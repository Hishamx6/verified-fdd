"""
5-Tuple IPv4 & IPv6 Cloud Firewall, AWS NACL JSON, Reachability, and CLI tests.
"""

from __future__ import annotations

import io
import json
import os
import tempfile
import unittest
from contextlib import redirect_stdout

from verified_fdd import (
    IPV4_5TUPLE_BOUNDS,
    audit_firewall,
    compile_policy,
    diff_firewalls,
    eval_fdd,
    eval_policy_flat,
    format_5tuple_packet,
    parse_aws_nacl_json,
    parse_aws_security_group_json,
    parse_iptables_save,
    parse_terraform_json,
    parse_text_firewall,
    query_reachability,
)
from verified_fdd.cli import main as cli_main


class TestFirewall5Tuple(unittest.TestCase):
    def test_ipv4_5tuple_refactoring_and_counterexample_hole(self) -> None:
        baseline_txt = """
        DEFAULT DENY
        # Block SSH from untrusted subnet before broad internal allow
        DENY  tcp 10.99.0.0/16 any -> 10.0.0.0/8 22
        ALLOW tcp 10.0.0.0/9   any -> 10.0.0.0/8 443
        ALLOW tcp 10.128.0.0/9 any -> 10.0.0.0/8 443
        ALLOW tcp 10.1.0.0/16  any -> 10.0.0.0/8 443  # shadowed redundant!
        """
        refactored_equiv_txt = """
        DEFAULT DENY
        DENY  tcp 10.99.0.0/16 any -> 10.0.0.0/8 22
        ALLOW tcp 10.0.0.0/8   any -> 10.0.0.0/8 443
        """
        buggy_refactor_txt = """
        DEFAULT DENY
        ALLOW tcp 10.0.0.0/8   any -> 10.0.0.0/8 22-443
        DENY  tcp 10.99.0.0/16 any -> 10.0.0.0/8 22
        """
        p_base = parse_text_firewall(baseline_txt)
        p_ok = parse_text_firewall(refactored_equiv_txt)
        p_bug = parse_text_firewall(buggy_refactor_txt)

        entries, pruned = audit_firewall(p_base)
        self.assertEqual(entries[3].status, "SHADOW_REDUNDANT")
        self.assertEqual(len(pruned.rules), 3)
        self.assertIsNone(diff_firewalls(p_base, p_ok))

        # Buggy refactor swapped rule order and widened port range -> catches SSH leak!
        diff = diff_firewalls(p_base, p_bug)
        self.assertIsNotNone(diff)
        assert diff is not None
        pkt, (a1, a2) = diff
        self.assertEqual((a1, a2), ("DENY", "ALLOW"))
        self.assertIn("proto=TCP(6)", format_5tuple_packet(pkt))

        # Reachability query: SSH from 10.99.0.0/16 must be unreachable on baseline, reachable on buggy!
        self.assertIsNone(
            query_reachability(
                p_base,
                src_ip="10.99.0.0/16",
                dst_ip="10.0.0.0/8",
                proto="tcp",
                dst_port=22,
                target_action="ALLOW",
            )
        )
        ssh_leak = query_reachability(
            p_bug,
            src_ip="10.99.0.0/16",
            dst_ip="10.0.0.0/8",
            proto="tcp",
            dst_port=22,
            target_action="ALLOW",
        )
        self.assertIsNotNone(ssh_leak)

    def test_ipv6_128bit_and_non_cidr_ip_ranges(self) -> None:
        v6_txt = """
        DEFAULT DENY
        ALLOW tcp 2001:db8::1-2001:db8::ff any -> 2001:db8:1::/48 80-443
        DENY  tcp 2001:db8::50             any -> 2001:db8:1::/48 80     # shadowed conflict!
        """
        pol6 = parse_text_firewall(v6_txt, ip_version=6)
        entries, _ = audit_firewall(pol6)
        self.assertEqual(entries[0].status, "LIVE")
        self.assertEqual(entries[1].status, "SHADOW_CONFLICT")
        self.assertEqual(entries[1].conflicting_action, "ALLOW")
        assert entries[1].witness_packet is not None
        self.assertIn("src=2001:db8::50", format_5tuple_packet(entries[1].witness_packet, ip_version=6))

    def test_aws_nacl_json_and_cli_gates(self) -> None:
        nacl_doc = {
            "Entries": [
                {
                    "RuleNumber": 200,
                    "Protocol": "6",
                    "RuleAction": "allow",
                    "Egress": False,
                    "CidrBlock": "10.0.1.0/24",
                    "PortRange": {"From": 443, "To": 443},
                },
                {
                    "RuleNumber": 100,
                    "Protocol": "6",
                    "RuleAction": "deny",
                    "Egress": False,
                    "CidrBlock": "10.0.0.0/16",
                    "PortRange": {"From": 1, "To": 1024},
                },
                {
                    "RuleNumber": 32767,
                    "Protocol": "-1",
                    "RuleAction": "deny",
                    "Egress": False,
                    "CidrBlock": "0.0.0.0/0",
                },
            ]
        }
        # RuleNumber 100 denies 10.0.0.0/16 on 1..1024 BEFORE RuleNumber 200 allows 10.0.1.0/24 on 443!
        pol = parse_aws_nacl_json(nacl_doc)
        entries, _ = audit_firewall(pol)
        self.assertEqual(entries[1].status, "SHADOW_CONFLICT")
        self.assertEqual(entries[1].conflicting_action, "DENY")

        with tempfile.TemporaryDirectory() as tmp:
            p_path = os.path.join(tmp, "nacl.json")
            with open(p_path, "w", encoding="utf-8") as fh:
                json.dump(nacl_doc, fh)

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli_main(["audit", p_path, "-f", "aws-nacl", "-o", "json", "--fail-on-conflict"])
            self.assertEqual(rc, 1)
            report = json.loads(buf.getvalue())
            self.assertEqual(report["shadow_conflicts"], 1)

    def test_terraform_plan_aws_sg_and_iptables_stateful_6tuple(self) -> None:
        # 1. AWS Security Group vs Terraform `aws_security_group` plan JSON equivalence
        aws_sg = {
            "SecurityGroups": [
                {
                    "IpPermissions": [
                        {
                            "IpProtocol": "tcp",
                            "FromPort": 443,
                            "ToPort": 443,
                            "IpRanges": [
                                {"CidrIp": "10.0.0.0/9"},
                                {"CidrIp": "10.128.0.0/9"},
                            ],
                        }
                    ]
                }
            ]
        }
        tf_plan = {
            "planned_values": {
                "root_module": {
                    "resources": [
                        {
                            "type": "aws_security_group",
                            "values": {
                                "ingress": [
                                    {
                                        "protocol": "tcp",
                                        "from_port": 443,
                                        "to_port": 443,
                                        "cidr_blocks": ["10.0.0.0/8"],
                                    }
                                ]
                            },
                        }
                    ]
                }
            }
        }
        pol_sg = parse_aws_security_group_json(aws_sg)
        pol_tf = parse_terraform_json(tf_plan)
        self.assertIsNone(diff_firewalls(pol_sg, pol_tf))

        # 2. Linux `iptables-save` 6-tuple `--ctstate` ordering bug detection!
        # Policy A blocks attacker BEFORE ESTABLISHED; Policy B puts DROP AFTER ESTABLISHED!
        ipt_block_all = """
        *filter
        :INPUT DROP [0:0]
        -A INPUT -s 198.51.100.0/24 -j DROP
        -A INPUT -m conntrack --ctstate RELATED,ESTABLISHED -j ACCEPT
        -A INPUT -p tcp -s 10.0.0.0/8 --dport 443 -m conntrack --ctstate NEW -j ACCEPT
        COMMIT
        """
        ipt_leaky_established = """
        *filter
        :INPUT DROP [0:0]
        -A INPUT -m conntrack --ctstate RELATED,ESTABLISHED -j ACCEPT
        -A INPUT -s 198.51.100.0/24 -j DROP
        -A INPUT -p tcp -s 10.0.0.0/8 --dport 443 -m conntrack --ctstate NEW -j ACCEPT
        COMMIT
        """
        pol_a = parse_iptables_save(ipt_block_all)
        pol_b = parse_iptables_save(ipt_leaky_established)
        self.assertTrue(pol_a.stateful and pol_b.stateful)
        diff = diff_firewalls(pol_a, pol_b)
        self.assertIsNotNone(diff)
        assert diff is not None
        wpkt, (v_a, v_b) = diff
        self.assertEqual((v_a, v_b), ("DENY", "ALLOW"))
        self.assertIn("src=198.51.100.0", format_5tuple_packet(wpkt))
        self.assertIn("ctstate=ESTABLISHED", format_5tuple_packet(wpkt))

    def test_500_rule_5tuple_short_circuit_performance(self) -> None:
        import random

        rng = random.Random(2026)
        rules = []
        for _ in range(500):
            base_s = rng.randint(0, (1 << 24) - 1) << 8
            base_d = rng.randint(0, (1 << 24) - 1) << 8
            proto = rng.choice([(6, 6), (17, 17), (0, 255)])
            dport = rng.choice([(80, 80), (443, 443), (1024, 65535)])
            box = ((base_s, base_s + 255), (base_d, base_d + 255), proto, (0, 65535), dport)
            rules.append((box, rng.choice(["ALLOW", "DENY"])))

        fdd = compile_policy(IPV4_5TUPLE_BOUNDS, rules, "DENY")
        for _ in range(100):
            r_box, _ = rng.choice(rules)
            pkt = tuple(lo for lo, _ in r_box)
            self.assertEqual(
                eval_fdd(fdd, "DENY", pkt),
                eval_policy_flat(rules, "DENY", pkt),
            )


if __name__ == "__main__":
    unittest.main()
