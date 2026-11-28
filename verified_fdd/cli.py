"""
Production DevSecOps Command-Line Interface (`verified-fdd` / `python -m verified_fdd`).

Subcommands:
  - `audit`: Detect shadowed/dead rules and classify harmless redundancy vs critical security conflicts.
  - `diff`:  Prove 100% 5-tuple equivalence between two firewall/NACL policies or synthesize a counterexample packet.
  - `reach`: Verify reachability / isolation invariants across all 2^104 IPv4 or 2^296 IPv6 5-tuple packets.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence

from .firewall import (
    FirewallPolicy,
    FirewallRule,
    audit_firewall,
    diff_firewalls,
    format_5tuple_packet,
    parse_aws_nacl_json,
    parse_aws_security_group_json,
    parse_ip_interval,
    parse_iptables_save,
    parse_port_interval,
    parse_proto_interval,
    parse_terraform_json,
    parse_text_firewall,
    query_reachability,
)

SUPPORTED_FORMATS = ["text", "json", "aws-nacl", "aws-sg", "terraform", "iptables"]


def _load_policy(path: str, fmt: str, ip_version: int) -> FirewallPolicy:
    raw = sys.stdin.read() if path == "-" else Path(path).read_text(encoding="utf-8")
    if fmt == "aws-nacl":
        return parse_aws_nacl_json(json.loads(raw), ip_version=ip_version)
    if fmt == "aws-sg":
        return parse_aws_security_group_json(json.loads(raw), ip_version=ip_version)
    if fmt == "terraform":
        return parse_terraform_json(json.loads(raw), ip_version=ip_version)
    if fmt == "iptables":
        return parse_iptables_save(raw, ip_version=ip_version)
    if fmt == "json":
        obj = json.loads(raw)
        default_act = str(obj.get("default", "DENY")).upper()
        ver = int(obj.get("ip_version", ip_version))
        rules: List[FirewallRule] = []
        for item in obj.get("rules", []):
            rules.append(
                FirewallRule(
                    action=str(item["action"]).upper(),
                    src_ip=parse_ip_interval(str(item.get("src_ip", "any")), ip_version=ver),
                    dst_ip=parse_ip_interval(str(item.get("dst_ip", "any")), ip_version=ver),
                    proto=parse_proto_interval(item.get("proto", "any")),
                    src_port=parse_port_interval(item.get("src_port", "any")),
                    dst_port=parse_port_interval(item.get("dst_port", "any")),
                    comment=str(item.get("comment", "")),
                )
            )
        return FirewallPolicy(rules=tuple(rules), default_action=default_act, ip_version=ver)
    return parse_text_firewall(raw, ip_version=ip_version)


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="verified-fdd",
        description="Formally verified (Lean 4) 5-Tuple Firewall & Cloud ACL Equivalence/Shadow Auditor.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    # audit
    p_audit = sub.add_parser("audit", help="Audit a policy for shadowed rules and security conflicts")
    p_audit.add_argument("policy", help="Policy file path or '-' for stdin")
    p_audit.add_argument("-f", "--format", choices=SUPPORTED_FORMATS, default="text")
    p_audit.add_argument("-o", "--output", choices=["text", "json"], default="text")
    p_audit.add_argument("-6", "--ipv6", action="store_true", help="Interpret addresses as IPv6")
    p_audit.add_argument("--fail-on-shadow", action="store_true", help="Exit 1 if any shadowed rule exists")
    p_audit.add_argument(
        "--fail-on-conflict",
        action="store_true",
        help="Exit 1 if any shadowed rule conflicts with an earlier verdict",
    )

    # diff
    p_diff = sub.add_parser("diff", help="Prove two policies equivalent or print a counterexample packet")
    p_diff.add_argument("policy1", help="Baseline policy path")
    p_diff.add_argument("policy2", help="Candidate policy path")
    p_diff.add_argument("-f", "--format", choices=SUPPORTED_FORMATS, default="text")
    p_diff.add_argument("-o", "--output", choices=["text", "json"], default="text")
    p_diff.add_argument("-6", "--ipv6", action="store_true", help="Interpret addresses as IPv6")

    # reach
    p_reach = sub.add_parser("reach", help="Query whether any packet in a subspace achieves an action")
    p_reach.add_argument("policy", help="Policy file path or '-'")
    p_reach.add_argument("-f", "--format", choices=SUPPORTED_FORMATS, default="text")
    p_reach.add_argument("-6", "--ipv6", action="store_true")
    p_reach.add_argument("--src", default="any")
    p_reach.add_argument("--dst", default="any")
    p_reach.add_argument("--proto", default="any")
    p_reach.add_argument("--sport", default="any")
    p_reach.add_argument("--dport", default="any")
    p_reach.add_argument("--ctstate", default="NEW", help="Connection state for 6-tuple policies (default: NEW)")
    p_reach.add_argument("--action", default="ALLOW", help="Action to search for (default: ALLOW)")
    p_reach.add_argument("--forbid", action="store_true", help="Exit 1 if a matching witness packet is found")

    args = parser.parse_args(argv)
    ver = 6 if getattr(args, "ipv6", False) else 4

    if args.cmd == "audit":
        pol = _load_policy(args.policy, args.format, ver)
        entries, pruned = audit_firewall(pol)
        conflicts = [e for e in entries if e.status == "SHADOW_CONFLICT"]
        redundants = [e for e in entries if e.status == "SHADOW_REDUNDANT"]

        if args.output == "json":
            payload: Dict[str, Any] = {
                "total_rules": len(pol.rules),
                "live_rules": len(pruned.rules),
                "shadow_redundant": len(redundants),
                "shadow_conflicts": len(conflicts),
                "entries": [
                    {
                        "index": e.index,
                        "status": e.status,
                        "conflicting_action": e.conflicting_action,
                        "witness": (
                            format_5tuple_packet(e.witness_packet, ip_version=pol.ip_version)
                            if e.witness_packet is not None
                            else None
                        ),
                    }
                    for e in entries
                ],
            }
            sys.stdout.write(json.dumps(payload, indent=2) + "\n")
        else:
            sys.stdout.write(
                f"Policy Audit: {len(pol.rules)} rules -> {len(pruned.rules)} live, "
                f"{len(redundants)} redundant, {len(conflicts)} conflict(s)\n"
            )
            for e in entries:
                if e.status == "LIVE":
                    assert e.witness_packet is not None
                    sys.stdout.write(
                        f"  [LIVE]             rule #{e.index}: sample {format_5tuple_packet(e.witness_packet, ip_version=pol.ip_version)}\n"
                    )
                elif e.status == "SHADOW_REDUNDANT":
                    sys.stdout.write(f"  [SHADOW_REDUNDANT] rule #{e.index}: safely removable\n")
                else:
                    assert e.witness_packet is not None
                    sys.stdout.write(
                        f"  [SHADOW_CONFLICT]  rule #{e.index}: wanted {pol.rules[e.index].action}, "
                        f"overridden by {e.conflicting_action} on {format_5tuple_packet(e.witness_packet, ip_version=pol.ip_version)}\n"
                    )

        if args.fail_on_conflict and conflicts:
            return 1
        if args.fail_on_shadow and (conflicts or redundants):
            return 1
        return 0

    if args.cmd == "diff":
        pol1 = _load_policy(args.policy1, args.format, ver)
        pol2 = _load_policy(args.policy2, args.format, ver)
        ans = diff_firewalls(pol1, pol2)
        if ans is None:
            if args.output == "json":
                sys.stdout.write(json.dumps({"equivalent": True, "counterexample": None}, indent=2) + "\n")
            else:
                sys.stdout.write("EQUIVALENT: 100% identical verdict across all 5-tuple packets.\n")
            return 0
        pkt, (a1, a2) = ans
        desc = format_5tuple_packet(pkt, ip_version=pol1.ip_version)
        if args.output == "json":
            sys.stdout.write(
                json.dumps(
                    {
                        "equivalent": False,
                        "counterexample": desc,
                        "raw_packet": list(pkt),
                        "policy1_action": a1,
                        "policy2_action": a2,
                    },
                    indent=2,
                )
                + "\n"
            )
        else:
            sys.stdout.write(f"DIFFERENT: policy1={a1} vs policy2={a2} on {desc}\n")
        return 1

    # reach
    pol = _load_policy(args.policy, args.format, ver)
    pkt = query_reachability(
        pol,
        src_ip=args.src,
        dst_ip=args.dst,
        proto=args.proto,
        src_port=args.sport,
        dst_port=args.dport,
        ct_state=args.ctstate,
        target_action=args.action,
    )
    if pkt is None:
        sys.stdout.write(f"UNREACHABLE: no matching packet achieves action {args.action.upper()}.\n")
        return 0
    sys.stdout.write(
        f"REACHABLE ({args.action.upper()}): {format_5tuple_packet(pkt, ip_version=pol.ip_version)}\n"
    )
    return 1 if args.forbid else 0


if __name__ == "__main__":
    raise SystemExit(main())
