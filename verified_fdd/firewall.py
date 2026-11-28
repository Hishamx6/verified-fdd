"""
5-Tuple (Stateless) & 6-Tuple (Connection-State Aware) Cloud Firewall / AWS Security Group /
AWS NACL / Terraform JSON / Linux `iptables-save` Policy Analyzer (`verified_fdd.firewall`).

Maps packet headers onto exact closed integer intervals for formal analysis by `verified_fdd.core`:
  - Stateless 5-tuple: `(src_ip, dst_ip, protocol, src_port, dst_port)`
  - Stateful  6-tuple: `(src_ip, dst_ip, protocol, src_port, dst_port, ct_state)`
      where `ct_state = 0` (`NEW` / unsolicited flow initiation) and
            `ct_state = 1` (`ESTABLISHED` / `RELATED` return traffic).
"""

from __future__ import annotations

import ipaddress
import shlex
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .core import (
    Box,
    Interval,
    Packet,
    RuleAuditEntry,
    audit_policy,
    box_fdd,
    combine_fdd,
    compile_policy,
    diff_policies,
    find_where,
)

IPV4_MAX = (1 << 32) - 1
IPV6_MAX = (1 << 128) - 1

CT_NEW = 0
CT_ESTABLISHED = 1

IPV4_5TUPLE_BOUNDS: Tuple[int, ...] = (IPV4_MAX, IPV4_MAX, 255, 65535, 65535)
IPV6_5TUPLE_BOUNDS: Tuple[int, ...] = (IPV6_MAX, IPV6_MAX, 255, 65535, 65535)
IPV4_6TUPLE_BOUNDS: Tuple[int, ...] = (IPV4_MAX, IPV4_MAX, 255, 65535, 65535, 1)
IPV6_6TUPLE_BOUNDS: Tuple[int, ...] = (IPV6_MAX, IPV6_MAX, 255, 65535, 65535, 1)

PROTO_NAMES_TO_NUM: Dict[str, int] = {
    "icmp": 1,
    "igmp": 2,
    "tcp": 6,
    "udp": 17,
    "gre": 47,
    "esp": 50,
    "ah": 51,
    "icmpv6": 58,
    "ipv6-icmp": 58,
    "ospf": 89,
    "sctp": 132,
}
PROTO_NUM_TO_NAME: Dict[int, str] = {
    1: "ICMP",
    2: "IGMP",
    6: "TCP",
    17: "UDP",
    47: "GRE",
    50: "ESP",
    51: "AH",
    58: "ICMPV6",
    89: "OSPF",
    132: "SCTP",
}


@dataclass(frozen=True, slots=True)
class FirewallRule:
    """High-level 5-tuple or 6-tuple (`ct_state`) firewall rule."""

    action: str
    src_ip: Interval
    dst_ip: Interval
    proto: Interval
    src_port: Interval
    dst_port: Interval
    ct_state: Interval = (0, 1)
    comment: str = ""

    def to_box(self, *, stateful: bool = False) -> Box:
        if stateful:
            return (self.src_ip, self.dst_ip, self.proto, self.src_port, self.dst_port, self.ct_state)
        return (self.src_ip, self.dst_ip, self.proto, self.src_port, self.dst_port)

    @property
    def box(self) -> Box:
        return self.to_box(stateful=False)


@dataclass(frozen=True, slots=True)
class FirewallPolicy:
    """Complete 5-tuple (stateless) or 6-tuple (`stateful=True`) firewall / Cloud ACL policy."""

    rules: Tuple[FirewallRule, ...]
    default_action: str = "DENY"
    ip_version: int = 4
    stateful: bool = False

    @property
    def bounds(self) -> Tuple[int, ...]:
        if self.stateful:
            return IPV6_6TUPLE_BOUNDS if self.ip_version == 6 else IPV4_6TUPLE_BOUNDS
        return IPV6_5TUPLE_BOUNDS if self.ip_version == 6 else IPV4_5TUPLE_BOUNDS

    @property
    def raw_rules(self) -> List[Tuple[Box, str]]:
        return [(r.to_box(stateful=self.stateful), r.action) for r in self.rules]


def parse_ip_interval(spec: str, *, ip_version: int = 4) -> Interval:
    """Parse `'any'`, CIDR (`'10.1.0.0/16'`), single IP (`'10.0.0.1'`), or range (`'10.0.0.1-10.0.0.50'`)."""
    s = spec.strip().lower()
    max_ip = IPV6_MAX if ip_version == 6 else IPV4_MAX
    if s in ("any", "*", "all"):
        return (0, max_ip)
    if "-" in s:
        left, right = s.split("-", 1)
        a_lo = ipaddress.ip_address(left.strip())
        a_hi = ipaddress.ip_address(right.strip())
        if a_lo.version != ip_version or a_hi.version != ip_version:
            raise ValueError(f"IP version mismatch in range {spec!r} (expected IPv{ip_version})")
        if int(a_lo) > int(a_hi):
            raise ValueError(f"Inverted IP range {spec!r}")
        return (int(a_lo), int(a_hi))
    if "/" in s:
        net = ipaddress.ip_network(s, strict=False)
        if net.version != ip_version:
            raise ValueError(f"Expected IPv{ip_version} CIDR, got {spec!r}")
        return (int(net.network_address), int(net.broadcast_address))
    addr = ipaddress.ip_address(s)
    if addr.version != ip_version:
        raise ValueError(f"Expected IPv{ip_version} address, got {spec!r}")
    v = int(addr)
    return (v, v)


def parse_proto_interval(spec: str | int) -> Interval:
    """Parse protocol `'any'`/`'*'`/`'-1'`, name (`'tcp'`, `'udp'`), int (`6`), or range (`'50-51'`)."""
    if isinstance(spec, int):
        if spec == -1:
            return (0, 255)
        if not (0 <= spec <= 255):
            raise ValueError(f"Protocol number out of [0, 255]: {spec}")
        return (spec, spec)
    s = spec.strip().lower()
    if s in ("any", "*", "all", "-1"):
        return (0, 255)
    if s in PROTO_NAMES_TO_NUM:
        p = PROTO_NAMES_TO_NUM[s]
        return (p, p)
    if "-" in s:
        lo_s, hi_s = s.split("-", 1)
        lo, hi = int(lo_s), int(hi_s)
        if not (0 <= lo <= hi <= 255):
            raise ValueError(f"Invalid protocol range {spec!r}")
        return (lo, hi)
    p = int(s)
    if not (0 <= p <= 255):
        raise ValueError(f"Protocol number out of [0, 255]: {spec!r}")
    return (p, p)


def parse_port_interval(spec: str | int) -> Interval:
    """Parse TCP/UDP port `'any'`/`'*'`, single port (`443`), or range (`'1024-65535'` / `'80:443'`)."""
    if isinstance(spec, int):
        if not (0 <= spec <= 65535):
            raise ValueError(f"Port out of [0, 65535]: {spec}")
        return (spec, spec)
    s = spec.strip().lower()
    if s in ("any", "*", "all"):
        return (0, 65535)
    if "-" in s or ":" in s:
        sep = "-" if "-" in s else ":"
        lo_s, hi_s = s.split(sep, 1)
        lo, hi = int(lo_s), int(hi_s)
        if not (0 <= lo <= hi <= 65535):
            raise ValueError(f"Invalid port range {spec!r}")
        return (lo, hi)
    p = int(s)
    if not (0 <= p <= 65535):
        raise ValueError(f"Port out of [0, 65535]: {spec!r}")
    return (p, p)


def parse_ctstate_interval(spec: str) -> Interval:
    """Parse connection-tracking state `'any'`, `'NEW'`, or `'ESTABLISHED,RELATED'` into `[0, 1]`."""
    tokens = {t.strip().upper() for t in spec.split(",") if t.strip()}
    if not tokens or "ANY" in tokens or "*" in tokens:
        return (0, 1)
    has_new = bool(tokens & {"NEW", "UNTRACKED"})
    has_est = bool(tokens & {"ESTABLISHED", "RELATED"})
    if has_new and has_est:
        return (0, 1)
    if has_new:
        return (CT_NEW, CT_NEW)
    if has_est:
        return (CT_ESTABLISHED, CT_ESTABLISHED)
    raise ValueError(f"Unsupported ctstate specification: {spec!r}")


def format_5tuple_packet(pkt: Packet, *, ip_version: int = 4) -> str:
    """Format a 5-tuple or 6-tuple integer packet into human-readable IP/proto/port[/ctstate] notation."""
    src_i, dst_i, proto_i, sport_i, dport_i = pkt[:5]
    ip_cls = ipaddress.IPv6Address if ip_version == 6 else ipaddress.IPv4Address
    proto_label = f"{PROTO_NUM_TO_NAME.get(proto_i, 'PROTO')}({proto_i})"
    base = (
        f"src={ip_cls(src_i)} dst={ip_cls(dst_i)} "
        f"proto={proto_label} sport={sport_i} dport={dport_i}"
    )
    if len(pkt) >= 6:
        ct_str = "ESTABLISHED" if pkt[5] == CT_ESTABLISHED else "NEW"
        return f"{base} ctstate={ct_str}"
    return base


def parse_text_firewall(
    text: str,
    *,
    default_action: str = "DENY",
    ip_version: int = 4,
    stateful: bool = False,
) -> FirewallPolicy:
    """Parse concise firewall DSL lines:
    `<ACTION> <PROTO> <SRC_IP> <SRC_PORT> -> <DST_IP> <DST_PORT> [ctstate=NEW|ESTABLISHED] [# comment]`
    """
    rules: List[FirewallRule] = []
    for line_no, raw_line in enumerate(text.splitlines(), start=1):
        comment = ""
        line = raw_line
        if "#" in line:
            line, comment = line.split("#", 1)
            comment = comment.strip()
        line = line.strip()
        if not line:
            continue
        if line.upper().startswith("DEFAULT "):
            default_action = line.split(None, 1)[1].strip().upper()
            continue
        toks = line.replace("->", " ").split()
        ct_iv = (0, 1)
        if len(toks) == 7 and toks[6].lower().startswith("ctstate="):
            ct_iv = parse_ctstate_interval(toks[6].split("=", 1)[1])
            toks = toks[:6]
            stateful = True
        if len(toks) != 6:
            raise ValueError(
                f"Line {line_no}: expected '<ACTION> <PROTO> <SRC_IP> <SRC_PORT> -> <DST_IP> <DST_PORT>', "
                f"got {raw_line!r}"
            )
        act, proto_s, src_s, sport_s, dst_s, dport_s = toks
        rules.append(
            FirewallRule(
                action=act.upper(),
                src_ip=parse_ip_interval(src_s, ip_version=ip_version),
                dst_ip=parse_ip_interval(dst_s, ip_version=ip_version),
                proto=parse_proto_interval(proto_s),
                src_port=parse_port_interval(sport_s),
                dst_port=parse_port_interval(dport_s),
                ct_state=ct_iv,
                comment=comment,
            )
        )
    return FirewallPolicy(
        rules=tuple(rules),
        default_action=default_action.upper(),
        ip_version=ip_version,
        stateful=stateful,
    )


def parse_aws_nacl_json(
    data: Dict[str, Any] | List[Dict[str, Any]],
    *,
    egress: bool = False,
    ip_version: int = 4,
) -> FirewallPolicy:
    """Parse AWS EC2 `NetworkAcl` JSON (`Entries` list) into a canonical stateless `FirewallPolicy`."""
    entries = data["Entries"] if isinstance(data, dict) and "Entries" in data else data
    if not isinstance(entries, list):
        raise ValueError("AWS NACL JSON must be a list of Entries or {'Entries': [...]}")

    filtered = [e for e in entries if bool(e.get("Egress", False)) == egress]
    filtered.sort(key=lambda e: int(e["RuleNumber"]))

    default_action = "DENY"
    rules: List[FirewallRule] = []
    max_ip = IPV6_MAX if ip_version == 6 else IPV4_MAX

    for entry in filtered:
        rnum = int(entry["RuleNumber"])
        act = str(entry["RuleAction"]).upper()
        if rnum >= 32767:
            default_action = act
            continue
        cidr = entry.get("Ipv6CidrBlock") if ip_version == 6 else entry.get("CidrBlock")
        if not cidr:
            continue
        ip_iv = parse_ip_interval(cidr, ip_version=ip_version)
        proto_iv = parse_proto_interval(str(entry.get("Protocol", "-1")))
        if "PortRange" in entry and entry["PortRange"]:
            pr = entry["PortRange"]
            port_iv = (int(pr["From"]), int(pr["To"]))
        else:
            port_iv = (0, 65535)

        src_ip = (0, max_ip) if egress else ip_iv
        dst_ip = ip_iv if egress else (0, max_ip)
        rules.append(
            FirewallRule(
                action=act,
                src_ip=src_ip,
                dst_ip=dst_ip,
                proto=proto_iv,
                src_port=(0, 65535),
                dst_port=port_iv,
                comment=f"RuleNumber={rnum}",
            )
        )

    return FirewallPolicy(rules=tuple(rules), default_action=default_action, ip_version=ip_version)


def parse_aws_security_group_json(
    data: Dict[str, Any],
    *,
    egress: bool = False,
    ip_version: int = 4,
    stateful: bool = True,
) -> FirewallPolicy:
    """Parse AWS EC2 `describe-security-groups` JSON (`SecurityGroups[0]` or single SG dict).

    Models AWS Security Groups accurately:
      - If `stateful=True` (default): inserts the implicit top-priority `ESTABLISHED` return-traffic
        rule (`ct_state == 1 -> ALLOW`), followed by explicit `ALLOW` rules on `NEW`/all flows, and
        implicit fallback `default_action = 'DENY'`.
    """
    sg = data["SecurityGroups"][0] if "SecurityGroups" in data and data["SecurityGroups"] else data
    key = "IpPermissionsEgress" if egress else "IpPermissions"
    perms = sg.get(key, [])
    max_ip = IPV6_MAX if ip_version == 6 else IPV4_MAX

    rules: List[FirewallRule] = []
    if stateful:
        rules.append(
            FirewallRule(
                action="ALLOW",
                src_ip=(0, max_ip),
                dst_ip=(0, max_ip),
                proto=(0, 255),
                src_port=(0, 65535),
                dst_port=(0, 65535),
                ct_state=(CT_ESTABLISHED, CT_ESTABLISHED),
                comment="Implicit AWS SG stateful return traffic",
            )
        )

    for perm in perms:
        proto_raw = str(perm.get("IpProtocol", "-1"))
        proto_iv = parse_proto_interval(proto_raw)
        if proto_raw in ("-1", "all") or perm.get("FromPort") in (None, -1):
            port_iv = (0, 65535)
        else:
            port_iv = (int(perm["FromPort"]), int(perm["ToPort"]))

        cidr_items = perm.get("Ipv6Ranges", []) if ip_version == 6 else perm.get("IpRanges", [])
        cidr_key = "CidrIpv6" if ip_version == 6 else "CidrIp"
        for c_obj in cidr_items:
            cidr = c_obj.get(cidr_key)
            if not cidr:
                continue
            ip_iv = parse_ip_interval(cidr, ip_version=ip_version)
            src_ip = (0, max_ip) if egress else ip_iv
            dst_ip = ip_iv if egress else (0, max_ip)
            rules.append(
                FirewallRule(
                    action="ALLOW",
                    src_ip=src_ip,
                    dst_ip=dst_ip,
                    proto=proto_iv,
                    src_port=(0, 65535),
                    dst_port=port_iv,
                    ct_state=(CT_NEW, CT_NEW) if stateful else (0, 1),
                    comment=str(c_obj.get("Description", "")),
                )
            )

    return FirewallPolicy(
        rules=tuple(rules),
        default_action="DENY",
        ip_version=ip_version,
        stateful=stateful,
    )


def parse_terraform_json(
    data: Dict[str, Any],
    *,
    egress: bool = False,
    ip_version: int = 4,
    stateful_sg: bool = True,
) -> FirewallPolicy:
    """Parse `terraform show -json` plan or state output containing `aws_security_group` or
    `aws_network_acl` resources."""
    root = (
        data.get("planned_values", {}).get("root_module")
        or data.get("values", {}).get("root_module")
        or data.get("root_module")
        or data
    )
    resources = root.get("resources", [])
    max_ip = IPV6_MAX if ip_version == 6 else IPV4_MAX

    # Check if an aws_network_acl resource is present
    for res in resources:
        if res.get("type") == "aws_network_acl":
            vals = res.get("values", {})
            block_list = vals.get("egress" if egress else "ingress", [])
            entries = []
            for blk in block_list:
                cidr = blk.get("ipv6_cidr_block") if ip_version == 6 else blk.get("cidr_block")
                if not cidr:
                    continue
                entries.append(
                    {
                        "RuleNumber": int(blk["rule_no"]),
                        "RuleAction": str(blk["action"]),
                        "Egress": egress,
                        "Protocol": str(blk.get("protocol", "-1")),
                        "CidrBlock": cidr if ip_version == 4 else None,
                        "Ipv6CidrBlock": cidr if ip_version == 6 else None,
                        "PortRange": {
                            "From": int(blk.get("from_port", 0)),
                            "To": int(blk.get("to_port", 65535)),
                        }
                        if blk.get("from_port") is not None and int(blk.get("to_port", 0)) > 0
                        else None,
                    }
                )
            return parse_aws_nacl_json(entries, egress=egress, ip_version=ip_version)

    # Otherwise collect aws_security_group / aws_vpc_security_group_*_rule resources
    perms: List[Dict[str, Any]] = []
    for res in resources:
        rtype = res.get("type", "")
        vals = res.get("values", {})
        if rtype == "aws_security_group":
            blocks = vals.get("egress" if egress else "ingress", [])
            for blk in blocks:
                cidrs = blk.get("ipv6_cidr_blocks" if ip_version == 6 else "cidr_blocks") or []
                from_p = int(blk.get("from_port", 0))
                to_p = int(blk.get("to_port", 0))
                proto = str(blk.get("protocol", "-1"))
                if proto not in ("-1", "all") and from_p == 0 and to_p == 0:
                    from_p, to_p = 0, 65535
                range_key = "Ipv6Ranges" if ip_version == 6 else "IpRanges"
                c_key = "CidrIpv6" if ip_version == 6 else "CidrIp"
                perms.append(
                    {
                        "IpProtocol": proto,
                        "FromPort": from_p,
                        "ToPort": to_p,
                        range_key: [{c_key: c, "Description": str(blk.get("description") or "")} for c in cidrs],
                    }
                )
        elif (not egress and rtype == "aws_vpc_security_group_ingress_rule") or (
            egress and rtype == "aws_vpc_security_group_egress_rule"
        ):
            cidr = vals.get("cidr_ipv6" if ip_version == 6 else "cidr_ipv4")
            if cidr:
                range_key = "Ipv6Ranges" if ip_version == 6 else "IpRanges"
                c_key = "CidrIpv6" if ip_version == 6 else "CidrIp"
                perms.append(
                    {
                        "IpProtocol": str(vals.get("ip_protocol", "-1")),
                        "FromPort": vals.get("from_port"),
                        "ToPort": vals.get("to_port"),
                        range_key: [{c_key: cidr}],
                    }
                )

    sg_key = "IpPermissionsEgress" if egress else "IpPermissions"
    return parse_aws_security_group_json(
        {sg_key: perms},
        egress=egress,
        ip_version=ip_version,
        stateful=stateful_sg,
    )


def parse_iptables_save(
    text: str,
    *,
    chain: str = "INPUT",
    ip_version: int = 4,
) -> FirewallPolicy:
    """Parse Linux `iptables-save` / `ip6tables-save` filter rules for `chain`.

    Automatically enables 6-tuple `stateful=True` mode whenever `-m state` or `-m conntrack`
    (`--state` / `--ctstate`) appears in the chain.
    """
    target_map = {
        "ACCEPT": "ALLOW",
        "DROP": "DENY",
        "REJECT": "REJECT",
    }
    default_action = "ALLOW"
    parsed_items: List[Tuple[str, Interval, Interval, Interval, Interval, Interval, Optional[Interval], str]] = []
    uses_ct = False
    max_ip = IPV6_MAX if ip_version == 6 else IPV4_MAX

    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#") or line.startswith("*") or line == "COMMIT":
            continue
        if line.startswith(":"):
            # e.g. `:INPUT DROP [0:0]`
            parts = line[1:].split()
            if len(parts) >= 2 and parts[0] == chain and parts[1].upper() in target_map:
                default_action = target_map[parts[1].upper()]
            continue

        toks = shlex.split(line)
        if len(toks) < 4 or toks[0] not in ("-A", "--append") or toks[1] != chain:
            continue

        src_iv: Interval = (0, max_ip)
        dst_iv: Interval = (0, max_ip)
        proto_iv: Interval = (0, 255)
        sport_iv: Interval = (0, 65535)
        dport_iv: Interval = (0, 65535)
        ct_iv: Optional[Interval] = None
        action = "DENY"

        i = 2
        while i < len(toks):
            flag = toks[i]
            if flag in ("-s", "--source", "--src"):
                src_iv = parse_ip_interval(toks[i + 1], ip_version=ip_version)
                i += 2
            elif flag in ("-d", "--destination", "--dst"):
                dst_iv = parse_ip_interval(toks[i + 1], ip_version=ip_version)
                i += 2
            elif flag in ("-p", "--protocol"):
                proto_iv = parse_proto_interval(toks[i + 1])
                i += 2
            elif flag in ("--sport", "--source-port"):
                sport_iv = parse_port_interval(toks[i + 1])
                i += 2
            elif flag in ("--dport", "--destination-port"):
                dport_iv = parse_port_interval(toks[i + 1])
                i += 2
            elif flag in ("--ctstate", "--state"):
                ct_iv = parse_ctstate_interval(toks[i + 1])
                uses_ct = True
                i += 2
            elif flag in ("-j", "--jump"):
                raw_t = toks[i + 1].upper()
                action = target_map.get(raw_t, raw_t)
                i += 2
            elif flag in ("-m", "--match"):
                i += 2
            else:
                i += 1

        parsed_items.append((action, src_iv, dst_iv, proto_iv, sport_iv, dport_iv, ct_iv, line))

    rules = tuple(
        FirewallRule(
            action=act,
            src_ip=s_iv,
            dst_ip=d_iv,
            proto=p_iv,
            src_port=sp_iv,
            dst_port=dp_iv,
            ct_state=(0, 1) if ct_iv is None else ct_iv,
            comment=raw,
        )
        for act, s_iv, d_iv, p_iv, sp_iv, dp_iv, ct_iv, raw in parsed_items
    )
    return FirewallPolicy(
        rules=rules,
        default_action=default_action,
        ip_version=ip_version,
        stateful=uses_ct,
    )


def audit_firewall(
    policy: FirewallPolicy,
) -> Tuple[List[RuleAuditEntry[str]], FirewallPolicy]:
    """Audit a `FirewallPolicy` for live rules, harmless redundancies, and shadowing conflicts."""
    entries, _ = audit_policy(policy.bounds, policy.raw_rules)
    live_rules = tuple(policy.rules[e.index] for e in entries if e.status == "LIVE")
    return entries, FirewallPolicy(
        rules=live_rules,
        default_action=policy.default_action,
        ip_version=policy.ip_version,
        stateful=policy.stateful,
    )


def diff_firewalls(
    policy1: FirewallPolicy,
    policy2: FirewallPolicy,
) -> Optional[Tuple[Packet, Tuple[str, str]]]:
    """Prove equivalence of two firewalls or synthesize a concrete counterexample packet."""
    if policy1.ip_version != policy2.ip_version:
        raise ValueError("Cannot diff IPv4 policy against IPv6 policy")
    use_stateful = policy1.stateful or policy2.stateful
    p1 = FirewallPolicy(policy1.rules, policy1.default_action, policy1.ip_version, stateful=use_stateful)
    p2 = FirewallPolicy(policy2.rules, policy2.default_action, policy2.ip_version, stateful=use_stateful)
    return diff_policies(
        p1.bounds,
        p1.raw_rules,
        p1.default_action,
        p2.bounds and p2.raw_rules,
        p2.default_action,
    )


def query_reachability(
    policy: FirewallPolicy,
    *,
    src_ip: str = "any",
    dst_ip: str = "any",
    proto: str | int = "any",
    src_port: str | int = "any",
    dst_port: str | int = "any",
    ct_state: str = "NEW",
    target_action: str = "ALLOW",
) -> Optional[Packet]:
    """Search the entire 5-tuple/6-tuple subspace for a packet achieving `target_action`."""
    v = policy.ip_version
    q_ivs: List[Interval] = [
        parse_ip_interval(src_ip, ip_version=v),
        parse_ip_interval(dst_ip, ip_version=v),
        parse_proto_interval(proto),
        parse_port_interval(src_port),
        parse_port_interval(dst_port),
    ]
    if policy.stateful:
        q_ivs.append(parse_ctstate_interval(ct_state))
    q_box: Box = tuple(q_ivs)
    pol_fdd = compile_policy(policy.bounds, policy.raw_rules, policy.default_action)
    q_mask = box_fdd(policy.bounds, q_box, True, False)
    want = target_action.upper()
    hit_fdd = combine_fdd(
        lambda act, in_q: in_q and (act == want),
        policy.bounds,
        pol_fdd,
        q_mask,
    )
    ans = find_where(bool, policy.bounds, hit_fdd)
    return None if ans is None else ans[0]
