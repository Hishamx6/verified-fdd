"""
verified_fdd
============
Formally verified (Pure Lean 4) multi-dimensional Firewall Decision Diagram (FDD)
policy compiler, differential equivalence verifier, multi-rule shadow detector,
and 5-tuple/6-tuple Cloud ACL & Firewall reachability analyzer.

Literature credit:
  Mohamed G. Gouda and Alex X. Liu, "Firewall Design: Consistency, Completeness,
  and Compactness" (IEEE ICDCS 2004) and "Structured Firewall Design"
  (Computer Networks, Vol. 51, No. 4, 2007).
"""

from .core import (
    FDDBranch,
    FDDNode,
    FDDTerminal,
    RuleAuditEntry,
    audit_policy,
    box_fdd,
    coalesce_segs,
    combine_fdd,
    compile_first_match,
    compile_policy,
    const_fdd,
    diff_policies,
    eval_fdd,
    eval_policy_flat,
    find_where,
    prune_shadowed,
)
from .firewall import (
    CT_ESTABLISHED,
    CT_NEW,
    IPV4_5TUPLE_BOUNDS,
    IPV4_6TUPLE_BOUNDS,
    IPV6_5TUPLE_BOUNDS,
    IPV6_6TUPLE_BOUNDS,
    FirewallPolicy,
    FirewallRule,
    audit_firewall,
    diff_firewalls,
    format_5tuple_packet,
    parse_aws_nacl_json,
    parse_aws_security_group_json,
    parse_ctstate_interval,
    parse_ip_interval,
    parse_iptables_save,
    parse_port_interval,
    parse_proto_interval,
    parse_terraform_json,
    parse_text_firewall,
    query_reachability,
)

__all__ = [
    "CT_ESTABLISHED",
    "CT_NEW",
    "FDDBranch",
    "FDDNode",
    "FDDTerminal",
    "FirewallPolicy",
    "FirewallRule",
    "IPV4_5TUPLE_BOUNDS",
    "IPV4_6TUPLE_BOUNDS",
    "IPV6_5TUPLE_BOUNDS",
    "IPV6_6TUPLE_BOUNDS",
    "RuleAuditEntry",
    "audit_firewall",
    "audit_policy",
    "box_fdd",
    "coalesce_segs",
    "combine_fdd",
    "compile_first_match",
    "compile_policy",
    "const_fdd",
    "diff_firewalls",
    "diff_policies",
    "eval_fdd",
    "eval_policy_flat",
    "find_where",
    "format_5tuple_packet",
    "parse_aws_nacl_json",
    "parse_aws_security_group_json",
    "parse_ctstate_interval",
    "parse_ip_interval",
    "parse_iptables_save",
    "parse_port_interval",
    "parse_proto_interval",
    "parse_terraform_json",
    "parse_text_firewall",
    "prune_shadowed",
    "query_reachability",
]
