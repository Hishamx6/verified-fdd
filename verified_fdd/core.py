"""
Core arbitrary-dimension Interval Firewall Decision Diagram engine (`verified_fdd.core`).

Implements the exact operations proved in `VerifiedFDD/{Spec,Segments,FDD,Verification}.lean`
over arbitrary-precision Python `int` intervals (supporting 32-bit IPv4, 128-bit IPv6,
ports, protocols, connection-tracking state tags, and arbitrary multi-dimensional domains).

Includes canonical hash-consed node interning and algebraic constant-subtree short-circuiting
(`right_identity` / `left_annihilator`) to prevent state explosion on large 1,000+ rule policies
while remaining 100% semantically and structurally identical to the Pure Lean 4 specification.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Dict, Generic, Hashable, List, Optional, Sequence, Tuple, TypeVar, Union

A = TypeVar("A", bound=Hashable)
B = TypeVar("B", bound=Hashable)
C = TypeVar("C", bound=Hashable)

Interval = Tuple[int, int]
Packet = Tuple[int, ...]
Box = Tuple[Interval, ...]
Rule = Tuple[Box, A]
Bounds = Tuple[int, ...]

_NON_UNIFORM = object()


@dataclass(frozen=True, slots=True)
class FDDTerminal(Generic[A]):
    """Leaf terminal decision node of an FDD."""

    action: A


@dataclass(frozen=True, slots=True)
class FDDBranch(Generic[A]):
    """Internal dimension node storing a complete disjoint contiguous partition of `[0, B]`.

    `uniform_action` caches `act` iff this branch consists of a single `[0, B]` segment whose
    entire descendant sub-diagram uniformly evaluates to `act` (enabling O(1) short-circuiting).
    """

    segs: Tuple[Tuple[int, int, "FDDNode[A]"], ...]
    uniform_action: object = _NON_UNIFORM


FDDNode = Union[FDDTerminal[A], FDDBranch[A]]


def _uniform_val(node: FDDNode[A]) -> object:
    if isinstance(node, FDDTerminal):
        return node.action
    return node.uniform_action


def _make_branch(segs: Tuple[Tuple[int, int, FDDNode[A]], ...]) -> FDDBranch[A]:
    u_act: object = _NON_UNIFORM
    if len(segs) == 1:
        u_act = _uniform_val(segs[0][2])
    return FDDBranch(segs=segs, uniform_action=u_act)


@dataclass(frozen=True, slots=True)
class RuleAuditEntry(Generic[A]):
    """Per-rule audit verdict matching `VerifiedFDD.Verification` theorems."""

    index: int
    status: str  # "LIVE" | "SHADOW_REDUNDANT" | "SHADOW_CONFLICT"
    witness_packet: Optional[Packet] = None
    conflicting_action: Optional[A] = None


def matches_box(box: Sequence[Interval], pkt: Sequence[int]) -> bool:
    """Flat specification of hyperrectangle matching (`VerifiedFDD.Spec.matchesBox`)."""
    if len(box) != len(pkt):
        return False
    for (lo, hi), x in zip(box, pkt):
        if not (lo <= x <= hi):
            return False
    return True


def eval_policy_flat(
    rules: Sequence[Tuple[Sequence[Interval], A]],
    default: A,
    pkt: Sequence[int],
) -> A:
    """Reference flat First-Match policy evaluation (`VerifiedFDD.Spec.evalPolicy`)."""
    for box, act in rules:
        if matches_box(box, pkt):
            return act
    return default


def single_interval_segs(
    bound: int,
    lo: int,
    hi: int,
    inside: C,
    outside: C,
) -> List[Tuple[int, int, C]]:
    """Complete partition of `[0, bound]` matching `VerifiedFDD.Segments.singleIntervalSegs`."""
    if hi < lo or bound < lo or lo < 0:
        if lo < 0 and hi >= 0:
            lo = 0
        else:
            return [(0, bound, outside)]
    hi_clip = min(hi, bound)
    tail: List[Tuple[int, int, C]] = [(hi_clip + 1, bound, outside)] if hi_clip < bound else []
    mid_and_tail: List[Tuple[int, int, C]] = [(lo, hi_clip, inside)] + tail
    if 0 < lo:
        return [(0, lo - 1, outside)] + mid_and_tail
    return mid_and_tail


def coalesce_segs(segs: Sequence[Tuple[int, int, C]]) -> Tuple[Tuple[int, int, C], ...]:
    """Merge adjacent contiguous segments with equal child diagrams (`VerifiedFDD.Segments.coalesceSegs`)."""
    if not segs:
        return ()
    out: List[Tuple[int, int, C]] = [segs[0]]
    for lo2, hi2, c2 in segs[1:]:
        lo1, _hi1, c1 = out[-1]
        if c1 is c2 or c1 == c2:
            out[-1] = (lo1, hi2, c1)
        else:
            out.append((lo2, hi2, c2))
    return tuple(out)


def zip_partitions(
    combine: Callable[[A, B], C],
    s1: Sequence[Tuple[int, int, A]],
    s2: Sequence[Tuple[int, int, B]],
) -> List[Tuple[int, int, C]]:
    """Iterative synchronized refinement matching `VerifiedFDD.Segments.zipPartitions`."""
    out: List[Tuple[int, int, C]] = []
    i, j = 0, 0
    n1, n2 = len(s1), len(s2)
    cur_lo1: Optional[int] = None
    cur_lo2: Optional[int] = None

    while i < n1 and j < n2:
        lo1, hi1, c1 = s1[i]
        lo2, hi2, c2 = s2[j]
        eff_lo1 = lo1 if cur_lo1 is None else cur_lo1
        eff_lo2 = lo2 if cur_lo2 is None else cur_lo2

        if hi1 == hi2:
            out.append((eff_lo1, hi1, combine(c1, c2)))
            i += 1
            j += 1
            cur_lo1 = None
            cur_lo2 = None
        elif hi1 < hi2:
            out.append((eff_lo1, hi1, combine(c1, c2)))
            i += 1
            cur_lo1 = None
            cur_lo2 = hi1 + 1
        else:
            out.append((eff_lo2, hi2, combine(c1, c2)))
            j += 1
            cur_lo2 = None
            cur_lo1 = hi2 + 1

    return out


def _const_chain(bounds: Sequence[int], act: A) -> List[FDDNode[A]]:
    """Return `[const_fdd(bounds[0:], act), ..., const_fdd(bounds[d:], act)]`."""
    chain: List[FDDNode[A]] = [FDDTerminal(act)]
    node: FDDNode[A] = chain[0]
    for b in reversed(bounds):
        node = _make_branch(((0, b, node),))
        chain.append(node)
    chain.reverse()
    return chain


def const_fdd(bounds: Sequence[int], act: A) -> FDDNode[A]:
    """Constant FDD returning `act` across `bounds` (`VerifiedFDD.FDD.constFDD`)."""
    return _const_chain(bounds, act)[0]


def box_fdd(bounds: Sequence[int], box: Sequence[Interval], hit: A, miss: A) -> FDDNode[A]:
    """Single-rule hyperrectangle FDD (`VerifiedFDD.FDD.boxFDD`)."""
    if len(bounds) != len(box):
        return const_fdd(bounds, miss)
    miss_chain = _const_chain(bounds, miss)
    hit_node: FDDNode[A] = FDDTerminal(hit)
    for idx in range(len(bounds) - 1, -1, -1):
        b = bounds[idx]
        lo, hi = box[idx]
        miss_child = miss_chain[idx + 1]
        raw_segs = single_interval_segs(b, lo, hi, hit_node, miss_child)
        hit_node = _make_branch(coalesce_segs(raw_segs))
    return hit_node


def combine_fdd(
    fn: Callable[[A, B], C],
    bounds: Sequence[int],
    d1: FDDNode[A],
    d2: FDDNode[B],
    *,
    short_circuit: Optional[Callable[[int, FDDNode[A], FDDNode[B]], Optional[FDDNode[C]]]] = None,
) -> FDDNode[C]:
    """Synchronized memoized binary product of two FDDs (`VerifiedFDD.FDD.combineFDD`)."""
    memo: Dict[Tuple[int, FDDNode[A], FDDNode[B]], FDDNode[C]] = {}
    intern_branch: Dict[Tuple[int, Tuple[Tuple[int, int, FDDNode[C]], ...]], FDDNode[C]] = {}

    def _rec(dim: int, u1: FDDNode[A], u2: FDDNode[B]) -> FDDNode[C]:
        if short_circuit is not None:
            sc = short_circuit(dim, u1, u2)
            if sc is not None:
                return sc
        key = (dim, u1, u2)
        if key in memo:
            return memo[key]
        if dim == len(bounds):
            assert isinstance(u1, FDDTerminal) and isinstance(u2, FDDTerminal)
            res: FDDNode[C] = FDDTerminal(fn(u1.action, u2.action))
        else:
            assert isinstance(u1, FDDBranch) and isinstance(u2, FDDBranch)
            zipped = zip_partitions(lambda c1, c2: _rec(dim + 1, c1, c2), u1.segs, u2.segs)
            coal = coalesce_segs(zipped)
            b_key = (dim, coal)
            res = intern_branch.get(b_key)  # type: ignore[assignment]
            if res is None:
                res = _make_branch(coal)
                intern_branch[b_key] = res
        memo[key] = res
        return res

    return _rec(0, d1, d2)


def map_fdd(fn: Callable[[A], B], bounds: Sequence[int], d: FDDNode[A]) -> FDDNode[B]:
    """Pointwise terminal mapping with coalescing (`VerifiedFDD.FDD.mapFDD`)."""
    memo: Dict[Tuple[int, FDDNode[A]], FDDNode[B]] = {}
    intern_branch: Dict[Tuple[int, Tuple[Tuple[int, int, FDDNode[B]], ...]], FDDNode[B]] = {}

    def _rec(dim: int, u: FDDNode[A]) -> FDDNode[B]:
        key = (dim, u)
        if key in memo:
            return memo[key]
        if dim == len(bounds):
            assert isinstance(u, FDDTerminal)
            res: FDDNode[B] = FDDTerminal(fn(u.action))
        else:
            assert isinstance(u, FDDBranch)
            mapped = [(lo, hi, _rec(dim + 1, c)) for lo, hi, c in u.segs]
            coal = coalesce_segs(mapped)
            b_key = (dim, coal)
            res = intern_branch.get(b_key)  # type: ignore[assignment]
            if res is None:
                res = _make_branch(coal)
                intern_branch[b_key] = res
        memo[key] = res
        return res

    return _rec(0, d)


def eval_fdd(fdd: FDDNode[A], default: A, pkt: Sequence[int]) -> A:
    """Evaluate `fdd` on `pkt` using O(log S) binary search at each dimension."""
    cur: FDDNode[A] = fdd
    for x in pkt:
        if not isinstance(cur, FDDBranch):
            return default
        segs = cur.segs
        lo_idx, hi_idx = 0, len(segs) - 1
        found_child: Optional[FDDNode[A]] = None
        while lo_idx <= hi_idx:
            mid = (lo_idx + hi_idx) // 2
            s_lo, s_hi, s_child = segs[mid]
            if x < s_lo:
                hi_idx = mid - 1
            elif x > s_hi:
                lo_idx = mid + 1
            else:
                found_child = s_child
                break
        if found_child is None:
            return default
        cur = found_child
    return cur.action if isinstance(cur, FDDTerminal) else default


def find_where(
    pred: Callable[[A], bool],
    bounds: Sequence[int],
    fdd: FDDNode[A],
) -> Optional[Tuple[Packet, A]]:
    """Return lexicographically smallest witness `(pkt, action)` satisfying `pred(action)`
    (`VerifiedFDD.FDD.findWhere`)."""

    def _rec(dim: int, u: FDDNode[A]) -> Optional[Tuple[List[int], A]]:
        u_val = _uniform_val(u)
        if u_val is not _NON_UNIFORM and not pred(u_val):  # type: ignore[arg-type]
            return None
        if dim == len(bounds):
            assert isinstance(u, FDDTerminal)
            return ([], u.action) if pred(u.action) else None
        assert isinstance(u, FDDBranch)
        for lo, _hi, child in u.segs:
            sub = _rec(dim + 1, child)
            if sub is not None:
                coords, act = sub
                return ([lo] + coords, act)
        return None

    ans = _rec(0, fdd)
    if ans is None:
        return None
    coords, act = ans
    return (tuple(coords), act)


_MISS_SENTINEL = object()


def _or_first_short_circuit(
    _dim: int,
    u1: FDDNode[object],
    u2: FDDNode[object],
) -> Optional[FDDNode[object]]:
    u1_val = _uniform_val(u1)
    if u1_val is not _NON_UNIFORM:
        if u1_val is _MISS_SENTINEL:
            return u2  # Option.or none x = x in O(1)!
        return u1      # Option.or (some a) x = some a in O(1)!
    if _uniform_val(u2) is _MISS_SENTINEL:
        return u1      # Option.or x none = x in O(1)!
    return None


def compile_first_match(
    bounds: Sequence[int],
    rules: Sequence[Tuple[Sequence[Interval], A]],
) -> FDDNode[object]:
    """Compile First-Match rules into a canonical FDD using O(1) constant-region short-circuits."""
    acc: FDDNode[object] = const_fdd(bounds, _MISS_SENTINEL)
    for box, act in rules:
        if len(box) != len(bounds):
            raise ValueError(f"Rule box dimension {len(box)} != bounds dimension {len(bounds)}")
        r_fdd: FDDNode[object] = box_fdd(bounds, box, act, _MISS_SENTINEL)
        acc = combine_fdd(
            lambda m1, m2: m2 if m1 is _MISS_SENTINEL else m1,
            bounds,
            acc,
            r_fdd,
            short_circuit=_or_first_short_circuit,
        )
    return acc


def compile_policy(
    bounds: Sequence[int],
    rules: Sequence[Tuple[Sequence[Interval], A]],
    default: A,
) -> FDDNode[A]:
    """Compile `(rules, default)` into a canonical coalesced `FDDNode[A]`."""
    fm = compile_first_match(bounds, rules)
    return map_fdd(lambda m: default if m is _MISS_SENTINEL else m, bounds, fm)  # type: ignore[return-value]


def diff_policies(
    bounds: Sequence[int],
    rules1: Sequence[Tuple[Sequence[Interval], A]],
    default1: A,
    rules2: Sequence[Tuple[Sequence[Interval], A]],
    default2: A,
) -> Optional[Tuple[Packet, Tuple[A, A]]]:
    """Compare two policies (`VerifiedFDD.Verification.diffPolicies`).

    Returns `None` iff identical on 100% of packets in `bounds`, else `(pkt, (act1, act2))`.
    """
    fdd1 = compile_policy(bounds, rules1, default1)
    fdd2 = compile_policy(bounds, rules2, default2)
    same_false_chain = _const_chain(bounds, False)

    def _neq_sc(dim: int, u1: FDDNode[A], u2: FDDNode[A]) -> Optional[FDDNode[bool]]:
        if u1 is u2 or u1 == u2:
            return same_false_chain[dim]
        return None

    neq_fdd = combine_fdd(lambda a1, a2: a1 != a2, bounds, fdd1, fdd2, short_circuit=_neq_sc)
    hit = find_where(bool, bounds, neq_fdd)
    if hit is None:
        return None
    pkt, _ = hit
    return (pkt, (eval_fdd(fdd1, default1, pkt), eval_fdd(fdd2, default2, pkt)))


def audit_policy(
    bounds: Sequence[int],
    rules: Sequence[Tuple[Sequence[Interval], A]],
) -> Tuple[List[RuleAuditEntry[A]], List[Tuple[Box, A]]]:
    """Incremental single-pass shadowing & conflict audit (`VerifiedFDD.Verification`).

    Returns `(audit_entries, pruned_live_rules)`. Matches `Main.lean` (`verified-fdd-oracle audit`)
    identically on every rule status and witness coordinate.
    """
    prev_fdd: FDDNode[object] = const_fdd(bounds, _MISS_SENTINEL)
    false_chain = _const_chain(bounds, False)
    miss_chain = _const_chain(bounds, _MISS_SENTINEL)
    entries: List[RuleAuditEntry[A]] = []
    pruned: List[Tuple[Box, A]] = []

    def _reach_sc(dim: int, u_prev: FDDNode[object], u_mask: FDDNode[bool]) -> Optional[FDDNode[bool]]:
        if _uniform_val(u_mask) is False:
            return false_chain[dim]
        u_p = _uniform_val(u_prev)
        if u_p is not _NON_UNIFORM:
            return u_mask if u_p is _MISS_SENTINEL else false_chain[dim]
        return None

    for idx, (raw_box, act) in enumerate(rules):
        box = tuple((int(lo), int(hi)) for lo, hi in raw_box)
        if len(box) != len(bounds):
            raise ValueError(f"Rule #{idx} box dimension {len(box)} != bounds {len(bounds)}")

        mask_fdd = box_fdd(bounds, box, True, False)
        reach_fdd = combine_fdd(
            lambda m, hit: (m is _MISS_SENTINEL) and hit,
            bounds,
            prev_fdd,
            mask_fdd,
            short_circuit=_reach_sc,
        )
        reach_witness = find_where(bool, bounds, reach_fdd)

        if reach_witness is not None:
            pkt, _ = reach_witness
            entries.append(RuleAuditEntry(index=idx, status="LIVE", witness_packet=pkt))
            pruned.append((box, act))
            r_fdd: FDDNode[object] = box_fdd(bounds, box, act, _MISS_SENTINEL)
            prev_fdd = combine_fdd(
                lambda m1, m2: m2 if m1 is _MISS_SENTINEL else m1,
                bounds,
                prev_fdd,
                r_fdd,
                short_circuit=_or_first_short_circuit,
            )
        else:
            def _conf_sc(
                dim: int,
                u_prev: FDDNode[object],
                u_mask: FDDNode[bool],
                _act: A = act,
            ) -> Optional[FDDNode[object]]:
                if _uniform_val(u_mask) is False:
                    return miss_chain[dim]
                u_p = _uniform_val(u_prev)
                if u_p is not _NON_UNIFORM and (u_p is _MISS_SENTINEL or u_p == _act):
                    return miss_chain[dim]
                return None

            conf_fdd = combine_fdd(
                lambda m, hit, _act=act: (
                    m if (m is not _MISS_SENTINEL and hit and m != _act) else _MISS_SENTINEL
                ),
                bounds,
                prev_fdd,
                mask_fdd,
                short_circuit=_conf_sc,
            )
            conf_witness = find_where(lambda v: v is not _MISS_SENTINEL, bounds, conf_fdd)
            if conf_witness is None:
                entries.append(RuleAuditEntry(index=idx, status="SHADOW_REDUNDANT"))
            else:
                cpkt, prev_act = conf_witness
                entries.append(
                    RuleAuditEntry(
                        index=idx,
                        status="SHADOW_CONFLICT",
                        witness_packet=cpkt,
                        conflicting_action=prev_act,  # type: ignore[arg-type]
                    )
                )

    return entries, pruned


def prune_shadowed(
    bounds: Sequence[int],
    rules: Sequence[Tuple[Sequence[Interval], A]],
) -> List[Tuple[Box, A]]:
    """Return `rules` with all shadowed rules removed (`VerifiedFDD.Verification.pruneShadowed`)."""
    _, pruned = audit_policy(bounds, rules)
    return pruned
