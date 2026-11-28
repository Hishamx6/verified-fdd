"""
Exhaustive multi-dimensional grid verification on bounded domains (`tests/test_exhaustive_2d.py`).

Checks every single point `(x, y)` in `[0..7] x [0..7]` across 300 randomized 2D/3D policies to
empirically cross-verify Theorems 1–4:
  1. `eval_fdd == eval_policy_flat` on 100% of grid points.
  2. `diff_policies == None` iff exact pointwise agreement; counterexamples are minimal & genuine.
  3. `audit_policy` marks rule `i` shadowed iff NO grid point reaches rule `i` first (including
     4-way checkerboard / L-shaped multi-rule union shadowing where NO single rule covers rule `i`!).
  4. `prune_shadowed` preserves 100% identical evaluation across all grid points.
"""

from __future__ import annotations

import itertools
import random
import unittest
from typing import List, Tuple

from verified_fdd import (
    audit_policy,
    compile_policy,
    diff_policies,
    eval_fdd,
    eval_policy_flat,
    prune_shadowed,
)


class TestExhaustiveGridVerification(unittest.TestCase):
    def test_four_tile_union_shadowing_missed_by_pairwise_checks(self) -> None:
        """Rule #4 `[2,5] x [2,5]` is covered by four quadrant rules (#0..#3), NONE of which
        individually covers `[2,5] x [2,5]`!"""
        bounds = (7, 7)
        rules = [
            (((0, 3), (0, 3)), "ALLOW"),  # top-left quadrant
            (((0, 3), (4, 7)), "ALLOW"),  # top-right quadrant
            (((4, 7), (0, 3)), "ALLOW"),  # bottom-left quadrant
            (((4, 7), (4, 7)), "DENY"),   # bottom-right quadrant (different action!)
            (((2, 5), (2, 5)), "ALLOW"),  # Rule #4: 100% shadowed by union of #0..#3, with conflict at (4,4)!
        ]
        entries, pruned = audit_policy(bounds, rules)
        self.assertEqual([e.status for e in entries], [
            "LIVE",
            "LIVE",
            "LIVE",
            "LIVE",
            "SHADOW_CONFLICT",
        ])
        self.assertEqual(entries[4].conflicting_action, "DENY")
        self.assertEqual(entries[4].witness_packet, (4, 4))
        self.assertEqual(len(pruned), 4)
        self.assertIsNone(diff_policies(bounds, rules, "DENY", pruned, "DENY"))

    def test_300_random_2d_and_3d_policies_against_full_grid(self) -> None:
        rng = random.Random(20261128)
        for trial in range(300):
            bounds = (6, 6) if trial % 2 == 0 else (3, 3, 3)
            all_pkts = list(itertools.product(*(range(b + 1) for b in bounds)))
            actions = ["ALLOW", "DENY", "LOG"]
            default1 = rng.choice(actions)
            default2 = rng.choice(actions)

            def gen_policy(n: int) -> List[Tuple[Tuple[Tuple[int, int], ...], str]]:
                pol = []
                for _ in range(n):
                    box = []
                    for b in bounds:
                        u, v = rng.randint(0, b), rng.randint(0, b)
                        box.append((min(u, v), max(u, v)))
                    pol.append((tuple(box), rng.choice(actions)))
                return pol

            p1 = gen_policy(rng.randint(0, 12))
            p2 = gen_policy(rng.randint(0, 12))

            fdd1 = compile_policy(bounds, p1, default1)
            for pkt in all_pkts:
                self.assertEqual(eval_fdd(fdd1, default1, pkt), eval_policy_flat(p1, default1, pkt))

            # Check exact multi-rule shadowing iff against brute-force grid scan
            entries, pruned = audit_policy(bounds, p1)
            for idx, (box, act) in enumerate(p1):
                prefix = p1[:idx]
                brute_reachable = [
                    pkt
                    for pkt in all_pkts
                    if all(lo <= x <= hi for (lo, hi), x in zip(box, pkt))
                    and all(
                        not all(lo <= x <= hi for (lo, hi), x in zip(pbox, pkt))
                        for pbox, _ in prefix
                    )
                ]
                if brute_reachable:
                    self.assertEqual(entries[idx].status, "LIVE")
                    self.assertEqual(entries[idx].witness_packet, min(brute_reachable))
                else:
                    conflicts = [
                        pkt
                        for pkt in all_pkts
                        if all(lo <= x <= hi for (lo, hi), x in zip(box, pkt))
                        and eval_policy_flat(prefix, act, pkt) != act
                    ]
                    if conflicts:
                        self.assertEqual(entries[idx].status, "SHADOW_CONFLICT")
                        self.assertEqual(entries[idx].witness_packet, min(conflicts))
                    else:
                        self.assertEqual(entries[idx].status, "SHADOW_REDUNDANT")

            # Pruned policy must agree on every single grid point
            self.assertEqual(prune_shadowed(bounds, p1), pruned)
            for pkt in all_pkts:
                self.assertEqual(
                    eval_policy_flat(pruned, default1, pkt),
                    eval_policy_flat(p1, default1, pkt),
                )

            # Differential check against brute-force grid scan
            diff_pkts = [
                pkt
                for pkt in all_pkts
                if eval_policy_flat(p1, default1, pkt) != eval_policy_flat(p2, default2, pkt)
            ]
            d_ans = diff_policies(bounds, p1, default1, p2, default2)
            if not diff_pkts:
                self.assertIsNone(d_ans)
            else:
                self.assertIsNotNone(d_ans)
                assert d_ans is not None
                wpkt, (a1, a2) = d_ans
                self.assertEqual(wpkt, min(diff_pkts))
                self.assertEqual(a1, eval_policy_flat(p1, default1, wpkt))
                self.assertEqual(a2, eval_policy_flat(p2, default2, wpkt))
                self.assertNotEqual(a1, a2)


if __name__ == "__main__":
    unittest.main()
