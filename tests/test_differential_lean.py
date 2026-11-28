"""
Live Differential Fuzzing Suite: Python `verified_fdd` vs Compiled Lean 4 `verified-fdd-oracle`.

Verifies 100% agreement between Python and native compiled Lean 4 across:
  - `audit` mode: per-rule `LIVE` / `SHADOW_REDUNDANT` / `SHADOW_CONFLICT` classification AND
    exact witness packet coordinates across 150 randomized multi-dimensional policies (including
    32-bit IPv4 and 128-bit IPv6 coordinate magnitudes!).
  - `diff` mode: exact `EQUIV` / `DIFF` verdicts and identical minimal counterexample coordinates.
"""

from __future__ import annotations

import os
import random
import subprocess
import unittest
from pathlib import Path
from typing import List, Sequence, Tuple

from verified_fdd import audit_policy, diff_policies

REPO_ROOT = Path(__file__).resolve().parent.parent


def _find_lean_oracle() -> Path:
    candidates = [
        REPO_ROOT / ".lake" / "build" / "bin" / "verified-fdd-oracle.exe",
        REPO_ROOT / ".lake" / "build" / "bin" / "verified-fdd-oracle",
    ]
    for path in candidates:
        if path.is_file():
            return path
    raise FileNotFoundError(
        f"Compiled Lean 4 oracle not found in {candidates}. Run `lake build` first."
    )


def _format_rule_line(box: Sequence[Tuple[int, int]], act: int) -> str:
    coords = " ".join(f"{lo} {hi}" for lo, hi in box)
    return f"{coords} {act}" if coords else str(act)


def run_oracle_audit(
    oracle_bin: Path,
    bounds: Sequence[int],
    rules: Sequence[Tuple[Sequence[Tuple[int, int]], int]],
) -> List[str]:
    lines = [
        "BOUNDS " + " ".join(str(b) for b in bounds),
        f"RULES {len(rules)}",
    ]
    for box, act in rules:
        lines.append(_format_rule_line(box, act))
    proc = subprocess.run(
        [os.fspath(oracle_bin), "audit"],
        input="\n".join(lines) + "\n",
        text=True,
        capture_output=True,
        check=True,
        timeout=30,
    )
    return [l.strip() for l in proc.stdout.splitlines() if l.strip()]


def run_oracle_diff(
    oracle_bin: Path,
    bounds: Sequence[int],
    p1: Sequence[Tuple[Sequence[Tuple[int, int]], int]],
    d1: int,
    p2: Sequence[Tuple[Sequence[Tuple[int, int]], int]],
    d2: int,
) -> str:
    lines = [
        "BOUNDS " + " ".join(str(b) for b in bounds),
        f"POLICY1 {d1} {len(p1)}",
        *(_format_rule_line(b, a) for b, a in p1),
        f"POLICY2 {d2} {len(p2)}",
        *(_format_rule_line(b, a) for b, a in p2),
    ]
    proc = subprocess.run(
        [os.fspath(oracle_bin), "diff"],
        input="\n".join(lines) + "\n",
        text=True,
        capture_output=True,
        check=True,
        timeout=30,
    )
    return proc.stdout.strip()


class TestDifferentialLeanFDD(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.oracle_bin = _find_lean_oracle()

    def test_oracle_self_test(self) -> None:
        proc = subprocess.run(
            [os.fspath(self.oracle_bin), "--self-test"],
            text=True,
            capture_output=True,
            check=True,
            timeout=15,
        )
        self.assertIn("OK verified-fdd-oracle self-test passed", proc.stdout)

    def test_150_random_multidim_audit_and_diff_trials(self) -> None:
        rng = random.Random(20261128)
        bound_configs = [
            (10, 10),
            (15, 15, 7),
            ((1 << 32) - 1, (1 << 32) - 1, 255, 65535, 65535),   # IPv4 5-tuple!
            ((1 << 128) - 1, (1 << 128) - 1, 255, 65535, 65535), # IPv6 5-tuple!
        ]

        for trial in range(150):
            bounds = bound_configs[trial % len(bound_configs)]
            n_acts = rng.randint(2, 4)

            def rand_box() -> Tuple[Tuple[int, int], ...]:
                ivs = []
                for b in bounds:
                    mode = rng.randint(0, 3)
                    if mode == 0:
                        ivs.append((0, b))
                    elif mode == 1:
                        pt = rng.randint(0, b)
                        ivs.append((pt, pt))
                    else:
                        u, v = rng.randint(0, b), rng.randint(0, b)
                        ivs.append((min(u, v), max(u, v)))
                return tuple(ivs)

            n1 = rng.randint(1, 14)
            p1 = [(rand_box(), rng.randint(0, n_acts - 1)) for _ in range(n1)]
            # Include deliberate duplicate/sub-box rules to trigger shadowing frequently
            if len(p1) >= 2 and trial % 2 == 0:
                base_box, base_act = p1[0]
                sub_box = tuple((lo, (lo + hi) // 2) for lo, hi in base_box)
                p1.append((sub_box, (base_act + (trial % 2)) % n_acts))

            # 1. Compare Python `audit_policy` vs Lean 4 `verified-fdd-oracle audit`
            py_entries, py_pruned = audit_policy(bounds, p1)
            py_formatted: List[str] = []
            for e in py_entries:
                if e.status == "LIVE":
                    assert e.witness_packet is not None
                    pkt_s = ",".join(str(x) for x in e.witness_packet)
                    py_formatted.append(f"LIVE {e.index} {pkt_s}")
                elif e.status == "SHADOW_REDUNDANT":
                    py_formatted.append(f"SHADOW_REDUNDANT {e.index}")
                else:
                    assert e.witness_packet is not None
                    pkt_s = ",".join(str(x) for x in e.witness_packet)
                    py_formatted.append(
                        f"SHADOW_CONFLICT {e.index} {e.conflicting_action} {pkt_s}"
                    )

            lean_audit = run_oracle_audit(self.oracle_bin, bounds, p1)
            self.assertEqual(py_formatted, lean_audit, f"Audit mismatch on trial {trial}")

            # 2. Verify Lean 4 confirms `p1` and `py_pruned` are EQUIV, AND test random p2 diff!
            d1 = rng.randint(0, n_acts - 1)
            self.assertEqual(
                run_oracle_diff(self.oracle_bin, bounds, p1, d1, py_pruned, d1),
                "EQUIV",
            )

            p2 = (
                list(py_pruned)
                if trial % 3 == 0
                else [(rand_box(), rng.randint(0, n_acts - 1)) for _ in range(rng.randint(0, 10))]
            )
            d2 = d1 if trial % 3 == 0 else rng.randint(0, n_acts - 1)

            py_diff = diff_policies(bounds, p1, d1, p2, d2)
            lean_diff = run_oracle_diff(self.oracle_bin, bounds, p1, d1, p2, d2)
            if py_diff is None:
                self.assertEqual(lean_diff, "EQUIV", f"Diff mismatch on trial {trial}")
            else:
                wpkt, (a1, a2) = py_diff
                pkt_s = ",".join(str(x) for x in wpkt)
                self.assertEqual(
                    lean_diff,
                    f"DIFF {pkt_s} {a1} {a2}",
                    f"Diff witness mismatch on trial {trial}",
                )


if __name__ == "__main__":
    unittest.main()
