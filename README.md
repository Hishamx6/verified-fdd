# `verified-fdd` — Catch Silent Firewall & AWS Security Group Bugs Before `terraform apply`

[![CI](https://github.com/Hishamx6/verified-fdd/actions/workflows/ci.yml/badge.svg)](https://github.com/Hishamx6/verified-fdd/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.36.0_(Zero_sorry,_No_Mathlib)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

**Prevent silent SSH exposures, shadowed `DENY` rules, and broken Security Group refactors in Pull Requests — with a 100% mathematical guarantee (Zero False Negatives).**

`verified-fdd` compiles **Terraform plans (`terraform show -json`), AWS Security Groups, AWS Network ACLs, and Linux `iptables-save`** rulesets into canonical multi-dimensional **Firewall Decision Diagrams (FDDs)** over the entire $2^{104}$ (IPv4) or $2^{296}$ (IPv6) packet space, backed by a **machine-checked soundness & completeness proof in Pure Lean 4**.

---

## 10-Line GitHub Action: Terraform Firewall Guard in Pull Requests

Drop this workflow into `.github/workflows/firewall-guard.yml` to block any Terraform PR that accidentally opens TCP/22 (`SSH`) to the internet on `NEW` flows or diverges unexpectedly from baseline policy:

```yaml
name: Terraform Firewall Guard
on: [pull_request]
jobs:
  verify-security-groups:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      # Assume prior step generated `tfplan.json` via `terraform show -json tfplan.bin > tfplan.json`
      - uses: Hishamx6/verified-fdd@v1
        with:
          mode: forbid-reach          # or 'diff' (against baseline) / 'audit' (shadow conflicts)
          format: terraform
          policy: tfplan.json
          src: 0.0.0.0/0
          proto: tcp
          dport: "22"
```

### Live Demo (Included in [`examples/terraform_ssh_leak/`](examples/terraform_ssh_leak/))

Suppose a developer widens an ingress port range to `20–443` on `0.0.0.0/0`, silently exposing `SSH (22)` and shadowing the bastion-only rule:

```bash
$ verified-fdd diff examples/terraform_ssh_leak/baseline_plan.json \
                    examples/terraform_ssh_leak/pr_leaky_plan.json -f terraform
DIFFERENT: policy1=DENY vs policy2=ALLOW on src=0.0.0.0 dst=0.0.0.0 proto=TCP(6) sport=0 dport=20 ctstate=NEW

$ verified-fdd reach examples/terraform_ssh_leak/pr_leaky_plan.json -f terraform \
                     --src 0.0.0.0/0 --proto tcp --dport 22 --ctstate NEW --action ALLOW --forbid
REACHABLE (ALLOW): src=0.0.0.0 dst=0.0.0.0 proto=TCP(6) sport=0 dport=22 ctstate=NEW
# Exits with code 1 -> blocks the Pull Request!
```

---

## Supported Real-World Formats & CLI Commands

`verified-fdd` has **zero external Python dependencies** (`pip install .`) and supports `-f terraform | aws-sg | aws-nacl | iptables | json | text`:

```bash
# Audit AWS Security Groups or Network ACLs for dead/shadowed rules & conflicts
verified-fdd audit sg.json -f aws-sg --fail-on-shadow
verified-fdd audit nacl.json -f aws-nacl --fail-on-conflict

# Audit Linux `iptables-save` (automatically models 6-tuple `--ctstate NEW/ESTABLISHED` ordering!)
verified-fdd diff /etc/iptables/rules.v4 candidate.v4 -f iptables
```

### Explicit Engineering Scope (Stateless 5-Tuple + Stateful 6-Tuple)

* **Modeled exactly:** Stateless 5-tuple filters (`src_ip, dst_ip, proto, src_port, dst_port` for IPv4 & IPv6, including non-CIDR IP ranges) **and** 6-tuple connection-tracking state (`ct_state ∈ {NEW, ESTABLISHED/RELATED}`) as used in **AWS Security Groups** and **`iptables -m conntrack --ctstate`**.
* **Performance:** Uses DAG node interning and $O(1)$ constant-region algebraic short-circuiting to compile 500–1,000+ overlapping rules in seconds in pure Python without tree explosion.
* **Out of scope:** Stateful TCP sequence-number tracking, NAT address rewriting, and L7 payload inspection (DPI).

---

## The Competitive Moat: Honest Literature Positioning & Pure Lean 4 Proofs

* **Literature foundations:**
  1. **Firewall Decision Diagrams (FDDs):** Introduced by **Mohamed G. Gouda and Alex X. Liu** in *"Firewall Design: Consistency, Completeness, and Compactness"* (**IEEE ICDCS 2004**, pp. 320–327) and *"Structured Firewall Design"* (**Computer Networks**, Vol. 51, No. 4, pp. 1106–1120, 2007).
  2. **Prior mechanized firewall verification:** **Cornelius Diekmann et al.** formalized Linux `iptables` chain simplifications and IP space partitions in **Isabelle/HOL** (*Journal of Automated Reasoning*, 2018).
* **What `verified-fdd` proves in Pure Lean 4 (`VerifiedFDD/`, zero Mathlib, zero `sorry`):**
  Every theorem below is verified with `lake build --wfail`, audited via `scripts/check_axioms.lean` (`#print axioms`), and cross-checked on 150+ randomized 5-tuple policies (`450` subprocess checks) against the compiled native Lean 4 binary (`verified-fdd-oracle`):

| Theorem | Module | Formal Guarantee |
| :--- | :--- | :--- |
| `compilePolicy_eval_eq` | `VerifiedFDD/FDD.lean` | **Theorem 1 (Compilation Equivalence):** Evaluating the compiled, coalesced multi-dimensional FDD agrees with flat First-Match `evalPolicy` on every valid packet in `bounds`. |
| `diffPolicies_some_sound` & `diffPolicies_none_iff` | `VerifiedFDD/Verification.lean` | **Theorem 2 (Sound & Complete Diff Witness):** Returns `none` **iff** `P1` and `P2` agree on 100% of packets; otherwise synthesizes a verified concrete counterexample packet `pkt`. |
| `isRuleShadowed_iff` & `pruneShadowed_eval_eq` | `VerifiedFDD/Verification.lean` | **Theorem 3 (Exact Multi-Rule Union Shadowing):** Detects rules shadowed even by the **joint union** of arbitrarily many fragmented earlier rules across dimensions (`iff`), and proves `pruneShadowed` preserves exact semantics. |
| `findShadowConflict_some_sound` & `findShadowConflict_none_iff` | `VerifiedFDD/Verification.lean` | **Theorem 4 (Redundancy vs. Security Conflict):** Distinguishes harmless same-action redundancy from critical shadowing conflicts (`a_prev ≠ act`). |

---

## Local Build & Verification

```bash
lake build --wfail
lake env lean scripts/check_axioms.lean
./.lake/build/bin/verified-fdd-oracle --self-test
python -W error -m unittest discover -s tests -v
```
