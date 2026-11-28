/-
  VerifiedFDD.Spec
  ================
  Minimal Trusted Computing Base (TCB) for Multi-Dimensional First-Match Firewall / Cloud ACL Policies.

  Literature Attribution:
  - Firewall Decision Diagrams (FDDs): Mohamed G. Gouda and Alex X. Liu,
    "Firewall Design: Consistency, Completeness, and Compactness" (IEEE ICDCS 2004) and
    "Structured Firewall Design" (Computer Networks, Vol. 51, No. 4, 2007).
  - Prior mechanized firewall verification in Isabelle/HOL (for Linux iptables chains):
    Cornelius Diekmann et al., "Verified iptables Firewall Analysis and Verification"
    (Journal of Automated Reasoning, 2018).

  This module specifies multi-dimensional packets, hyperrectangle boxes of closed intervals
  `[lo, hi]`, and First-Match priority policy evaluation directly on flat lists without
  referencing any decision diagram structure.
-/

namespace VerifiedFDD

/-- A closed integer interval `(lo, hi)` representing `{ x : Nat | lo ≤ x ∧ x ≤ hi }`. -/
abbrev Interval := Nat × Nat

/-- A `d`-dimensional packet header vector (e.g., 5-tuple `[srcIP, dstIP, proto, srcPort, dstPort]`). -/
abbrev Packet := List Nat

/-- A `d`-dimensional hyperrectangle (one closed interval per header dimension). -/
abbrev Box := List Interval

/-- A single priority firewall / ACL rule pairing a `Box` predicate with an action `α`. -/
abbrev Rule (α : Type) := Box × α

/-- A priority-ordered First-Match firewall policy. -/
abbrev Policy (α : Type) := List (Rule α)

/-- Domain upper bounds `[B_0, ..., B_{d-1}]`; coordinate `i` ranges over `0 ≤ pkt[i] ≤ B_i`. -/
abbrev Bounds := List Nat

/-- `pkt` has matching dimension and satisfies `0 ≤ pkt[i] ≤ bounds[i]` on every coordinate. -/
def WithinBounds : Bounds → Packet → Prop
  | [], [] => True
  | B :: bs, x :: xs => x ≤ B ∧ WithinBounds bs xs
  | _, _ => False

/-- Whether coordinate `x` lies inside closed interval `iv = (lo, hi)`. -/
def inInterval (iv : Interval) (x : Nat) : Bool :=
  decide (iv.1 ≤ x) && decide (x ≤ iv.2)

/-- Whether packet `pkt` matches every dimension of hyperrectangle `box`. -/
def matchesBox : Box → Packet → Bool
  | [], [] => true
  | iv :: ivs, x :: xs => inInterval iv x && matchesBox ivs xs
  | _, _ => false

/-- First matching rule's action in `P` for `pkt`, or `none` if no rule matches. -/
def firstMatch (P : Policy α) (pkt : Packet) : Option α :=
  match P with
  | [] => none
  | (box, act) :: rest =>
    if matchesBox box pkt then some act
    else firstMatch rest pkt

/-- Standard First-Match firewall evaluation with fallback `default` action. -/
def evalPolicy (P : Policy α) (default : α) (pkt : Packet) : α :=
  (firstMatch P pkt).getD default

/-- Every rule box in `P` has the same number of dimensions as `bounds`. -/
def ValidPolicy (bounds : Bounds) (P : Policy α) : Prop :=
  ∀ r ∈ P, r.1.length = bounds.length

/-- Remove the rule at 0-based index `idx` from `P`. -/
def removeRuleAt : Policy α → Nat → Policy α
  | [], _ => []
  | _ :: rest, 0 => rest
  | r :: rest, idx + 1 => r :: removeRuleAt rest idx

/-! ### Fundamental Lemmas on Flat First-Match Semantics -/

theorem withinBounds_zero (bounds : Bounds) :
    WithinBounds bounds (bounds.map (fun _ => 0)) := by
  induction bounds with
  | nil => trivial
  | cons B bs ih =>
    exact ⟨Nat.zero_le B, ih⟩

theorem firstMatch_append (P1 P2 : Policy α) (pkt : Packet) :
    firstMatch (P1 ++ P2) pkt = (firstMatch P1 pkt).or (firstMatch P2 pkt) := by
  induction P1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨box, act⟩
    simp only [List.cons_append, firstMatch]
    cases matchesBox box pkt
    · exact ih
    · rfl

/-- Semantic definition of rule shadowing: rule `(box, act)` at position `idx` (after prefix `P_prev`)
    is semantically unreachable on `bounds` iff no valid packet misses `P_prev` and matches `box`. -/
def SemanticallyShadowed (bounds : Bounds) (P_prev : Policy α) (box : Box) : Prop :=
  ∀ pkt : Packet, WithinBounds bounds pkt →
    ¬ (firstMatch P_prev pkt = none ∧ matchesBox box pkt = true)

/-- Removing a semantically shadowed rule after `P_prev` preserves `firstMatch` on all valid packets. -/
theorem firstMatch_drop_shadowed {bounds : Bounds} {P_prev P_rest : Policy α}
    {box : Box} {act : α}
    (hshad : SemanticallyShadowed bounds P_prev box)
    {pkt : Packet} (hpkt : WithinBounds bounds pkt) :
    firstMatch (P_prev ++ (box, act) :: P_rest) pkt =
      firstMatch (P_prev ++ P_rest) pkt := by
  rw [firstMatch_append, firstMatch_append]
  cases hprev : firstMatch P_prev pkt with
  | some a => rfl
  | none =>
    simp only [Option.or, firstMatch]
    cases hbox : matchesBox box pkt
    · rfl
    · exfalso
      exact hshad pkt hpkt ⟨hprev, hbox⟩

/-- Removing a semantically shadowed rule preserves `evalPolicy` on all valid packets. -/
theorem evalPolicy_drop_shadowed {bounds : Bounds} {P_prev P_rest : Policy α}
    {box : Box} {act : α} (default : α)
    (hshad : SemanticallyShadowed bounds P_prev box)
    {pkt : Packet} (hpkt : WithinBounds bounds pkt) :
    evalPolicy (P_prev ++ (box, act) :: P_rest) default pkt =
      evalPolicy (P_prev ++ P_rest) default pkt := by
  unfold evalPolicy
  rw [firstMatch_drop_shadowed hshad hpkt]

end VerifiedFDD
