/-
  VerifiedFDD.Verification
  ========================
  Complete Proofs of Multi-Dimensional Policy Verification & Optimization:
    - Theorem 2 (`diffPolicies_some_sound` & `diffPolicies_none_iff`):
      Sound and Complete Differential Equivalence + Counterexample Packet Synthesis.
    - Theorem 3 (`checkShadowed_none_iff` & `pruneShadowed_eval_eq`):
      Sound and Complete Multi-Rule Shadowing Detection + Semantics-Preserving Dead-Rule Pruning.
    - Theorem 4 (`findShadowConflict_some_sound` & `findShadowConflict_none_iff`):
      Exact Anomaly Classification distinguishing harmless redundancy from security conflicts.
-/
import VerifiedFDD.FDD

namespace VerifiedFDD

/-! ### 1. Differential Policy Equivalence & Counterexample Synthesis (Theorem 2) -/

/-- Compare `(P1, d1)` and `(P2, d2)` over `bounds`.
    Returns `none` if they are 100% equivalent on every valid packet, or
    `some (pkt, (a1, a2))` with a concrete counterexample packet `pkt` where `a1 ≠ a2`. -/
def diffPolicies [DecidableEq α] (bounds : Bounds)
    (P1 : Policy α) (d1 : α) (P2 : Policy α) (d2 : α) : Option (Packet × (α × α)) :=
  let fdd1 := compilePolicy bounds P1 d1
  let fdd2 := compilePolicy bounds P2 d2
  let pairFdd := combineFDD Prod.mk bounds fdd1 fdd2
  findWhere (fun pair => decide (pair.1 ≠ pair.2)) bounds pairFdd

/-- **Theorem 2a (Counterexample Soundness):**
    Whenever `diffPolicies` returns `some (pkt, (a1, a2))`, `pkt` is a valid packet inside
    `bounds` on which `P1` evaluates to `a1`, `P2` evaluates to `a2`, and `a1 ≠ a2`. -/
theorem diffPolicies_some_sound [DecidableEq α] (bounds : Bounds)
    (P1 : Policy α) (d1 : α) (P2 : Policy α) (d2 : α)
    (hP1 : ValidPolicy bounds P1) (hP2 : ValidPolicy bounds P2)
    {pkt : Packet} {a1 a2 : α}
    (hdiff : diffPolicies bounds P1 d1 P2 d2 = some (pkt, (a1, a2))) :
    WithinBounds bounds pkt ∧
      evalPolicy P1 d1 pkt = a1 ∧
      evalPolicy P2 d2 pkt = a2 ∧
      a1 ≠ a2 := by
  unfold diffPolicies at hdiff
  let fdd1 := compilePolicy bounds P1 d1
  let fdd2 := compilePolicy bounds P2 d2
  have hw1 : WellFormed bounds fdd1 := compilePolicy_wellFormed bounds P1 d1
  have hw2 : WellFormed bounds fdd2 := compilePolicy_wellFormed bounds P2 d2
  have hwPair : WellFormed bounds (combineFDD Prod.mk bounds fdd1 fdd2) :=
    combineFDD_wellFormed Prod.mk bounds fdd1 fdd2 hw1 hw2
  obtain ⟨hpkt, hevalPair, hneqB⟩ :=
    findWhere_some (fun pair : α × α => decide (pair.1 ≠ pair.2)) (d1, d2)
      bounds _ pkt (a1, a2) hwPair hdiff
  rw [combineFDD_eval Prod.mk d1 d2 (d1, d2) bounds fdd1 fdd2 pkt hw1 hw2 hpkt] at hevalPair
  rw [compilePolicy_eval_eq bounds P1 d1 hP1 hpkt,
      compilePolicy_eval_eq bounds P2 d2 hP2 hpkt] at hevalPair
  injection hevalPair with he1 he2
  simp only [decide_eq_true_eq] at hneqB
  exact ⟨hpkt, he1, he2, hneqB⟩

/-- **Theorem 2b (Equivalence Completeness — Bidirectional `iff`):**
    `diffPolicies` returns `none` **if and only if** `(P1, d1)` and `(P2, d2)` evaluate to
    the exact same action on **every** valid packet in `bounds`. -/
theorem diffPolicies_none_iff [DecidableEq α] (bounds : Bounds)
    (P1 : Policy α) (d1 : α) (P2 : Policy α) (d2 : α)
    (hP1 : ValidPolicy bounds P1) (hP2 : ValidPolicy bounds P2) :
    diffPolicies bounds P1 d1 P2 d2 = none ↔
      ∀ pkt : Packet, WithinBounds bounds pkt →
        evalPolicy P1 d1 pkt = evalPolicy P2 d2 pkt := by
  constructor
  · intro hnone pkt hpkt
    unfold diffPolicies at hnone
    let fdd1 := compilePolicy bounds P1 d1
    let fdd2 := compilePolicy bounds P2 d2
    have hw1 : WellFormed bounds fdd1 := compilePolicy_wellFormed bounds P1 d1
    have hw2 : WellFormed bounds fdd2 := compilePolicy_wellFormed bounds P2 d2
    have hwPair : WellFormed bounds (combineFDD Prod.mk bounds fdd1 fdd2) :=
      combineFDD_wellFormed Prod.mk bounds fdd1 fdd2 hw1 hw2
    have hfalse :=
      findWhere_none (fun pair : α × α => decide (pair.1 ≠ pair.2)) (d1, d2)
        bounds _ hwPair hnone pkt hpkt
    rw [combineFDD_eval Prod.mk d1 d2 (d1, d2) bounds fdd1 fdd2 pkt hw1 hw2 hpkt] at hfalse
    rw [compilePolicy_eval_eq bounds P1 d1 hP1 hpkt,
        compilePolicy_eval_eq bounds P2 d2 hP2 hpkt] at hfalse
    simp only [decide_eq_false_iff_not, Classical.not_not] at hfalse
    exact hfalse
  · intro hall
    cases hres : diffPolicies bounds P1 d1 P2 d2 with
    | none => rfl
    | some res =>
      rcases res with ⟨pkt, a1, a2⟩
      obtain ⟨hpkt, he1, he2, hneq⟩ :=
        diffPolicies_some_sound bounds P1 d1 P2 d2 hP1 hP2 hres
      have heq := hall pkt hpkt
      rw [he1, he2] at heq
      exact absurd heq hneq

/-! ### 2. Multi-Rule Shadowing Detection & Safe Policy Pruning (Theorem 3) -/

/-- Test whether a rule with hyperrectangle `box` is reachable after an accumulated prefix FDD
    `prevFdd : FDD (Option α)`. Returns `some pkt` if live (reachable on `pkt`), or `none` if
    100% shadowed by the union of earlier rules. -/
def findReachableWitness (bounds : Bounds) (prevFdd : FDD (Option α)) (box : Box) :
    Option Packet :=
  (findWhere (fun b => b) bounds
    (combineFDD (fun m hit => m.isNone && hit) bounds prevFdd (boxFDD bounds box true false))).map Prod.fst

/-- Check whether `box` is shadowed after earlier rules `P_prev`. -/
def isRuleShadowed [DecidableEq α] (bounds : Bounds) (P_prev : Policy α) (box : Box) : Bool :=
  (findReachableWitness bounds (compileFirstMatch bounds P_prev) box).isNone

theorem findReachableWitness_some_sound [DecidableEq α] (bounds : Bounds)
    (P_prev : Policy α) (hPrev : ValidPolicy bounds P_prev)
    {box : Box} (hbox : box.length = bounds.length) {pkt : Packet}
    (hw : findReachableWitness bounds (compileFirstMatch bounds P_prev) box = some pkt) :
    WithinBounds bounds pkt ∧ firstMatch P_prev pkt = none ∧ matchesBox box pkt = true := by
  dsimp only [findReachableWitness] at hw
  let prevFdd := compileFirstMatch bounds P_prev
  let maskFdd := boxFDD bounds box true false
  have hwPrev : WellFormed bounds prevFdd := compileFirstMatch_wellFormed bounds P_prev
  have hwMask : WellFormed bounds maskFdd := boxFDD_wellFormed bounds box true false
  have hwReach :
      WellFormed bounds (combineFDD (fun m hit => m.isNone && hit) bounds prevFdd maskFdd) :=
    combineFDD_wellFormed _ bounds prevFdd maskFdd hwPrev hwMask
  cases hfw :
      findWhere (fun b => b) bounds
        (combineFDD (fun m hit => m.isNone && hit) bounds prevFdd maskFdd) with
  | none =>
    dsimp only [prevFdd, maskFdd] at hfw
    rw [hfw] at hw
    cases hw
  | some pair =>
    have hfw' := hfw
    dsimp only [prevFdd, maskFdd] at hfw'
    rw [hfw'] at hw
    rcases pair with ⟨pkt0, bval⟩
    simp only [Option.map, Option.some.injEq] at hw
    subst hw
    obtain ⟨hpkt, hevalR, hbTrue⟩ :=
      findWhere_some (fun b => b) false bounds _ pkt0 bval hwReach hfw
    subst hbTrue
    rw [combineFDD_eval _ none false false bounds prevFdd maskFdd pkt0 hwPrev hwMask hpkt] at hevalR
    rw [compileFirstMatch_eval_eq bounds P_prev hPrev hpkt,
        boxFDD_eval bounds box true false false hbox hpkt] at hevalR
    simp only [Bool.and_eq_true] at hevalR
    rcases hevalR with ⟨hisNone, hifBox⟩
    have hfmNone : firstMatch P_prev pkt0 = none := by
      cases hfm0 : firstMatch P_prev pkt0
      · rfl
      · rw [hfm0] at hisNone; cases hisNone
    have hmbTrue : matchesBox box pkt0 = true := by
      cases hmb0 : matchesBox box pkt0
      · rw [hmb0] at hifBox; cases hifBox
      · rfl
    exact ⟨hpkt, hfmNone, hmbTrue⟩

/-- **Theorem 3a (Exact Multi-Rule Shadowing Completeness — Bidirectional `iff`):**
    `isRuleShadowed bounds P_prev box = true` **if and only if** `box` is semantically
    unreachable after `P_prev` across the entire multi-dimensional packet space (even when
    occluded only by the joint union of arbitrarily many fragmented rules in `P_prev`). -/
theorem isRuleShadowed_iff [DecidableEq α] (bounds : Bounds)
    (P_prev : Policy α) (hPrev : ValidPolicy bounds P_prev)
    {box : Box} (hbox : box.length = bounds.length) :
    isRuleShadowed bounds P_prev box = true ↔ SemanticallyShadowed bounds P_prev box := by
  unfold isRuleShadowed SemanticallyShadowed
  constructor
  · intro hisNone pkt hpkt ⟨hfmNone, hmbTrue⟩
    have hwNone :
        findReachableWitness bounds (compileFirstMatch bounds P_prev) box = none := by
      cases h : findReachableWitness bounds (compileFirstMatch bounds P_prev) box <;> simp_all
    unfold findReachableWitness at hwNone
    let prevFdd := compileFirstMatch bounds P_prev
    let maskFdd := boxFDD bounds box true false
    have hwPrev : WellFormed bounds prevFdd := compileFirstMatch_wellFormed bounds P_prev
    have hwMask : WellFormed bounds maskFdd := boxFDD_wellFormed bounds box true false
    have hwReach :
        WellFormed bounds (combineFDD (fun m hit => m.isNone && hit) bounds prevFdd maskFdd) :=
      combineFDD_wellFormed _ bounds prevFdd maskFdd hwPrev hwMask
    have hfwNone :
        findWhere (fun b => b) bounds
          (combineFDD (fun m hit => m.isNone && hit) bounds prevFdd maskFdd) = none := by
      cases h : findWhere (fun b => b) bounds
          (combineFDD (fun m hit => m.isNone && hit) bounds prevFdd maskFdd) with
      | none => rfl
      | some val =>
        dsimp only [prevFdd, maskFdd] at h
        rw [h] at hwNone
        cases hwNone
    have hfalse := findWhere_none (fun b => b) false bounds _ hwReach hfwNone pkt hpkt
    rw [combineFDD_eval _ none false false bounds prevFdd maskFdd pkt hwPrev hwMask hpkt] at hfalse
    rw [compileFirstMatch_eval_eq bounds P_prev hPrev hpkt,
        boxFDD_eval bounds box true false false hbox hpkt] at hfalse
    simp [hfmNone, hmbTrue] at hfalse
  · intro hsem
    cases hw : findReachableWitness bounds (compileFirstMatch bounds P_prev) box with
    | none => rfl
    | some pkt =>
      obtain ⟨hpkt, hfmNone, hmbTrue⟩ :=
        findReachableWitness_some_sound bounds P_prev hPrev hbox hw
      exact absurd ⟨hfmNone, hmbTrue⟩ (hsem pkt hpkt)

/-- Incremental single-pass policy pruner removing all shadowed rules while preserving order. -/
def pruneShadowedAux [DecidableEq α] (bounds : Bounds)
    (prevFdd : FDD (Option α)) : Policy α → Policy α
  | [] => []
  | (box, act) :: rest =>
    match findReachableWitness bounds prevFdd box with
    | none =>
      -- Shadowed: prevFdd does not even change, skip rule!
      pruneShadowedAux bounds prevFdd rest
    | some _ =>
      let nextFdd := combineFDD Option.or bounds prevFdd (boxFDD bounds box (some act) none)
      (box, act) :: pruneShadowedAux bounds nextFdd rest

/-- Remove every shadowed/dead rule from `P` in a single incremental FDD pass. -/
def pruneShadowed [DecidableEq α] (bounds : Bounds) (P : Policy α) : Policy α :=
  pruneShadowedAux bounds (constFDD bounds none) P

theorem pruneShadowed_length_le [DecidableEq α] (bounds : Bounds) (P : Policy α) :
    (pruneShadowed bounds P).length ≤ P.length := by
  unfold pruneShadowed
  generalize constFDD bounds (none : Option α) = prevFdd
  induction P generalizing prevFdd with
  | nil => simp [pruneShadowedAux]
  | cons hd tl ih =>
    rcases hd with ⟨box, act⟩
    simp only [pruneShadowedAux, List.length_cons]
    cases findReachableWitness bounds prevFdd box with
    | none =>
      dsimp only
      have h := ih prevFdd
      omega
    | some _ =>
      dsimp only
      simp only [List.length_cons]
      have h := ih (combineFDD Option.or bounds prevFdd (boxFDD bounds box (some act) none))
      omega

private theorem pruneShadowedAux_eval_eq [DecidableEq α] (bounds : Bounds)
    (P : Policy α) (hP : ValidPolicy bounds P)
    (prevFdd : FDD (Option α)) (hwPrev : WellFormed bounds prevFdd)
    {pkt : Packet} (hpkt : WithinBounds bounds pkt) :
    (evalFDD prevFdd none pkt).or (firstMatch (pruneShadowedAux bounds prevFdd P) pkt) =
      (evalFDD prevFdd none pkt).or (firstMatch P pkt) := by
  induction P generalizing prevFdd with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨box, act⟩
    have hbox : box.length = bounds.length := hP (box, act) (List.Mem.head _)
    have htl : ValidPolicy bounds tl := fun r hr => hP r (List.Mem.tail _ hr)
    simp only [pruneShadowedAux]
    cases hw : findReachableWitness bounds prevFdd box with
    | none =>
      rw [ih htl prevFdd hwPrev]
      cases hprev : evalFDD prevFdd none pkt with
      | some a0 => rfl
      | none =>
        -- Show `matchesBox box pkt` must be `false` since `findReachableWitness = none`
        unfold findReachableWitness at hw
        let maskFdd := boxFDD bounds box true false
        have hwMask : WellFormed bounds maskFdd := boxFDD_wellFormed bounds box true false
        have hwReach :
            WellFormed bounds (combineFDD (fun m hit => m.isNone && hit) bounds prevFdd maskFdd) :=
          combineFDD_wellFormed _ bounds prevFdd maskFdd hwPrev hwMask
        have hfwNone :
            findWhere (fun b => b) bounds
              (combineFDD (fun m hit => m.isNone && hit) bounds prevFdd maskFdd) = none := by
          cases h : findWhere (fun b => b) bounds
              (combineFDD (fun m hit => m.isNone && hit) bounds prevFdd maskFdd) with
          | none => rfl
          | some val =>
            dsimp only [maskFdd] at h
            rw [h] at hw
            cases hw
        have hfalse := findWhere_none (fun b => b) false bounds _ hwReach hfwNone pkt hpkt
        rw [combineFDD_eval _ none false false bounds prevFdd maskFdd pkt hwPrev hwMask hpkt] at hfalse
        rw [hprev, boxFDD_eval bounds box true false false hbox hpkt] at hfalse
        have hmbFalse : matchesBox box pkt = false := by
          cases hmb0 : matchesBox box pkt
          · rfl
          · rw [hmb0] at hfalse
            cases hfalse
        simp [firstMatch, hmbFalse]
    | some _ =>
      let rFdd := boxFDD bounds box (some act) none
      let nextFdd := combineFDD Option.or bounds prevFdd rFdd
      have hwNext : WellFormed bounds nextFdd :=
        combineFDD_wellFormed Option.or bounds prevFdd rFdd hwPrev
          (boxFDD_wellFormed bounds box (some act) none)
      have ihStep := ih htl nextFdd hwNext
      have hNextEval :
          evalFDD nextFdd none pkt =
            (evalFDD prevFdd none pkt).or (if matchesBox box pkt then some act else none) := by
        rw [combineFDD_eval Option.or none none none bounds prevFdd rFdd pkt hwPrev
              (boxFDD_wellFormed bounds box (some act) none) hpkt]
        rw [boxFDD_eval bounds box (some act) none none hbox hpkt]
      cases hprev : evalFDD prevFdd none pkt with
      | some a0 =>
        simp [Option.or]
      | none =>
        rw [hNextEval, hprev] at ihStep
        simp only [Option.or, firstMatch] at ihStep ⊢
        cases hmb : matchesBox box pkt
        · rw [hmb] at ihStep
          simp only [Bool.false_eq_true, ↓reduceIte] at ihStep ⊢
          exact ihStep
        · rfl

/-- **Theorem 3b (Semantics-Preserving Policy Pruning):**
    `pruneShadowed bounds P` removes all shadowed rules while preserving exact `evalPolicy`
    behavior on every valid packet in `bounds`. -/
theorem pruneShadowed_eval_eq [DecidableEq α] (bounds : Bounds) (P : Policy α) (default : α)
    (hP : ValidPolicy bounds P) {pkt : Packet} (hpkt : WithinBounds bounds pkt) :
    evalPolicy (pruneShadowed bounds P) default pkt = evalPolicy P default pkt := by
  unfold pruneShadowed evalPolicy
  have h :=
    pruneShadowedAux_eval_eq bounds P hP
      (constFDD bounds none) (constFDD_wellFormed bounds none) hpkt
  rw [constFDD_eval bounds none none hpkt] at h
  simp only [Option.or] at h
  rw [h]

/-! ### 3. Shadow Anomaly Classification: Redundancy vs. Security Conflict (Theorem 4) -/

/-- Search for a packet inside `box` that was already intercepted by `prevFdd` with a
    **different** action `a_prev ≠ act` (indicating a shadowing security conflict rather than
    harmless same-action redundancy). -/
def findShadowConflict [DecidableEq α] (bounds : Bounds) (prevFdd : FDD (Option α))
    (box : Box) (act : α) : Option (Packet × α) :=
  match
    findWhere Option.isSome bounds
      (combineFDD
        (fun m hit =>
          match m with
          | some a_prev => if hit && decide (a_prev ≠ act) then some a_prev else none
          | none => none)
        bounds prevFdd (boxFDD bounds box true false))
  with
  | some (pkt, some a_prev) => some (pkt, a_prev)
  | _ => none

/-- **Theorem 4 (Sound & Complete Shadow-Conflict Witness):**
    `findShadowConflict` returns `none` iff every valid packet matching `box` that is intercepted
    by `P_prev` receives the **exact same action** `act` (harmless redundancy); and when it returns
    `some (pkt, a_prev)`, `pkt` is a concrete witness matching `box` where `P_prev` enforces
    conflicting verdict `a_prev ≠ act`. -/
theorem findShadowConflict_some_sound [DecidableEq α] (bounds : Bounds)
    (P_prev : Policy α) (hPrev : ValidPolicy bounds P_prev)
    {box : Box} (hbox : box.length = bounds.length) {act : α}
    {pkt : Packet} {a_prev : α}
    (hc : findShadowConflict bounds (compileFirstMatch bounds P_prev) box act = some (pkt, a_prev)) :
    WithinBounds bounds pkt ∧
      matchesBox box pkt = true ∧
      firstMatch P_prev pkt = some a_prev ∧
      a_prev ≠ act := by
  dsimp only [findShadowConflict] at hc
  let prevFdd := compileFirstMatch bounds P_prev
  let maskFdd := boxFDD bounds box true false
  let combFn : Option α → Bool → Option α := fun m hit =>
    match m with
    | some ap => if hit && decide (ap ≠ act) then some ap else none
    | none => none
  have hwPrev : WellFormed bounds prevFdd := compileFirstMatch_wellFormed bounds P_prev
  have hwMask : WellFormed bounds maskFdd := boxFDD_wellFormed bounds box true false
  have hwConf : WellFormed bounds (combineFDD combFn bounds prevFdd maskFdd) :=
    combineFDD_wellFormed combFn bounds prevFdd maskFdd hwPrev hwMask
  cases hfw : findWhere Option.isSome bounds (combineFDD combFn bounds prevFdd maskFdd) with
  | none =>
    have hfw' := hfw; dsimp only [prevFdd, maskFdd, combFn] at hfw'
    rw [hfw'] at hc; cases hc
  | some pair =>
    have hfw' := hfw; dsimp only [prevFdd, maskFdd, combFn] at hfw'
    rw [hfw'] at hc
    rcases pair with ⟨pkt0, optA⟩
    cases optA with
    | none => cases hc
    | some ap =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      obtain ⟨hpkt, hevalC, _⟩ :=
        findWhere_some Option.isSome none bounds _ pkt0 (some ap) hwConf hfw
      rw [combineFDD_eval combFn none false none bounds prevFdd maskFdd pkt0 hwPrev hwMask hpkt] at hevalC
      rw [compileFirstMatch_eval_eq bounds P_prev hPrev hpkt,
          boxFDD_eval bounds box true false false hbox hpkt] at hevalC
      dsimp [combFn] at hevalC
      cases hfm : firstMatch P_prev pkt0 with
      | none =>
        rw [hfm] at hevalC; cases hevalC
      | some ap0 =>
        rw [hfm] at hevalC
        cases hmb : matchesBox box pkt0 with
        | false =>
          rw [hmb] at hevalC; simp at hevalC
        | true =>
          rw [hmb] at hevalC
          by_cases hne : ap0 ≠ act
          · simp [hne] at hevalC
            subst hevalC
            exact ⟨hpkt, rfl, rfl, hne⟩
          · simp [hne] at hevalC

theorem findShadowConflict_none_iff [DecidableEq α] (bounds : Bounds)
    (P_prev : Policy α) (hPrev : ValidPolicy bounds P_prev)
    {box : Box} (hbox : box.length = bounds.length) (act : α) :
    findShadowConflict bounds (compileFirstMatch bounds P_prev) box act = none ↔
      ∀ pkt : Packet, WithinBounds bounds pkt → matchesBox box pkt = true →
        ∀ a_prev : α, firstMatch P_prev pkt = some a_prev → a_prev = act := by
  constructor
  · intro hnone pkt hpkt hmb a_prev hfm
    dsimp only [findShadowConflict] at hnone
    let prevFdd := compileFirstMatch bounds P_prev
    let maskFdd := boxFDD bounds box true false
    let combFn : Option α → Bool → Option α := fun m hit =>
      match m with
      | some ap => if hit && decide (ap ≠ act) then some ap else none
      | none => none
    have hwPrev : WellFormed bounds prevFdd := compileFirstMatch_wellFormed bounds P_prev
    have hwMask : WellFormed bounds maskFdd := boxFDD_wellFormed bounds box true false
    have hwConf : WellFormed bounds (combineFDD combFn bounds prevFdd maskFdd) :=
      combineFDD_wellFormed combFn bounds prevFdd maskFdd hwPrev hwMask
    have hfwNone : findWhere Option.isSome bounds (combineFDD combFn bounds prevFdd maskFdd) = none := by
      cases hfw : findWhere Option.isSome bounds (combineFDD combFn bounds prevFdd maskFdd) with
      | none => rfl
      | some pair =>
        rcases pair with ⟨pkt0, optA⟩
        obtain ⟨_, _, hisSome⟩ :=
          findWhere_some Option.isSome none bounds _ pkt0 optA hwConf hfw
        cases optA with
        | none => cases hisSome
        | some ap =>
          have hfw' := hfw; dsimp only [prevFdd, maskFdd, combFn] at hfw'
          rw [hfw'] at hnone
          cases hnone
    have hfalse := findWhere_none Option.isSome none bounds _ hwConf hfwNone pkt hpkt
    rw [combineFDD_eval combFn none false none bounds prevFdd maskFdd pkt hwPrev hwMask hpkt] at hfalse
    rw [compileFirstMatch_eval_eq bounds P_prev hPrev hpkt,
        boxFDD_eval bounds box true false false hbox hpkt] at hfalse
    dsimp [combFn] at hfalse
    rw [hfm, hmb] at hfalse
    by_cases hne : a_prev ≠ act
    · simp [hne, Option.isSome] at hfalse
    · exact Classical.not_not.mp hne
  · intro hall
    cases hc : findShadowConflict bounds (compileFirstMatch bounds P_prev) box act with
    | none => rfl
    | some pair =>
      rcases pair with ⟨pkt, a_prev⟩
      obtain ⟨hpkt, hmb, hfm, hne⟩ :=
        findShadowConflict_some_sound bounds P_prev hPrev hbox hc
      exact absurd (hall pkt hpkt hmb a_prev hfm) hne

end VerifiedFDD
