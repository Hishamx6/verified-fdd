/-
  VerifiedFDD.Segments
  ====================
  1D Complete Disjoint Contiguous Interval Partitions over `[L, U]`.

  Provides polymorphic, non-mutual interval operations (`singleIntervalSegs`, `zipPartitions`,
  `coalesceSegs`, `findSeg`) and their machine-checked invariants.
-/
import VerifiedFDD.Spec

namespace VerifiedFDD

/-- A 1D interval segment `(lo, hi, payload)` covering `lo ≤ x ≤ hi`. -/
abbrev Seg (γ : Type) := Nat × Nat × γ

/-- `segs` forms a contiguous, gap-free, strictly ordered partition of `[L, U]`. -/
def IsPartition (L U : Nat) : List (Seg γ) → Prop
  | [] => U < L
  | (lo, hi, _) :: rest =>
    lo = L ∧ L ≤ hi ∧ hi ≤ U ∧
      (if hi = U then rest = [] else IsPartition (hi + 1) U rest)

/-- Evaluate a 1D segment list at coordinate `x`. -/
def lookupSeg (segs : List (Seg γ)) (fallback : γ) (x : Nat) : γ :=
  match segs with
  | [] => fallback
  | (lo, hi, val) :: rest =>
    if decide (lo ≤ x) && decide (x ≤ hi) then val
    else lookupSeg rest fallback x

/-! ### Basic Properties of `IsPartition` and `lookupSeg` -/

theorem lookupSeg_fallback_irrel {L U : Nat} {segs : List (Seg γ)}
    (hp : IsPartition L U segs) (fb1 fb2 : γ) {x : Nat}
    (hxL : L ≤ x) (hxU : x ≤ U) :
    lookupSeg segs fb1 x = lookupSeg segs fb2 x := by
  induction segs generalizing L with
  | nil =>
    simp only [IsPartition] at hp
    omega
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, val⟩
    rcases hp with ⟨hlo, _, hhiU, hrest⟩
    rw [hlo] at *
    simp only [lookupSeg]
    by_cases hxh : x ≤ hi
    · have hcond : (decide (L ≤ x) && decide (x ≤ hi)) = true := by
        simp [hxL, hxh]
      rw [hcond]; rfl
    · have hcond : (decide (L ≤ x) && decide (x ≤ hi)) = false := by
        simp [hxh]
      rw [hcond]
      have hne : hi ≠ U := by omega
      simp only [hne, ↓reduceIte] at hrest
      exact ih hrest (by omega)

/-! ### 1. Partitioning `[0, B]` for a Single Closed Interval `[lo, hi]` -/

/-- Build a complete partition of `[0, B]` returning `inside` on `[lo, hi] ∩ [0, B]`
    and `outside` everywhere else on `[0, B]`. Handles empty or out-of-bounds `[lo, hi]` cleanly. -/
def singleIntervalSegs (B lo hi : Nat) (inside outside : γ) : List (Seg γ) :=
  if hi < lo ∨ B < lo then
    [(0, B, outside)]
  else
    let hiClip := min hi B
    let tailSegs : List (Seg γ) :=
      if hiClip < B then [(hiClip + 1, B, outside)] else []
    let midAndTail : List (Seg γ) := (lo, hiClip, inside) :: tailSegs
    if 0 < lo then
      (0, lo - 1, outside) :: midAndTail
    else
      midAndTail

theorem singleIntervalSegs_isPartition (B lo hi : Nat) (inside outside : γ) :
    IsPartition 0 B (singleIntervalSegs B lo hi inside outside) := by
  unfold singleIntervalSegs
  by_cases hempty : hi < lo ∨ B < lo
  · simp only [hempty, ↓reduceIte]
    dsimp only [IsPartition]
    refine ⟨rfl, Nat.zero_le B, Nat.le_refl B, ?_⟩
    simp
  · simp only [hempty, ↓reduceIte]
    have hlo_hi : lo ≤ hi := by omega
    have hlo_B : lo ≤ B := by omega
    have hmidPart :
        IsPartition lo B
          ((lo, min hi B, inside) :: (if min hi B < B then [(min hi B + 1, B, outside)] else [])) := by
      dsimp only [IsPartition]
      refine ⟨rfl, by omega, by omega, ?_⟩
      by_cases hlt : min hi B < B
      · have hne : min hi B ≠ B := by omega
        simp only [hlt, hne, ↓reduceIte]
        dsimp only [IsPartition]
        exact ⟨rfl, by omega, Nat.le_refl B, by simp⟩
      · have heq : min hi B = B := by omega
        simp [heq]
    by_cases hpos : 0 < lo
    · simp only [hpos, ↓reduceIte]
      rw [IsPartition]
      have hne0 : lo - 1 ≠ B := by omega
      have hsucc : lo - 1 + 1 = lo := by omega
      refine ⟨rfl, Nat.zero_le _, by omega, ?_⟩
      simp only [hne0, ↓reduceIte, hsucc]
      exact hmidPart
    · have hlo0 : lo = 0 := by omega
      simp only [hpos, ↓reduceIte]
      rw [← hlo0]
      exact hmidPart

theorem lookupSeg_singleIntervalSegs (B lo hi : Nat) (inside outside fb : γ)
    {x : Nat} (hxB : x ≤ B) :
    lookupSeg (singleIntervalSegs B lo hi inside outside) fb x =
      if decide (lo ≤ x) && decide (x ≤ hi) then inside else outside := by
  unfold singleIntervalSegs
  by_cases hempty : hi < lo ∨ B < lo
  · simp only [hempty, ↓reduceIte, lookupSeg]
    have h0B : (decide (0 ≤ x) && decide (x ≤ B)) = true := by simp [hxB]
    rw [h0B]
    have hnot : (decide (lo ≤ x) && decide (x ≤ hi)) = false := by
      rcases hempty with h1 | h2
      · by_cases hlx : lo ≤ x
        · have hxh : ¬ (x ≤ hi) := by omega
          simp [hxh]
        · simp [hlx]
      · have hlx : ¬ (lo ≤ x) := by omega
        simp [hlx]
    rw [hnot]
    rfl
  · simp only [hempty, ↓reduceIte]
    have hlo_hi : lo ≤ hi := by omega
    have hlo_B : lo ≤ B := by omega
    have hmidEval :
        ∀ (y : Nat), lo ≤ y → y ≤ B →
          lookupSeg
            ((lo, min hi B, inside) ::
              (if min hi B < B then [(min hi B + 1, B, outside)] else [])) fb y =
            if decide (lo ≤ y) && decide (y ≤ hi) then inside else outside := by
      intro y hly hyB
      simp only [lookupSeg]
      by_cases hyh : y ≤ hi
      · have hyMin : y ≤ min hi B := by omega
        simp [hly, hyh, hyMin]
      · have hyNotMin : ¬ (y ≤ min hi B) := by omega
        have hlt : min hi B < B := by omega
        have hyGe : min hi B + 1 ≤ y := by omega
        simp [hly, hyh, hyNotMin, hlt, lookupSeg, hyGe, hyB]
    by_cases hpos : 0 < lo
    · simp only [hpos, ↓reduceIte, lookupSeg]
      by_cases hxl : x ≤ lo - 1
      · have hnotL : ¬ (lo ≤ x) := by omega
        simp [hxl, hnotL]
      · simp only [Nat.zero_le x, decide_true, hxl, decide_false, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte]
        exact hmidEval x (by omega) hxB
    · simp only [hpos, ↓reduceIte]
      exact hmidEval x (by omega) hxB

/-! ### 2. Binary Product Refinement (`zipPartitions`) -/

/-- Synchronized refinement of two partitions `s1` and `s2` of the same interval `[L, U]`. -/
def zipPartitions (combine : γ₁ → γ₂ → γ₃)
    (s1 : List (Seg γ₁)) (s2 : List (Seg γ₂)) : List (Seg γ₃) :=
  match s1, s2 with
  | [], _ => []
  | _, [] => []
  | (lo1, hi1, c1) :: r1, (lo2, hi2, c2) :: r2 =>
    if hi1 = hi2 then
      (lo1, hi1, combine c1 c2) :: zipPartitions combine r1 r2
    else if hi1 < hi2 then
      (lo1, hi1, combine c1 c2) :: zipPartitions combine r1 ((hi1 + 1, hi2, c2) :: r2)
    else
      (lo2, hi2, combine c1 c2) :: zipPartitions combine ((hi2 + 1, hi1, c1) :: r1) r2
termination_by s1.length + s2.length
decreasing_by
  all_goals simp only [List.length_cons]; omega

theorem zipPartitions_isPartition (combine : γ₁ → γ₂ → γ₃) :
    ∀ (s1 : List (Seg γ₁)) (s2 : List (Seg γ₂)) (L U : Nat),
      IsPartition L U s1 → IsPartition L U s2 →
      IsPartition L U (zipPartitions combine s1 s2)
  | [], [], _, _, hp1, _ => by
    unfold zipPartitions
    exact hp1
  | [], _ :: _, _, _, hp1, hp2 => by
    simp only [IsPartition] at hp1 hp2
    omega
  | _ :: _, [], _, _, hp1, hp2 => by
    simp only [IsPartition] at hp1 hp2
    omega
  | (lo1, hi1, c1) :: r1, (lo2, hi2, c2) :: r2, L, U, hp1, hp2 => by
    rcases hp1 with ⟨hlo1, hL1, hU1, hr1⟩
    rcases hp2 with ⟨hlo2, hL2, hU2, hr2⟩
    unfold zipPartitions
    by_cases heq : hi1 = hi2
    · subst heq
      simp only [↓reduceIte]
      rw [IsPartition]
      refine ⟨hlo1, hL1, hU1, ?_⟩
      by_cases hU : hi1 = U
      · simp only [hU, ↓reduceIte] at hr1 hr2 ⊢
        rw [hr1, hr2]
        unfold zipPartitions
        rfl
      · simp only [hU, ↓reduceIte] at hr1 hr2 ⊢
        exact zipPartitions_isPartition combine r1 r2 (hi1 + 1) U hr1 hr2
    · by_cases hlt : hi1 < hi2
      · simp only [heq, hlt, ↓reduceIte]
        dsimp only [IsPartition]
        have hneU1 : hi1 ≠ U := by omega
        simp only [hneU1, ↓reduceIte] at hr1 ⊢
        refine ⟨hlo1, hL1, hU1, ?_⟩
        have hp2' : IsPartition (hi1 + 1) U ((hi1 + 1, hi2, c2) :: r2) := by
          dsimp only [IsPartition]
          exact ⟨rfl, by omega, hU2, hr2⟩
        exact zipPartitions_isPartition combine r1 ((hi1 + 1, hi2, c2) :: r2) (hi1 + 1) U hr1 hp2'
      · simp only [heq, hlt, ↓reduceIte]
        dsimp only [IsPartition]
        have hneU2 : hi2 ≠ U := by omega
        simp only [hneU2, ↓reduceIte] at hr2 ⊢
        refine ⟨hlo2, hL2, hU2, ?_⟩
        have hp1' : IsPartition (hi2 + 1) U ((hi2 + 1, hi1, c1) :: r1) := by
          dsimp only [IsPartition]
          exact ⟨rfl, by omega, hU1, hr1⟩
        exact zipPartitions_isPartition combine ((hi2 + 1, hi1, c1) :: r1) r2 (hi2 + 1) U hp1' hr2
termination_by s1 s2 => s1.length + s2.length
decreasing_by
  all_goals simp only [List.length_cons]; omega

theorem lookupSeg_zipPartitions (combine : γ₁ → γ₂ → γ₃) (fb1 : γ₁) (fb2 : γ₂) (fb3 : γ₃) :
    ∀ (s1 : List (Seg γ₁)) (s2 : List (Seg γ₂)) (L U x : Nat),
      IsPartition L U s1 → IsPartition L U s2 → L ≤ x → x ≤ U →
      lookupSeg (zipPartitions combine s1 s2) fb3 x =
        combine (lookupSeg s1 fb1 x) (lookupSeg s2 fb2 x)
  | [], _, _, _, _, hp1, _, _, _ => by
    simp only [IsPartition] at hp1
    omega
  | _ :: _, [], _, _, _, _, hp2, _, _ => by
    simp only [IsPartition] at hp2
    omega
  | (lo1, hi1, c1) :: r1, (lo2, hi2, c2) :: r2, L, U, x, hp1, hp2, hxL, hxU => by
    rcases hp1 with ⟨hlo1, _, hU1, hr1⟩
    rcases hp2 with ⟨hlo2, _, hU2, hr2⟩
    unfold zipPartitions
    rw [hlo1, hlo2]
    by_cases heq : hi1 = hi2
    · subst heq
      simp only [↓reduceIte, lookupSeg]
      by_cases hxh : x ≤ hi1
      · simp [hxL, hxh]
      · simp only [hxL, decide_true, hxh, decide_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        have hneU : hi1 ≠ U := by omega
        simp only [hneU, ↓reduceIte] at hr1 hr2
        exact lookupSeg_zipPartitions combine fb1 fb2 fb3 r1 r2 (hi1 + 1) U x hr1 hr2 (by omega) hxU
    · by_cases hlt : hi1 < hi2
      · simp only [heq, hlt, ↓reduceIte, lookupSeg]
        by_cases hxh1 : x ≤ hi1
        · have hxh2 : x ≤ hi2 := by omega
          simp [hxL, hxh1, hxh2]
        · have hneU1 : hi1 ≠ U := by omega
          simp only [hneU1, ↓reduceIte] at hr1
          have hp2' : IsPartition (hi1 + 1) U ((hi1 + 1, hi2, c2) :: r2) := by
            dsimp only [IsPartition]
            exact ⟨rfl, by omega, hU2, hr2⟩
          simp only [hxL, decide_true, hxh1, decide_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          rw [lookupSeg_zipPartitions combine fb1 fb2 fb3 r1 ((hi1 + 1, hi2, c2) :: r2)
                (hi1 + 1) U x hr1 hp2' (by omega) hxU]
          have hxGe : hi1 + 1 ≤ x := by omega
          simp only [lookupSeg, hxGe, decide_true, Bool.true_and]
      · simp only [heq, hlt, ↓reduceIte, lookupSeg]
        by_cases hxh2 : x ≤ hi2
        · have hxh1 : x ≤ hi1 := by omega
          simp [hxL, hxh1, hxh2]
        · have hneU2 : hi2 ≠ U := by omega
          simp only [hneU2, ↓reduceIte] at hr2
          have hp1' : IsPartition (hi2 + 1) U ((hi2 + 1, hi1, c1) :: r1) := by
            dsimp only [IsPartition]
            exact ⟨rfl, by omega, hU1, hr1⟩
          simp only [hxL, decide_true, hxh2, decide_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          rw [lookupSeg_zipPartitions combine fb1 fb2 fb3 ((hi2 + 1, hi1, c1) :: r1) r2
                (hi2 + 1) U x hp1' hr2 (by omega) hxU]
          have hxGe : hi2 + 1 ≤ x := by omega
          simp only [lookupSeg, hxGe, decide_true, Bool.true_and]
termination_by s1 s2 => s1.length + s2.length
decreasing_by
  all_goals simp only [List.length_cons]; omega

/-! ### 3. Adjacent-Segment Coalescing (`coalesceSegs`) -/

/-- Insert `(lo, hi, c)` in front of an already-coalesced tail, merging if payloads match. -/
def insertCoalesced (eqPay : γ → γ → Bool) (lo hi : Nat) (c : γ) :
    List (Seg γ) → List (Seg γ)
  | [] => [(lo, hi, c)]
  | (lo2, hi2, c2) :: rest =>
    if eqPay c c2 then (lo, hi2, c) :: rest
    else (lo, hi, c) :: (lo2, hi2, c2) :: rest

/-- Merge adjacent contiguous segments whose payloads satisfy `eqPay`. -/
def coalesceSegs (eqPay : γ → γ → Bool) : List (Seg γ) → List (Seg γ)
  | [] => []
  | (lo, hi, c) :: rest => insertCoalesced eqPay lo hi c (coalesceSegs eqPay rest)

theorem coalesceSegs_isPartition (eqPay : γ → γ → Bool) (segs : List (Seg γ)) (L U : Nat)
    (hp : IsPartition L U segs) :
    IsPartition L U (coalesceSegs eqPay segs) := by
  induction segs generalizing L with
  | nil => exact hp
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, c⟩
    rcases hp with ⟨hlo, hLhi, hhiU, htl⟩
    simp only [coalesceSegs]
    by_cases hU : hi = U
    · simp only [hU, ↓reduceIte] at htl
      rw [htl]
      simp only [coalesceSegs, insertCoalesced]
      dsimp only [IsPartition]
      exact ⟨hlo, hLhi, hhiU, by simp [hU]⟩
    · simp only [hU, ↓reduceIte] at htl
      have ihTl := ih (hi + 1) htl
      cases hcs : coalesceSegs eqPay tl with
      | nil =>
        rw [hcs] at ihTl
        simp only [IsPartition] at ihTl
        omega
      | cons hd2 rest2 =>
        rw [hcs] at ihTl
        rcases hd2 with ⟨lo2, hi2, c2⟩
        rcases ihTl with ⟨hlo2, hhi2Lo, hhi2U, hrest2⟩
        simp only [insertCoalesced]
        by_cases heq : eqPay c c2 = true
        · simp only [heq, ↓reduceIte]
          dsimp only [IsPartition]
          exact ⟨hlo, by omega, hhi2U, hrest2⟩
        · have heqf : eqPay c c2 = false := Bool.eq_false_iff.mpr heq
          simp only [heqf, Bool.false_eq_true, ↓reduceIte]
          dsimp only [IsPartition]
          refine ⟨hlo, hLhi, hhiU, ?_⟩
          simp only [hU, ↓reduceIte]
          exact ⟨hlo2, hhi2Lo, hhi2U, hrest2⟩

theorem lookupSeg_coalesceSegs {eqPay : γ → γ → Bool} {evalPay : γ → δ}
    (heqSound : ∀ c1 c2, eqPay c1 c2 = true → evalPay c1 = evalPay c2)
    (segs : List (Seg γ)) (fb : γ) (L U x : Nat)
    (hp : IsPartition L U segs) (hxL : L ≤ x) (hxU : x ≤ U) :
    evalPay (lookupSeg (coalesceSegs eqPay segs) fb x) =
      evalPay (lookupSeg segs fb x) := by
  induction segs generalizing L with
  | nil =>
    simp only [IsPartition] at hp
    omega
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, c⟩
    rcases hp with ⟨hlo, _, hhiU, htl⟩
    rw [hlo]
    simp only [coalesceSegs]
    by_cases hU : hi = U
    · simp only [hU, ↓reduceIte] at htl
      rw [htl]
      rfl
    · simp only [hU, ↓reduceIte] at htl
      have hCoalPart := coalesceSegs_isPartition eqPay tl (hi + 1) U htl
      cases hcs : coalesceSegs eqPay tl with
      | nil =>
        rw [hcs] at hCoalPart
        simp only [IsPartition] at hCoalPart
        omega
      | cons hd2 rest2 =>
        rw [hcs] at hCoalPart
        rcases hd2 with ⟨lo2, hi2, c2⟩
        rcases hCoalPart with ⟨hlo2, _, _, _⟩
        rw [hlo2]
        simp only [insertCoalesced]
        by_cases heq : eqPay c c2 = true
        · simp only [heq, ↓reduceIte, lookupSeg]
          by_cases hxh : x ≤ hi
          · have hxh2 : x ≤ hi2 := by omega
            simp [hxL, hxh, hxh2]
          · simp only [hxL, decide_true, hxh, decide_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            have ihEq := ih (hi + 1) htl (by omega)
            rw [hcs, hlo2] at ihEq
            simp only [lookupSeg] at ihEq
            have hxGe : hi + 1 ≤ x := by omega
            by_cases hxh2 : x ≤ hi2
            · simp only [hxGe, hxh2, decide_true, Bool.and_self, ↓reduceIte] at ihEq ⊢
              rw [← ihEq]
              exact heqSound c c2 heq
            · simp only [hxGe, decide_true, hxh2, decide_false, Bool.true_and,
                Bool.false_eq_true, ↓reduceIte] at ihEq ⊢
              exact ihEq
        · have heqf : eqPay c c2 = false := Bool.eq_false_iff.mpr heq
          simp only [heqf, Bool.false_eq_true, ↓reduceIte, lookupSeg]
          by_cases hxh : x ≤ hi
          · simp [hxL, hxh]
          · simp only [hxL, decide_true, hxh, decide_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            have ihEq := ih (hi + 1) htl (by omega)
            rw [hcs, hlo2] at ihEq
            exact ihEq

/-! ### 4. Witness Search (`findSeg`) -/

/-- Search `segs` left-to-right for the first segment where `searchChild payload` returns `some res`,
    returning `(lo, res)` where `lo` is the canonical minimum coordinate of that segment. -/
def findSeg (searchChild : γ → Option ρ) : List (Seg γ) → Option (Nat × ρ)
  | [] => none
  | (lo, _, c) :: rest =>
    match searchChild c with
    | some res => some (lo, res)
    | none => findSeg searchChild rest

theorem findSeg_some {searchChild : γ → Option ρ} {segs : List (Seg γ)}
    {L U : Nat} (hp : IsPartition L U segs) (fb : γ)
    {x : Nat} {res : ρ} (h : findSeg searchChild segs = some (x, res)) :
    L ≤ x ∧ x ≤ U ∧ ∃ c, lookupSeg segs fb x = c ∧ searchChild c = some res := by
  induction segs generalizing L with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, c⟩
    rcases hp with ⟨hlo, hLhi, hhiU, htl⟩
    rw [hlo] at h ⊢
    simp only [findSeg] at h
    cases hsc : searchChild c with
    | some r0 =>
      rw [hsc] at h
      injection h with hpair
      injection hpair with hx hres
      rw [← hx, ← hres]
      refine ⟨Nat.le_refl L, by omega, c, ?_, hsc⟩
      simp [lookupSeg, hLhi]
    | none =>
      rw [hsc] at h
      by_cases hU : hi = U
      · simp only [hU, ↓reduceIte] at htl
        rw [htl] at h
        cases h
      · simp only [hU, ↓reduceIte] at htl
        obtain ⟨hxGe, hxU, c', hlook, hsc'⟩ := ih htl h
        refine ⟨by omega, hxU, c', ?_, hsc'⟩
        simp only [lookupSeg]
        have hnot : ¬ (x ≤ hi) := by omega
        simp [hnot, hlook]

theorem findSeg_none {searchChild : γ → Option ρ} {segs : List (Seg γ)}
    {L U : Nat} (hp : IsPartition L U segs) (fb : γ)
    (h : findSeg searchChild segs = none)
    {x : Nat} (hxL : L ≤ x) (hxU : x ≤ U) :
    searchChild (lookupSeg segs fb x) = none := by
  induction segs generalizing L with
  | nil =>
    simp only [IsPartition] at hp
    omega
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, c⟩
    rcases hp with ⟨hlo, _, hhiU, htl⟩
    rw [hlo]
    simp only [findSeg] at h
    cases hsc : searchChild c with
    | some _ =>
      rw [hsc] at h
      cases h
    | none =>
      rw [hsc] at h
      simp only [lookupSeg]
      by_cases hxh : x ≤ hi
      · simp [hxL, hxh, hsc]
      · simp only [hxL, decide_true, hxh, decide_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        have hU : hi ≠ U := by omega
        simp only [hU, ↓reduceIte] at htl
        exact ih htl h (by omega)

end VerifiedFDD
