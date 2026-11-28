/-
  VerifiedFDD.FDD
  ===============
  Multi-Dimensional Interval Firewall Decision Diagrams (FDDs) and Theorem 1
  (`compilePolicy_eval_eq`: Exact Semantic Equivalence of FDD Compilation).

  Uses a first-order (non-nested) inductive spine (`terminal` / `nilSeg` / `consSeg`)
  isomorphic to `List (Seg (FDD α))` via `packBranch` / `unpackBranch`, giving kernel
  `DecidableEq (FDD α)` directly while reusing all 1D partition theorems from `Segments.lean`.
-/
import VerifiedFDD.Segments

namespace VerifiedFDD

/-- First-order multi-dimensional Firewall Decision Diagram over terminal action type `α`. -/
inductive FDD (α : Type) where
  | terminal : α → FDD α
  | nilSeg   : FDD α
  | consSeg  : Nat → Nat → FDD α → FDD α → FDD α
  deriving DecidableEq, Repr

/-- Pack a 1D segment list `List (Seg (FDD α))` into an `FDD α` branch spine. -/
def packBranch : List (Seg (FDD α)) → FDD α
  | [] => .nilSeg
  | (lo, hi, c) :: rest => .consSeg lo hi c (packBranch rest)

/-- Unpack an `FDD α` branch spine into `some segs`, or `none` if `.terminal` or malformed. -/
def unpackBranch : FDD α → Option (List (Seg (FDD α)))
  | .terminal _ => none
  | .nilSeg => some []
  | .consSeg lo hi c tail =>
    match unpackBranch tail with
    | some rest => some ((lo, hi, c) :: rest)
    | none => none

@[simp] theorem unpackBranch_packBranch (segs : List (Seg (FDD α))) :
    unpackBranch (packBranch segs) = some segs := by
  induction segs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, c⟩
    simp [packBranch, unpackBranch, ih]

/-- Structural well-formedness of an `FDD α` with respect to domain upper bounds `bounds`. -/
def WellFormed : Bounds → FDD α → Prop
  | [], d => ∃ a, d = .terminal a
  | B :: bs, d =>
    ∃ segs, unpackBranch d = some segs ∧
      IsPartition 0 B segs ∧
      ∀ s ∈ segs, WellFormed bs s.2.2

/-- Evaluate an `FDD α` on `pkt` (terminates structurally on `pkt`). -/
def evalFDD (d : FDD α) (fallback : α) (pkt : Packet) : α :=
  match pkt with
  | [] =>
    match d with
    | .terminal a => a
    | _ => fallback
  | x :: xs =>
    match unpackBranch d with
    | some segs => evalFDD (lookupSeg segs (.terminal fallback) x) fallback xs
    | none => fallback

/-! ### Segment Payload Membership Preservation Helpers -/

private theorem lookupSeg_mem {segs : List (Seg γ)} {L U x : Nat}
    (hp : IsPartition L U segs) (fb : γ) (hxL : L ≤ x) (hxU : x ≤ U) :
    ∃ s ∈ segs, s.2.2 = lookupSeg segs fb x := by
  induction segs generalizing L with
  | nil =>
    simp only [IsPartition] at hp
    omega
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, c⟩
    rcases hp with ⟨hlo, _, hhiU, htl⟩
    rw [hlo]
    simp only [lookupSeg]
    by_cases hxh : x ≤ hi
    · refine ⟨(L, hi, c), List.Mem.head _, ?_⟩
      simp [hxL, hxh]
    · simp only [hxL, decide_true, hxh, decide_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      have hU : hi ≠ U := by omega
      simp only [hU, ↓reduceIte] at htl
      obtain ⟨s, hsmem, hseq⟩ := ih htl (by omega)
      exact ⟨s, List.Mem.tail _ hsmem, hseq⟩

private theorem mem_insertCoalesced {eqPay : γ → γ → Bool} {lo hi : Nat} {c : γ}
    {segs : List (Seg γ)} {P : γ → Prop}
    (hc : P c) (hsegs : ∀ s ∈ segs, P s.2.2) :
    ∀ s ∈ insertCoalesced eqPay lo hi c segs, P s.2.2 := by
  cases segs with
  | nil =>
    intro s hs
    simp only [insertCoalesced, List.mem_singleton] at hs
    subst hs
    exact hc
  | cons hd tl =>
    rcases hd with ⟨lo2, hi2, c2⟩
    intro s hs
    simp only [insertCoalesced] at hs
    by_cases heq : eqPay c c2 = true
    · simp only [heq, ↓reduceIte, List.mem_cons] at hs
      rcases hs with rfl | htl
      · exact hc
      · exact hsegs s (List.Mem.tail _ htl)
    · have heqf : eqPay c c2 = false := Bool.eq_false_iff.mpr heq
      simp only [heqf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hs
      rcases hs with rfl | rfl | htl
      · exact hc
      · exact hsegs (lo2, hi2, c2) (List.Mem.head _)
      · exact hsegs s (List.Mem.tail _ htl)

private theorem mem_coalesceSegs {eqPay : γ → γ → Bool} {segs : List (Seg γ)} {P : γ → Prop}
    (hsegs : ∀ s ∈ segs, P s.2.2) :
    ∀ s ∈ coalesceSegs eqPay segs, P s.2.2 := by
  induction segs with
  | nil =>
    intro s hs; cases hs
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, c⟩
    simp only [coalesceSegs]
    apply mem_insertCoalesced (hsegs (lo, hi, c) (List.Mem.head _))
    exact ih (fun s hs => hsegs s (List.Mem.tail _ hs))

private theorem mem_zipPartitions (combine : γ₁ → γ₂ → γ₃)
    {P1 : γ₁ → Prop} {P2 : γ₂ → Prop} {P3 : γ₃ → Prop}
    (hcomb : ∀ c1 c2, P1 c1 → P2 c2 → P3 (combine c1 c2)) :
    ∀ (s1 : List (Seg γ₁)) (s2 : List (Seg γ₂)),
      (∀ a ∈ s1, P1 a.2.2) → (∀ b ∈ s2, P2 b.2.2) →
      ∀ s ∈ zipPartitions combine s1 s2, P3 s.2.2
  | [], _, _, _, s, hs => by unfold zipPartitions at hs; cases hs
  | _ :: _, [], _, _, s, hs => by unfold zipPartitions at hs; cases hs
  | (lo1, hi1, c1) :: r1, (lo2, hi2, c2) :: r2, hs1, hs2, s, hs => by
    have hc1 : P1 c1 := hs1 (lo1, hi1, c1) (List.Mem.head _)
    have hc2 : P2 c2 := hs2 (lo2, hi2, c2) (List.Mem.head _)
    have hr1 : ∀ a ∈ r1, P1 a.2.2 := fun a ha => hs1 a (List.Mem.tail _ ha)
    have hr2 : ∀ b ∈ r2, P2 b.2.2 := fun b hb => hs2 b (List.Mem.tail _ hb)
    unfold zipPartitions at hs
    by_cases heq : hi1 = hi2
    · simp only [heq, ↓reduceIte, List.mem_cons] at hs
      rcases hs with rfl | hrest
      · exact hcomb c1 c2 hc1 hc2
      · exact mem_zipPartitions combine hcomb r1 r2 hr1 hr2 s hrest
    · by_cases hlt : hi1 < hi2
      · simp only [heq, hlt, ↓reduceIte, List.mem_cons] at hs
        rcases hs with rfl | hrest
        · exact hcomb c1 c2 hc1 hc2
        · have hs2' : ∀ b ∈ ((hi1 + 1, hi2, c2) :: r2), P2 b.2.2 := by
            intro b hb
            cases hb with
            | head _ => exact hc2
            | tail _ hbtl => exact hr2 b hbtl
          exact mem_zipPartitions combine hcomb r1 ((hi1 + 1, hi2, c2) :: r2) hr1 hs2' s hrest
      · simp only [heq, hlt, ↓reduceIte, List.mem_cons] at hs
        rcases hs with rfl | hrest
        · exact hcomb c1 c2 hc1 hc2
        · have hs1' : ∀ a ∈ ((hi2 + 1, hi1, c1) :: r1), P1 a.2.2 := by
            intro a ha
            cases ha with
            | head _ => exact hc1
            | tail _ hatl => exact hr1 a hatl
          exact mem_zipPartitions combine hcomb ((hi2 + 1, hi1, c1) :: r1) r2 hs1' hr2 s hrest
termination_by s1 s2 => s1.length + s2.length
decreasing_by
  all_goals simp only [List.length_cons]; omega

private theorem mem_singleIntervalSegs (B lo hi : Nat) (inside outside : γ) {P : γ → Prop}
    (hIn : P inside) (hOut : P outside) :
    ∀ s ∈ singleIntervalSegs B lo hi inside outside, P s.2.2 := by
  unfold singleIntervalSegs
  intro s hs
  by_cases hempty : hi < lo ∨ B < lo
  · simp only [hempty, ↓reduceIte, List.mem_singleton] at hs
    subst hs; exact hOut
  · simp only [hempty, ↓reduceIte] at hs
    have hmid :
        ∀ s0 ∈ ((lo, min hi B, inside) ::
          (if min hi B < B then [(min hi B + 1, B, outside)] else [])), P s0.2.2 := by
      intro s0 hs0
      cases hs0 with
      | head _ => exact hIn
      | tail _ htl =>
        by_cases hlt : min hi B < B
        · simp only [hlt, ↓reduceIte] at htl
          cases htl with
          | head _ => exact hOut
          | tail _ hnil => cases hnil
        · simp only [hlt, ↓reduceIte] at htl
          cases htl
    by_cases hpos : 0 < lo
    · simp only [hpos, ↓reduceIte] at hs
      cases hs with
      | head _ => exact hOut
      | tail _ hrest => exact hmid s hrest
    · simp only [hpos, ↓reduceIte] at hs
      exact hmid s hs

/-! ### Core FDD Constructors: `constFDD`, `boxFDD`, `combineFDD`, `mapFDD` -/

/-- Decidable equality check helper on `FDD γ` for `coalesceSegs`. -/
private def fddEq [DecidableEq γ] (c1 c2 : FDD γ) : Bool :=
  decide (c1 = c2)

/-- Constant FDD returning `act` across the entire `bounds` space. -/
def constFDD (bounds : Bounds) (act : α) : FDD α :=
  match bounds with
  | [] => .terminal act
  | B :: bs => packBranch [(0, B, constFDD bs act)]

theorem constFDD_wellFormed (bounds : Bounds) (act : α) :
    WellFormed bounds (constFDD bounds act) := by
  induction bounds with
  | nil => exact ⟨act, rfl⟩
  | cons B bs ih =>
    refine ⟨[(0, B, constFDD bs act)], unpackBranch_packBranch _, ?_, ?_⟩
    · rw [IsPartition]
      exact ⟨rfl, Nat.zero_le B, Nat.le_refl B, by simp⟩
    · intro s hs
      cases hs with
      | head _ => exact ih
      | tail _ hnil => cases hnil

theorem constFDD_eval (bounds : Bounds) (act fb : α) {pkt : Packet}
    (hpkt : WithinBounds bounds pkt) :
    evalFDD (constFDD bounds act) fb pkt = act := by
  induction bounds generalizing pkt with
  | nil =>
    cases pkt with
    | nil => rfl
    | cons _ _ => cases hpkt
  | cons B bs ih =>
    cases pkt with
    | nil => cases hpkt
    | cons x xs =>
      rcases hpkt with ⟨hxB, hxs⟩
      simp only [constFDD, evalFDD, unpackBranch_packBranch, lookupSeg,
        Nat.zero_le x, hxB, decide_true, Bool.and_self, ↓reduceIte]
      exact ih hxs

/-- Single-rule FDD returning `hit` inside `box` and `miss` outside `box`. -/
def boxFDD [DecidableEq α] (bounds : Bounds) (box : Box) (hit miss : α) : FDD α :=
  match bounds, box with
  | [], [] => .terminal hit
  | B :: bs, (lo, hi) :: ivs =>
    let hitChild := boxFDD bs ivs hit miss
    let missChild := constFDD bs miss
    packBranch (coalesceSegs fddEq (singleIntervalSegs B lo hi hitChild missChild))
  | bs, _ => constFDD bs miss

theorem boxFDD_wellFormed [DecidableEq α] (bounds : Bounds) (box : Box) (hit miss : α) :
    WellFormed bounds (boxFDD bounds box hit miss) := by
  induction bounds generalizing box with
  | nil =>
    cases box with
    | nil => exact ⟨hit, rfl⟩
    | cons _ _ => exact constFDD_wellFormed [] miss
  | cons B bs ih =>
    cases box with
    | nil => exact constFDD_wellFormed (B :: bs) miss
    | cons iv ivs =>
      rcases iv with ⟨lo, hi⟩
      let raw := singleIntervalSegs B lo hi (boxFDD bs ivs hit miss) (constFDD bs miss)
      have hRawPart := singleIntervalSegs_isPartition B lo hi (boxFDD bs ivs hit miss) (constFDD bs miss)
      refine ⟨coalesceSegs fddEq raw, unpackBranch_packBranch _,
              coalesceSegs_isPartition fddEq raw 0 B hRawPart, ?_⟩
      apply mem_coalesceSegs
      exact mem_singleIntervalSegs B lo hi _ _ (ih ivs) (constFDD_wellFormed bs miss)

theorem boxFDD_eval [DecidableEq α] (bounds : Bounds) (box : Box) (hit miss fb : α)
    (hlen : box.length = bounds.length) {pkt : Packet} (hpkt : WithinBounds bounds pkt) :
    evalFDD (boxFDD bounds box hit miss) fb pkt =
      if matchesBox box pkt then hit else miss := by
  induction bounds generalizing box pkt with
  | nil =>
    cases box with
    | nil =>
      cases pkt with
      | nil => rfl
      | cons _ _ => cases hpkt
    | cons _ _ => cases hlen
  | cons B bs ih =>
    cases box with
    | nil => cases hlen
    | cons iv ivs =>
      cases pkt with
      | nil => cases hpkt
      | cons x xs =>
        rcases iv with ⟨lo, hi⟩
        rcases hpkt with ⟨hxB, hxs⟩
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [boxFDD, evalFDD, unpackBranch_packBranch]
        have hRawPart :=
          singleIntervalSegs_isPartition B lo hi (boxFDD bs ivs hit miss) (constFDD bs miss)
        have hCoalEval :=
          lookupSeg_coalesceSegs
            (eqPay := fddEq)
            (evalPay := fun c => evalFDD c fb xs)
            (fun c1 c2 h => by
              simp only [fddEq, decide_eq_true_eq] at h
              rw [h])
            _ (FDD.terminal fb) 0 B x hRawPart (Nat.zero_le x) hxB
        rw [hCoalEval, lookupSeg_singleIntervalSegs B lo hi _ _ (FDD.terminal fb) hxB]
        rw [matchesBox, inInterval]
        by_cases hin : (decide (lo ≤ x) && decide (x ≤ hi)) = true
        · simp only [hin, ↓reduceIte, Bool.true_and]
          exact ih ivs hlen hxs
        · have hinf : (decide (lo ≤ x) && decide (x ≤ hi)) = false := Bool.eq_false_iff.mpr hin
          simp only [hinf, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          exact constFDD_eval bs miss fb hxs

/-- Synchronized product of two well-formed FDDs with adjacent-segment coalescing. -/
def combineFDD [DecidableEq γ] (f : α → β → γ) : Bounds → FDD α → FDD β → FDD γ
  | [], .terminal a, .terminal b => .terminal (f a b)
  | _ :: bs, d1, d2 =>
    match unpackBranch d1, unpackBranch d2 with
    | some s1, some s2 =>
      packBranch (coalesceSegs fddEq (zipPartitions (combineFDD f bs) s1 s2))
    | _, _ => .nilSeg
  | [], _, _ => .nilSeg

theorem combineFDD_wellFormed [DecidableEq γ] (f : α → β → γ) :
    ∀ (bounds : Bounds) (d1 : FDD α) (d2 : FDD β),
      WellFormed bounds d1 → WellFormed bounds d2 →
      WellFormed bounds (combineFDD f bounds d1 d2)
  | [], _, _, ⟨a, rfl⟩, ⟨b, rfl⟩ => ⟨f a b, rfl⟩
  | B :: bs, d1, d2, ⟨s1, hu1, hp1, hc1⟩, ⟨s2, hu2, hp2, hc2⟩ => by
    simp only [combineFDD, hu1, hu2]
    have hZipPart := zipPartitions_isPartition (combineFDD f bs) s1 s2 0 B hp1 hp2
    refine ⟨coalesceSegs fddEq (zipPartitions (combineFDD f bs) s1 s2),
            unpackBranch_packBranch _,
            coalesceSegs_isPartition fddEq _ 0 B hZipPart, ?_⟩
    apply mem_coalesceSegs
    exact mem_zipPartitions (combineFDD f bs) (combineFDD_wellFormed f bs) s1 s2 hc1 hc2

theorem combineFDD_eval [DecidableEq γ] (f : α → β → γ) (fb1 : α) (fb2 : β) (fb3 : γ) :
    ∀ (bounds : Bounds) (d1 : FDD α) (d2 : FDD β) (pkt : Packet),
      WellFormed bounds d1 → WellFormed bounds d2 → WithinBounds bounds pkt →
      evalFDD (combineFDD f bounds d1 d2) fb3 pkt =
        f (evalFDD d1 fb1 pkt) (evalFDD d2 fb2 pkt)
  | [], _, _, [], ⟨a, rfl⟩, ⟨b, rfl⟩, _ => rfl
  | [], _, _, _ :: _, _, _, hpkt => by cases hpkt
  | _ :: _, _, _, [], _, _, hpkt => by cases hpkt
  | B :: bs, d1, d2, x :: xs, ⟨s1, hu1, hp1, hc1⟩, ⟨s2, hu2, hp2, hc2⟩, ⟨hxB, hxs⟩ => by
    simp only [combineFDD, hu1, hu2, evalFDD, unpackBranch_packBranch]
    have hZipPart := zipPartitions_isPartition (combineFDD f bs) s1 s2 0 B hp1 hp2
    have hCoal :=
      lookupSeg_coalesceSegs
        (eqPay := fddEq)
        (evalPay := fun c => evalFDD c fb3 xs)
        (fun c1 c2 h => by
          simp only [fddEq, decide_eq_true_eq] at h
          rw [h])
        _ (.terminal fb3) 0 B x hZipPart (Nat.zero_le x) hxB
    rw [hCoal]
    rw [lookupSeg_zipPartitions (combineFDD f bs) (.terminal fb1) (.terminal fb2) (.terminal fb3)
          s1 s2 0 B x hp1 hp2 (Nat.zero_le x) hxB]
    obtain ⟨sa, hsaMem, hsaEq⟩ := lookupSeg_mem hp1 (.terminal fb1) (Nat.zero_le x) hxB
    obtain ⟨sb, hsbMem, hsbEq⟩ := lookupSeg_mem hp2 (.terminal fb2) (Nat.zero_le x) hxB
    rw [← hsaEq, ← hsbEq]
    exact combineFDD_eval f fb1 fb2 fb3 bs sa.2.2 sb.2.2 xs (hc1 sa hsaMem) (hc2 sb hsbMem) hxs

/-- Pointwise mapping over terminal values of a well-formed FDD (with coalescing). -/
def mapFDD [DecidableEq β] (g : α → β) : Bounds → FDD α → FDD β
  | [], .terminal a => .terminal (g a)
  | _ :: bs, d =>
    match unpackBranch d with
    | some segs =>
      packBranch (coalesceSegs fddEq (segs.map (fun (lo, hi, c) => (lo, hi, mapFDD g bs c))))
    | none => .nilSeg
  | [], _ => .nilSeg

private theorem map_segs_isPartition (f : γ₁ → γ₂) (segs : List (Seg γ₁)) (L U : Nat)
    (hp : IsPartition L U segs) :
    IsPartition L U (segs.map (fun (lo, hi, c) => (lo, hi, f c))) := by
  induction segs generalizing L with
  | nil => exact hp
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, c⟩
    rcases hp with ⟨hlo, hLhi, hhiU, htl⟩
    simp only [List.map_cons]
    rw [IsPartition]
    refine ⟨hlo, hLhi, hhiU, ?_⟩
    by_cases hU : hi = U
    · simp only [hU, ↓reduceIte] at htl ⊢
      rw [htl]; rfl
    · simp only [hU, ↓reduceIte] at htl ⊢
      exact ih (hi + 1) htl

private theorem lookupSeg_map_segs (f : γ₁ → γ₂) (segs : List (Seg γ₁)) (fb : γ₁) (x : Nat) :
    lookupSeg (segs.map (fun (lo, hi, c) => (lo, hi, f c))) (f fb) x =
      f (lookupSeg segs fb x) := by
  induction segs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, c⟩
    simp only [List.map_cons, lookupSeg]
    by_cases hcond : (decide (lo ≤ x) && decide (x ≤ hi)) = true
    · simp [hcond]
    · have hcondf : (decide (lo ≤ x) && decide (x ≤ hi)) = false := Bool.eq_false_iff.mpr hcond
      simp [hcondf, ih]

theorem mapFDD_wellFormed [DecidableEq β] (g : α → β) :
    ∀ (bounds : Bounds) (d : FDD α),
      WellFormed bounds d → WellFormed bounds (mapFDD g bounds d)
  | [], _, ⟨a, rfl⟩ => ⟨g a, rfl⟩
  | B :: bs, d, ⟨segs, hu, hp, hc⟩ => by
    simp only [mapFDD, hu]
    have hMapPart := map_segs_isPartition (mapFDD g bs) segs 0 B hp
    refine ⟨coalesceSegs fddEq _, unpackBranch_packBranch _,
            coalesceSegs_isPartition fddEq _ 0 B hMapPart, ?_⟩
    apply mem_coalesceSegs
    intro s hs
    simp only [List.mem_map] at hs
    rcases hs with ⟨⟨lo, hi, c⟩, hmem, rfl⟩
    exact mapFDD_wellFormed g bs c (hc (lo, hi, c) hmem)

theorem mapFDD_eval [DecidableEq β] (g : α → β) (fb1 : α) (fb2 : β) :
    ∀ (bounds : Bounds) (d : FDD α) (pkt : Packet),
      WellFormed bounds d → WithinBounds bounds pkt →
      evalFDD (mapFDD g bounds d) fb2 pkt = g (evalFDD d fb1 pkt)
  | [], _, [], ⟨_, rfl⟩, _ => rfl
  | [], _, _ :: _, _, hpkt => by cases hpkt
  | _ :: _, _, [], _, hpkt => by cases hpkt
  | B :: bs, d, x :: xs, ⟨segs, hu, hp, hc⟩, ⟨hxB, hxs⟩ => by
    simp only [mapFDD, hu, evalFDD, unpackBranch_packBranch]
    have hMapPart := map_segs_isPartition (mapFDD g bs) segs 0 B hp
    have hCoal :=
      lookupSeg_coalesceSegs
        (eqPay := fddEq)
        (evalPay := fun c => evalFDD c fb2 xs)
        (fun c1 c2 h => by
          simp only [fddEq, decide_eq_true_eq] at h
          rw [h])
        _ (.terminal fb2) 0 B x hMapPart (Nat.zero_le x) hxB
    rw [hCoal]
    have hFbIrrel :=
      lookupSeg_fallback_irrel hMapPart (.terminal fb2) (mapFDD g bs (.terminal fb1)) (Nat.zero_le x) hxB
    rw [hFbIrrel, lookupSeg_map_segs]
    obtain ⟨s, hsMem, hsEq⟩ := lookupSeg_mem hp (.terminal fb1) (Nat.zero_le x) hxB
    rw [← hsEq]
    exact mapFDD_eval g fb1 fb2 bs s.2.2 xs (hc s hsMem) hxs

/-! ### Policy Compilation & Theorem 1 (Exact Semantic Equivalence) -/

/-- Compile a priority list of rules into an `FDD (Option α)` capturing `firstMatch P`. -/
def compileFirstMatch [DecidableEq α] (bounds : Bounds) (P : Policy α) : FDD (Option α) :=
  P.foldl
    (fun acc (box, act) =>
      combineFDD Option.or bounds acc (boxFDD bounds box (some act) none))
    (constFDD bounds none)

/-- Complete FDD compilation of `(P, default)` into a reduced `FDD α`. -/
def compilePolicy [DecidableEq α] (bounds : Bounds) (P : Policy α) (default : α) : FDD α :=
  mapFDD (fun (m : Option α) => m.getD default) bounds (compileFirstMatch bounds P)

private theorem foldl_compile_wellFormed [DecidableEq α] (bounds : Bounds)
    (P : Policy α) (acc : FDD (Option α)) (hacc : WellFormed bounds acc) :
    WellFormed bounds
      (P.foldl
        (fun a (box, act) => combineFDD Option.or bounds a (boxFDD bounds box (some act) none))
        acc) := by
  induction P generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    rcases hd with ⟨box, act⟩
    simp only [List.foldl_cons]
    apply ih
    exact combineFDD_wellFormed Option.or bounds acc _ hacc
      (boxFDD_wellFormed bounds box (some act) none)

theorem compileFirstMatch_wellFormed [DecidableEq α] (bounds : Bounds) (P : Policy α) :
    WellFormed bounds (compileFirstMatch bounds P) :=
  foldl_compile_wellFormed bounds P (constFDD bounds none) (constFDD_wellFormed bounds none)

theorem compilePolicy_wellFormed [DecidableEq α] (bounds : Bounds) (P : Policy α) (default : α) :
    WellFormed bounds (compilePolicy bounds P default) :=
  mapFDD_wellFormed _ bounds _ (compileFirstMatch_wellFormed bounds P)

private theorem option_or_assoc (o1 o2 o3 : Option α) :
    (o1.or o2).or o3 = o1.or (o2.or o3) := by
  cases o1 <;> cases o2 <;> rfl

private theorem foldl_compile_eval [DecidableEq α] (bounds : Bounds)
    (P : Policy α) (hP : ValidPolicy bounds P)
    (acc : FDD (Option α)) (hacc : WellFormed bounds acc)
    {pkt : Packet} (hpkt : WithinBounds bounds pkt) :
    evalFDD
      (P.foldl
        (fun a (box, act) => combineFDD Option.or bounds a (boxFDD bounds box (some act) none))
        acc)
      none pkt =
      (evalFDD acc none pkt).or (firstMatch P pkt) := by
  induction P generalizing acc with
  | nil =>
    simp only [List.foldl_nil, firstMatch]
    cases evalFDD acc none pkt <;> rfl
  | cons hd tl ih =>
    rcases hd with ⟨box, act⟩
    have hboxLen : box.length = bounds.length := hP (box, act) (List.Mem.head _)
    have htlValid : ValidPolicy bounds tl := fun r hr => hP r (List.Mem.tail _ hr)
    let rFdd := boxFDD bounds box (some act) none
    have hrWf : WellFormed bounds rFdd := boxFDD_wellFormed bounds box (some act) none
    have hCombWf : WellFormed bounds (combineFDD Option.or bounds acc rFdd) :=
      combineFDD_wellFormed Option.or bounds acc rFdd hacc hrWf
    simp only [List.foldl_cons]
    rw [ih htlValid _ hCombWf]
    rw [combineFDD_eval Option.or none none none bounds acc rFdd pkt hacc hrWf hpkt]
    rw [boxFDD_eval bounds box (some act) none none hboxLen hpkt]
    rw [option_or_assoc]
    congr 1
    simp only [firstMatch]
    cases matchesBox box pkt <;> rfl

theorem compileFirstMatch_eval_eq [DecidableEq α] (bounds : Bounds) (P : Policy α)
    (hP : ValidPolicy bounds P) {pkt : Packet} (hpkt : WithinBounds bounds pkt) :
    evalFDD (compileFirstMatch bounds P) none pkt = firstMatch P pkt := by
  unfold compileFirstMatch
  rw [foldl_compile_eval bounds P hP (constFDD bounds none) (constFDD_wellFormed bounds none) hpkt]
  rw [constFDD_eval bounds none none hpkt]
  rfl

/-- **Theorem 1 (Exact Semantic Equivalence of Multi-Dimensional FDD Compilation):**
    For every dimension vector `bounds`, valid First-Match policy `P`, default action `default`,
    and packet `pkt` within `bounds`, evaluating the compiled, coalesced FDD returns the exact
    same forwarding/filtering verdict as `evalPolicy P default pkt`. -/
theorem compilePolicy_eval_eq [DecidableEq α] (bounds : Bounds) (P : Policy α) (default : α)
    (hP : ValidPolicy bounds P) {pkt : Packet} (hpkt : WithinBounds bounds pkt) :
    evalFDD (compilePolicy bounds P default) default pkt = evalPolicy P default pkt := by
  unfold compilePolicy evalPolicy
  rw [mapFDD_eval (fun (m : Option α) => m.getD default) none default bounds
        (compileFirstMatch bounds P) pkt (compileFirstMatch_wellFormed bounds P) hpkt]
  rw [compileFirstMatch_eval_eq bounds P hP hpkt]

/-! ### Witness Search (`findWhere`) Soundness & Completeness -/

/-- Find the lexicographically smallest valid packet `pkt` in `d` satisfying `pred (evalFDD d pkt)`. -/
def findWhere (pred : α → Bool) : Bounds → FDD α → Option (Packet × α)
  | [], .terminal a => if pred a then some ([], a) else none
  | _ :: bs, d =>
    match unpackBranch d with
    | some segs =>
      match findSeg (findWhere pred bs) segs with
      | some (x, (xs, a)) => some (x :: xs, a)
      | none => none
    | none => none
  | [], _ => none

theorem findWhere_some (pred : α → Bool) (fb : α) :
    ∀ (bounds : Bounds) (d : FDD α) (pkt : Packet) (a : α),
      WellFormed bounds d →
      findWhere pred bounds d = some (pkt, a) →
      WithinBounds bounds pkt ∧ evalFDD d fb pkt = a ∧ pred a = true
  | [], _, pkt, a, ⟨a0, rfl⟩, h => by
    simp only [findWhere] at h
    by_cases hp : pred a0 = true
    · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨trivial, rfl, hp⟩
    · have hpf : pred a0 = false := Bool.eq_false_iff.mpr hp
      simp [hpf] at h
  | B :: bs, d, pkt, a, ⟨segs, hu, hpart, hchildren⟩, h => by
    simp only [findWhere, hu] at h
    cases hfs : findSeg (findWhere pred bs) segs with
    | none =>
      rw [hfs] at h
      cases h
    | some pair =>
      rw [hfs] at h
      rcases pair with ⟨x, xs, a0⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨_, hxB, c, hlook, hfw⟩ := findSeg_some hpart (.terminal fb) hfs
      obtain ⟨s, hsMem, hsEq⟩ := lookupSeg_mem hpart (.terminal fb) (Nat.zero_le x) hxB
      have hcWf : WellFormed bs c := by
        rw [← hlook, ← hsEq]
        exact hchildren s hsMem
      obtain ⟨hxsB, hevalC, hpredA⟩ := findWhere_some pred fb bs c xs a0 hcWf hfw
      refine ⟨⟨hxB, hxsB⟩, ?_, hpredA⟩
      simp only [evalFDD, hu, hlook]
      exact hevalC

theorem findWhere_none (pred : α → Bool) (fb : α) :
    ∀ (bounds : Bounds) (d : FDD α),
      WellFormed bounds d →
      findWhere pred bounds d = none →
      ∀ pkt : Packet, WithinBounds bounds pkt → pred (evalFDD d fb pkt) = false
  | [], _, ⟨a0, rfl⟩, h, [], _ => by
    simp only [findWhere] at h
    by_cases hp : pred a0 = true
    · simp [hp] at h
    · simp only [evalFDD]
      exact Bool.eq_false_iff.mpr hp
  | [], _, _, _, _ :: _, hpkt => by cases hpkt
  | _ :: _, _, _, _, [], hpkt => by cases hpkt
  | B :: bs, d, ⟨segs, hu, hpart, hchildren⟩, h, x :: xs, ⟨hxB, hxs⟩ => by
    simp only [findWhere, hu] at h
    have hfsNone : findSeg (findWhere pred bs) segs = none := by
      cases hfs : findSeg (findWhere pred bs) segs with
      | none => rfl
      | some pair =>
        rcases pair with ⟨x0, xs0, a0⟩
        rw [hfs] at h
        cases h
    have hChildNone := findSeg_none hpart (.terminal fb) hfsNone (Nat.zero_le x) hxB
    obtain ⟨s, hsMem, hsEq⟩ := lookupSeg_mem hpart (.terminal fb) (Nat.zero_le x) hxB
    have hcWf : WellFormed bs (lookupSeg segs (.terminal fb) x) := by
      rw [← hsEq]
      exact hchildren s hsMem
    simp only [evalFDD, hu]
    exact findWhere_none pred fb bs _ hcWf hChildNone xs hxs

end VerifiedFDD
