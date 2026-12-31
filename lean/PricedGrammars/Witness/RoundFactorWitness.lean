/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.ForcedStayRounds

/-!
# A witness: a forced-stay factor of one with a round factor below one

On `A → a⟨B⟩ | b⟨B⟩ | x`, `B → c⟨A⟩ | y` both rules are exit rules of the one cyclic component. The
only stay of `B` leads straight to `A`, so the segment at `B` has mass one and the forced-stay
factor is one: a bound per forced stay says nothing. Every round has two segments, one of them at
`A`, whose two stays share the mass of a forced stay, so the round factor is below one and the
heaviest mass still falls per round.

## Main definitions

* `RoundFactorWitness.skeleton` — the two-rule skeleton above.

## Main results

* `RoundFactorWitness.forcedStayFactor_eq_one_and_roundFactor_lt_one` — at every proper, strictly
  positive law and every price `c ∈ [0, 1)` of a side reference, the forced-stay factor of `{A, B}`
  is `1` and its round factor is below `1`.

## Modeling decisions

* The rules are `Fin 2` with `A = 0`, `B = 1`; the stays come first and the exit last at each rule;
  terminals are not modelled.
* A segment at an exit rule whose continuation is an exit rule has the trivial walk
  (`Laps.ExitRuleWalk.arrive`); there is no exit-free rule here, so every walk is trivial.

## Scope

One concrete skeleton, a labelled witness. The value of the round factor is not computed.

## Tags

round, exit rule, segment, forced-stay factor, round factor, witness
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace RoundFactorWitness

open Skeleton Condensation Laps

/-- The skeleton `A → a⟨B⟩ | b⟨B⟩ | x`, `B → c⟨A⟩ | y`: rule `0` is `A` (productions `0`, `1` the
stays, `2` the exit), rule `1` is `B` (production `0` the stay, `1` the exit). -/
abbrev skeleton : Skeleton (Fin 2) where
  Production R := Fin (if R = 0 then 3 else 2)
  eFin _ := inferInstance
  nonempty R := ⟨⟨0, by split_ifs <;> omega⟩⟩
  mult R p S := if S ≠ R ∧ p.val + 1 < (if R = 0 then 3 else 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The two rules of `RoundFactorWitness.skeleton` form one component. -/
theorem component_eq (R : Fin 2) : component skeleton R = Finset.univ := by
  have h01 : Refs skeleton 0 1 := ⟨(0 : Fin 3), by decide⟩
  have h10 : Refs skeleton 1 0 := ⟨(0 : Fin 2), by decide⟩
  ext S
  simp only [mem_component_iff, Finset.mem_univ, iff_true]
  by_cases h : S = R
  · exact Or.inl h
  · refine Or.inr ?_
    have hc : (R = 0 ∧ S = 1) ∨ (R = 1 ∧ S = 0) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.single h01, .single h10⟩
    · exact ⟨.single h10, .single h01⟩

/-- `RoundFactorWitness.skeleton` has one cyclic component, the two rules. -/
theorem cycComponents_eq : cycComponents skeleton = {Finset.univ} := by
  ext C
  rw [mem_cycComponents, Finset.mem_singleton]
  constructor
  · rintro ⟨R, -, rfl⟩
    exact component_eq R
  · rintro rfl
    refine ⟨0, fun h => ?_, component_eq 0⟩
    have := h.1
    rw [component_eq] at this
    exact absurd this (by decide)

/-- A production is a stay exactly when it is not the last of its rule. Here the grammar is
`RoundFactorWitness.skeleton`. -/
theorem isStay_iff (R : Fin 2) (p : skeleton.Production R) :
    IsStay skeleton R p ↔ p.val + 1 < if R = 0 then 3 else 2 := by
  rw [IsStay, component_eq]
  constructor
  · rintro ⟨S, -, hS⟩
    by_contra h
    exact hS (if_neg fun h' => h h'.2)
  · intro h
    exact ⟨1 - R, Finset.mem_univ _, by
      change (if _ then 1 else 0) ≠ 0
      rw [if_pos ⟨by omega, h⟩]
      exact one_ne_zero⟩

/-- Both rules are exit rules. Here the grammar is `RoundFactorWitness.skeleton`. -/
theorem isCyclicExitRule (R : Fin 2) : IsCyclicExitRule skeleton R := by
  refine ⟨fun h => ?_, ⟨(if R = 0 then 3 else 2) - 1, by split_ifs <;> omega⟩, fun h => ?_⟩
  · have h1 : (Finset.univ : Finset (Fin 2)) = {R} := by rw [← component_eq R]; exact h.1
    have h2 : 1 - R ∈ ({R} : Finset (Fin 2)) := h1 ▸ Finset.mem_univ _
    rw [Finset.mem_singleton] at h2
    omega
  · rw [isStay_iff] at h
    revert h
    simp only
    split_ifs <;> omega

open scoped Classical in
/-- The component has two exit rules. Here the grammar is `RoundFactorWitness.skeleton`. -/
theorem exitRuleCount_eq : exitRuleCount skeleton Finset.univ = 2 := by
  rw [exitRuleCount, Finset.filter_true_of_mem fun R _ => isCyclicExitRule R]
  rfl

/-- The arrival of a segment of the component is not its exit rule, so it is the other rule. Here
the grammar is `RoundFactorWitness.skeleton`. -/
theorem arrival_ne (s : Segment skeleton Finset.univ) : s.arrival ≠ s.exitRule := by
  obtain ⟨R, hR, hg, p, T, hT, w⟩ := s
  have hTR : T ≠ R := by
    rintro rfl
    exact hT (if_neg fun h => h.1 rfl)
  cases w with
  | arrive _ _ => exact hTR
  | step _ hf _ _ _ => exact absurd (isCyclicExitRule T).2 hf.2

open scoped Classical in
/-- A segment at `A` is lossy: the other stay of `A` has positive mass. Here the grammar is
`RoundFactorWitness.skeleton` and `P` is strictly positive. -/
theorem isLossy_of_exitRule_eq_zero {P : skeleton.ProdFun} (hPpos : skeleton.IsPositiveLaw P)
    (s : Segment skeleton Finset.univ) (hs : s.exitRule = 0) : s.IsLossy P := by
  obtain ⟨R, hR, hg, p, T, hT, w⟩ := s
  change R = 0 at hs
  subst hs
  refine Or.inl ?_
  change stayRow skeleton P 0 p < 1
  have hp : IsStay skeleton 0 p := ⟨T, by rw [component_eq]; exact Finset.mem_univ _, hT⟩
  have hf : (Finset.univ.filter fun q => IsStay skeleton 0 q) =
      ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)) := by
    ext q
    rw [Finset.mem_filter, isStay_iff]
    revert q
    decide
  have h0 := hPpos 0 (0 : Fin 3)
  have h1 := hPpos 0 (1 : Fin 3)
  have hsum : ∑ q ∈ (Finset.univ.filter fun q => IsStay skeleton 0 q), P 0 q =
      P 0 (0 : Fin 3) + P 0 (1 : Fin 3) := by
    rw [hf]
    exact Finset.sum_pair (by decide)
  rw [stayRow, keepRow, if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩), hsum,
    if_neg (by positivity), div_lt_one (by positivity)]
  have hp' : p = (0 : Fin 3) ∨ p = (1 : Fin 3) := by
    have := (isStay_iff 0 p).1 hp
    have h3 : p.val + 1 < 3 := by simpa using this
    rcases (by omega : p.val = 0 ∨ p.val = 1) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hp' with rfl | rfl <;> linarith

/-- The segment at `B`: its one stay, which leads straight to the exit rule `A`. Here the grammar is
`RoundFactorWitness.skeleton`. -/
def segmentB : Segment skeleton Finset.univ where
  exitRule := 1
  exitRule_mem := Finset.mem_univ _
  isCyclicExitRule := isCyclicExitRule 1
  stay := (0 : Fin 2)
  child := 0
  mult_ne_zero := by decide
  walk := .arrive (Finset.mem_univ _) (isCyclicExitRule 0)

open scoped Classical in
/-- The segment at `B` is not lossy. Here the grammar is `RoundFactorWitness.skeleton` and `P` is
strictly positive. -/
theorem not_isLossy_segmentB {P : skeleton.ProdFun} (hPpos : skeleton.IsPositiveLaw P) :
    ¬ segmentB.IsLossy P := by
  have hf : (Finset.univ.filter fun q => IsStay skeleton 1 q) =
      ({(0 : Fin 2)} : Finset (Fin 2)) := by
    ext q
    rw [Finset.mem_filter, isStay_iff]
    revert q
    decide
  have h0 := hPpos 1 (0 : Fin 2)
  have hsum : ∑ q ∈ (Finset.univ.filter fun q => IsStay skeleton 1 q), P 1 q =
      P 1 (0 : Fin 2) := by
    rw [hf]
    exact Finset.sum_singleton _ _
  rintro (h | h | h)
  · change stayRow skeleton P 1 (0 : Fin 2) < 1 at h
    have hmem : (0 : Fin 2) ∈ (Finset.univ.filter fun q => IsStay skeleton 1 q) := by
      rw [hf]
      exact Finset.mem_singleton_self _
    rw [stayRow, keepRow, if_pos hmem, hsum, if_neg h0.ne', div_self h0.ne'] at h
    exact lt_irrefl _ h
  · exact absurd h (by decide)
  · exact h

/-- **The forced-stay factor is one and the round factor is below one** on
`RoundFactorWitness.skeleton`, that is `A → a⟨B⟩ | b⟨B⟩ | x`, `B → c⟨A⟩ | y`, at every proper,
strictly positive law `P` and every price `c ∈ [0, 1)` of a side reference. -/
theorem forcedStayFactor_eq_one_and_roundFactor_lt_one (P : skeleton.ProdFun)
    (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P) (c : ℝ) (hc0 : 0 ≤ c)
    (hc1 : c < 1) :
    forcedStayFactor skeleton Finset.univ P c = 1 ∧ roundFactor skeleton Finset.univ P c < 1 := by
  constructor
  · refine le_antisymm (forcedStayFactor_le_one hPp hc0 hc1.le) (not_lt.1 fun h => ?_)
    exact not_isLossy_segmentB hPpos ((forcedStayFactor_lt_one_iff hPp hc0 hc1).1 h segmentB)
  · rw [roundFactor_lt_one_iff hPp hc0 hc1]
    intro r
    have h2 := exitRuleCount_eq
    by_cases h0 : (r.segs ⟨0, by omega⟩).exitRule = 0
    · exact ⟨_, isLossy_of_exitRule_eq_zero hPpos _ h0⟩
    · refine ⟨⟨1, by omega⟩, isLossy_of_exitRule_eq_zero hPpos _ ?_⟩
      have hch : (r.segs ⟨1, by omega⟩).exitRule = (r.segs ⟨0, by omega⟩).arrival :=
        r.chain 0 (by omega)
      have hne := arrival_ne (r.segs ⟨0, by omega⟩)
      rw [hch]
      omega

end RoundFactorWitness

end PricedGrammars
