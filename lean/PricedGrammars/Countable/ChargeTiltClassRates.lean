/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.FiniteIndex
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.RClassification
import PricedGrammars.Countable.ChargeTiltClasses
import PricedGrammars.Countable.ComponentFirstReturnFinishing
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FiniteRuleFinishing
import PricedGrammars.Countable.InexactnessResidual
import PricedGrammars.Countable.PhaseCells

/-!
# The classes of the charge-tilted reading at bounded charges and at finitely many rules

The classes `FC`, `IC`, `SV` of a rule (`CountableSkeleton.IsFiniteChargeFinishing`,
`CountableSkeleton.IsInfiniteChargeFinishing`, `CountableSkeleton.IsSurviving`) read the
finishing probability `q(R)` and the expected charge from `R`. Here:
* at charges in `[γ_min, γ_max]` (a charge floor and a ceiling) the expected charge and the
  expected size are finite together, so `IC` at `R` is `q(R) = 1` with infinite expected size and
  `FC` is `q(R) = 1` with finite expected size: the classes do not depend on the charge among such
  charges;
* with finitely many rules, finite means and a rule `s` reaching every rule, on a productive
  skeleton at a strictly positive law and at such charges, `IC` at `s` is exactly `ρ(M_Q) = 1`, the
  spectral radius of the mean matrix; at an irreducible mean matrix this holds at every rule;
* in cell 4 (global rate one at every rule, not finishing), at a strictly positive law with an
  irreducible mean matrix, every rule is `SV`.

## Main results

* `PricedGrammars.CountableSkeleton.isInfiniteChargeFinishing_iff_expectedSize_eq_top` — a law,
  a charge with a floor and a ceiling: `IC` at `R` iff `q(R) = 1` and the expected size from `R`
  is infinite.
* `PricedGrammars.CountableSkeleton.isFiniteChargeFinishing_iff_expectedSize_ne_top` — the same
  hypotheses: `FC` at `R` iff `q(R) = 1` and the expected size from `R` is finite.
* `PricedGrammars.CountableSkeleton.isInfiniteChargeFinishing_iff_of_isBoundedCharge` — two
  charges, each with a floor and a ceiling, have the same `IC` rules.
* `PricedGrammars.CountableSkeleton.isInfiniteChargeFinishing_iff_realRadius_eq_one` —
  finitely many rules, finite means, `G` productive, `Q` strictly positive, charges with a floor
  and a ceiling, and a rule `s` reaching every rule: `IC` at `s` iff `ρ(M_Q) = 1`.
* `CountableSkeleton.isInfiniteChargeFinishing_iff_realRadius_eq_one_of_isIrreducible` —
  the same with an irreducible mean matrix, at every rule.
* `PricedGrammars.CountableSkeleton.isSurviving_of_isCell4` — cell 4, `Q` strictly positive,
  irreducible mean matrix: every rule is `SV`.

## Modeling decisions

* `ρ(M_Q)` is `Matrix.realRadius` of `NonnegKernel.toMatrix` of the mean matrix, read where every
  mean is finite; with finitely many rules and finitely many productions per rule every mean is
  finite, and the statements also hold with countably many productions per rule.
* "Bounded charges" is read as charges in `[γ_min, γ_max]` with `γ_min > 0`:
  `CountableSkeleton.HasChargeFloor` and `CountableSkeleton.IsBoundedCharge`.
* "A finite skeleton with the start reaching every rule" is read as a countable skeleton with
  finitely many rules and a rule `s` from which every rule is reachable (`CountableSkeleton.Reach`).

## Scope

* At a rule that does not reach every rule, `IC` is not read here through the spectral radius of
  the part of the mean matrix it reaches; only the reaching rule and the irreducible case are
  stated.
* The floor is used for `size = ∞ ⇒ charge = ∞` and the ceiling for the converse; neither is
  shown necessary here.

## Tags

charge tilt, finishing, critical, spectral radius, expected size, cells
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Bounded charges: the classes read the expected size -/

/-- **`IC` at bounded charges**: for a law and charges with a floor and a ceiling, a rule is `IC`
iff the law finishes from it with infinite expected size. -/
theorem isInfiniteChargeFinishing_iff_expectedSize_eq_top (Q : G.ProperLaw)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ)
    (R : V) :
    G.IsInfiniteChargeFinishing γ Q.rows R ↔
      G.extinctionVector Q.rows R = 1 ∧ G.expectedSize Q.rows R = ⊤ := by
  obtain ⟨c, hc0, hc⟩ := hfl
  obtain ⟨C, hC⟩ := hb
  have hlo := mul_expectedSize_le_expectedCharge Q hc R
  have hhi := expectedCharge_le_mul_expectedSize Q hC R
  refine and_congr_right fun hq => ?_
  rw [tsum_derivMass_mul_accumulatedCharge_eq γ Q hq]
  constructor
  · intro hD
    by_contra hs
    rw [hD, top_le_iff] at hhi
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hs hhi
  · intro hs
    rw [hs, ENNReal.mul_top (by exact_mod_cast hc0.ne')] at hlo
    exact top_le_iff.1 hlo

/-- **`FC` at bounded charges**: for a law and charges with a floor and a ceiling, a rule is `FC`
iff the law finishes from it with finite expected size. -/
theorem isFiniteChargeFinishing_iff_expectedSize_ne_top (Q : G.ProperLaw)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ)
    (R : V) :
    G.IsFiniteChargeFinishing γ Q.rows R ↔
      G.extinctionVector Q.rows R = 1 ∧ G.expectedSize Q.rows R ≠ ⊤ := by
  have h := isInfiniteChargeFinishing_iff_expectedSize_eq_top Q hfl hb R
  unfold IsInfiniteChargeFinishing at h
  unfold IsFiniteChargeFinishing
  refine and_congr_right fun hq => ?_
  simp only [hq, true_and] at h
  exact not_congr h

/-- **`IC` does not depend on the charge among bounded charges**: two charges, each with a floor and
a ceiling, have the same `IC` rules under a law. -/
theorem isInfiniteChargeFinishing_iff_of_isBoundedCharge (Q : G.ProperLaw)
    {γ γ' : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ)
    (hfl' : G.HasChargeFloor γ') (hb' : G.IsBoundedCharge γ') (R : V) :
    G.IsInfiniteChargeFinishing γ Q.rows R ↔ G.IsInfiniteChargeFinishing γ' Q.rows R := by
  rw [isInfiniteChargeFinishing_iff_expectedSize_eq_top Q hfl hb,
    isInfiniteChargeFinishing_iff_expectedSize_eq_top Q hfl' hb']

/-! ### Finitely many rules: `IC` is spectral radius one -/

/-- The tree-law visitation of a row function is at most the expected size from the rule it starts
at. -/
theorem treeLawVisitation_le_expectedSize (Q : ∀ R, G.Production R → ℝ≥0∞) (R S : V) :
    (G.meanMatrix Q).green R S ≤ G.expectedSize Q R := by
  rw [NonnegKernel.green_apply, expectedSize_apply]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [NonnegKernel.smul_apply]
  calc (G.meanMatrix Q ^ n) R S = (G.meanMatrix Q ^ n) R S * (1 : V → ℝ≥0∞) S := by simp
    _ ≤ _ := ENNReal.le_tsum (f := fun T => (G.meanMatrix Q ^ n) R T * (1 : V → ℝ≥0∞) T) S

/-- The expected size from a rule is the sum of the tree-law visitation from it. -/
theorem expectedSize_eq_tsum_treeLawVisitation (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.expectedSize Q R = ∑' S, (G.meanMatrix Q).green R S := by
  rw [expectedSize_apply]
  simp_rw [NonnegKernel.smul_apply, NonnegKernel.green_apply, Pi.one_apply, mul_one]
  exact ENNReal.tsum_comm

/-- **Finite expected size from a rule reaching every rule is spectral radius below one**: with
finitely many rules and finite means, for a strictly positive law and a rule `s` from which every
rule is reachable. -/
theorem expectedSize_ne_top_iff_realRadius_lt_one [Fintype V] [DecidableEq V] {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (hfin : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) {s : V}
    (hs : ∀ R, G.Reach s R) :
    G.expectedSize Q.rows s ≠ ⊤ ↔ (G.meanMatrix Q.rows).toMatrix.realRadius < 1 := by
  rw [NonnegKernel.realRadius_toMatrix_lt_one_iff hfin]
  constructor
  · intro h i j
    obtain ⟨a, ha⟩ : ∃ a, (G.meanMatrix Q.rows ^ a) s i ≠ 0 := by
      have h0 := (treeLawVisitation_ne_zero_iff_reach hpos s i).2 (hs i)
      rw [NonnegKernel.green_apply] at h0
      by_contra hne
      push Not at hne
      exact h0 (by simp [hne])
    have hle := NonnegKernel.pow_apply_mul_green_mul_pow_apply_le (G.meanMatrix Q.rows) a 0 s i j j
    rw [pow_zero, NonnegKernel.one_apply, if_pos rfl, mul_one] at hle
    intro hij
    rw [hij, ENNReal.mul_top ha, top_le_iff] at hle
    exact h (top_le_iff.1 (hle ▸ treeLawVisitation_le_expectedSize Q.rows s j))
  · intro h
    rw [expectedSize_eq_tsum_treeLawVisitation, tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun j _ => h s j

/-- **`IC` is spectral radius one at a rule reaching every rule**: with finitely many rules and
finite means, on a productive skeleton, for a strictly positive law and charges with a floor and a
ceiling, a rule `s` from which every rule is reachable is `IC` iff `ρ(M_Q) = 1`. -/
theorem isInfiniteChargeFinishing_iff_realRadius_eq_one [Fintype V] [DecidableEq V]
    (hG : G.Productive) {Q : G.ProperLaw} (hpos : IsPositiveLaw Q)
    (hfin : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ) {s : V} (hs : ∀ R, G.Reach s R) :
    G.IsInfiniteChargeFinishing γ Q.rows s ↔ (G.meanMatrix Q.rows).toMatrix.realRadius = 1 := by
  have hq : G.extinctionVector Q.rows s = 1 ↔ (G.meanMatrix Q.rows).toMatrix.realRadius ≤ 1 := by
    have hM : ∀ a b, G.meanMatrix Q.rows a b ≠ ⊤ →
        G.meanMatrix Q.rows a b = ENNReal.ofReal ((G.meanMatrix Q.rows).toMatrix a b) :=
      fun a b h => by rw [NonnegKernel.toMatrix_apply, ENNReal.ofReal_toReal h]
    rw [← (NonnegKernel.forall_convergenceNorm_le_one_iff (NonnegKernel.toMatrix_nonneg _) hM
      fun a b h => absurd h (hfin a b)).trans (and_iff_right fun a b h => absurd h (hfin a b))]
    change _ ↔ ∀ i, G.localRate Q.rows i ≤ 1
    rw [← isFinishing_iff_forall_localRate_le_one hG hpos]
    refine ⟨fun h => funext fun R => extinctionVector_eq_one_of_reach hpos (hs R) h,
      fun h => congrFun h s⟩
  have hsz : G.expectedSize Q.rows s = ⊤ ↔ 1 ≤ (G.meanMatrix Q.rows).toMatrix.realRadius := by
    rw [← not_lt, ← expectedSize_ne_top_iff_realRadius_lt_one hpos hfin hs, not_not]
  rw [isInfiniteChargeFinishing_iff_expectedSize_eq_top Q hfl hb, hq, hsz]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- **`IC` is spectral radius one at an irreducible law**: with finitely many rules and finite
means, on a productive skeleton, for a strictly positive law with irreducible mean matrix and
charges with a floor and a ceiling, every rule is `IC` iff `ρ(M_Q) = 1`. -/
theorem isInfiniteChargeFinishing_iff_realRadius_eq_one_of_isIrreducible [Fintype V]
    [DecidableEq V] (hG : G.Productive) {Q : G.ProperLaw} (hpos : IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (hfin : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ)
    (R : V) :
    G.IsInfiniteChargeFinishing γ Q.rows R ↔ (G.meanMatrix Q.rows).toMatrix.realRadius = 1 :=
  isInfiniteChargeFinishing_iff_realRadius_eq_one hG hpos hfin hfl hb fun S =>
    let ⟨_, hn⟩ := hirr.exists_pow_apply_ne_zero R S
    reach_of_meanMatrix_pow_ne_zero _ hn

/-! ### Cell 4 reads `SV` at every rule -/

/-- **Cell 4 reads `SV` at every rule**: for a strictly positive law with irreducible mean matrix
in cell 4, the derivation from every rule survives with positive probability. -/
theorem isSurviving_of_isCell4 {Q : G.ProperLaw} (hpos : IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (h : G.IsCell4 Q.rows) (R : V) :
    G.IsSurviving Q.rows R :=
  lt_of_le_of_ne (extinctionVector_le_one Q R) fun hR =>
    h.2 ((isFinishing_iff_extinctionVector_eq_one hpos hirr R).2 hR)

end CountableSkeleton

end PricedGrammars

end
