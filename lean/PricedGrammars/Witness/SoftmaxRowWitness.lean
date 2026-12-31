/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.BranchingDivergenceWitness
public import PricedGrammars.Pricing.ShareSoftmax
import PricedGrammars.ChargedOperator.ChargedLfp

/-!
# Normalisation matters: two witnesses on the doubling skeleton

On the one-rule skeleton `A → ⟨A⟩⟨A⟩ | ε` (`BranchingDivergence.treeSkeleton`) at the unit charge:

* positive unnormalised shares (not normalised to the production count) can price supercritically:
  at the unnormalised shares `(2/5, 3)` (terminating production first) the from-zero solve
  is `2`, the priced rows are `(2/5, 3/5)`, and the spectral radius of their mean matrix exceeds
  one;
* the probability-normalised softmax row `σ(η)_p / n_R` at the zero logits is `(1/2, 1/2)`, whose
  mean matrix is the `1 × 1` matrix `1`: spectral radius exactly one (critical).

## Main results

* `SoftmaxRowWitness.chargedLfp_supercriticalShares` — the from-zero solve at
  `(2/5, 3)` is `2`.
* `SoftmaxRowWitness.chart_supercriticalShares` — the priced rows are `(2/5, 3/5)`.
* `SoftmaxRowWitness.one_lt_spectralRadius_supercriticalShares` — the priced rows are
  supercritical: the spectral radius of their mean matrix exceeds one.
* `SoftmaxRowWitness.softmaxRow_critical` — the normalised softmax row at zero logits is
  `(1/2, 1/2)` with spectral radius one.
* `SoftmaxRowWitness.softmaxRow_witnesses` — both witnesses together.

## Modeling decisions

* **Witnesses.** The probability row `σ(η)_p / n_R` is formed only here, as the witness
  that normalising the softmax to probabilities rather than to shares reaches the critical
  boundary; nothing prices with it.
* **Spectral radii** of `1 × 1` matrices are read through `Matrix.realRadius` and the finiteness of
  the spectral radius of a matrix.

## Scope

* Two explicit numerical facts on one skeleton; no general statement.
* This module is a witness: a hand-built skeleton showing that subcriticality of the priced rows
  fails without share normalisation (the unnormalised shares `(2/5, 3)` price supercritically), and
  that normalising the softmax to probabilities instead of shares reaches criticality; nothing here
  is a result about every admissible grammar.

## Tags

witness
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace SoftmaxRowWitness

open Skeleton BranchingDivergence

/-- **The supercritical unnormalised shares** `(2/5, 3)` on the doubling skeleton: positive, not
share-normalised (they sum to `17/5`, not `2`). -/
noncomputable def supercriticalShares : treeSkeleton.ProdFun :=
  fun _ p => cond (show Bool from p) 3 (2 / 5)

/-- The supercritical unnormalised shares are positive. -/
theorem supercriticalShares_pos : treeSkeleton.IsUnnormalizedShares supercriticalShares := by
  intro R p
  cases p <;> simp [supercriticalShares]

/-- **The from-zero solve at the unit charge and the supercritical unnormalised shares is `2`.** -/
theorem chargedLfp_supercriticalShares :
    treeSkeleton.chargedLfp treeSkeleton.unitCharge supercriticalShares () = 2 := by
  have hfix :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp (G :=
          treeSkeleton)
    (γ := treeSkeleton.unitCharge) (fun _ _ => one_pos) supercriticalShares_pos
    treeSkeleton_productive
  set Γ := treeSkeleton.chargedLfp treeSkeleton.unitCharge supercriticalShares
      () with hΓdef
  have hΓ : 0 ≤ Γ := hfix.1 ()
  have h := hfix.2 ()
  change ((treeSkeleton.n () : ℝ) /
    ∑ p : Bool, supercriticalShares () p *
      (treeSkeleton.prodCharge treeSkeleton.unitCharge (fun _ => Γ) (R := ()) p)⁻¹) = Γ at h
  rw [treeSkeleton_n, Fintype.sum_bool] at h
  simp only [prodCharge_eq, supercriticalShares, if_true, Bool.false_eq_true, if_false, cond_true,
    cond_false, inv_one, mul_one, Nat.cast_ofNat] at h
  have hpos : (0 : ℝ) < 1 + 2 * Γ := by linarith
  have hD : (0 : ℝ) < 3 * (1 + 2 * Γ)⁻¹ + 2 / 5 := by positivity
  rw [div_eq_iff hD.ne'] at h
  field_simp at h
  have hfac : (Γ - 2) * (4 * Γ + 5) = 0 := by nlinarith [h]
  rcases mul_eq_zero.1 hfac with h1 | h1
  · linarith
  · linarith

/-- The priced rows at the unit charge and the supercritical unnormalised shares: `2/5` at the
terminating production, `3/5` at the branching one. -/
theorem chart_supercriticalShares (p : Bool) :
    treeSkeleton.chart treeSkeleton.unitCharge supercriticalShares () p =
      if p then 3 / 5 else 2 / 5 := by
  change supercriticalShares () p * treeSkeleton.chargedLfp treeSkeleton.unitCharge
      supercriticalShares () / ((treeSkeleton.n () : ℝ) *
      treeSkeleton.prodCharge treeSkeleton.unitCharge
        (fun _ => treeSkeleton.chargedLfp treeSkeleton.unitCharge supercriticalShares ())
        (R := ()) p) = _
  rw [prodCharge_eq, chargedLfp_supercriticalShares, treeSkeleton_n]
  cases p <;> norm_num [supercriticalShares]

/-- **Unnormalised shares can price supercritically.** At the unit charge and the unnormalised
shares `(2/5, 3)` the mean matrix of the priced rows has spectral radius greater than one. -/
theorem one_lt_spectralRadius_supercriticalShares :
    1 < spectralRadius ℂ ((treeSkeleton.meanMatrix
      (treeSkeleton.chart treeSkeleton.unitCharge supercriticalShares)).map Complex.ofReal) := by
  have hA : treeSkeleton.meanMatrix
      (treeSkeleton.chart treeSkeleton.unitCharge supercriticalShares) () () = 6 / 5 := by
    change ∑ p : Bool, treeSkeleton.chart treeSkeleton.unitCharge supercriticalShares () p *
      (treeSkeleton.mult () p () : ℝ) = 6 / 5
    rw [Fintype.sum_bool, chart_supercriticalShares,
      chart_supercriticalShares, treeSkeleton_mult, treeSkeleton_mult]
    norm_num
  rw [Matrix.spectralRadius_unit (by rw [hA]; norm_num), hA]
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- **The normalised softmax row reaches the critical boundary.** At the zero logits the
probability row `σ(η)_p / n_R` is `(1/2, 1/2)` and its mean matrix has spectral radius one. -/
theorem softmaxRow_critical :
    (∀ R (p : treeSkeleton.Production R), treeSkeleton.softmaxShare 0 R p / treeSkeleton.n R = 1
        / 2) ∧
      spectralRadius ℂ ((treeSkeleton.meanMatrix
        (fun R p => treeSkeleton.softmaxShare 0 R p / treeSkeleton.n R)).map Complex.ofReal) =
        1 := by
  have hrow : ∀ R (p : treeSkeleton.Production R),
      treeSkeleton.softmaxShare 0 R p / treeSkeleton.n R = 1 / 2 := by
    intro R p
    cases R
    change (treeSkeleton.n () : ℝ) * (Real.exp 0 / ∑ q : Bool, Real.exp 0) /
      treeSkeleton.n () = 1 / 2
    rw [treeSkeleton_n, Fintype.sum_bool]
    norm_num
  refine ⟨hrow, ?_⟩
  have hA : treeSkeleton.meanMatrix
      (fun R p => treeSkeleton.softmaxShare 0 R p / treeSkeleton.n R) () () = 1 := by
    rw [meanMatrix_apply]
    simp only [hrow]
    change ∑ p : Bool, 1 / 2 * (treeSkeleton.mult () p () : ℝ) = 1
    rw [Fintype.sum_bool, treeSkeleton_mult, treeSkeleton_mult]
    norm_num
  rw [Matrix.spectralRadius_unit (by rw [hA]; norm_num), hA, ENNReal.ofReal_one]

/-- **Both witnesses.** Positive unnormalised shares can price supercritically at the unit
charge, and the probability-normalised softmax row reaches the critical rows `(1/2, 1/2)`. -/
theorem softmaxRow_witnesses :
    (∃ m : treeSkeleton.ProdFun, treeSkeleton.IsUnnormalizedShares m ∧
      1 < spectralRadius ℂ ((treeSkeleton.meanMatrix
        (treeSkeleton.chart treeSkeleton.unitCharge m)).map Complex.ofReal)) ∧
    (∃ η : treeSkeleton.ProdFun,
      (∀ R (p : treeSkeleton.Production R), treeSkeleton.softmaxShare η R p / treeSkeleton.n R = 1
          / 2) ∧
      spectralRadius ℂ ((treeSkeleton.meanMatrix
        (fun R p => treeSkeleton.softmaxShare η R p / treeSkeleton.n R)).map Complex.ofReal) =
        1) :=
  ⟨⟨supercriticalShares, supercriticalShares_pos, one_lt_spectralRadius_supercriticalShares⟩,
    ⟨0, softmaxRow_critical⟩⟩

end SoftmaxRowWitness

end PricedGrammars
