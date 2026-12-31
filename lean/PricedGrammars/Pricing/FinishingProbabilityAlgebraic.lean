/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.Solver.ExpectedChargeCertificates
import Mathlib.FieldTheory.AlgebraicClosure
import PricedGrammars.ChargedOperator.ComponentLocality
import PricedGrammars.Classical.FieldTheory.JacobianAlgebraic
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.Estimation.ConditionedLawSafe
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedSkeleton
import PricedGrammars.Pricing.ConditionedSubcritical
import PricedGrammars.Pricing.SubfieldChartReadOff

/-!
# Algebraic finishing probabilities at a strictly positive rational law on a productive skeleton

On a productive skeleton, at a proper law `Q` positive on every production whose
values are rational, the finishing probabilities `q_R` (the extinction vector) are real algebraic
numbers, at every spectral radius of the mean matrix and with no irreducibility. So are the rows
of the law conditioned to finish, and, where that law is subcritical, the share vector that the
chart reads off it at an algebraic positive charge.

## Main definitions

* `Skeleton.finishingPoly` — the polynomial `X_R − Σ_p Q(p|R)·Π_S X_S^{c_p(S)}` over `ℚ` whose
  common zero is the vector of finishing probabilities.

## Main results

* `Skeleton.spectralRadius_jacobian_finishing_lt_one` — the Jacobian of the finishing system at
  `q`, with the rows of the rules that finish almost surely set to zero, has spectral radius
  below one (a productive skeleton, a proper law positive on every production).
* `Skeleton.isAlgebraic_extinctionVector_of_rat` — the finishing probabilities of a proper,
  strictly positive, rational law on a productive skeleton are algebraic over `ℚ`.
* `Skeleton.isAlgebraic_extinctionDualRows_of_rat` — under the same hypotheses the rows of the
  law conditioned to finish are algebraic.
* `Skeleton.isAlgebraic_shares_of_conditioned` — under the same hypotheses, when the law
  conditioned to finish is subcritical, a share vector whose pricing at a positive algebraic
  charge is that law has algebraic entries.

## Modeling decisions

* The law `Q` is an input read on the skeleton; nothing here forms or edits a law. "Rational"
  is `∀ R p, ∃ r : ℚ, Q R p = r`; algebraic means `IsAlgebraic ℚ` in `ℝ`.
* The finishing probabilities are the shipped `Skeleton.extinctionVector`, the least fixed point
  of the generating map in `[0, 1]`.
* The polynomial system has one equation per rule: `finishingPoly` at a rule with `q_R < 1`, and
  `X_R − 1` at a rule with `q_R = 1`. Its Jacobian at `q` is one minus the Jacobian of the
  offspring system with the rows of the second kind set to zero; that matrix is similar (by the
  diagonal of `q`) to the mean matrix of the conditioned rows on the first kind of rule, which is
  subcritical on every component of the reference graph: a component where `q < 1` by
  `Skeleton.spectralRadius_blockOn_dualProb_lt_one`, a component where `q ≡ 1` because its rows
  are zero. The algebraicity then follows from `MvPolynomial.isAlgebraic_of_det_jacobian_ne_zero`.
* The read-off of a subcritical law with algebraic entries at an algebraic charge stays
  algebraic (`Skeleton.isAlgebraic_chartInv_of_isAlgebraic`): the expected charge solves a
  linear system with an invertible matrix over the field of real algebraic numbers.

## Scope

The hypotheses kept here are a productive skeleton and a law positive on every
production; a law with zero entries, or a rule that is not productive, is not treated in this
module. The share vector of the conditioned law is treated only where that law is subcritical
(hypothesis `hsub` of `Skeleton.isAlgebraic_shares_of_conditioned`); at a law whose conditioned
law has a critical component nothing about the read-off is claimed here. No bound on the degree
of the algebraic numbers is given.

## Tags

finishing probability, extinction vector, algebraic number, Jacobian criterion, conditioned law
-/

@[expose] public section

open Matrix MvPolynomial

namespace MvPolynomial

variable {σ : Type*}

/-- The partial derivative of a monomial `Π_T X_T^{e_T}`, evaluated at a real point. -/
theorem aeval_pderiv_prod_X_pow [Fintype σ] [DecidableEq σ] (e : σ → ℕ) (S : σ)
    (y : σ → ℝ) :
    aeval y (pderiv S (∏ T, (X T : MvPolynomial σ ℚ) ^ e T)) =
      (e S : ℝ) * (y S ^ (e S - 1) * ∏ T ∈ Finset.univ.erase S, y T ^ e T) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ S), Derivation.leibniz,
    pderiv_prod_X_pow_of_notMem e S _ (Finset.notMem_erase S _), Derivation.leibniz_pow,
    pderiv_X_self]
  simp [map_prod]
  ring

end MvPolynomial

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The finishing polynomial** at a rule: `X_R − Σ_p Q(p|R)·Π_S X_S^{c_p(S)}` over `ℚ`, for a
law given by its rational values `Qq`. The finishing probabilities are a common zero. -/
noncomputable def finishingPoly (G : Skeleton V) (Qq : ∀ R, G.Production R → ℚ) (R : V) :
    MvPolynomial V ℚ :=
  X R - ∑ p : G.Production R, C (Qq R p) * ∏ S, X S ^ G.mult R p S

/-- The partial derivatives of the finishing polynomial at a real point are the entries of one minus
the Jacobian of the offspring system there. Here the rows `Q` are nonnegative, with the rational
values `Qq`. -/
theorem aeval_pderiv_finishingPoly [DecidableEq V] {Q : G.ProdFun}
    {Qq : ∀ R, G.Production R → ℚ}
    (hQq : ∀ R p, Q R p = Qq R p) (hQ : ∀ R p, 0 ≤ Q R p) (y : V → ℝ) (R S : V) :
    aeval y (pderiv S (finishingPoly G Qq R)) =
      (1 - (G.offspringSystem Q hQ).jacobian y) R S := by
  simp only [finishingPoly, map_sub, pderiv_X, map_sum, pderiv_C_mul, map_mul, aeval_C,
    aeval_pderiv_prod_X_pow, Matrix.sub_apply, MonotonePolySystem.jacobian_apply,
    Matrix.one_apply, Pi.single_apply, eq_ratCast]
  congr 1
  · by_cases h : R = S <;> simp [h]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp [offspringSystem, hQq]

/-- The finishing probabilities are a common zero of the finishing polynomials. Here `Q` is a proper
law with the rational values `Qq`. -/
theorem aeval_finishingPoly {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {Qq : ∀ R, G.Production R → ℚ} (hQq : ∀ R p, Q R p = Qq R p) (R : V) :
    aeval (G.extinctionVector Q) (finishingPoly G Qq R) = 0 := by
  have h := extinctionVector_eq_sum hQ R
  simp only [finishingPoly, map_sub, aeval_X, map_sum, map_mul, aeval_C, map_prod, map_pow,
    eq_ratCast, ← hQq]
  rw [← h, sub_self]

/-- At a proper, strictly positive law, finishing almost surely is shared by every rule reachable
from a rule that finishes almost surely. -/
theorem extinctionVector_eq_one_of_condensationReach {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) {R S : V}
    (h : Condensation.ReachByStep G R S) (hR : G.extinctionVector Q R = 1) :
    G.extinctionVector Q S = 1 := by
  induction h with
  | single hab =>
    obtain ⟨p, hp⟩ := hab
    exact extinctionVector_eq_one_of_mult_ne_zero hQ hR (hpos _ p) hp
  | tail _ hbc ih =>
    obtain ⟨p, hp⟩ := hbc
    exact extinctionVector_eq_one_of_mult_ne_zero hQ ih (hpos _ p) hp

/-- At a proper, strictly positive law, on a component of the reference graph the finishing
probabilities are all one or all below one. -/
theorem extinctionVector_eq_one_iff_of_mem_component [DecidableEq V]
    {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) {T S : V}
    (hS : S ∈ Condensation.component G T) :
    G.extinctionVector Q S = 1 ↔ G.extinctionVector Q T = 1 := by
  rcases (Condensation.mem_component_iff G T S).1 hS with rfl | ⟨hTS, hST⟩
  · exact Iff.rfl
  · exact ⟨extinctionVector_eq_one_of_condensationReach hQ hpos hST,
      extinctionVector_eq_one_of_condensationReach hQ hpos hTS⟩

/-- **The masked Jacobian of the finishing system is subcritical.** On a productive skeleton,
at a proper law positive on every production, the Jacobian of the offspring
system at the finishing probabilities `q`, with the rows of the rules where `q_R = 1` set to
zero, has spectral radius below one. -/
theorem spectralRadius_jacobian_finishing_lt_one [DecidableEq V]
    (hG : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) :
    spectralRadius ℂ ((Matrix.of fun R S => if G.extinctionVector Q R < 1 then
      (G.offspringSystem Q hQ.1).jacobian (G.extinctionVector Q) R S else 0).map
        Complex.ofReal) < 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Subsingleton.elim (Matrix.map _ Complex.ofReal) 0, spectrum.spectralRadius_zero]
    exact zero_lt_one
  set q := G.extinctionVector Q with hqdef
  have hq0 : ∀ R, 0 < q R := extinctionVector_pos_of_productive hG hQ hpos
  have hq1 : ∀ R, q R ≤ 1 := fun R => (extinctionVector_mem_Icc hQ R).2
  set Qm : G.ProdFun := fun R p => if q R < 1 then G.extinctionDualRows Q R p else 0 with hQm
  have hQm0 : ∀ R p, 0 ≤ Qm R p := fun R p => by
    simp only [hQm]
    split_ifs
    · exact extinctionDualRows_nonneg hQ R p
    · exact le_rfl
  have hconj : (Matrix.of fun R S => if q R < 1 then
      (G.offspringSystem Q hQ.1).jacobian q R S else 0).diagConj q = G.meanMatrix Qm := by
    ext R S
    have h := congrFun (congrFun (meanMatrix_extinctionDualRows Q hQ.1) R) S
    rw [Matrix.diagConj_apply] at h
    rw [Matrix.diagConj_apply, Matrix.of_apply, meanMatrix_apply]
    by_cases hR : q R < 1
    · simp only [hQm, if_pos hR]
      rw [← h, meanMatrix_apply]
    · simp [hQm, hR]
  rw [← Matrix.spectralRadius_diagConj _ hq0, hconj]
  refine spectralRadius_meanMatrix_lt_one_of_forall_blockOn_component G hQm0 fun T => ?_
  by_cases hT : q T < 1
  · have hlt : ∀ S ∈ Condensation.component G T, q S < 1 := fun S hS =>
      lt_of_le_of_ne (hq1 S) fun h1 =>
        hT.ne ((extinctionVector_eq_one_iff_of_mem_component hQ hpos hS).1 h1)
    have hblock : (G.meanMatrix Qm).blockOn (Condensation.component G T : Set V) =
        (G.meanMatrix (DualWeights.dualProb Q q)).blockOn (Condensation.component G T : Set V) := by
      ext i j
      by_cases hi : i ∈ (Condensation.component G T : Set V)
      · by_cases hj : j ∈ (Condensation.component G T : Set V)
        · rw [blockOn_of_mem hi hj, blockOn_of_mem hi hj, meanMatrix_apply, meanMatrix_apply]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [hQm, if_pos (hlt i hi)]
          rfl
        · rw [blockOn_of_notMem_right hj, blockOn_of_notMem_right hj]
      · rw [blockOn_of_notMem_left hi, blockOn_of_notMem_left hi]
    rw [hblock]
    refine spectralRadius_blockOn_dualProb_lt_one hpos hq0 hq1 (fun R => (hQ.2 R).le)
      (extinctionVector_eq_sum hQ) (fun x hx0 _ hsup R => ?_) T hlt
    refine extinctionVector_le_of_generatingMap_le hQ.1 hx0 (fun U => ?_) R
    rw [generatingMap_apply _ _ _]
    exact hsup U
  · have hzero : (G.meanMatrix Qm).blockOn (Condensation.component G T : Set V) = 0 := by
      ext i j
      by_cases hi : i ∈ (Condensation.component G T : Set V)
      · have hi1 : ¬ q i < 1 := fun h => hT (lt_of_le_of_ne (hq1 T) fun hT1 =>
          h.ne ((extinctionVector_eq_one_iff_of_mem_component hQ hpos hi).2 hT1))
        by_cases hj : j ∈ (Condensation.component G T : Set V)
        · rw [blockOn_of_mem hi hj, meanMatrix_apply]
          simp [hQm, hi1]
        · rw [blockOn_of_notMem_right hj]; rfl
      · rw [blockOn_of_notMem_left hi]; rfl
    rw [hzero, Matrix.map_zero _ Complex.ofReal_zero, spectrum.spectralRadius_zero]
    exact zero_lt_one

/-- **The finishing probabilities of a rational law are algebraic.** On a productive skeleton,
at a proper law positive on every production whose values are rational, every
finishing probability is algebraic over `ℚ` — at every spectral radius of the mean matrix, with
no irreducibility. -/
theorem isAlgebraic_extinctionVector_of_rat (hG : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hQq : ∀ R p, ∃ r : ℚ, Q R p = r) (R : V) : IsAlgebraic ℚ (G.extinctionVector Q R) := by
  classical
  choose Qq hQq using hQq
  set q := G.extinctionVector Q with hqdef
  set J := (G.offspringSystem Q hQ.1).jacobian q with hJ
  set Jm : Matrix V V ℝ := Matrix.of fun R S => if q R < 1 then J R S else 0 with hJm
  have hrad : Jm.realRadius < 1 :=
    (realRadius_lt_one_iff Jm).2 (spectralRadius_jacobian_finishing_lt_one hG hQ hpos)
  refine MvPolynomial.isAlgebraic_of_det_jacobian_ne_zero q
    (fun R => if q R < 1 then finishingPoly G Qq R else X R - 1) (fun R' => ?_) ?_ R
  · by_cases h : q R' < 1
    · simp only [if_pos h]
      exact aeval_finishingPoly hQ hQq R'
    · simp only [if_neg h, map_sub, aeval_X, map_one]
      have h1 : q R' = 1 := le_antisymm (extinctionVector_mem_Icc hQ R').2 (not_lt.1 h)
      rw [h1, sub_self]
  · have : (Matrix.of fun i j => aeval q (pderiv j
        (if q i < 1 then finishingPoly G Qq i else X i - 1))) = 1 - Jm := by
      ext i j
      by_cases h : q i < 1
      · simp only [Matrix.of_apply, if_pos h, hJm, Matrix.sub_apply]
        rw [aeval_pderiv_finishingPoly hQq hQ.1 q i j, Matrix.sub_apply]
      · simp only [Matrix.of_apply, if_neg h, hJm, Matrix.sub_apply, map_sub, pderiv_X,
          Derivation.map_one_eq_zero, sub_zero, Matrix.one_apply, Pi.single_apply]
        by_cases hij : i = j <;> simp [hij]
    rw [this]
    exact (isUnit_det_one_sub_of_realRadius_lt_one hrad).ne_zero

/-- **The law conditioned to finish has algebraic rows.** On a productive skeleton, at a proper law
positive on every production whose values are rational, every row of the law conditioned to finish,
`Q(p|R)·Π_S q_S^{c_p(S)} / q_R` with `q` the finishing probabilities, is algebraic over `ℚ`. -/
theorem isAlgebraic_extinctionDualRows_of_rat (hG : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hQq : ∀ R p, ∃ r : ℚ, Q R p = r) (R : V) (p : G.Production R) :
    IsAlgebraic ℚ (G.extinctionDualRows Q R p) := by
  have hq : ∀ S, G.extinctionVector Q S ∈ (algebraicClosure ℚ ℝ).toSubfield := fun S =>
    mem_algebraicClosure_iff.2 (isAlgebraic_extinctionVector_of_rat hG hQ hpos hQq S)
  obtain ⟨r, hr⟩ := hQq R p
  rw [← mem_algebraicClosure_iff (F := ℚ), extinctionDualRows_apply]
  refine div_mem (mul_mem (hr ▸ ?_) (prod_mem fun S _ => pow_mem (hq S) _)) (hq R)
  exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap r)

/-- **The shares of the conditioned law are algebraic.** On a productive skeleton,
at a proper law positive on every production whose values are rational and whose law
conditioned to finish is subcritical, a share vector whose pricing at a positive charge with
algebraic entries is the law conditioned to finish has algebraic entries. -/
theorem isAlgebraic_shares_of_conditioned [DecidableEq V] (hG : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hQq : ∀ R p, ∃ r : ℚ, Q R p = r) (hsub : G.IsSubcriticalLaw (G.extinctionDualRows Q))
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hγa : ∀ R p, IsAlgebraic ℚ (γ R p))
    {m : G.ProdFun} (hm : G.IsShareVector m) (hchart : G.chart γ m = G.extinctionDualRows Q)
    (R : V) (p : G.Production R) : IsAlgebraic ℚ (m R p) := by
  have h := ChargedChartBijection.chartInv_chart hG hγ hm
  rw [hchart] at h
  rw [← h]
  exact isAlgebraic_chartInv_of_isAlgebraic hγa
    (isAlgebraic_extinctionDualRows_of_rat hG hQ hpos hQq) hsub R p

end Skeleton

end PricedGrammars
