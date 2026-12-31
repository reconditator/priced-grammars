/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Classical.LinearAlgebra.GaussNewtonCondition
public import PricedGrammars.Estimation.ShareTuning
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.MomentMapDerivative
import PricedGrammars.Estimation.ResidualJacobianRank
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# The three factors of the gauge-quotient condition number on grounded binary skeletons

At a positive charge on a productive skeleton where every rule has exactly two productions, one of
which (`t R`) references no rule, the residual Jacobian `J_res = ∂Γ̄/∂η` of the solved charges in
the share logits is, on the gauge quotient, the resolvent `(I − J)⁻¹` times the diagonal `diag β`
with `β_R = P(t R|R)·(Γ̄(R) − γ(t R))` (`P` the chart output, `Γ̄` the solved charges, `γ` the
charge). Its squared condition number on gauge-fixed directions is therefore that of
`(I − J)⁻¹·diag β`, which lies within the squared spread of `|β|` of `κ((I − J)⁻¹)²` in both
directions. The matrix facts this uses (Frobenius bounds on gains, a ratio of two gains at most the
squared condition number, the two-sided bound under a diagonal factor) are another module's lemmas
(`GaussNewtonCondition`); this module supplies the gauge-quotient reduction, the factorisation and
two readings of the chart at a positive charge.

## Main results

* `Skeleton.quotientGainSet_eq_image_gainSet`, `Skeleton.sSup_div_sInf_quotientGainSet` — on a
  skeleton whose productions at every rule are exactly `t R ≠ r R`, a matrix whose column at `t R`
  is minus its column at `r R` has gauge-quotient squared gains exactly twice those of the column
  matrix, hence the same condition number.
* `Skeleton.residualJacobian_binary_columns`,
  `Skeleton.sSup_div_sInf_quotientGainSet_residualJacobian` — the factorisation, at a
  positive charge on a productive skeleton, grounded and binary as above.
* `Skeleton.cutIf_residualJacobian_factors` — on a skeleton grounded and binary as above, the
  factorisation and the two-sided bound at an admissible grammar, on either arm, at every logit
  vector, given bounds `a ≤ P(t R|R) ≤ A` and `b ≤ |Γ̄(R) − γ(t R)| ≤ B` with `a, b > 0`.
* `Skeleton.exists_chart_softmaxShare_eq` — at a positive charge, a positive law whose rows sum to
  one is the chart output of some logits as soon as a positive vector `x` solves
  `x(R) = Σ_p Q(p|R)·γ_x(p)`, with `γ_x(p)` the charge through `p` at `x`.
* `Skeleton.solverJacobian_softmaxShare_apply` — `J(R, S) = Γ̄(R)·Σ_p P(p|R)·c_p(S)/Γ̄(p)` at the
  softmax shares, at a positive charge on a productive skeleton, with `c_p(S)` the number of
  references of `p` to `S`.

## Modeling decisions

* Condition numbers enter squared, as `Matrix.GaussNewton.condSq` (largest over least squared
  gain); the gauge-quotient condition number of `J_res` is the ratio of the real supremum and
  infimum of `Skeleton.quotientGainSet`, the squared gains over nonzero gauge-fixed flat
  directions in the flat dot product.
* "Grounded binary" is two maps `t r : ∀ R, H.Production R` with `t R ≠ r R`, every production equal
  to
  one of them, and `t R` referencing no rule. A gauge-fixed direction then has opposite entries at
  `t R` and `r R`, so it is determined by its reference coordinates; this costs a factor `2` in
  every squared gain, which the ratio does not see.
* The spreads of `P(t R|R)` and of `|Γ̄(R) − γ(t R)|` are entered through lower and upper bounds
  `a ≤ · ≤ A`, `b ≤ · ≤ B`; at the extrema these are the spreads themselves.
* The cut arm is covered because `cutIf` keeps the productions and only lowers
  multiplicities, so a grounded binary skeleton stays one.
* Junk values: on an empty column type the gain set is empty and `condSq` is `0` (Lean's
  `sSup ∅ = 0`); the bounds then hold trivially.
* The two-sided bound under a diagonal factor, `κ(X)²·(c/C)² ≤ κ(X·diag d)² ≤ κ(X)²·(C/c)²` when
  `Z·X = 1` and `0 < c ≤ |d i| ≤ C`, is `Matrix.GaussNewton.condSq_mul_diagonal_bounds`; with
  `Matrix.GaussNewton.condSq_le_sumSq_mul_sumSq`, `Matrix.GaussNewton.div_le_condSq` and
  `Matrix.GaussNewton.div_le_condSq_single` it is another module's (`GaussNewtonCondition`).

## Scope

* Only grounded binary skeletons are covered: a rule with three or more productions, or with both
  productions referencing rules, is outside the factorisation (the diagonal factor needs one
  source per rule).
* The bounds are two-sided inequalities with the spreads squared, not equalities. In particular
  the lower bound `κ_res²·(ab/(AB))²` does not force divergence when `κ_res` stays bounded and a
  spread diverges; the witnesses of `ResidualJacobianFactorWitnesses` use column ratios instead.
* `Skeleton.exists_chart_softmaxShare_eq` needs the positive state `x` supplied; it makes
  no claim about laws for which no such vector is given. -/
@[expose] public section

open scoped BigOperators Pointwise

open Matrix

namespace PricedGrammars

namespace Skeleton

open Matrix.GaussNewton

variable {V : Type*} [Fintype V] {H : Skeleton V}

/-- On a skeleton whose productions at every rule `R` are exactly `t R ≠ r R`, a gauge-fixed
direction is determined by its reference coordinates, the entries at `r R`: against a matrix whose
column at `t R` is minus its column at `r R` (the column `Y_R`), the image is twice `Y` applied to
the reference coordinates, and the squared length is twice theirs. -/
theorem mulVec_and_dotProduct_of_isGaugeFixed {t r : ∀ R, H.Production R} (htr : ∀ R, t R ≠ r R)
    (hbin : ∀ R (q : H.Production R), q = t R ∨ q = r R) {Jq : Matrix V (Σ R : V, H.Production R) ℝ}
    {Y : Matrix V V ℝ} (hr : ∀ S R, Jq S ⟨R, r R⟩ = Y S R) (ht : ∀ S R, Jq S ⟨R, t R⟩ = -Y S R)
    {v : (Σ R : V, H.Production R) → ℝ} (hv : H.IsGaugeFixed (Sigma.curry v)) :
    Jq *ᵥ v = (2 : ℝ) • (Y *ᵥ fun R => v ⟨R, r R⟩) ∧
      v ⬝ᵥ v = 2 * ((fun R => v ⟨R, r R⟩) ⬝ᵥ (fun R => v ⟨R, r R⟩)) := by
  have hvt : ∀ R, v ⟨R, t R⟩ = -v ⟨R, r R⟩ := fun R => by
    have h := hv R
    rw [ChartBJacobian.sum_binary H (htr R) (hbin R)] at h
    change v ⟨R, t R⟩ + v ⟨R, r R⟩ = 0 at h
    linarith
  constructor
  · funext S
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [ChartBJacobian.sum_binary H (htr R) (hbin R) (fun q => Jq S ⟨R, q⟩ * v ⟨R, q⟩), ht, hr,
      hvt]
    ring
  · simp only [dotProduct, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [ChartBJacobian.sum_binary H (htr R) (hbin R) (fun q => v ⟨R, q⟩ * v ⟨R, q⟩), hvt]
    ring

/-- **The gauge-quotient gains of a binary column pattern**: on a skeleton whose productions at
every rule `R` are exactly `t R ≠ r R`, for a matrix whose column at `t R` is minus its column at
`r R`, the latter being the `R`-th column of `Y`, the squared gains on gauge-fixed directions are
exactly twice the squared gains of `Y`. -/
theorem quotientGainSet_eq_image_gainSet {t r : ∀ R, H.Production R} (htr : ∀ R, t R ≠ r R)
    (hbin : ∀ R (q : H.Production R), q = t R ∨ q = r R) {Jq : Matrix V (Σ R : V, H.Production R) ℝ}
    {Y : Matrix V V ℝ} (hr : ∀ S R, Jq S ⟨R, r R⟩ = Y S R) (ht : ∀ S R, Jq S ⟨R, t R⟩ = -Y S R) :
    H.quotientGainSet Jq = (fun x => 2 * x) '' gainSet Y := by
  classical
  ext x
  constructor
  · rintro ⟨v, hv0, hv, rfl⟩
    obtain ⟨h1, h2⟩ := mulVec_and_dotProduct_of_isGaugeFixed htr hbin hr ht hv
    have hu : (fun R => v ⟨R, r R⟩) ≠ 0 := by
      intro hu
      apply hv0
      have h0 := congrArg (fun z => z) h2
      rw [hu, zero_dotProduct, mul_zero] at h0
      exact dotProduct_self_eq_zero.mp h0
    refine ⟨_, ⟨_, hu, rfl⟩, ?_⟩
    rw [h1, h2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have := dotProduct_self_pos hu
    field_simp
  · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
    set v : (Σ R : V, H.Production R) → ℝ := fun a => if a.2 = r a.1 then u a.1 else -u a.1
    have hvr : ∀ R, v ⟨R, r R⟩ = u R := fun R => if_pos rfl
    have hvt : ∀ R, v ⟨R, t R⟩ = -u R := fun R => if_neg (htr R)
    have hv : H.IsGaugeFixed (Sigma.curry v) := fun R => by
      rw [ChartBJacobian.sum_binary H (htr R) (hbin R)]
      change v ⟨R, t R⟩ + v ⟨R, r R⟩ = 0
      rw [hvr, hvt]; ring
    have hur : (fun R => v ⟨R, r R⟩) = u := funext hvr
    obtain ⟨h1, h2⟩ := mulVec_and_dotProduct_of_isGaugeFixed htr hbin hr ht hv
    rw [hur] at h1 h2
    have hupos := dotProduct_self_pos hu
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, zero_dotProduct] at h2
      linarith
    refine ⟨v, hv0, hv, ?_⟩
    rw [h1, h2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp

/-- **The gauge-quotient condition number of a binary column pattern** is the condition number of
the column matrix `Y`, both squared. Here the productions at every rule `R` are exactly `t R ≠ r R`,
and the matrix has the `R`-th column of `Y` at `r R` and its negative at `t R`. -/
theorem sSup_div_sInf_quotientGainSet {t r : ∀ R, H.Production R} (htr : ∀ R, t R ≠ r R)
    (hbin : ∀ R (q : H.Production R), q = t R ∨ q = r R) {Jq : Matrix V (Σ R : V, H.Production R) ℝ}
    {Y : Matrix V V ℝ} (hr : ∀ S R, Jq S ⟨R, r R⟩ = Y S R) (ht : ∀ S R, Jq S ⟨R, t R⟩ = -Y S R) :
    sSup (H.quotientGainSet Jq) / sInf (H.quotientGainSet Jq) = condSq Y := by
  rw [quotientGainSet_eq_image_gainSet htr hbin hr ht]
  have himg : (fun x => 2 * x) '' gainSet Y = (2 : ℝ) • gainSet Y := by
    rw [← Set.image_smul]; rfl
  rw [himg, Real.sSup_smul_of_nonneg (by norm_num), Real.sInf_smul_of_nonneg (by norm_num),
    smul_eq_mul, smul_eq_mul, condSq]
  rcases eq_or_ne (sInf (gainSet Y)) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- **A law with a supplied positive state is a chart output**: at a positive charge on a skeleton,
a positive law `Q` (rows summing to one) for which a positive vector `x` satisfies
`x(R) = Σ_p Q(p|R)·γ_x(p)` at every rule is the chart output of the softmax shares of some logits.
Here `γ_x(p)` is the charge through `p` at `x`; the proof takes the shares
`m_p = n_R·Q(p|R)·γ_x(p)/x(R)`, with `n_R` the number of productions of `R`. -/
theorem exists_chart_softmaxShare_eq {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) {Q : H.ProdFun} {x : V → ℝ} (hx : ∀ R, 0 < x R)
    (hQ : ∀ R p, 0 < Q R p) (hQ1 : ∀ R, ∑ p, Q R p = 1)
    (hmean : ∀ R, ∑ p, Q R p * H.prodCharge γ x p = x R) :
    ∃ η : H.ProdFun, H.chart γ (H.softmaxShare η) = Q := by
  have hw : ∀ R (p : H.Production R), 0 < H.prodCharge γ x p := fun R p =>
    H.prodChargeFun_pos_of_nonneg hγ (fun S => (hx S).le) R p
  set m : H.ProdFun := fun R p => (H.n R : ℝ) * Q R p * H.prodCharge γ x p / x R
  have hn : ∀ R, (0 : ℝ) < H.n R := fun R => by
    exact_mod_cast H.n_pos R
  have hm : ∀ R p, 0 < m R p := fun R p => by
    have := hn R; have := hQ R p; have := hw R p; have := hx R
    positivity
  obtain ⟨hfix, hout⟩ := ChargedChartBijection.isNonnegFixedPoint_of_mul_prodCharge_eq
    (m := m) hx hw hQ1 fun R p => by
      simp only [m]; field_simp [(hx R).ne']
  have hnorm : H.IsShareNormalized m := fun R => by
    simp only [m]
    rw [← Finset.sum_div, div_eq_iff (hx R).ne']
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hmean]
  obtain ⟨θ, hθ⟩ := (H.exists_softmaxShare_eq_iff m).mpr ⟨hm, hnorm⟩
  refine ⟨θ, ?_⟩
  rw [hθ, ChargedLfp.chart_eq_pricingOutput hγ hm hfix, hout]

/-- **The solver Jacobian read through the chart**: at a positive charge on a productive skeleton,
`J(R, S) = Γ̄(R)·Σ_p P(p|R)·c_p(S)/Γ̄(p)` at the softmax shares of `η`, with `Γ̄` the solved charges
(`momentMap`), `P` the chart output, `Γ̄(p)` the production charges and `c_p(S)` the number of
references of `p` to `S`. -/
theorem solverJacobian_softmaxShare_apply {γ : H.ProdFun} (hp : H.Productive)
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) (R S : V) :
    H.solverJacobian γ (H.softmaxShare η) R S = H.momentMap γ η R *
      ∑ q : H.Production R, H.chart γ (H.softmaxShare η) R q * (H.mult R q S : ℝ) /
        H.prodCharge γ (H.momentMap γ η) q := by
  have hm : H.IsUnnormalizedShares (H.softmaxShare η) := fun R p => H.softmaxShare_pos η R p
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hp
  have hn : (H.n R : ℝ) ≠ 0 := by exact_mod_cast H.n_ne_zero R
  rw [solverJacobian_eq, tangentMap_apply, hfix.2 R, chart_eq, momentMap_eq, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hw := H.prodChargeFun_pos_of_nonneg hγ (fun S => hfix.1 S) R q
  rw [pricingOutput_apply]
  change _ = _ * (_ / (_ * H.prodCharge γ (H.chargedLfp γ (H.softmaxShare η)) q) * _ /
    H.prodCharge γ (H.chargedLfp γ (H.softmaxShare η)) q)
  have hw' : H.prodCharge γ (H.chargedLfp γ (H.softmaxShare η)) q ≠ 0 := hw.ne'
  field_simp


section Factors

variable [DecidableEq V]

/-- **The two columns of a grounded binary rule**: at a positive charge, if every rule has exactly
the two productions `t R ≠ r R` and `t R` references no rule, then the column of `J_res` at `r R` is
the `R`-th column of `(I − J)⁻¹·diag β`, with `β_R = P(t R|R)·(Γ̄(R) − γ(t R))`, and the column at
`t R` is its negative. Here `J_res` is the residual Jacobian at logits `η`, and `J` is the solver
Jacobian, `P` the chart output and `Γ̄` the solved charges at the softmax shares of `η`, at the
charge `γ`. -/
theorem residualJacobian_binary_columns [DecidableEq (Σ R : V, H.Production R)]
    {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ) {t r : ∀ R, H.Production R}
    (htr : ∀ R, t R ≠ r R) (hbin : ∀ R (q : H.Production R), q = t R ∨ q = r R)
    (hterm : ∀ R S, H.mult R (t R) S = 0) (η : H.ProdFun) :
    (∀ S R, H.residualJacobian γ η S ⟨R, r R⟩ =
      ((1 - H.solverJacobian γ (H.softmaxShare η))⁻¹ *
        diagonal (fun R' => H.chart γ (H.softmaxShare η) R' (t R') *
          (H.momentMap γ η R' - γ R' (t R')))) S R) ∧
    (∀ S R, H.residualJacobian γ η S ⟨R, t R⟩ =
      -((1 - H.solverJacobian γ (H.softmaxShare η))⁻¹ *
        diagonal (fun R' => H.chart γ (H.softmaxShare η) R' (t R') *
          (H.momentMap γ η R' - γ R' (t R')))) S R) := by
  have hp : H.Productive := fun R => (H.nonempty_derivation_iff R).1
    ⟨.node (t R) fun S i => (Fin.cast (hterm R S) i).elim0⟩
  have hsrc_t : ∀ R, H.logitSource γ (H.softmaxShare η) R (t R) =
      -(H.chart γ (H.softmaxShare η) R (t R) * (H.momentMap γ η R - γ R (t R))) := fun R => by
    rw [logitSource_apply, prodChargeFun_apply, momentMap_eq, chart_eq]
    simp only [hterm, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    ring
  have hsrc_r : ∀ R, H.logitSource γ (H.softmaxShare η) R (r R) =
      H.chart γ (H.softmaxShare η) R (t R) * (H.momentMap γ η R - γ R (t R)) := fun R => by
    have h := sum_logitSource hp hγ η R
    rw [ChartBJacobian.sum_binary H (htr R) (hbin R), hsrc_t] at h
    linarith
  refine ⟨fun S R => ?_, fun S R => ?_⟩
  · rw [residualJacobian_apply_eq_mul hp hγ, mul_diagonal, hsrc_r]
  · rw [residualJacobian_apply_eq_mul hp hγ, mul_diagonal, hsrc_t, mul_neg]

/-- **The gauge-quotient condition number of `J_res` on a grounded binary skeleton** is the
condition number of `(I − J)⁻¹·diag β`, `β_R = P(t R|R)·(Γ̄(R) − γ(t R))`. Here `γ` is a positive
charge, every rule has exactly the two productions `t R ≠ r R`, and `t R` references no rule. -/
theorem sSup_div_sInf_quotientGainSet_residualJacobian [DecidableEq (Σ R : V, H.Production R)]
    {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ)
    {t r : ∀ R, H.Production R} (htr : ∀ R, t R ≠ r R) (hbin : ∀ R (q : H.Production R), q = t R ∨ q
        = r R)
    (hterm : ∀ R S, H.mult R (t R) S = 0) (η : H.ProdFun) :
    sSup (H.quotientGainSet (H.residualJacobian γ η)) /
        sInf (H.quotientGainSet (H.residualJacobian γ η)) =
      condSq ((1 - H.solverJacobian γ (H.softmaxShare η))⁻¹ *
        diagonal (fun R' => H.chart γ (H.softmaxShare η) R' (t R') *
          (H.momentMap γ η R' - γ R' (t R')))) :=
  have h := residualJacobian_binary_columns hγ htr hbin hterm η
  sSup_div_sInf_quotientGainSet htr hbin h.1 h.2

open Classical in
/-- **The three factors of the gauge-quotient condition number on a grounded all-binary
skeleton**, at an admissible grammar, on either arm (the priced skeleton `G.cutIf cut`), at
every logit vector `η`. Every rule has exactly two productions `t R ≠ r R`, and `t R` references
no rule. Then the column of `J_res` at `r R` is the `R`-th column of `(I − J)⁻¹·diag β` with
`β_R = P(t R|R)·(Γ̄(R) − γ(t R))`; and when `a ≤ P(t R|R) ≤ A` and `b ≤ |Γ̄(R) − γ(t R)| ≤ B` at
every rule (`a, b > 0`), the squared gauge-quotient condition number of `J_res` (the ratio of its
largest to its least squared gain on gauge-fixed directions) lies between
`κ((I − J)⁻¹)²·(ab/(AB))²` and `κ((I − J)⁻¹)²·(AB/(ab))²`. -/
theorem cutIf_residualJacobian_factors {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (η : G.ProdFun)
    (t r : ∀ R, G.Production R) (htr : ∀ R, t R ≠ r R) (hbin : ∀ R (q : G.Production R), q = t R ∨ q
        = r R)
    (hterm : ∀ R S, G.mult R (t R) S = 0) :
    (∀ S R, (G.cutIf cut).residualJacobian γ η S ⟨R, r R⟩ =
      ((1 - (G.cutIf cut).solverJacobian γ ((G.cutIf cut).softmaxShare η))⁻¹ *
        Matrix.diagonal (fun R' => (G.cutIf cut).chart γ
            ((G.cutIf cut).softmaxShare η) R' (t R') *
          ((G.cutIf cut).momentMap γ η R' - γ R' (t R')))) S R) ∧
    ∀ a A b B : ℝ, 0 < a → 0 < b →
      (∀ R, a ≤ (G.cutIf cut).chart γ ((G.cutIf cut).softmaxShare η) R (t R) ∧
        (G.cutIf cut).chart γ ((G.cutIf cut).softmaxShare η) R (t R) ≤ A) →
      (∀ R, b ≤ |(G.cutIf cut).momentMap γ η R - γ R (t R)| ∧
        |(G.cutIf cut).momentMap γ η R - γ R (t R)| ≤ B) →
      sSup ((G.cutIf cut).quotientGainSet
            ((G.cutIf cut).residualJacobian γ η)) /
          sInf ((G.cutIf cut).quotientGainSet
            ((G.cutIf cut).residualJacobian γ η)) ≤
        Matrix.GaussNewton.condSq
          ((1 - (G.cutIf cut).solverJacobian γ
            ((G.cutIf cut).softmaxShare η))⁻¹) * (A * B / (a * b)) ^ 2 ∧
        Matrix.GaussNewton.condSq ((1 - (G.cutIf cut).solverJacobian γ
            ((G.cutIf cut).softmaxShare η))⁻¹) * (a * b / (A * B)) ^ 2 ≤
          sSup ((G.cutIf cut).quotientGainSet
              ((G.cutIf cut).residualJacobian γ η)) /
            sInf ((G.cutIf cut).quotientGainSet
              ((G.cutIf cut).residualJacobian γ η)) := by
  set H := G.cutIf cut
  have hp : H.Productive := G.cutIf_productive cut hadm.productive
  have hγ : H.IsPositiveCharge γ := hadm.charge_pos
  have hterm' : ∀ R S, H.mult R (t R) S = 0 := fun R S =>
    Nat.le_zero.mp ((G.cutIf_mult_le cut (t R) S).trans (hterm R S).le)
  refine ⟨(residualJacobian_binary_columns hγ htr hbin hterm' η).1, ?_⟩
  intro a A b B ha hb hP hW
  rw [sSup_div_sInf_quotientGainSet_residualJacobian hγ htr hbin hterm' η]
  have hdet := isUnit_det_one_sub_solverJacobian hp hγ η
  have hZ := Matrix.mul_nonsing_inv _ hdet
  refine Matrix.GaussNewton.condSq_mul_diagonal_bounds hZ (mul_pos ha hb) fun R => ?_
  have hP0 : 0 ≤ H.chart γ (H.softmaxShare η) R (t R) := ha.le.trans (hP R).1
  rw [abs_mul, abs_of_nonneg hP0]
  exact ⟨mul_le_mul (hP R).1 (hW R).1 hb.le hP0,
    mul_le_mul (hP R).2 (hW R).2 (abs_nonneg _) (hP0.trans (hP R).2)⟩

end Factors

end Skeleton

end PricedGrammars
