/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.EntropyRate
public import PricedGrammars.DerivationLaw.Census.OneRuleSizeLaw
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PricedGrammars.Classical.Calculus.ImplicitAnalytic
import PricedGrammars.Classical.Calculus.TangentThroughOrigin
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionCircle
import PricedGrammars.DerivationLaw.Census.ClosedRuleSetCensus
import PricedGrammars.DerivationLaw.Census.DressedCensusRadius
import PricedGrammars.DerivationLaw.Census.FlowPolytopePressure

/-!
# The pressure of one branching rule that references only itself

Take a rule `R` that references no rule but itself, with a production that carries no reference and
one that carries at least two. At strictly positive rows `Q` and a real order `β` its productions
are collected in one polynomial, `F(y) = Σ_p Q(p|R)^β y^{c_p}`, where `c_p` is the number of times
`p` references `R`. Exactly one tangent to the graph of `F` over the positive half-line passes
through the origin. Its slope is the exponential of the pressure from `R` at `β`.

The reason is the size transform. At a tilt `z` the transform `Z` of the powered masses solves
`Z = z F(Z)`. The tangent through the origin lies below the graph, so no such `Z` exists once `z`
exceeds the reciprocal of its slope, and below that value the point of contact is itself a
postfixed point. The radius of convergence is therefore the reciprocal of the slope.

The point of contact is a simple root of an equation analytic in the order, so it moves
analytically, and with it the pressure. The derivative of the pressure is read off at a fixed point
of contact, which gives the entropy of the pressure as the entropy of one finite vector.

## Main definitions

* `Skeleton.selfReferencePolynomial` — the polynomial `F` of a rule at a table and an order.

## Main results

* `Skeleton.exists_tangentPoint_pressure_eq_log` — the point of contact `y_β`, the pressure
  `log F'(y_β)`, its analyticity in the order, and the entropy `h(β) = 𝒫(β) − β𝒫'(β)`, which is
  strictly positive.
* `Skeleton.eval_selfReferencePolynomial_ne_mul_eval_derivative` — if every production of `R`
  references `R` at most once and one of them not at all, no point of contact exists.
* `Skeleton.selfReferencePolynomial_one` — over a one-rule skeleton at order one the polynomial is
  the offspring polynomial of the rows.

## Modeling decisions

* **Any strictly positive rows.** The table `Q` need not be proper and need not come from a
  pricing. The rows of a priced grammar are strictly positive, so its pressure is covered.
* **Every real order**, negative orders included.
* **The rest of the skeleton is arbitrary.** Only the productions of `R` are restricted; other rules
  may reference `R`, and nothing is asked of them.
* **One function of the order.** The point of contact is given as a function `y : ℝ → ℝ`, with its
  uniqueness at each order.

## Scope

One rule. A cyclic component with several branching rules is not treated, and neither is a rule
that references other rules as well as itself.

## Tags

skeleton, pressure, branching rule, tangent point, analytic, entropy, census
-/

@[expose] public section

open Filter Topology Polynomial

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- **The self-reference polynomial of a rule** at a table `Q` and an order `β`:
`F(y) = Σ_p Q(p|R)^β y^{c_p}` over the productions `p` of `R`, where `c_p` is the number of
references of `p` to `R` itself. References to other rules are not recorded. -/
noncomputable def selfReferencePolynomial (G : Skeleton V) (Q : G.ProdFun) (β : ℝ) (R : V) : ℝ[X] :=
  ∑ p, C (Q R p ^ β) * X ^ G.mult R p R

variable {G : Skeleton V}

/-- The self-reference polynomial at a point is the sum of the powered rows times powers of the
point. -/
theorem eval_selfReferencePolynomial (Q : G.ProdFun) (β : ℝ) (R : V) (y : ℝ) :
    (G.selfReferencePolynomial Q β R).eval y = ∑ p, Q R p ^ β * y ^ G.mult R p R := by
  simp [selfReferencePolynomial, eval_finsetSum]

/-- A coefficient of the self-reference polynomial is the powered row mass of the productions with
that many references to the rule. -/
theorem coeff_selfReferencePolynomial (Q : G.ProdFun) (β : ℝ) (R : V) (n : ℕ) :
    (G.selfReferencePolynomial Q β R).coeff n =
      ∑ p, if n = G.mult R p R then Q R p ^ β else 0 := by
  simp only [selfReferencePolynomial, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero]

/-- Over a one-rule skeleton at order one, the self-reference polynomial is the offspring polynomial
of the rows. -/
theorem selfReferencePolynomial_one [Unique V] (Q : G.ProdFun) :
    G.selfReferencePolynomial Q 1 default = G.offspringPolynomial Q := by
  simp only [selfReferencePolynomial, offspringPolynomial, Real.rpow_one]

/-- At nonnegative rows the self-reference polynomial has nonnegative coefficients. -/
theorem coeff_selfReferencePolynomial_nonneg {Q : G.ProdFun} {R : V} (hQ : ∀ p, 0 ≤ Q R p) (β : ℝ)
    (n : ℕ) : 0 ≤ (G.selfReferencePolynomial Q β R).coeff n := by
  rw [coeff_selfReferencePolynomial]
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs
  exacts [Real.rpow_nonneg (hQ p) β, le_rfl]

/-- At strictly positive rows the coefficient at the number of references of a production is
positive. -/
theorem coeff_selfReferencePolynomial_pos {Q : G.ProdFun} {R : V} (hQ : ∀ p, 0 < Q R p) (β : ℝ)
    (p : G.Production R) : 0 < (G.selfReferencePolynomial Q β R).coeff (G.mult R p R) := by
  rw [coeff_selfReferencePolynomial]
  refine Finset.sum_pos' (fun q _ => ?_) ⟨p, Finset.mem_univ p, ?_⟩
  · split_ifs
    exacts [Real.rpow_nonneg (hQ q).le β, le_rfl]
  · rw [if_pos rfl]; exact Real.rpow_pos_of_pos (hQ p) β

/-- **No root for a linear rule**: if every production of `R` references `R` at most once and one
does not reference it, then `F(z) = z F'(z)` has no real root. Here the rows of `R` are strictly
positive and `F` is the self-reference polynomial of `R` at a real order `β`. -/
theorem eval_selfReferencePolynomial_ne_mul_eval_derivative {Q : G.ProdFun} {R : V}
    (hQ : ∀ p, 0 < Q R p) (h0 : ∃ p, G.mult R p R = 0) (h1 : ∀ p, G.mult R p R ≤ 1) (β : ℝ)
    {z : ℝ} : (G.selfReferencePolynomial Q β R).eval z ≠
      z * (derivative (G.selfReferencePolynomial Q β R)).eval z := by
  intro h
  obtain ⟨p, hp⟩ := h0
  obtain ⟨m, hm, hpos⟩ := exists_coeff_pos_of_eval_eq_mul_eval_derivative
    (coeff_selfReferencePolynomial_nonneg (fun p => (hQ p).le) β)
    (hp ▸ coeff_selfReferencePolynomial_pos hQ β p) h
  rw [coeff_selfReferencePolynomial, Finset.sum_eq_zero fun q _ => if_neg fun hq => ?_] at hpos
  · exact lt_irrefl _ hpos
  · have := h1 q
    omega

/-- The pressure of a one-rule skeleton at order one, for any strictly positive table: the logarithm
of the slope of the tangent through the origin. Here some production has no reference, `F` is the
self-reference polynomial of the table at order one, and `y > 0` is a root of `F(z) = z F'(z)`. -/
theorem pressure_one_eq_log_of_tangentPoint {G : Skeleton Unit} {W : G.ProdFun}
    (hW : ∀ R p, 0 < W R p) (h0 : ∃ p, G.mult () p () = 0) {y : ℝ} (hy : 0 < y)
    (ht : (G.selfReferencePolynomial W 1 ()).eval y =
      y * (derivative (G.selfReferencePolynomial W 1 ())).eval y) :
    G.pressure W () 1 =
      ((Real.log ((G.selfReferencePolynomial W 1 ()).eval y / y) : ℝ) : EReal) := by
  set Φ := G.selfReferencePolynomial W 1 () with hΦ
  have hW0 : ∀ R p, 0 ≤ W R p := fun R p => (hW R p).le
  have hΦpos : ∀ Z, 0 ≤ Z → 0 < Φ.eval Z := fun Z hZ => by
    obtain ⟨p, hp⟩ := h0
    rw [hΦ, eval_selfReferencePolynomial]
    refine Finset.sum_pos' (fun p _ => mul_nonneg (Real.rpow_nonneg (hW0 () p) _)
      (pow_nonneg hZ _)) ⟨p, Finset.mem_univ p, ?_⟩
    rw [hp, pow_zero, mul_one]
    exact Real.rpow_pos_of_pos (hW () p) _
  have hop : ∀ (z : ℝ) (Z : Unit → ℝ) (R : Unit),
      G.tiltOp (fun R p => W R p ^ (1 : ℝ)) z Z R = z * Φ.eval (Z ()) := by
    intro z Z R
    simp only [tiltOp, hΦ, eval_selfReferencePolynomial, Finset.mul_sum, Finset.univ_unique,
      Finset.prod_singleton]
    exact Finset.sum_congr rfl fun p _ => by change _ * z * Z () ^ _ = _; ring
  have hz : 0 < y / Φ.eval y := div_pos hy (hΦpos y hy.le)
  -- at the reciprocal of the slope the point of contact is a postfixed point
  have h1 : ENNReal.ofReal (y / Φ.eval y) ≤ (-G.pressure W () 1).exp :=
    ofReal_le_exp_neg_pressure_of_postfixed hW0 zero_le_one hz (Z := fun _ => y) (fun _ => hy.le)
      (fun R => by rw [hop, div_mul_cancel₀ _ (hΦpos y hy.le).ne']) ()
  -- above it the size transform would be a fixed point below the tangent
  have h2 : (-G.pressure W () 1).exp ≤ ENNReal.ofReal (y / Φ.eval y) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨z, hz0, hz1, hz2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
    have hzz : y / Φ.eval y < z := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hz.le).1 hz1
    have hne := sizeTransform_ne_top_of_lt_exp_neg_pressure hW0 zero_le_one (hz.trans hzz) hz2
    have hfix := tiltOp_toReal_sizeTransform (a := fun R p => W R p ^ (1 : ℝ))
      (fun R p => Real.rpow_nonneg (hW0 R p) _) hz0 (fun _ => hne) ()
    rw [hop] at hfix
    set Z := (BranchingGap.sizeTransform G (fun R p => W R p ^ (1 : ℝ)) z ()).toReal with hZ
    have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
    have hZpos : 0 < Z := by rw [← hfix]; exact mul_pos (hz.trans hzz) (hΦpos Z hZ0)
    have h3 : Φ.eval y / y * Z ≤ Φ.eval Z :=
      eval_div_mul_le_eval (coeff_selfReferencePolynomial_nonneg (hW0 ()) 1) hy ht hZ0
    have h4 : z * (Φ.eval y / y * Z) ≤ Z := (mul_le_mul_of_nonneg_left h3 hz0).trans hfix.le
    have h5 : 1 < z * (Φ.eval y / y) := by
      rw [div_lt_iff₀ (hΦpos y hy.le)] at hzz
      rw [mul_div_assoc', one_lt_div hy]; exact hzz
    nlinarith
  have h := le_antisymm h2 h1
  have h6 : (-G.pressure W () 1) = ((Real.log (y / Φ.eval y) : ℝ) : EReal) := by
    apply EReal.exp_strictMono.injective
    rw [h, EReal.exp_coe, Real.exp_log hz]
  rw [← neg_neg (G.pressure W () 1), h6, ← EReal.coe_neg, ← Real.log_inv, inv_div]

/-- **The equation of a point of contact as a sum over the productions.** `z F'(z) − F(z)` is
`Σ_p Q(p|R)^β (c_p − 1) z^{c_p}`, where `F` is the self-reference polynomial of `R` at `β` and
`c_p` the number of references of `p` to `R`. -/
private theorem mul_eval_derivative_sub_eval_selfReferencePolynomial (Q : G.ProdFun) (β : ℝ) (R : V)
    (z : ℝ) : z * (derivative (G.selfReferencePolynomial Q β R)).eval z -
      (G.selfReferencePolynomial Q β R).eval z =
      ∑ p, Q R p ^ β * ((G.mult R p R : ℝ) - 1) * z ^ G.mult R p R := by
  have hdev : (derivative (G.selfReferencePolynomial Q β R)).eval z =
      ∑ p, Q R p ^ β * ((G.mult R p R : ℝ) * z ^ (G.mult R p R - 1)) := by
    simp only [selfReferencePolynomial, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum,
      eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hdev, eval_selfReferencePolynomial, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases Nat.eq_zero_or_pos (G.mult R p R) with h | h
  · rw [h]; simp
  · obtain ⟨k, hk⟩ : ∃ k, G.mult R p R = k + 1 := ⟨G.mult R p R - 1, by omega⟩
    rw [hk]; simp only [Nat.add_sub_cancel]; ring

/-- A power with a positive base is analytic in the exponent. -/
private theorem analyticAt_const_rpow {a : ℝ} (ha : 0 < a) (β : ℝ) :
    AnalyticAt ℝ (fun β => a ^ β) β := by
  simp only [Real.rpow_def_of_pos ha]
  fun_prop

/-- **The point of contact is analytic in the order.** At strictly positive rows of `R`, let
`y β > 0` satisfy `F(y) = y F'(y)` at the order `β`, and at every order let `y` be the only
possible positive such point. Then `y` is real-analytic at `β`. -/
private theorem analyticAt_tangentPoint {Q : G.ProdFun} {R : V} (hQ : ∀ p, 0 < Q R p)
    {y : ℝ → ℝ}
    {β : ℝ} (hy : 0 < y β ∧ (G.selfReferencePolynomial Q β R).eval (y β) =
      y β * (derivative (G.selfReferencePolynomial Q β R)).eval (y β))
    (hyu : ∀ β z, 0 < z → (G.selfReferencePolynomial Q β R).eval z =
      z * (derivative (G.selfReferencePolynomial Q β R)).eval z → z = y β) :
    AnalyticAt ℝ y β := by
  have h2 : ∃ p, 2 ≤ G.mult R p R := by
    by_contra! hlt
    have hterm : ∀ z : ℝ, 0 < z → ∀ p, Q R p ^ β * ((G.mult R p R : ℝ) - 1) * z ^ G.mult R p R =
        Q R p ^ β * ((G.mult R p R : ℝ) - 1) := fun z _ p => by
      have := hlt p
      interval_cases h : G.mult R p R <;> simp
    have key : ∀ z, 0 < z → z * (derivative (G.selfReferencePolynomial Q β R)).eval z -
        (G.selfReferencePolynomial Q β R).eval z = ∑ p, Q R p ^ β * ((G.mult R p R : ℝ) - 1) :=
      fun z hz => (mul_eval_derivative_sub_eval_selfReferencePolynomial Q β R z).trans
        (Finset.sum_congr rfl fun p _ => hterm z hz p)
    have h1 := key _ hy.1
    have h3 := key (y β + 1) (by linarith [hy.1])
    linarith [hyu β (y β + 1) (by linarith [hy.1]) (by linarith [hy.2])]
  set c : G.Production R → ℕ := fun p => G.mult R p R with hc
  let a : ℝ → G.Production R → ℝ := fun β p => Q R p ^ β
  have ha : ∀ β p, 0 < a β p := fun β p => Real.rpow_pos_of_pos (hQ p) β
  let F : ℝ → ℝ → ℝ := fun β z => ∑ p, a β p * ((c p : ℝ) - 1) * z ^ c p
  have hF : ∀ β z, z * (derivative (G.selfReferencePolynomial Q β R)).eval z -
      (G.selfReferencePolynomial Q β R).eval z = F β z :=
    fun β z => mul_eval_derivative_sub_eval_selfReferencePolynomial Q β R z
  have hFy : F β (y β) = 0 := by rw [← hF, ← hy.2, sub_self]
  let f : ℝ × ℝ → ℝ := fun u => F u.1 u.2
  have hf : AnalyticAt ℝ f (β, y β) := by
    refine Finset.analyticAt_fun_sum _ fun p _ => ?_
    refine AnalyticAt.mul (AnalyticAt.mul ?_ analyticAt_const) (AnalyticAt.pow analyticAt_snd _)
    exact AnalyticAt.fun_comp (g := fun β => a β p) (f := Prod.fst) (analyticAt_const_rpow (hQ p) β)
      analyticAt_fst
  set d : ℝ := ∑ p, a β p * ((c p : ℝ) - 1) * ((c p : ℝ) * y β ^ (c p - 1)) with hd
  have hdpos : 0 < d := by
    obtain ⟨q, hq⟩ := h2
    have hy0 := hy.1
    refine Finset.sum_pos' (fun p _ => ?_) ⟨q, Finset.mem_univ q, ?_⟩
    · rcases Nat.eq_zero_or_pos (c p) with h | h
      · rw [h]; simp
      · have h1 : (1 : ℝ) ≤ c p := Nat.one_le_cast.2 h
        have h3 := ha β p
        positivity
    · have h1 : (2 : ℝ) ≤ c q := by exact_mod_cast hq
      have h3 := ha β q
      have h4 : 0 < (c q : ℝ) - 1 := by linarith
      positivity
  have hJ : HasDerivAt (fun z => f (β, z)) d (y β) :=
    HasDerivAt.fun_sum fun p _ =>
      (hasDerivAt_pow (c p) (y β)).const_mul (a β p * ((c p : ℝ) - 1))
  obtain ⟨ψ, hψan, hψ0, hψ, -⟩ := hf.exists_implicitFunction (u := (β, y β))
    (J := ContinuousLinearMap.toSpanSingleton ℝ d) hJ.hasFDerivAt
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hdpos.ne'), by ext; simp⟩
  have hψpos : ∀ᶠ x in 𝓝 β, 0 < ψ x :=
    hψan.continuousAt.eventually_const_lt (by rw [hψ0]; exact hy.1)
  refine hψan.congr ?_
  filter_upwards [hψ, hψpos] with x hx hxp
  have h0 : F x (ψ x) = 0 := hx.trans hFy
  exact hyu x _ hxp (sub_eq_zero.1 ((hF x _).trans h0)).symm

/-- **The derivative of the logarithmic slope at a point of contact.** At strictly positive rows of
`R`, let `y x > 0` satisfy `F(y) = y F'(y)` at every order `x`, and let `P x = log (F(y x) / y x)`.
If `P` is differentiable at `β`, its derivative there is `Σ_p ν_p log Q(p|R)`, where
`ν_p = Q(p|R)^β (y β)^{c_p} / F(y β)`. -/
private theorem hasDerivAt_log_eval_div_tangentPoint {Q : G.ProdFun} {R : V}
    (hQ : ∀ p, 0 < Q R p) {y : ℝ → ℝ}
    (hy : ∀ x, 0 < y x ∧ (G.selfReferencePolynomial Q x R).eval (y x) =
      y x * (derivative (G.selfReferencePolynomial Q x R)).eval (y x))
    {P : ℝ → ℝ}
    (hP : ∀ x, P x = Real.log ((G.selfReferencePolynomial Q x R).eval (y x) / y x)) {β : ℝ}
    (hd : DifferentiableAt ℝ P β) :
    HasDerivAt P (∑ p, Q R p ^ β * y β ^ G.mult R p R /
      (G.selfReferencePolynomial Q β R).eval (y β) * Real.log (Q R p)) β := by
  rcases isEmpty_or_nonempty (G.Production R) with h | h
  · have h0 : P = fun _ => 0 := funext fun x => by
      rw [hP, eval_selfReferencePolynomial]; simp
    rw [Finset.univ_eq_empty, Finset.sum_empty, h0]
    exact hasDerivAt_const _ _
  have hΦ : ∀ x, 0 < (G.selfReferencePolynomial Q x R).eval (y x) := fun x => by
    rw [eval_selfReferencePolynomial]
    exact Finset.sum_pos
      (fun q _ => mul_pos (Real.rpow_pos_of_pos (hQ q) x) (pow_pos (hy x).1 _))
      Finset.univ_nonempty
  have hy0 := (hy β).1
  have hUder : HasDerivAt
      (fun x => Real.log ((G.selfReferencePolynomial Q x R).eval (y β) / y β))
      (∑ p, Q R p ^ β * y β ^ G.mult R p R /
        (G.selfReferencePolynomial Q β R).eval (y β) * Real.log (Q R p)) β := by
    have h1 : HasDerivAt (fun x => (G.selfReferencePolynomial Q x R).eval (y β))
        (∑ p, Real.log (Q R p) * Q R p ^ β * y β ^ G.mult R p R) β := by
      simp only [eval_selfReferencePolynomial]
      refine HasDerivAt.fun_sum fun p _ => HasDerivAt.mul_const ?_ _
      have h := (hasDerivAt_id β).const_rpow (hQ p)
      simpa [mul_comm] using h
    have h2 := (h1.div_const (y β)).log (div_pos (hΦ β) hy0).ne'
    convert h2 using 1
    rw [div_div_div_cancel_right₀ hy0.ne', Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hmax : IsLocalMax (fun x => P x -
      Real.log ((G.selfReferencePolynomial Q x R).eval (y β) / y β)) β := by
    refine Filter.Eventually.of_forall fun x => ?_
    have h1 := eval_div_mul_le_eval
      (coeff_selfReferencePolynomial_nonneg (fun p => (hQ p).le) x) (hy x).1 (hy x).2 hy0.le
    have h2 : (G.selfReferencePolynomial Q x R).eval (y x) / y x ≤
        (G.selfReferencePolynomial Q x R).eval (y β) / y β := by
      rwa [le_div_iff₀ hy0]
    have h3 := Real.log_le_log (div_pos (hΦ x) (hy x).1) h2
    simp only [hP]
    linarith
  have h := hmax.hasDerivAt_eq_zero (hd.hasDerivAt.sub hUder)
  rw [sub_eq_zero] at h
  exact h ▸ hd.hasDerivAt

/-- **The pressure of a one-rule branching skeleton.** Over one rule, with a production that has no
reference and one that has at least two, at strictly positive rows `Q`, write `F` for the
self-reference polynomial of the rule at the order `β`. A function `y` of the order gives at every
real `β` the unique positive root of `F(z) = z F'(z)`, the pressure `log F'(y β)`, its analyticity
and the positive entropy `𝒫(β) − β𝒫'(β)` (the one-rule case of
`exists_tangentPoint_pressure_eq_log`). -/
theorem exists_tangentPoint_pressure_eq_log_unit {G : Skeleton Unit} {Q : G.ProdFun}
    (hQ : ∀ R p, 0 < Q R p) (h0 : ∃ p, G.mult () p () = 0) (h2 : ∃ p, 2 ≤ G.mult () p ()) :
    ∃ y : ℝ → ℝ, ∀ β : ℝ,
      (0 < y β ∧ ∀ z : ℝ, 0 < z →
        ((G.selfReferencePolynomial Q β ()).eval z =
          z * (derivative (G.selfReferencePolynomial Q β ())).eval z ↔ z = y β)) ∧
      G.pressure Q () β = ((Real.log
        ((derivative (G.selfReferencePolynomial Q β ())).eval (y β)) : ℝ) : EReal) ∧
      AnalyticAt ℝ (G.realPressure Q ()) β ∧
      G.tangentIntercept Q () β =
        InformationTheory.EntropyRate.entropy (fun p => Q () p ^ β * y β ^ G.mult () p () /
          (G.selfReferencePolynomial Q β ()).eval (y β)) ∧
      0 < G.tangentIntercept Q () β := by
  classical
  set c : G.Production () → ℕ := fun p => G.mult () p () with hc
  let a : ℝ → G.Production () → ℝ := fun β p => Q () p ^ β
  let Φ : ℝ → ℝ[X] := fun β => G.selfReferencePolynomial Q β ()
  have ha : ∀ β p, 0 < a β p := fun β p => Real.rpow_pos_of_pos (hQ () p) β
  have hev : ∀ β z, (Φ β).eval z = ∑ p, a β p * z ^ c p :=
    fun β z => eval_selfReferencePolynomial Q β () z
  -- the equation of the point of contact, as a sum over the productions
  let F : ℝ → ℝ → ℝ := fun β z => ∑ p, a β p * ((c p : ℝ) - 1) * z ^ c p
  have hF : ∀ β z, z * (derivative (Φ β)).eval z - (Φ β).eval z = F β z :=
    fun β z => mul_eval_derivative_sub_eval_selfReferencePolynomial Q β () z
  have hcoeff : ∀ β n, 0 ≤ (Φ β).coeff n := fun β =>
    coeff_selfReferencePolynomial_nonneg (fun p => (hQ () p).le) β
  have hcoeff0 : ∀ β, 0 < (Φ β).coeff 0 := fun β => by
    obtain ⟨p, hp⟩ := h0
    exact hp ▸ coeff_selfReferencePolynomial_pos (hQ ()) β p
  have hex : ∀ β, ∃ y, 0 < y ∧ (Φ β).eval y = y * (derivative (Φ β)).eval y := fun β => by
    obtain ⟨p, hp⟩ := h2
    exact exists_eval_eq_mul_eval_derivative (hcoeff β) (hcoeff0 β) hp
      (coeff_selfReferencePolynomial_pos (hQ ()) β p)
  choose y hy using hex
  have hyu : ∀ β z, 0 < z ∧ (Φ β).eval z = z * (derivative (Φ β)).eval z → z = y β := fun β z hz =>
    eq_of_eval_eq_mul_eval_derivative (hcoeff β) (hcoeff0 β) hz.1.le (hy β).1.le hz.2 (hy β).2
  have hFy : ∀ β, F β (y β) = 0 := fun β => by rw [← hF, ← (hy β).2, sub_self]
  have hval : ∀ β, G.pressure Q () β =
      ((Real.log ((Φ β).eval (y β) / y β) : ℝ) : EReal) := by
    intro β
    have hpoly : G.selfReferencePolynomial (fun R p => Q R p ^ β) 1 () = Φ β := by
      simp only [Φ, selfReferencePolynomial, Real.rpow_one]
    rw [pressure_eq_pressure_rpow hQ () β, ← hpoly]
    exact pressure_one_eq_log_of_tangentPoint (W := fun R p => Q R p ^ β)
      (fun R p => Real.rpow_pos_of_pos (hQ R p) β) h0 (hy β).1 (by rw [hpoly]; exact (hy β).2)
  have hreal : ∀ β, G.realPressure Q () β = Real.log ((Φ β).eval (y β) / y β) :=
    fun β => congrArg EReal.toReal (hval β)
  have hΦ : ∀ β, 0 < (Φ β).eval (y β) := by
    intro β
    obtain ⟨p, hp⟩ := h0
    rw [hev]
    refine Finset.sum_pos (fun q _ => mul_pos (ha β q) (pow_pos (hy β).1 _)) ⟨p, Finset.mem_univ p⟩
  -- the point of contact moves analytically
  have hyan : ∀ β, AnalyticAt ℝ y β := fun β => analyticAt_tangentPoint (hQ ()) (hy β)
    fun β z hz h => hyu β z ⟨hz, h⟩
  have hPan : ∀ β, AnalyticAt ℝ (G.realPressure Q ()) β := by
    intro β
    have hfun : G.realPressure Q () = fun β => Real.log ((∑ p, a β p * y β ^ c p) / y β) :=
      funext fun β => by rw [hreal, hev]
    rw [hfun]
    refine AnalyticAt.log (AnalyticAt.div ?_ (hyan β) (hy β).1.ne')
      (div_pos (by rw [← hev]; exact hΦ β) (hy β).1)
    exact Finset.analyticAt_fun_sum _ fun p _ => (analyticAt_const_rpow (hQ () p) β).mul
      ((hyan β).pow _)
  refine ⟨y, fun β => ?_⟩
  have hy0 := (hy β).1
  have hdval : (derivative (Φ β)).eval (y β) = (Φ β).eval (y β) / y β := by
    rw [eq_div_iff hy0.ne', (hy β).2]; ring
  -- the vector of the production masses at the point of contact
  set ν : G.Production () → ℝ := fun p => a β p * y β ^ c p / (Φ β).eval (y β) with hν
  have hνpos : ∀ p, 0 < ν p := fun p =>
    div_pos (mul_pos (ha β p) (pow_pos hy0 _)) (hΦ β)
  have hνsum : ∑ p, ν p = 1 := by
    rw [hν, ← Finset.sum_div, ← hev]; exact div_self (hΦ β).ne'
  have hνc : ∑ p, ν p * (c p : ℝ) = 1 := by
    have h1 : ∑ p, ν p * ((c p : ℝ) - 1) = F β (y β) / (Φ β).eval (y β) := by
      simp only [F]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => by rw [hν]; ring
    rw [hFy, zero_div] at h1
    have h2 : ∑ p, ν p * ((c p : ℝ) - 1) = ∑ p, ν p * (c p : ℝ) - ∑ p, ν p := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
    linarith
  -- the derivative of the pressure, read at a fixed point of contact
  have hPder : HasDerivAt (G.realPressure Q ()) (∑ p, ν p * Real.log (Q () p)) β :=
    hasDerivAt_log_eval_div_tangentPoint (hQ ()) hy hreal (hPan β).differentiableAt
  have hgap : G.tangentIntercept Q () β = InformationTheory.EntropyRate.entropy ν := by
    rw [G.tangentIntercept_eq, ConvexPressure.gap_eq_of_hasDerivAt hPder, hreal,
      InformationTheory.EntropyRate.entropy]
    have hlog : ∀ p, ν p * Real.log (ν p) = β * (ν p * Real.log (Q () p)) +
        Real.log (y β) * (ν p * (c p : ℝ)) - Real.log ((Φ β).eval (y β)) * ν p := by
      intro p
      have : Real.log (ν p) = β * Real.log (Q () p) + (c p : ℝ) * Real.log (y β) -
          Real.log ((Φ β).eval (y β)) := by
        rw [hν]
        simp only
        rw [Real.log_div (mul_pos (ha β p) (pow_pos hy0 _)).ne' (hΦ β).ne',
          Real.log_mul (ha β p).ne' (pow_pos hy0 _).ne', Real.log_pow]
        congr 2
        exact Real.log_rpow (hQ () p) β
      rw [this]; ring
    rw [Finset.sum_congr rfl fun p _ => hlog p, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hνsum, hνc,
      Real.log_div (hΦ β).ne' hy0.ne']
    ring
  refine ⟨⟨hy0, fun z hz => ⟨fun h => hyu β z ⟨hz, h⟩, fun h => h ▸ (hy β).2⟩⟩, ?_, hPan β, hgap,
    ?_⟩
  · change _ = ((Real.log ((derivative (Φ β)).eval (y β)) : ℝ) : EReal)
    rw [hdval, hval β]
  · rw [hgap]
    obtain ⟨p, hp⟩ := h0
    obtain ⟨q, hq⟩ := h2
    have : Nontrivial (G.Production ()) := ⟨p, q, fun h => by rw [h] at hp; omega⟩
    exact InformationTheory.EntropyRate.entropy_pos hνpos hνsum

/-- **The pressure of one branching rule that references only itself.** Let `R` reference no other
rule, with a production that does not reference it and one that references it at least twice, at
strictly positive rows `Q`. Write `F` for the self-reference polynomial of `R` at the order `β`.
There is a function `y` of the order such that at every real `β`: `y β` is the unique positive root
of `F(z) = z F'(z)`; the pressure from `R` is `log F'(y β)`; the pressure is real-analytic at `β`;
and `h(β) = 𝒫(β) − β𝒫'(β)` is the entropy of the vector `Q(p|R)^β (y β)^{c_p} / F(y β)` over the
productions of `R`, which is strictly positive. -/
theorem exists_tangentPoint_pressure_eq_log {Q : G.ProdFun} (hQ : ∀ R p, 0 < Q R p) {R : V}
    (hcl : ∀ (p : G.Production R) T, T ≠ R → G.mult R p T = 0) (h0 : ∃ p, G.mult R p R = 0)
    (h2 : ∃ p, 2 ≤ G.mult R p R) :
    ∃ y : ℝ → ℝ, ∀ β : ℝ,
      (0 < y β ∧ ∀ z : ℝ, 0 < z →
        ((G.selfReferencePolynomial Q β R).eval z =
          z * (derivative (G.selfReferencePolynomial Q β R)).eval z ↔ z = y β)) ∧
      G.pressure Q R β = ((Real.log
        ((derivative (G.selfReferencePolynomial Q β R)).eval (y β)) : ℝ) : EReal) ∧
      AnalyticAt ℝ (G.realPressure Q R) β ∧
      G.tangentIntercept Q R β =
        InformationTheory.EntropyRate.entropy (fun p => Q R p ^ β * y β ^ G.mult R p R /
          (G.selfReferencePolynomial Q β R).eval (y β)) ∧
      0 < G.tangentIntercept Q R β := by
  let f : Unit → V := fun _ => R
  have hf : Function.Injective f := fun _ _ _ => rfl
  have hc : ∀ w (p : G.Production (f w)) T, G.mult (f w) p T ≠ 0 → ∃ w', f w' = T :=
    fun _ p T h => ⟨(), by by_contra hT; exact h (hcl p T (Ne.symm hT))⟩
  have hQ' : ∀ R p, 0 ≤ Q R p := fun R p => (hQ R p).le
  obtain ⟨y, hy⟩ := exists_tangentPoint_pressure_eq_log_unit (G := G.comapRules f)
    (Q := fun w p => Q (f w) p) (fun w p => hQ (f w) p) h0 h2
  refine ⟨y, fun β => ?_⟩
  have h := hy β
  rw [← pressure_comapRules hf hc hQ' () β, tangentIntercept_eq,
    ← realPressure_comapRules hf hc hQ' (), ← tangentIntercept_eq] at h
  exact h

end Skeleton

end PricedGrammars
