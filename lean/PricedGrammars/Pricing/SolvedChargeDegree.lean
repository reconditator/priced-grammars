/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.FieldTheory.IsolatedZeroDegree
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.ChargedSolveFaceAnalytic
import PricedGrammars.Pricing.ClosedShareProductiveSupport
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Pricing.SolvedChargeAlgebraic

/-!
# The degree of the solved charge over its data

At a positive charge and shares positive at every production, both with values in a field `K` of
real data (the rational numbers are the first case), the solved charges of all rules of a productive
skeleton generate over `K` a field of degree at most `(1 + ∑_R n_R)^|V|`, where `n_R` is the number
of productions of `R` and `|V|` the number of rules. So every solved charge, and every probability
of the pricing output, has degree at most that number over `K`.

The pricing equation is cleared of its denominators rule by rule: at the rule `R` it becomes a
polynomial equation of total degree at most `n_R` in the solved charges alone. Its left-hand side is
the residual `x_R − Φ_{γ,m}(x)(R)` times a factor that is positive at the solved charge, and the
residual has an invertible derivative there, so the cleared system is locally onto.

## Main definitions

* `PricedGrammars.Skeleton.ruleChargePoly`: a production charge as a polynomial in the rules.
* `PricedGrammars.Skeleton.clearedPoly`: the pricing equation at a rule, cleared of denominators.

## Main results

* `Skeleton.finrank_adjoin_le_of_isUnit`: the bound at a nonnegative fixed point where one minus the
  tangent map is invertible.
* `Skeleton.finrank_adjoin_chargedLfp_le`: the bound on a productive skeleton at shares positive at
  every production.
* `Skeleton.finrank_adjoin_chargedLfp_le_of_isClosedShare`: the bound at a closed share vector whose
  support skeleton is productive.
* `Skeleton.natDegree_minpoly_chargedLfp_le`, `Skeleton.natDegree_minpoly_chart_le`: the bound for
  one solved charge and for one probability of the pricing output.
* `Skeleton.natDegree_minpoly_chargedLfp_le_of_isClosedShare_of_isProductive`: the bound at a closed
  share vector, for the least fixed point at every rule that is productive in the support skeleton.

## Modeling decisions

* The data lie in the range of `algebraMap K ℝ`, with `K` a field.
* The degree is that of the intermediate field `IntermediateField.adjoin K (Set.range Γ)`.

## Scope

Finite skeletons. The bound is an upper bound; it is not claimed sharp, and no algorithm for the
minimal polynomial is given.

## Tags

solved charge, pricing equation, degree, algebraic number, field of data
-/

@[expose] public section

noncomputable section

open MvPolynomial Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

section Poly

variable {K : Type*} [Field K]

/-- The production charge `γ_p + ∑_S c_p(S)·x_S` as a polynomial in the solved charges. -/
def ruleChargePoly (γq : ∀ R, G.Production R → K) {R : V} (p : G.Production R) :
    MvPolynomial V K :=
  C (γq R p) + ∑ S, C (G.mult R p S : K) * X S

open scoped Classical in
/-- The pricing equation at the rule `R` cleared of its denominators:
`x_R · ∑_p m_p ∏_{q ≠ p} γ_x(q) − n_R ∏_q γ_x(q)`. -/
def clearedPoly (γq mq : ∀ R, G.Production R → K) (R : V) : MvPolynomial V K :=
  X R * ∑ p, C (mq R p) * ∏ q ∈ Finset.univ.erase p, G.ruleChargePoly γq q -
    C (G.n R : K) * ∏ q : G.Production R, G.ruleChargePoly γq q

variable {G}

/-- A production charge has total degree at most one. -/
theorem totalDegree_ruleChargePoly_le (γq : ∀ R, G.Production R → K) {R : V}
    (p : G.Production R) : (G.ruleChargePoly γq p).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine totalDegree_finsetSum_le fun S _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, totalDegree_X]

/-- The cleared pricing equation at `R` has total degree at most the number of productions
of `R`. -/
theorem totalDegree_clearedPoly_le (γq mq : ∀ R, G.Production R → K) (R : V) :
    (G.clearedPoly γq mq R).totalDegree ≤ G.n R := by
  classical
  have hprod : ∀ s : Finset (G.Production R),
      (∏ q ∈ s, G.ruleChargePoly γq q).totalDegree ≤ s.card := fun s =>
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun q _ =>
      totalDegree_ruleChargePoly_le γq q).trans_eq (by simp))
  have hn : (Finset.univ : Finset (G.Production R)).card = G.n R := rfl
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_mul _ _).trans ?_))
  · rw [totalDegree_X]
    have h1 : (∑ p, C (mq R p) * ∏ q ∈ Finset.univ.erase p,
        G.ruleChargePoly γq q).totalDegree ≤ G.n R - 1 := by
      refine totalDegree_finsetSum_le fun p _ => (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (hprod _).trans_eq ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), hn]
    have h2 := G.n_ne_zero R
    omega
  · rw [totalDegree_C, zero_add]
    exact (hprod _).trans_eq hn

variable [Algebra K ℝ]

/-- The production-charge polynomial takes the production charge as its value. Here the charge is
the image in `ℝ` of the family over the field of data `K` that gives the coefficients. -/
theorem aeval_ruleChargePoly {γ : G.ProdFun} {γq : ∀ R, G.Production R → K}
    (hγq : ∀ R p, γ R p = algebraMap K ℝ (γq R p)) (x : V → ℝ) {R : V} (p : G.Production R) :
    aeval x (G.ruleChargePoly γq p) = G.prodCharge γ x p := by
  simp [ruleChargePoly, prodCharge, hγq]

/-- Where the production charges of the rule do not vanish and their share-weighted reciprocals have
a nonzero sum, the cleared pricing equation is the residual times the product of the production
charges and that sum. Here the charge and the shares are the images in `ℝ` of the two families over
the field of data `K` that give the coefficients. -/
theorem aeval_clearedPoly {γ m : G.ProdFun} {γq mq : ∀ R, G.Production R → K}
    (hγq : ∀ R p, γ R p = algebraMap K ℝ (γq R p)) (hmq : ∀ R p, m R p = algebraMap K ℝ (mq R p))
    {x : V → ℝ} {R : V} (hx : ∀ p : G.Production R, G.prodCharge γ x p ≠ 0)
    (hS : ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ ≠ 0) :
    aeval x (G.clearedPoly γq mq R) =
      (∏ q : G.Production R, G.prodCharge γ x q) *
        (∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹) *
          (x R - G.chargedPhiAtShares γ m x R) := by
  classical
  have h1 : ∀ p : G.Production R, ∏ q ∈ Finset.univ.erase p, G.prodCharge γ x q =
      (∏ q : G.Production R, G.prodCharge γ x q) * (G.prodCharge γ x p)⁻¹ := fun p => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), mul_comm, inv_mul_cancel_left₀ (hx p)]
  simp only [clearedPoly, map_sub, map_mul, map_sum, map_prod, aeval_X, aeval_C, map_natCast,
    aeval_ruleChargePoly hγq, ← hmq, h1]
  rw [chargedPhiAtShares, mul_sub, mul_assoc _ _ (_ / _), mul_div_cancel₀ _ hS]
  congr 1
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  · ring

/-- **The degree of a nonsingular fixed point over its data.** Let `Γ` be a nonnegative fixed point
of the charged operator at a positive charge and nonnegative shares with a positive one at every
rule, both with values in the field of data `K`, at which one minus the tangent map is invertible.
Then the values of `Γ` generate over `K` a field of degree at most `(1 + ∑_R n_R)^|V|`. -/
theorem finrank_adjoin_le_of_isUnit [DecidableEq V] {γ m : G.ProdFun}
    (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (hγ : G.IsPositiveCharge γ)
    (hm0 : ∀ R p, 0 ≤ m R p) (hm : ∀ R, ∃ p, 0 < m R p) {Γ : V → ℝ}
    (hfix : G.IsNonnegFixedPoint γ m Γ) (hJ : IsUnit (1 - G.tangentMap γ m Γ)) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range Γ)) ∧
      Module.finrank K (IntermediateField.adjoin K (Set.range Γ)) ≤
        (1 + ∑ R, G.n R) ^ Fintype.card V := by
  choose γq hγq using hγq
  choose mq hmq using hmq
  refine finrank_adjoin_le_of_approach (G.clearedPoly γq mq) G.n
    (totalDegree_clearedPoly_le γq mq) Γ fun y => ?_
  let r : (V → ℝ) → V → ℝ := fun x => x - G.chargedPhiAtShares γ m x
  let F : (V → ℝ) → V → ℝ := fun x R => (∏ q : G.Production R, G.prodCharge γ x q) *
    ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹
  have hL : ∀ R (p : G.Production R), 0 < G.prodCharge γ Γ p := fun _ p =>
    prodCharge_pos_of_pos_charge hγ hfix.1 p
  have hcL : ∀ R (p : G.Production R), Continuous fun x : V → ℝ => G.prodCharge γ x p :=
    fun R p => by unfold prodCharge; fun_prop
  have hcS : ∀ R, ContinuousAt (fun x : V → ℝ => ∑ p : G.Production R,
      m R p * (G.prodCharge γ x p)⁻¹) Γ := fun R =>
    tendsto_finsetSum _ fun p _ => (((hcL R p).continuousAt.inv₀ (hL R p).ne').const_mul _)
  have hS : ∀ R, 0 < ∑ p : G.Production R, m R p * (G.prodCharge γ Γ p)⁻¹ := fun R =>
    sum_shares_mul_inv_prodCharge_pos hγ hm0 hm hfix R
  have hF : ContinuousAt F Γ := continuousAt_pi.2 fun R =>
    (tendsto_finsetProd _ fun q _ => (hcL R q).continuousAt).mul (hcS R)
  have hFpos : ∀ R, 0 < F Γ R := fun R => mul_pos (Finset.prod_pos fun q _ => hL R q) (hS R)
  have hr0 : r Γ = 0 := funext fun R => by simp [r, hfix.2 R]
  let A := (Matrix.toLinearEquiv' (1 - G.tangentMap γ m Γ) hJ.invertible).toContinuousLinearEquiv
  have hder : HasStrictFDerivAt r (A : (V → ℝ) →L[ℝ] V → ℝ) Γ := by
    have han : AnalyticAt ℝ r Γ :=
      (ChargedSolveFaceAnalytic.analyticAt_residual_of_nonneg (G := G) (q₀ := ((γ, m), Γ)) hL hm0
        hm).comp_of_eq (f := fun x : V → ℝ => ((γ, m), x))
        (analyticAt_const.prod analyticAt_id) rfl
    have h1 := han.hasStrictFDerivAt
    rw [(ChargedSolveFaceAnalytic.hasFDerivAt_residual_of_nonneg hγ hm0 hm hfix.1).fderiv] at h1
    exact h1
  let g := hder.localInverse r A Γ
  let v : V → ℝ := fun R => y R / F Γ R
  have hv : Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝 (r Γ)) := by
    rw [hr0]
    have h1 : Continuous fun t : ℝ => t • v := by fun_prop
    exact (h1.tendsto' 0 0 (zero_smul ℝ v)).mono_left nhdsWithin_le_nhds
  have hx : Tendsto (fun t : ℝ => g (t • v)) (𝓝[≠] 0) (𝓝 Γ) := hder.localInverse_tendsto.comp hv
  refine ⟨fun t => g (t • v), fun t R => F (g (t • v)) R * v R, hx,
    tendsto_pi_nhds.2 fun R => ?_, ?_⟩
  · have h1 := ((tendsto_pi_nhds.1 (hF.tendsto.comp hx)) R).mul_const (v R)
    rwa [show F Γ R * v R = y R from mul_div_cancel₀ _ (hFpos R).ne'] at h1
  · have h1 : ∀ᶠ x in 𝓝 Γ, ∀ R, (∀ p : G.Production R, G.prodCharge γ x p ≠ 0) ∧
        ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ ≠ 0 :=
      eventually_all.2 fun R => (eventually_all.2 fun p =>
        (hcL R p).continuousAt.eventually_ne (hL R p).ne').and
          ((hcS R).eventually_ne (hS R).ne')
    filter_upwards [hx.eventually h1, hv.eventually hder.eventually_right_inverse] with t ht hrt R
    rw [aeval_clearedPoly (fun R p => (hγq R p).symm) (fun R p => (hmq R p).symm) (ht R).1
      (ht R).2]
    have h2 : g (t • v) R - G.chargedPhiAtShares γ m (g (t • v)) R = t * v R := congrFun hrt R
    rw [h2]
    simp only [F]
    ring

/-- **The degree of the solved charges over their data** (the open share region). On a productive
skeleton, at a positive charge and shares positive at every production, both with values in the
field of data `K`, the solved charges of all rules generate over `K` a field of degree at most
`(1 + ∑_R n_R)^|V|`. -/
theorem finrank_adjoin_chargedLfp_le (hG : G.Productive) {γ m : G.ProdFun}
    (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range (G.chargedLfp γ m))) ∧
      Module.finrank K (IntermediateField.adjoin K (Set.range (G.chargedLfp γ m))) ≤
        (1 + ∑ R, G.n R) ^ Fintype.card V := by
  classical
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  refine finrank_adjoin_le_of_isUnit hγq hmq hγ (fun R p => (hm R p).le) (fun R => ?_) hfix
    ((ChargedSolveAnalytic.solve_regularity G hG).2.2.2.2.2 γ m hγ hm _ hfix).2.2.2
  obtain ⟨p⟩ : Nonempty (G.Production R) := G.nonempty R
  exact ⟨p, hm R p⟩

/-- **The degree of the solved charges over their data on a closed face.** At a positive charge and
a closed share vector, zeros allowed, whose support skeleton is productive, both with values in the
field of data `K`, the solved charges of all rules generate over `K` a field of degree at most
`(1 + ∑_R n_R)^|V|`. -/
theorem finrank_adjoin_chargedLfp_le_of_isClosedShare {γ m : G.ProdFun}
    (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShare m) (hface : (G.maskSub hm.support).Productive) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range (G.chargedLfp γ m))) ∧
      Module.finrank K (IntermediateField.adjoin K (Set.range (G.chargedLfp γ m))) ≤
        (1 + ∑ R, G.n R) ^ Fintype.card V := by
  classical
  exact finrank_adjoin_le_of_isUnit hγq hmq hγ hm.1 hm.exists_pos
    (G.isNonnegFixedPoint_chargedLfp_of_isClosedShare γ hγ m hm hface)
    (Matrix.isUnit_one_sub_of_realRadius_lt_one
      (ChargedSolveFaceAnalytic.solve_face_regularity G γ m hγ hm hface).1)

/-- The probabilities of the pricing output lie in the field the solved charges generate over `K`,
at a charge and shares with values in `K`. -/
theorem chart_mem_adjoin_chargedLfp {γ m : G.ProdFun}
    (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (R : V) (p : G.Production R) :
    G.chart γ m R p ∈ IntermediateField.adjoin K (Set.range (G.chargedLfp γ m)) := by
  set E := IntermediateField.adjoin K (Set.range (G.chargedLfp γ m))
  have hΓ : ∀ S, G.chargedLfp γ m S ∈ E := fun S =>
    IntermediateField.subset_adjoin K _ ⟨S, rfl⟩
  have hdata : ∀ x ∈ Set.range (algebraMap K ℝ), x ∈ E := by
    rintro _ ⟨k, rfl⟩
    exact E.algebraMap_mem k
  have h1 : G.chart γ m R p = m R p * G.chargedLfp γ m R /
      ((G.n R : ℝ) * G.prodCharge γ (G.chargedLfp γ m) p) := rfl
  rw [h1, prodCharge]
  exact div_mem (mul_mem (hdata _ (hmq R p)) (hΓ R)) (mul_mem (natCast_mem E _)
    (add_mem (hdata _ (hγq R p)) (sum_mem fun S _ => mul_mem (natCast_mem E _) (hΓ S))))

/-- An element of a finite extension has degree at most that of the extension. -/
theorem natDegree_minpoly_le_finrank_of_mem {E : IntermediateField K ℝ} [FiniteDimensional K E]
    {x : ℝ} (hx : x ∈ E) : (minpoly K x).natDegree ≤ Module.finrank K E := by
  have h1 := minpoly.natDegree_le (A := K) (⟨x, hx⟩ : E)
  rwa [IntermediateField.minpoly_eq] at h1

/-- **The degree of one solved charge** over the field of its data is at most `(1 + ∑_R n_R)^|V|`,
on a productive skeleton at a positive charge and shares positive at every production. -/
theorem natDegree_minpoly_chargedLfp_le (hG : G.Productive) {γ m : G.ProdFun}
    (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (R : V) :
    (minpoly K (G.chargedLfp γ m R)).natDegree ≤ (1 + ∑ R, G.n R) ^ Fintype.card V := by
  obtain ⟨h1, h2⟩ := finrank_adjoin_chargedLfp_le hG hγq hmq hγ hm
  exact (natDegree_minpoly_le_finrank_of_mem
    (IntermediateField.subset_adjoin K _ (Set.mem_range_self R))).trans h2

/-- **The degree of one probability of the pricing output** over the field of the data is at most
`(1 + ∑_R n_R)^|V|`, on a productive skeleton at a positive charge and shares positive at every
production. -/
theorem natDegree_minpoly_chart_le (hG : G.Productive) {γ m : G.ProdFun}
    (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (R : V) (p : G.Production R) :
    (minpoly K (G.chart γ m R p)).natDegree ≤ (1 + ∑ R, G.n R) ^ Fintype.card V := by
  obtain ⟨h1, h2⟩ := finrank_adjoin_chargedLfp_le hG hγq hmq hγ hm
  exact (natDegree_minpoly_le_finrank_of_mem
    (chart_mem_adjoin_chargedLfp hγq hmq R p)).trans h2

/-- **The degree of a finite least fixed point at a closed share vector.** At a positive charge and
a closed share vector, zeros allowed and nothing asked of its support skeleton, the least fixed
point at every rule that is productive in the support skeleton has degree at most
`(1 + ∑_R n_R)^|V|` over the field of the data. -/
theorem natDegree_minpoly_chargedLfp_le_of_isClosedShare_of_isProductive {γ m : G.ProdFun}
    (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShare m) {R : V} (hR : (G.maskSub hm.support).IsProductive R) :
    (minpoly K (G.chargedLfp γ m R)).natDegree ≤ (1 + ∑ R, G.n R) ^ Fintype.card V := by
  classical
  have hK := G.restrictToKept_isPreconditioned_productive (G.supportMask m)
    ((G.maskPresentation hm.support).isProductive_iff.1 hR)
  rw [chargedLfp_eq_productiveSupport_chargedLfp hγ hm hR]
  refine (natDegree_minpoly_chargedLfp_le hK.2 ?_ ?_ ?_ ?_ _).trans ?_
  · exact fun T p => hγq T.1 p.1
  · intro T p
    obtain ⟨q, hq⟩ := hmq T.1 p.1
    refine ⟨((G.keptProductiveMask (G.supportMask m) T.1).card : K) / G.n T.1 * q, ?_⟩
    change _ = ((G.keptProductiveMask (G.supportMask m) T.1).card : ℝ) / G.n T.1 * m T.1 p.1
    rw [← hq]
    simp only [map_mul, map_div₀, map_natCast]
  · exact fun T p => hγ T.1 p.1
  · intro T p
    have hk : 0 < (G.keptProductiveMask (G.supportMask m) T.1).card :=
      Finset.card_pos.2 ⟨p.1, p.2⟩
    exact mul_pos (div_pos (Nat.cast_pos.2 hk)
        (Nat.cast_pos.2 (hk.trans_le (Finset.card_le_univ _))))
      ((G.mem_supportMask m p.1).1 ((G.mem_keptProductiveMask _).1 p.2).1)
  · refine (Nat.pow_le_pow_left (Nat.add_le_add_left ?_ 1) _).trans
      (Nat.pow_le_pow_right (by omega) (Fintype.card_subtype_le _))
    refine (Finset.sum_le_sum fun T _ => ?_).trans ((Finset.sum_coe_sort _ G.n).trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _))
    exact Fintype.card_subtype_le _

end Poly

end Skeleton

end PricedGrammars
