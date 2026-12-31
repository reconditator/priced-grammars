/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.Visitation.CountFlow
public import PricedGrammars.Estimation.ShareAtCountsClosed
public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Pricing.GatedShare
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.CorpusStrongLaw
import PricedGrammars.Estimation.CountTest
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Sweep.CutSkeletonLaw

/-!
# The plug-in estimate: count system, count ratios, likelihood and consistency

For a corpus of complete derivations (with positive provenance weights) on a grammar,
read on the priced skeleton of either arm (the grammar itself or its cut skeleton), at a positive
charge:

* the count system of the corpus counts is solved by its Neumann solve, and every solution agrees
  with it on the visited rules;
* the plug-in estimate (the share map at counts read at that solution) has re-priced solved charges
  equal, on the visited rules, to exactly that solution, and its re-priced output at a visited rule
  is the count ratio `cnt(p)/cnt(R)`, whatever the charge;
* the plug-in estimate maximises the weighted complete-derivation likelihood among closed share
  vectors with productive support;
* the shares read off by the chart are continuous along converging strictly positive subcritical
  laws, and, for independent draws from the law at a share vector `m_true`, the plug-in estimate of
  the unweighted corpora of the first `n` draws converges to `m_true` almost surely.

## Main results

* `Skeleton.Corpus.summable_countMatrix_pow` — the powers of the count matrix of a corpus
  are entrywise summable, on either arm.
* `Skeleton.summable_countMatrix_pow_of_anchored` — a flow conserving root mass `𝟙_s` and
  anchored at it has entrywise summable count-matrix powers, on either arm.
* `Skeleton.le_of_chargedPhiAtShares_eq_on` — comparison of two fixed points on a
  support-closed set of rules.
* `Skeleton.chargedLfp_shareAtCounts_eq`, `Skeleton.chart_shareAtCounts_eq` — the solve at the
  shares of a count-system solution is that solution, and the chart there is the count ratio, on the
  rules of positive mass, when the support of the counts is closed under reference and the shares
  have productive support.
* `Skeleton.Corpus.repricedChargedLfp_plugIn`,
  `Skeleton.Corpus.repricedOutput_plugIn` — the re-priced solved charges of the plug-in
  estimate of a corpus are the count-system solution and its re-priced output is the count ratio, on
  the visited rules (it is a closed share vector with the data support,
  `Skeleton.Corpus.plugIn_isClosedShare_supportMask`).
* `Skeleton.prod_rpow_le_prod_rpow_self` — the finite Gibbs inequality.
* `Skeleton.Corpus.plugIn_maximizes_likelihood` — the plug-in estimate is a maximum-likelihood
  share vector.
* `Skeleton.tendsto_chartInv_of_tendsto`, `Skeleton.cutIf_tendsto_chartInv` —
  continuity of the shares read off by the chart along converging laws.
* `Skeleton.ae_tendsto_plugIn` — strong consistency of the plug-in estimate.

## Modeling decisions

* **The skeleton is a parameter.** The count-system and fixed-point facts are proved for any
  skeleton `H` and any nonnegative count vector whose support is closed under reference; the cut
  skeleton has the productions of `G`, so the corpus facts are read on either arm. Existence and
  uniqueness (on the rules of positive mass) of a count-system solution with summable powers and
  closed support are another module's lemmas
  (`Skeleton.isCountSystemSolution_countSystemSolution`,
  `Skeleton.eq_countSystemSolution_of_isCountSystemSolution`, of `CorpusCounts`).
* **The likelihood is a product of real powers.** A derivation's probability is raised to its
  provenance weight; the product of the weighted probabilities is rewritten as
  `Π_{R,p} Q(p|R)^{cnt(p)}` and compared rule by rule.

## Scope

* The consistency statement is for unweighted corpora drawn independently from the law at a share
  vector; it uses only the strong law for the count ratios.
* The likelihood comparison is against closed share vectors with productive support on the priced
  skeleton; at other points the drawn rows are junk values and are not compared.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-! ### The count system on an arbitrary skeleton -/

/-! ### The count matrix of a corpus -/

section CorpusCountMatrix

variable [DecidableEq V] {G : Skeleton V} {s : V}

/-- At nonnegative counts, the count matrix of the priced skeleton (either arm) is entrywise at most
that of `G`. -/
theorem countMatrix_cutIf_le (G : Skeleton V) (cut : Bool) {N : G.ProdFun}
    (hN : ∀ R (p : G.Production R), 0 ≤ N R p) (R S : V) :
    (G.cutIf cut).countMatrix N R S ≤ G.countMatrix N R S := by
  change (∑ p : G.Production R, N R p * ((G.cutIf cut).mult R p S : ℝ)) / G.ruleMass N R ≤
    (∑ p : G.Production R, N R p * (G.mult R p S : ℝ)) / G.ruleMass N R
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_)
    (Finset.sum_nonneg fun p _ => hN R p)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.cutIf_mult_le cut p S))
    (hN R p)

namespace Corpus

/-- On a grammar the weighted visit count of a rule in a corpus is its rule count. -/
theorem sum_weight_derivVisits_eq_ruleCount (c : G.Corpus s) (R : V) :
    ∑ i, c.weight i * (DerivationLaw.derivVisits G (c.tree i) R).toReal = c.ruleCount R := by
  rw [ruleCount_apply]
  simp only [count_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← CountFlow.sum_derivProductionCount_eq_derivVisits G (c.tree i),
    ENNReal.toReal_sum fun p _ => CountFlow.derivProductionCount_ne_top G p (c.tree i)]

/-- On a grammar the count matrix of a corpus is the mean matrix of its relative
frequencies. -/
theorem countMatrix_eq_meanMatrix (c : G.Corpus s) :
    G.countMatrix c.count = G.meanMatrix (CountFlow.countFreq G
      (fun _ q => ∑ i, c.weight i * (DerivationLaw.derivProductionCount G q (c.tree i)).toReal)
      (fun S => ∑ i, c.weight i * (DerivationLaw.derivVisits G (c.tree i) S).toReal)) := by
  funext R S
  rw [countMatrix_apply, meanMatrix_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [CountFlow.countFreq, sum_weight_derivVisits_eq_ruleCount c]
  change c.count R p * _ / c.ruleCount R = _
  split_ifs with h
  · rw [h, div_zero, zero_mul]
  · rw [div_mul_eq_mul_div, count_apply]

/-- **The powers of the count matrix of a corpus are entrywise summable**, on either arm, on a
grammar. -/
theorem summable_countMatrix_pow (c : G.Corpus s) (cut : Bool) (i j : V) :
    Summable fun k => ((G.cutIf cut).countMatrix c.count ^ k) i j := by
  have hG' : ∀ i j, Summable fun k => (G.countMatrix c.count ^ k) i j := by
    by_cases hc : Nonempty (Fin c.size)
    · have : Nonempty V := ⟨s⟩
      rw [c.countMatrix_eq_meanMatrix]
      exact Matrix.summable_pow_apply_of_spectralRadius_lt_one
        (CountFlow.spectralRadius_lt_one_of_corpus G c.weight c.weight_pos c.tree)
    · have h0 : G.countMatrix c.count = 0 := by
        funext R S
        rw [countMatrix_apply]
        have : ∀ p : G.Production R, c.count R p = 0 := fun p => by
          rw [count_apply]
          exact Finset.sum_eq_zero fun i _ => absurd ⟨i⟩ hc
        rw [ruleMass_apply]
        simp only [this, zero_mul, Finset.sum_const_zero, zero_div, Matrix.zero_apply]
      intro i j
      rw [h0]
      refine (summable_nat_add_iff 1).mp ?_
      simp only [pow_succ, mul_zero, Matrix.zero_apply]
      exact summable_zero
  have hnn : ∀ R S, 0 ≤ (G.cutIf cut).countMatrix c.count R S := fun R S =>
    countMatrix_nonneg (G.cutIf cut) (N := c.count) (fun R p => c.count_nonneg R p) R S
  refine Summable.of_nonneg_of_le (fun k => Matrix.pow_apply_nonneg hnn k i j)
    (fun k => Matrix.pow_apply_le_of_entrywise_le hnn
      (fun R S => G.countMatrix_cutIf_le cut (fun R p => c.count_nonneg R p) R S) k i j)
    (hG' i j)

end Corpus

end CorpusCountMatrix

/-! ### Fixed points on a support-closed set of rules -/

section FixedPoints

variable (H : Skeleton V)

/-- **Comparison of fixed points on a support-closed set.** Let `U` be a set of rules such that
every rule referenced by a production of positive share at a rule of `U` is in `U`. If two
nonnegative states are fixed by the charged operator on `U`, and the second is positive on `U`, then
the first is below the second on `U`. Here `γ` is a positive charge and every share in `m` is
nonnegative. -/
theorem le_of_chargedPhiAtShares_eq_on {γ m : H.ProdFun} (hγ : H.IsPositiveCharge γ)
    (hm : ∀ R (p : H.Production R), 0 ≤ m R p) (U : V → Prop)
    (hU : ∀ R, U R → ∀ p : H.Production R, 0 < m R p → ∀ S, H.mult R p S ≠ 0 → U S)
    {y z : V → ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hz0 : ∀ S, 0 ≤ z S) (hy : ∀ R, U R → H.chargedPhiAtShares γ m y R = y R)
    (hz : ∀ R, U R → H.chargedPhiAtShares γ m z R = z R) (hzpos : ∀ R, U R → 0 < z R) :
    ∀ R, U R → y R ≤ z R := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨R1, hR1, hlt⟩ := hcon
  obtain ⟨R0, hR0F, hmax⟩ := Finset.exists_max_image (Finset.univ.filter U)
    (fun R => y R / z R) ⟨R1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR1⟩⟩
  have hR0 : U R0 := (Finset.mem_filter.mp hR0F).2
  set t := y R0 / z R0 with ht
  have hz0' := hzpos R0 hR0
  have ht1 : 1 < t := by
    have h1 : 1 < y R1 / z R1 := (one_lt_div (hzpos R1 hR1)).mpr hlt
    exact lt_of_lt_of_le h1 (hmax R1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR1⟩))
  have hle : ∀ S, U S → y S ≤ t * z S := fun S hS =>
    (div_le_iff₀ (hzpos S hS)).mp (hmax S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩))
  have hyR0 : y R0 = t * z R0 := by rw [ht, div_mul_cancel₀ _ hz0'.ne']
  have hypos : 0 < y R0 := by rw [hyR0]; exact mul_pos (by linarith) hz0'
  set Dy := ∑ p : H.Production R0, m R0 p * (H.prodCharge γ y p)⁻¹ with hDy
  set Dz := ∑ p : H.Production R0, m R0 p * (H.prodCharge γ z p)⁻¹ with hDz
  have hn : (0 : ℝ) < H.n R0 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (H.n_ne_zero R0))
  have hfy : (H.n R0 : ℝ) / Dy = y R0 := by
    rw [← chargedPhiAtShares_apply]; exact hy R0 hR0
  have hfz : (H.n R0 : ℝ) / Dz = z R0 := by
    rw [← chargedPhiAtShares_apply]; exact hz R0 hR0
  have hDypos : 0 < Dy := by
    by_contra h
    have : (H.n R0 : ℝ) / Dy ≤ 0 := div_nonpos_of_nonneg_of_nonpos hn.le (not_lt.mp h)
    linarith
  have hDzpos : 0 < Dz := by
    by_contra h
    have : (H.n R0 : ℝ) / Dz ≤ 0 := div_nonpos_of_nonneg_of_nonpos hn.le (not_lt.mp h)
    linarith
  -- `t·Dy = Dz` from the two fixed-point equations
  have heq : t * Dy = Dz := by
    have h1 : y R0 * Dy = H.n R0 := by rw [← hfy, div_mul_cancel₀ _ hDypos.ne']
    have h2 : z R0 * Dz = H.n R0 := by rw [← hfz, div_mul_cancel₀ _ hDzpos.ne']
    have h3 : z R0 * (t * Dy) = z R0 * Dz := by rw [h2, ← h1, hyR0]; ring
    exact mul_left_cancel₀ hz0'.ne' h3
  -- but termwise `t·m_p/γ_y(p) ≥ m_p/γ_z(p)`, strictly at a positive share
  obtain ⟨q, hq⟩ : ∃ q, 0 < m R0 q := by
    by_contra h
    push Not at h
    have : Dy = 0 := Finset.sum_eq_zero fun p _ => by
      rw [le_antisymm (h p) (hm R0 p), zero_mul]
    exact hDypos.ne' this
  have hterm : ∀ p : H.Production R0, 0 < m R0 p →
      H.prodCharge γ y p < t * H.prodCharge γ z p := by
    intro p hp
    simp only [prodCharge]
    have hsum : ∑ S, (H.mult R0 p S : ℝ) * y S ≤ t * ∑ S, (H.mult R0 p S : ℝ) * z S := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hmS : H.mult R0 p S = 0
      · simp [hmS]
      · have := hle S (hU R0 hR0 p hp S hmS)
        nlinarith [(Nat.cast_nonneg (H.mult R0 p S) : (0 : ℝ) ≤ H.mult R0 p S)]
    have hγp := hγ R0 p
    nlinarith
  have hlt' : Dz < t * Dy := by
    rw [hDz, hDy, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun p _ => ?_) ⟨q, Finset.mem_univ q, ?_⟩
    · rcases (hm R0 p).lt_or_eq with hp | hp
      · have hwz := ChargedSolveDynamics.prodCharge_pos hγ hz0 p
        have hwy := ChargedSolveDynamics.prodCharge_pos hγ hy0 p
        have h := hterm p hp
        rw [← mul_assoc, mul_comm t, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hm R0 p)
        rw [inv_le_iff_one_le_mul₀ hwz, show t * (H.prodCharge γ y p)⁻¹ * H.prodCharge γ z p =
          t * H.prodCharge γ z p / H.prodCharge γ y p by ring]
        exact (one_le_div hwy).mpr h.le
      · rw [← hp, zero_mul, zero_mul, mul_zero]
    · have hwz := ChargedSolveDynamics.prodCharge_pos hγ hz0 q
      have hwy := ChargedSolveDynamics.prodCharge_pos hγ hy0 q
      have h := hterm q hq
      rw [← mul_assoc, mul_comm t, mul_assoc]
      refine mul_lt_mul_of_pos_left ?_ hq
      rw [inv_lt_iff_one_lt_mul₀ hwz, show t * (H.prodCharge γ y q)⁻¹ * H.prodCharge γ z q =
        t * H.prodCharge γ z q / H.prodCharge γ y q by ring]
      exact (one_lt_div hwy).mpr h
  linarith

end FixedPoints

/-! ### The share map at a count-system solution -/

section CountShares

variable (H : Skeleton V)

/-- **A count-system solution is fixed by the operator of its own shares**: at a rule of positive
mass, the charged operator at the share map at counts `𝔪_x[N]` returns `x(R)`. Here `γ` is a
positive charge, the counts `N` are nonnegative and `x ≥ 0`. -/
theorem chargedPhiAtShares_shareAtCounts_eq {γ m0 N : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (hN : ∀ R (p : H.Production R), 0 ≤ N R p) {x : V → ℝ} (hx : 0 ≤ x)
    (hsol : H.IsCountSystemSolution γ N x) {R : V} (hR : 0 < H.ruleMass N R) :
    H.chargedPhiAtShares γ (H.shareAtCounts γ m0 x N) x R = x R := by
  have hS := H.sum_mul_prodChargeFun_pos hγ hx hN hR
  have hsolR := hsol R hR
  have hxR : 0 < x R := by
    rw [← hsolR] at hS
    exact pos_of_mul_pos_right hS hR.le
  have hn : (0 : ℝ) < H.n R := Nat.cast_pos.mpr (H.n_pos R)
  rw [chargedPhiAtShares_apply]
  have hterm : ∀ p : H.Production R, H.shareAtCounts γ m0 x N R p * (H.prodCharge γ x p)⁻¹ =
      (H.n R : ℝ) * N R p / (H.ruleMass N R * x R) := by
    intro p
    have hw := ChargedSolveDynamics.prodCharge_pos hγ (fun S => hx S) p
    rw [H.shareAtCounts_of_pos γ m0 x N hR, rowShareAt_apply, ← hsolR]
    change (H.n R : ℝ) * N R p * H.prodCharge γ x p / (H.ruleMass N R * x R) *
      (H.prodCharge γ x p)⁻¹ = _
    field_simp
  simp_rw [hterm]
  rw [← Finset.sum_div, ← Finset.mul_sum, ← ruleMass_apply]
  field_simp

/-- **The solve at the shares of a count-system solution is that solution on the rules of positive
mass**, when the support of the counts is closed under reference and the shares have productive
support. Here `γ` is a positive charge, the base shares `m0` are a share vector, and the counts `N`
and the solution `x` are nonnegative. -/
theorem chargedLfp_shareAtCounts_eq {γ m0 N : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (hm0 : H.IsShareVector m0) (hN : ∀ R (p : H.Production R), 0 ≤ N R
        p)
    (hclosed : ∀ R (p : H.Production R) S, 0 < N R p → H.mult R p S ≠ 0 → 0 < H.ruleMass N S)
    {x : V → ℝ} (hx : 0 ≤ x) (hsol : H.IsCountSystemSolution γ N x)
    (hface : (H.maskSub
      (H.shareAtCounts_isClosedShare hγ hm0.isClosedShare hx hN).support).Productive)
    (R : V) (hR : 0
        < H.ruleMass N R) : H.chargedLfp γ (H.shareAtCounts γ m0 x N) R = x R := by
  classical
  set m := H.shareAtCounts γ m0 x N with hm
  have hmc : H.IsClosedShare m := H.shareAtCounts_isClosedShare hγ hm0.isClosedShare hx hN
  have hW := H.isNonnegFixedPoint_chargedLfp_of_isClosedShare γ hγ m hmc hface
  have hpos : ∀ R (p : H.Production R), 0 < H.ruleMass N R → 0 < m R p → 0 < N R p :=
    fun R p hR hp => (H.shareAtCounts_pos_iff hγ hm0 hx hN R p).mp hp hR
  have hU : ∀ R, 0 < H.ruleMass N R → ∀ p : H.Production R, 0 < m R p → ∀ S, H.mult R p S ≠ 0 →
      0 < H.ruleMass N S := fun R hR p hp S hS => hclosed R p S (hpos R p hR hp) hS
  have hsupp : ∀ R, 0 < H.ruleMass N R → ∃ p, 0 < m R p := by
    intro R hR
    obtain ⟨q, hq⟩ : ∃ q, 0 < N R q := by
      by_contra h
      push Not at h
      exact (not_lt.mpr (Finset.sum_nonpos fun q _ => h q)) hR
    exact ⟨q, (H.shareAtCounts_pos_iff hγ hm0 hx hN R q).mpr fun _ => hq⟩
  have hxfix : ∀ R, 0 < H.ruleMass N R → H.chargedPhiAtShares γ m x R = x R := fun R hR =>
    H.chargedPhiAtShares_shareAtCounts_eq hγ hN hx hsol hR
  have hWfix : ∀ R, 0 < H.ruleMass N R → H.chargedPhiAtShares γ m (H.chargedLfp γ m) R =
      H.chargedLfp γ m R := fun R _ => hW.2 R
  have hxpos : ∀ R, 0 < H.ruleMass N R → 0 < x R := fun R hR =>
    H.pos_of_chargedPhiAtShares_eq hγ hmc.1 (fun S => hx S) (hsupp R hR) (hxfix R hR)
  have hWpos : ∀ R, 0 < H.ruleMass N R → 0 < H.chargedLfp γ m R := fun R hR =>
    H.pos_of_chargedPhiAtShares_eq hγ hmc.1 hW.1 (hsupp R hR) (hWfix R hR)
  exact le_antisymm
    (H.le_of_chargedPhiAtShares_eq_on hγ hmc.1 _ hU hW.1 (fun S =>
        hx S) hWfix hxfix
      hxpos R hR)
    (H.le_of_chargedPhiAtShares_eq_on hγ hmc.1 _ hU (fun S =>
        hx S) hW.1 hxfix hWfix
      hWpos R hR)

/-- **The chart at the shares of a count-system solution is the count ratio** on the rules of
positive mass, whatever the positive charge, when the support of the counts is closed under
reference and the shares have productive support. Here the base shares `m0` are a share vector, and
the counts `N` and the solution `x` are nonnegative.
-/
theorem chart_shareAtCounts_eq {γ m0 N : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (hm0 : H.IsShareVector m0) (hN : ∀ R (p : H.Production R), 0 ≤ N R
        p)
    (hclosed : ∀ R (p : H.Production R) S, 0 < N R p → H.mult R p S ≠ 0 → 0 < H.ruleMass N S)
    {x : V → ℝ} (hx : 0 ≤ x) (hsol : H.IsCountSystemSolution γ N x)
    (hface : (H.maskSub
      (H.shareAtCounts_isClosedShare hγ hm0.isClosedShare hx hN).support).Productive)
    (R : V) (hR : 0 < H.ruleMass N R) (p : H.Production R) :
    H.chart γ (H.shareAtCounts γ m0 x N) R p = N R p / H.ruleMass N R := by
  classical
  have hWx := H.chargedLfp_shareAtCounts_eq hγ hm0 hN hclosed hx hsol hface
  have hS := H.sum_mul_prodChargeFun_pos hγ hx hN hR
  have hsolR := hsol R hR
  have hxR : 0 < x R := by
    rw [← hsolR] at hS
    exact pos_of_mul_pos_right hS hR.le
  have hn : (0 : ℝ) < H.n R := Nat.cast_pos.mpr (H.n_pos R)
  rw [chart_eq, pricingOutput_apply, H.shareAtCounts_of_pos γ m0 x N hR, rowShareAt_apply,
    hWx R hR, ← hsolR]
  rcases (hN R p).lt_or_eq with hp | hp
  · have hw : H.prodCharge γ (H.chargedLfp γ (H.shareAtCounts γ m0 x N)) p =
        H.prodCharge γ x p := by
      simp only [prodCharge]
      refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
      by_cases hmS : H.mult R p S = 0
      · simp [hmS]
      · rw [hWx S (hclosed R p S hp hmS)]
    rw [hw]
    have hwx := ChargedSolveDynamics.prodCharge_pos hγ (fun S => hx S) p
    change (H.n R : ℝ) * N R p * H.prodCharge γ x p / (H.ruleMass N R * x R) * x R /
      ((H.n R : ℝ) * H.prodCharge γ x p) = N R p / H.ruleMass N R
    field_simp
  · rw [← hp]
    simp

end CountShares

/-! ### The plug-in estimate of a corpus -/

section PlugIn

variable [DecidableEq V] {G : Skeleton V} {s : V}

namespace Corpus

/-- The plug-in estimate on either arm is the share map at counts of the priced skeleton, read at
the Neumann solve of its count system. -/
theorem plugIn_eq_shareAtCounts (c : G.Corpus s) (cut : Bool) (γ m0 : G.ProdFun) :
    cond cut (c.cutPlugInEstimate γ m0) (c.plugInEstimate γ m0) =
      (G.cutIf cut).shareAtCounts γ m0
        ((G.cutIf cut).countSystemSolution γ c.count) c.count := by
  cases cut <;> rfl

/-- On a grammar, every rule referenced on the priced skeleton by a counted production
of a corpus is visited. -/
theorem cutIf_count_closed (c : G.Corpus s) (cut : Bool) (R : V)
    (p : G.Production R) (S : V) (hp : 0 < c.count R p) (hS : (G.cutIf cut).mult R p S ≠ 0)
        :
    0 < (G.cutIf cut).ruleMass c.count S :=
  c.isVisited_of_count_pos hp fun h =>
    hS (Nat.le_zero.mp (h ▸ G.cutIf_mult_le cut p S))

/-- **The re-priced solved charges of the plug-in estimate are the count-system solution** on
the visited rules: on an admissible grammar, for every corpus, on either arm and at every charge,
with base shares a share vector. -/
theorem repricedChargedLfp_plugIn (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0)
    (c : G.Corpus s) (R : V) (hR : c.IsVisited R) :
    (G.cutIf cut).repricedChargedLfp γ
        (cond cut (c.cutPlugInEstimate γ m0) (c.plugInEstimate γ m0)) R =
      (G.cutIf cut).countSystemSolution γ c.count R := by
  set H := G.cutIf cut with hHdef
  have hN : ∀ R (p : H.Production R), 0 ≤ c.count R p := c.count_nonneg
  have hsum := c.summable_countMatrix_pow cut
  have hclosed := c.cutIf_count_closed cut
  have hsol : H.IsCountSystemSolution γ c.count (H.countSystemSolution γ c.count) :=
    H.isCountSystemSolution_countSystemSolution hsum
  have hx : 0 ≤ H.countSystemSolution γ c.count :=
    H.countSystemSolution_nonneg hN fun R p => (hadm.charge_pos R p).le
  obtain ⟨hmc, hsupp⟩ := c.plugIn_isClosedShare_supportMask cut hadm.charge_pos hm0
  rw [c.plugIn_eq_shareAtCounts cut γ m0] at hmc hsupp
  have hface : (H.maskSub hmc.support).Productive :=
    (countTest G s γ hadm cut c).2.1 _ fun R => by
      rw [hsupp]
  have key : ∀ m : H.ProdFun,
      m = H.shareAtCounts γ m0 (H.countSystemSolution γ c.count) c.count →
      H.repricedChargedLfp γ m R = H.countSystemSolution γ c.count R := by
    rintro m rfl
    exact (congrFun (H.repricedChargedLfp_eq γ _) R).trans
      (H.chargedLfp_shareAtCounts_eq hadm.charge_pos hm0
        hN hclosed hx hsol hface R hR)
  exact key _ (c.plugIn_eq_shareAtCounts cut γ m0)

/-- **The re-priced output of the plug-in estimate is the count ratio** `cnt(p)/cnt(R)` at every
visited rule: on an admissible grammar, for every corpus, on either arm and at every charge, with
base shares a share vector. -/
theorem repricedOutput_plugIn (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0)
    (c : G.Corpus s) (R : V) (hR : c.IsVisited R) (p : G.Production R) :
    (G.cutIf cut).repricedOutput γ
        (cond cut (c.cutPlugInEstimate γ m0) (c.plugInEstimate γ m0)) R p =
      c.count R p / c.ruleCount R := by
  set H := G.cutIf cut with hHdef
  have hN : ∀ R (p : H.Production R), 0 ≤ c.count R p := c.count_nonneg
  have hsum := c.summable_countMatrix_pow cut
  have hclosed := c.cutIf_count_closed cut
  have hsol : H.IsCountSystemSolution γ c.count (H.countSystemSolution γ c.count) :=
    H.isCountSystemSolution_countSystemSolution hsum
  have hx : 0 ≤ H.countSystemSolution γ c.count :=
    H.countSystemSolution_nonneg hN fun R p => (hadm.charge_pos R p).le
  obtain ⟨hmc, hsupp⟩ := c.plugIn_isClosedShare_supportMask cut hadm.charge_pos hm0
  rw [c.plugIn_eq_shareAtCounts cut γ m0] at hmc hsupp
  have hface : (H.maskSub hmc.support).Productive :=
    (countTest G s γ hadm cut c).2.1 _ fun R => by
      rw [hsupp]
  have key : ∀ m : H.ProdFun,
      m = H.shareAtCounts γ m0 (H.countSystemSolution γ c.count) c.count →
      H.repricedOutput γ m R p = c.count R p / c.ruleCount R := by
    rintro m rfl
    exact (congrFun (congrFun (H.repricedOutput_eq γ _) R) p).trans
      (H.chart_shareAtCounts_eq hadm.charge_pos hm0 hN hclosed hx
        hsol hface R hR p)
  exact key _ (c.plugIn_eq_shareAtCounts cut γ m0)

end Corpus

end PlugIn

/-! ### The likelihood of a corpus -/

section Likelihood

/-- **The finite Gibbs inequality**, without logarithms: for a nonnegative row `q` of total at most
one and nonnegative counts `N`, `Π_i q_i^{N_i} ≤ Π_i (N_i/Σ_j N_j)^{N_i}`. -/
theorem prod_rpow_le_prod_rpow_self {ι : Type*} [Fintype ι] {q N : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hqs : ∑ i, q i ≤ 1) (hN : ∀ i, 0 ≤ N i) :
    ∏ i, q i ^ N i ≤ ∏ i, (N i / ∑ j, N j) ^ N i := by
  set M := ∑ j, N j with hM
  rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hN j).lt_or_eq with hMpos | hM0
  · set w : ι → ℝ := fun i => N i / M with hw
    have hw0 : ∀ i, 0 ≤ w i := fun i => div_nonneg (hN i) hMpos.le
    have hw1 : ∑ i, w i = 1 := by
      simp only [hw]
      rw [← Finset.sum_div, div_self hMpos.ne']
    have hNw : ∀ i, N i = w i * M := fun i => by
      simp only [hw]
      rw [div_mul_cancel₀ _ hMpos.ne']
    have hww : ∀ i, 0 < w i ^ w i := fun i => by
      rcases (hw0 i).lt_or_eq with h | h
      · exact Real.rpow_pos_of_pos h _
      · rw [← h, Real.rpow_zero]; exact one_pos
    have hkey : ∏ i, q i ^ w i ≤ ∏ i, w i ^ w i := by
      have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun i => q i / w i)
        (fun i _ => hw0 i) hw1 (fun i _ => div_nonneg (hq i) (hw0 i))
      have hsum : ∑ i, w i * (q i / w i) ≤ 1 := by
        refine le_trans (Finset.sum_le_sum fun i _ => ?_) hqs
        rcases (hw0 i).lt_or_eq with h | h
        · rw [mul_div_cancel₀ _ h.ne']
        · rw [← h, zero_mul]; exact hq i
      have hprod : ∏ i, (q i / w i) ^ w i = (∏ i, q i ^ w i) / ∏ i, w i ^ w i := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun i _ => Real.div_rpow (hq i) (hw0 i) _
      rw [hprod] at hgm
      exact (div_le_one (Finset.prod_pos fun i _ => hww i)).mp (hgm.trans hsum)
    have hrw : ∀ f : ι → ℝ, (∀ i, 0 ≤ f i) → ∏ i, f i ^ N i = (∏ i, f i ^ w i) ^ M := by
      intro f hf
      rw [← Real.finsetProd_rpow _ _ fun i _ => Real.rpow_nonneg (hf i) _]
      exact Finset.prod_congr rfl fun i _ => by rw [hNw i, Real.rpow_mul (hf i)]
    rw [hrw q hq]
    exact le_trans (Real.rpow_le_rpow (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hq i) _)
      hkey hMpos.le) (hrw w hw0).symm.le
  · have h0 : ∀ i, N i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hN j).mp hM0.symm i (Finset.mem_univ i)
    simp [h0]

variable [DecidableEq V] {G : Skeleton V} {s : V}

namespace Corpus

/-- **The weighted likelihood of a corpus through its counts**: at a nonnegative assignment `Q`,
`Π_i P_Q(τ_i)^{ω_i} = Π_{R,p} Q(p|R)^{cnt(p)}`. -/
theorem prod_prob_rpow_eq (c : G.Corpus s) {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R
    p) :
    ∏ i, (c.tree i).prob Q ^ c.weight i = ∏ R, ∏ p : G.Production R, Q R p ^ c.count R p := by
  have hi : ∀ i, (c.tree i).prob Q ^ c.weight i =
      ∏ R, ∏ p : G.Production R, Q R p ^ (c.weight i * ((c.tree i).useCount ⟨R, p⟩ : ℝ)) := by
    intro i
    rw [Derivation.prob_eq_prod_pow_useCount, ← Real.finsetProd_rpow _ _ fun R _ =>
      Finset.prod_nonneg fun p _ => pow_nonneg (hQ R p) _]
    refine Finset.prod_congr rfl fun R _ => ?_
    rw [← Real.finsetProd_rpow _ _ fun p _ => pow_nonneg (hQ R p) _]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hQ R p), mul_comm]
  simp_rw [hi]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun R _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Real.rpow_sum_of_nonneg (hQ R p) fun i _ =>
    mul_nonneg (c.weight_pos i).le (Nat.cast_nonneg _), count_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← VisitationNeumann.useCount_cast, ENNReal.toReal_natCast]

/-- On an admissible grammar, the drawn rows at a gated closed share vector of the priced skeleton
are its re-priced output, a proper law on the grammar. -/
theorem drawnChart_eq_repricedOutput (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : (G.cutIf cut).IsGatedClosedShare m) :
    G.drawnChart cut γ m = (G.cutIf cut).repricedOutput γ m ∧
      G.IsProperLaw (G.drawnChart cut γ m) := by
  have heq : G.drawnChart cut γ m = (G.cutIf cut).repricedOutput γ m :=
    ((G.cutIf cut).repricedOutput_eq γ m).symm
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (G.cutIf_repricedOutput_pricing cut hadm.charge_pos
    ⟨hm.nonneg, hm.share⟩ hm.productive).2.2.1

/-- **The plug-in estimate maximises the weighted likelihood.** On an admissible grammar, for every
corpus, on either arm and at every charge, no closed share vector with productive support on the
priced skeleton gives the corpus a larger weighted complete-derivation likelihood
`Π_i P_m(τ_i)^{ω_i}` than the plug-in estimate with base shares a share vector. -/
theorem plugIn_maximizes_likelihood (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0)
    (c : G.Corpus s) :
    ∀ m : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m →
      ∏ i, (c.tree i).prob (G.drawnChart cut γ m) ^ c.weight i ≤
        ∏ i, (c.tree i).prob (G.drawnChart cut γ
          (cond cut (c.cutPlugInEstimate γ m0) (c.plugInEstimate γ m0))) ^ c.weight i := by
  intro m hm
  obtain ⟨hmc, hsupp⟩ := c.plugIn_isClosedShare_supportMask cut hadm.charge_pos hm0
  have hratio := repricedOutput_plugIn G s γ hadm cut m0 hm0 c
  have hgate : (G.cutIf cut).IsGatedClosedShare
      (cond cut (c.cutPlugInEstimate γ m0) (c.plugInEstimate γ m0)) :=
    ((countTest G s γ hadm cut c).2.2 _ hmc fun R => by rw [hsupp]).1
  obtain ⟨heqm, hpropm⟩ := drawnChart_eq_repricedOutput G s γ hadm cut hm
  obtain ⟨heqh, hproph⟩ := drawnChart_eq_repricedOutput G s γ hadm cut
    (m := cond cut (c.cutPlugInEstimate γ m0) (c.plugInEstimate γ m0)) hgate
  rw [c.prod_prob_rpow_eq hpropm.1]
  refine le_trans ?_ (c.prod_prob_rpow_eq hproph.1).symm.le
  refine Finset.prod_le_prod (fun R _ => Finset.prod_nonneg fun p _ =>
    Real.rpow_nonneg (hpropm.1 R p) _) fun R _ => ?_
  by_cases hv : c.IsVisited R
  · have hQ : ∀ p : G.Production R, G.drawnChart cut γ
        (cond cut (c.cutPlugInEstimate γ m0) (c.plugInEstimate γ m0)) R p =
        c.count R p / ∑ q, c.count R q := fun p =>
      (congrFun (congrFun heqh R) p).trans ((hratio R hv p).trans
        (congrArg (c.count R p / ·) (ruleCount_apply c R)))
    simp_rw [hQ]
    exact prod_rpow_le_prod_rpow_self (hpropm.1 R) (hpropm.2 R).le
      (c.count_nonneg R)
  · have h0 : ∀ p : G.Production R, c.count R p = 0 := fun p =>
      (Finset.sum_eq_zero_iff_of_nonneg fun q _ => c.count_nonneg R q).mp
        (le_antisymm (not_lt.mp hv) (c.ruleCount_nonneg R)) p (Finset.mem_univ p)
    simp only [h0, Real.rpow_zero, Finset.prod_const_one, le_refl]

end Corpus

end Likelihood

/-! ### Consistency through the chart -/

section Consistency

variable [DecidableEq V]

/-- **The shares read off by the chart are continuous along converging laws**: on a
skeleton at a positive charge, if assignments converge entrywise to a strictly positive subcritical
law, the shares the chart reads off them converge entrywise to the shares it reads off the limit. -/
theorem tendsto_chartInv_of_tendsto (H : Skeleton V) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) {Qhat : ℕ → H.ProdFun} {Qstar : H.ProdFun}
    (hpos : H.IsPositiveLaw Qstar) (hsub : H.IsSubcriticalLaw Qstar)
    (hconv : ∀ R (p : H.Production R), Tendsto (fun n => Qhat n R p) atTop (𝓝 (Qstar R p))) :
    ∀ R (p : H.Production R),
      Tendsto (fun n => H.chartInv γ (Qhat n) R p) atTop (𝓝 (H.chartInv γ Qstar R p)) := by
  have hQ : Tendsto Qhat atTop (𝓝 Qstar) :=
    tendsto_pi_nhds.mpr fun R => tendsto_pi_nhds.mpr fun p => hconv R p
  have hc := (ChargedSolveAnalytic.analyticAt_chartInv hγ hpos hsub).continuousAt
  intro R p
  exact ((continuous_apply p).tendsto _).comp (((continuous_apply R).tendsto _).comp
    (hc.tendsto.comp hQ))

/-- **Consistency through the chart, on either arm.** On an admissible grammar, if assignments
`Q̂_n` converge entrywise to a proper, strictly positive, subcritical law `Q*`, then the shares the
chart of the priced skeleton reads off `Q̂_n` converge entrywise to those it reads off `Q*`. -/
theorem cutIf_tendsto_chartInv (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (Qhat : ℕ → G.ProdFun) (Qstar : G.ProdFun)
    (hQstar : G.IsProperLaw Qstar ∧ G.IsPositiveLaw Qstar ∧ G.IsSubcriticalLaw Qstar)
    (hconv : ∀ R (p : G.Production R), Tendsto (fun n => Qhat n R p) atTop (𝓝 (Qstar R p))) :
    ∀ R (p : G.Production R),
      Tendsto (fun n => (G.cutIf cut).chartInv γ (Qhat n) R p) atTop
        (𝓝 ((G.cutIf cut).chartInv γ Qstar R p)) :=
  tendsto_chartInv_of_tendsto (G.cutIf cut)
    hadm.charge_pos hQstar.2.1
    (G.isSubcriticalLaw_cutIf cut hQstar.1.1 hQstar.2.2) hconv

/-- **Strong consistency of the plug-in estimate, on either arm.** With a share vector as base
shares and independent draws from the law at a share vector `m_true` of an admissible grammar, at
every charge, almost surely the plug-in estimate of the unweighted corpora of the first `n` draws
converges to `m_true` at every production: the count ratios converge to the drawn rows at `m_true`,
the re-priced output of the plug-in estimate is the count ratios, and the shares read off by the
chart are continuous there. -/
theorem ae_tendsto_plugIn (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (hm0 : G.IsShareVector m0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n => cond cut
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPlugInEstimate
            γ m0)
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).plugInEstimate γ m0)
          R p) atTop (𝓝 (mstar R p)) := by
  set H := G.cutIf cut with hHdef
  have hHprod : H.Productive := G.cutIf_productive cut hadm.productive
  have hγ : H.IsPositiveCharge γ := hadm.charge_pos
  have hmstarH : H.IsShareVector mstar := hmstar
  have hcm := ChargedChartBijection.chart_mem hHprod hγ hmstarH
  have hinv : H.chartInv γ (H.chart γ mstar) = mstar :=
    ChargedChartBijection.chartInv_chart hHprod hγ hmstarH
  filter_upwards [ae_tendsto_countRatio hadm cut hmstar hdata] with ω hω
  intro R p
  set c : ℕ → G.Corpus s := fun n =>
    Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n with hc
  set Qhat : ℕ → H.ProdFun := fun n R p => (c n).count R p / (c n).ruleCount R with hQhat
  have hlim := tendsto_chartInv_of_tendsto H hγ hcm.2.1 hcm.2.2 (Qhat := Qhat) hω R p
  rw [hinv] at hlim
  refine hlim.congr' ?_
  have hev : ∀ᶠ n in atTop, ∀ R (p : G.Production R), 0 < Qhat n R p :=
    eventually_all.mpr fun R => eventually_all.mpr fun p =>
      (hω R p).eventually (lt_mem_nhds (hcm.2.1 R p))
  filter_upwards [hev] with n hn
  have hvis : ∀ R, (c n).IsVisited R := by
    intro R
    obtain ⟨q⟩ : Nonempty (G.Production R) := by
      have : 0 < G.n R := Nat.pos_of_ne_zero (G.n_ne_zero R)
      exact Fintype.card_pos_iff.mp this
    rcases ((c n).ruleCount_nonneg R).lt_or_eq with h | h
    · exact h
    · have := hn R q
      simp only [hQhat, ← h, div_zero, lt_irrefl] at this
  have hobs : ∀ R, (c n).IsVisited R → ∀ p : G.Production R, 0 < (c n).count R p :=
    fun R hR p => (div_pos_iff_of_pos_right hR).mp (hn R p)
  have hmc := ((c n).plugIn_isClosedShare_supportMask cut hadm.charge_pos hm0).1
  have hratio := (c n).repricedOutput_plugIn G s γ hadm cut m0 hm0
  have hpos := (c n).plugIn_pos_of_observed cut hadm.charge_pos hm0 hobs
  have key : ∀ m : H.ProdFun,
      m = cond cut ((c n).cutPlugInEstimate γ m0) ((c n).plugInEstimate γ m0) →
      H.chartInv γ (Qhat n) R p = m R p := by
    rintro m rfl
    have hsv : H.IsShareVector (cond cut ((c n).cutPlugInEstimate γ m0)
        ((c n).plugInEstimate γ m0)) := ⟨hpos, hmc.2⟩
    have hch : H.chart γ (cond cut ((c n).cutPlugInEstimate γ m0)
        ((c n).plugInEstimate γ m0)) = Qhat n := by
      funext R p
      exact (congrFun (congrFun (H.repricedOutput_eq γ _) R) p).symm.trans
        (hratio R (hvis R) p)
    rw [← hch, ChargedChartBijection.chartInv_chart hHprod hγ hsv]
    rfl
  exact key _ rfl

/-- **Anchored flow is summable.** If `N` conserves flow with root mass `e_s` and is anchored at
it, the powers of the count matrix of `N` on the priced skeleton (either arm) are entrywise
summable. -/
theorem summable_countMatrix_pow_of_anchored {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {s : V} {N : G.ProdFun}
    (hflow : G.ConservesFlow N (Pi.single s (1 : ℝ))) (hanc : G.IsAnchored N (Pi.single s (1 : ℝ)))
    (cut : Bool) (i j : V) : Summable fun k ↦ ((G.cutIf cut).countMatrix N ^ k) i j := by
  have : Nonempty V := ⟨s⟩
  have hG' : ∀ i j, Summable fun k => (G.countMatrix N ^ k) i j := by
    rw [countMatrix_eq_meanMatrix_countFreq]
    refine Matrix.summable_pow_apply_of_spectralRadius_lt_one
      (CountFlow.spectralRadius_lt_one_of_countFlow G (s := s) (root := 1)
        hflow.count_nonneg one_pos (fun R => rfl) (fun S => ?_) (fun R hR => ?_))
    · rw [hflow.balance S, Pi.single_apply, countInflow_apply]
    · obtain ⟨T, hT, hreach⟩ := hanc R hR
      have hTs : T = s := by
        by_contra h
        rw [Pi.single_apply, if_neg h] at hT
        exact lt_irrefl _ hT
      exact hTs ▸ hreach
  have hnn : ∀ R S, 0 ≤ (G.cutIf cut).countMatrix N R S := fun R S =>
    countMatrix_nonneg (G.cutIf cut) (N := N) hflow.count_nonneg R S
  exact Summable.of_nonneg_of_le (fun k => Matrix.pow_apply_nonneg hnn k i j)
    (fun k => Matrix.pow_apply_le_of_entrywise_le hnn
      (fun R S => G.countMatrix_cutIf_le cut hflow.count_nonneg R S) k i j)
    (hG' i j)

end Consistency

end Skeleton

end PricedGrammars

