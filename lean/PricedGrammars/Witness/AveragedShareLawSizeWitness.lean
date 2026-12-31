/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.BranchingDivergenceWitness
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.Estimation.ShareScore
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Topology.Separation.CompletelyRegular
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.AveragedShareLaw
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Estimation.PerTreeRatioWitness
import PricedGrammars.Estimation.SolvedChargeTargets
import PricedGrammars.Witness.TreeFaceDivergenceWitness

/-!
# Witness: a law on share vectors whose averaged derivation law has infinite expected size

Draw a share vector by a probability law `π` carried by share vectors, then a derivation from the
pricing at those shares. At an admissible charge, on either priced skeleton, the resulting law on
derivations, `π.bind (m ↦ P_{γ,m})`, is a probability law
(`Skeleton.isProbabilityMeasure_bind_shareLaw`), and the derivation law at every single share vector
has finite expected size (`Skeleton.lintegral_nodeCount_shareLaw_ne_top`). This module shows that
the averaged law need not have finite expected size.

The skeleton is `A → ⟨A⟩⟨A⟩ | ε` (`BranchingDivergence.treeSkeleton`) at the unit charge. Its share
vectors are the segment `(u, 2 − u)`, `0 < u < 2`, with `u` the share of the doubling production.
At shares `(u, 2 − u)` the solved charge `x` solves `(2 − u)·x² = 1 + x`, so
`x = (1 + √(9 − 4u)) / (2(2 − u))`; at the unit charge it is the expected number of nodes of a drawn
derivation, finite at every `u`, and at least `1 / (2 − u)`, which is not integrable up to `u = 2`.
So a law on `u` that puts at least a positive multiple of the length measure near `2` averages an
infinite expected size. Every hypothesis of `Skeleton.isProbabilityMeasure_bind_shareLaw` holds at
the uniform law on the segment (the charge is admissible, the law is a probability law carried by
share vectors); its conclusion holds; finite expected size of the averaged law fails.

## Main definitions

* `AveragedSizeWitness.branchShares` — the share vector `(u, 2 − u)`.
* `AveragedSizeWitness.uniformSegmentLaw` — the image of the uniform law on `(0, 2)` under
  `u ↦ (u, 2 − u)`.

## Main results

* `AveragedSizeWitness.eq_branchShares_of_isShareVector` — every share vector of the skeleton is
  `(u, 2 − u)` with `0 < u < 2`.
* `AveragedSizeWitness.chargedLfp_branchShares` — `0 < u < 2`: the solved charge at the
  unit charge is `(1 + √(9 − 4u)) / (2(2 − u))`.
* `AveragedSizeWitness.lintegral_nodeCount_shareLaw_of_isShareVector` — unit charge, either arm,
  every share vector: the expected number of nodes is that closed form (finite).
* `AveragedSizeWitness.lintegral_nodeCount_bind_eq_top` — unit charge, either arm, any law `ν` on
  `ℝ` carried by `(0, 2)` with `c • volume.restrict (a, 2) ≤ ν` for some `a < 2` and `c ≠ 0`: the
  expected number of nodes under the averaged law of the image of `ν` is infinite.
* `AveragedSizeWitness.uniformSegmentLaw_witness` — unit charge, either arm: the uniform law on the
  segment is a probability law carried by share vectors, the averaged law is a probability law,
  almost every drawn share vector prices a law of finite expected size, and the averaged law does
  not have finite expected size.
* `AveragedSizeWitness.uniformSegmentLaw_bind_ne_shareLaw` — every positive charge, every share
  vector, either arm: the averaged law of the uniform law is not the derivation law at them.
* `AveragedSizeWitness.uniformSegmentLaw_mem` — the uniform law on `(0, 2)` is a probability law,
  carried by `(0, 2)`, at least `1/2` times the length measure on `(0, 2)`, and its image under
  `u ↦ (u, 2 − u)` is `uniformSegmentLaw`: it meets the hypotheses on `ν` of
  `AveragedSizeWitness.lintegral_nodeCount_bind_eq_top`, with `a = 0` and `c = 1/2`.

## Modeling decisions

* The expected size is the library's: the expected number of nodes (`DerivationLaw.nodeCount`),
  as in `Skeleton.HasFiniteMeanSize`; here, at the unit charge, it is the solved charge.
* A law on share vectors is a `Measure` on the share space `Skeleton.ProdFun`; the laws here are
  images of laws on the branching share `u` under the continuous map `u ↦ (u, 2 − u)`. The
  averaged law is `Measure.bind`: a law that is read, defined through the share vectors drawn,
  and installed nowhere. For the uniform law it is the derivation law of no pricing of this
  skeleton at a positive charge (`AveragedSizeWitness.uniformSegmentLaw_bind_ne_shareLaw`).
* Both priced skeletons are covered: on this skeleton the only reference stays in the only
  component, so the cut skeleton is the skeleton itself (`AveragedSizeWitness.treeSkeleton_cutIf`).

## Scope

* A witness for one skeleton at one charge. It bounds
  `Skeleton.isProbabilityMeasure_bind_shareLaw`: its hypotheses hold at the uniform law on the
  segment (the unit charge is admissible, `PooledWitness.isAdmissibleGrammar_unitCharge`; the
  law is a probability law carried by share vectors) and so does its conclusion
  (`AveragedSizeWitness.uniformSegmentLaw_witness`); the stronger conclusion that the averaged
  law has finite expected size fails (`AveragedSizeWitness.uniformSegmentLaw_witness`,
  `AveragedSizeWitness.lintegral_nodeCount_bind_eq_top`), although at every single share vector
  the expected size is finite (`AveragedSizeWitness.lintegral_nodeCount_shareLaw_of_isShareVector`,
  `Skeleton.lintegral_nodeCount_shareLaw_ne_top`).
* The law on `u` is any law carried by `(0, 2)` that dominates a positive multiple of the length
  measure on an interval ending at `2`; laws that vanish fast enough at `u = 2` are not treated, and
  no condition on a law that is both necessary and sufficient for finite averaged size is stated.

## Tags

witness, share vector, law on shares, averaged derivation law, expected size, Giry monad
-/

@[expose] public section

open scoped ENNReal

open MeasureTheory Set

namespace PricedGrammars

namespace AveragedSizeWitness

open BranchingDivergence Skeleton

/-- **The share vector with branching share `u`** on `A → ⟨A⟩⟨A⟩ | ε`: share `u` on the doubling
production and `2 − u` on the terminating one; it is a share vector for `0 < u < 2`. -/
def branchShares (u : ℝ) : treeSkeleton.ProdFun := fun _ (p : Bool) => if p then u else 2 - u

/-- Positive shares on `A → ⟨A⟩⟨A⟩ | ε` adding up to two form a share vector. -/
theorem isShareVector_of_pos {m : treeSkeleton.ProdFun} (ht : 0 < m () true)
    (hf : 0 < m () false) (hs : m () true + m () false = 2) : treeSkeleton.IsShareVector m := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · cases R
    cases p
    · exact hf
    · exact ht
  · cases R
    have hsum : ∀ f : treeSkeleton.Production () → ℝ, ∑ p, f p = f true + f false :=
      fun f => Fintype.sum_bool f
    rw [hsum, treeSkeleton_n, hs]
    norm_num

/-- For `0 < u < 2` the shares `(u, 2 − u)` on `A → ⟨A⟩⟨A⟩ | ε` form a share vector. -/
theorem isShareVector_branchShares {u : ℝ} (h0 : 0 < u) (h2 : u < 2) :
    treeSkeleton.IsShareVector (branchShares u) :=
  isShareVector_of_pos h0 (show 0 < 2 - u by linarith) (show u + (2 - u) = 2 by ring)

/-- **Every share vector of `A → ⟨A⟩⟨A⟩ | ε` lies on the segment**: it is `(u, 2 − u)` with `u` its
share on the doubling production, `0 < u < 2`. -/
theorem eq_branchShares_of_isShareVector {m : treeSkeleton.ProdFun}
    (hm : treeSkeleton.IsShareVector m) :
    m = branchShares (m () true) ∧ 0 < m () true ∧ m () true < 2 := by
  have hs := share_false_add_true hm.2
  have hf := hm.1 () false
  refine ⟨funext fun R => funext fun p => ?_, hm.1 () true, by linarith⟩
  cases R
  cases p
  · change m () false = 2 - m () true
    linarith
  · rfl

/-- The shares `(u, 2 − u)` on `A → ⟨A⟩⟨A⟩ | ε` depend continuously on `u`. -/
theorem continuous_branchShares : Continuous branchShares :=
  continuous_pi fun _ => continuous_pi fun p => by
    cases p
    · exact continuous_const.sub continuous_id
    · exact continuous_id

/-- On `A → ⟨A⟩⟨A⟩ | ε` the cut skeleton is the skeleton itself: the only reference stays in the
only component. -/
theorem treeSkeleton_cutIf (cut : Bool) : treeSkeleton.cutIf cut = treeSkeleton := by
  cases cut
  · rfl
  · have hm : (treeSkeleton.cutIf true).mult = treeSkeleton.mult := by
      funext R p S
      cases R
      cases S
      exact Condensation.cutGraph_mult_of_mem treeSkeleton p
        (Condensation.mem_component_self treeSkeleton ())
    change Skeleton.mk treeSkeleton.Production treeSkeleton.eFin _ (treeSkeleton.cutIf true).mult
      (fun _ _ => 0) (fun _ _ => le_rfl) = treeSkeleton
    rw [hm]
    rfl

/-- On `A → ⟨A⟩⟨A⟩ | ε` the drawn rows on either arm are the chart of the skeleton. -/
theorem drawnChart_treeSkeleton (cut : Bool) (γ m : treeSkeleton.ProdFun) :
    treeSkeleton.drawnChart cut γ m = treeSkeleton.chart γ m := by
  have h : HEq (treeSkeleton.cutIf cut).chart treeSkeleton.chart := by
    rw [treeSkeleton_cutIf]
  exact congrFun (congrFun (eq_of_heq h) γ) m

/-- **The solved charge equation.** At the unit charge and shares `(u, 2 − u)` on `A → ⟨A⟩⟨A⟩ | ε`,
`0 < u < 2`, the solved charge `x` of `A` is positive and solves `(2 − u)·x² = 1 + x`. -/
theorem chargedLfp_branchShares_sq {u : ℝ} (h0 : 0 < u) (h2 : u < 2) :
    0 < treeSkeleton.chargedLfp treeSkeleton.unitCharge (branchShares u) () ∧
      (2 - u) * treeSkeleton.chargedLfp treeSkeleton.unitCharge (branchShares u) () ^ 2
        = 1 + treeSkeleton.chargedLfp treeSkeleton.unitCharge (branchShares u) () := by
  have hm := isShareVector_branchShares h0 h2
  have hfix : treeSkeleton.IsNonnegFixedPoint treeSkeleton.unitCharge (branchShares u)
      (treeSkeleton.chargedLfp treeSkeleton.unitCharge (branchShares u)) :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp
      (fun _ _ => one_pos) hm.1 treeSkeleton_productive
  set Γ := treeSkeleton.chargedLfp treeSkeleton.unitCharge (branchShares u) with hΓ
  have hfun : (fun _ : Unit => Γ ()) = Γ := funext fun v => by cases v; rfl
  have hx0 : 0 ≤ Γ () := hfix.1 ()
  have hfx := hfix.2 ()
  rw [← hfun, chargedPhiAtShares_unitCharge_apply] at hfx
  have hf : branchShares u () false = 2 - u := rfl
  have ht : branchShares u () true = u := rfl
  rw [hf, ht] at hfx
  have hA : (0 : ℝ) < 1 + 2 * Γ () := by linarith
  have hD : 0 < 2 - u + u * (1 + 2 * Γ ())⁻¹ := by
    have : 0 < 2 - u := by linarith
    positivity
  rw [div_eq_iff hD.ne'] at hfx
  have key : (2 - u) * Γ () ^ 2 = 1 + Γ () := by
    field_simp at hfx
    nlinarith [hfx]
  refine ⟨?_, key⟩
  rcases hx0.lt_or_eq with h | h
  · exact h
  · rw [← h] at key
    norm_num at key

/-- **The solved charge in closed form.** At the unit charge and shares `(u, 2 − u)` on
`A → ⟨A⟩⟨A⟩ | ε`, `0 < u < 2`, the solved charge of `A` is `(1 + √(9 − 4u)) / (2(2 − u))`. -/
theorem chargedLfp_branchShares {u : ℝ} (h0 : 0 < u) (h2 : u < 2) :
    treeSkeleton.chargedLfp treeSkeleton.unitCharge (branchShares u) ()
      = (1 + Real.sqrt (9 - 4 * u)) / (2 * (2 - u)) := by
  obtain ⟨hx, key⟩ := chargedLfp_branchShares_sq h0 h2
  set x := treeSkeleton.chargedLfp treeSkeleton.unitCharge (branchShares u) ()
  have hd : 0 < 2 - u := by linarith
  have hs : Real.sqrt (9 - 4 * u) ^ 2 = 9 - 4 * u := Real.sq_sqrt (by linarith)
  have hs1 : 1 < Real.sqrt (9 - 4 * u) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hfac : (2 * (2 - u) * x - 1 - Real.sqrt (9 - 4 * u)) *
      (2 * (2 - u) * x - 1 + Real.sqrt (9 - 4 * u)) = 0 := by
    nlinarith [key, hs]
  have hpos : 0 < 2 * (2 - u) * x - 1 + Real.sqrt (9 - 4 * u) := by
    have : 0 < 2 * (2 - u) * x := by positivity
    linarith
  rcases mul_eq_zero.1 hfac with h | h
  · rw [eq_div_iff (by positivity)]
    linarith
  · exact absurd h hpos.ne'

/-- **The expected size at every share vector of the segment, in closed form.** At the unit charge,
on either arm, the expected number of nodes of a derivation drawn from the pricing at the shares
`(u, 2 − u)` on `A → ⟨A⟩⟨A⟩ | ε`, `0 < u < 2`, is the solved charge `(1 + √(9 − 4u)) / (2(2 − u))`:
finite. -/
theorem lintegral_nodeCount_shareLaw_branchShares (cut : Bool) {u : ℝ} (h0 : 0 < u)
    (h2 : u < 2) :
    ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
        ∂treeSkeleton.shareLaw cut treeSkeleton.unitCharge (branchShares u) ()
      = ENNReal.ofReal ((1 + Real.sqrt (9 - 4 * u)) / (2 * (2 - u))) := by
  have hm := isShareVector_branchShares h0 h2
  have hE : ∀ R : Unit,
      0 < treeSkeleton.chargedLfp treeSkeleton.unitCharge (branchShares u) R := by
    intro R
    cases R
    exact (chargedLfp_branchShares_sq h0 h2).1
  have h := (Skeleton.lintegral_nodeCount_shareLaw_eq_iff treeSkeleton ()
    PooledWitness.isAdmissibleGrammar_unitCharge cut hE hm).2
    ⟨branchShares u, hm, rfl, drawnChart_treeSkeleton cut _ _⟩ ()
  rw [h, chargedLfp_branchShares h0 h2]

/-- **The expected size at every share vector.** At the unit charge, on either arm, for every share
vector `m` of `A → ⟨A⟩⟨A⟩ | ε`, with `u = m_⟨A⟩⟨A⟩`, the expected number of nodes of a derivation
drawn from the pricing at `m` is `(1 + √(9 − 4u)) / (2(2 − u))`. -/
theorem lintegral_nodeCount_shareLaw_of_isShareVector (cut : Bool) {m : treeSkeleton.ProdFun}
    (hm : treeSkeleton.IsShareVector m) :
    ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂treeSkeleton.shareLaw cut treeSkeleton.unitCharge m ()
      = ENNReal.ofReal ((1 + Real.sqrt (9 - 4 * m () true)) / (2 * (2 - m () true))) := by
  obtain ⟨he, h0, h2⟩ := eq_branchShares_of_isShareVector hm
  conv_lhs => rw [he]
  exact lintegral_nodeCount_shareLaw_branchShares cut h0 h2

/-- **The solved charge blows up at the doubling end**: at the unit charge and shares `(u, 2 − u)`
on `A → ⟨A⟩⟨A⟩ | ε`, `0 < u < 2`, the solved charge of `A` is at least `1 / (2 − u)`. -/
theorem inv_two_sub_le_chargedLfp {u : ℝ} (h0 : 0 < u) (h2 : u < 2) :
    (2 - u)⁻¹ ≤ treeSkeleton.chargedLfp treeSkeleton.unitCharge (branchShares u) () := by
  have hd : 0 < 2 - u := by linarith
  have hs1 : 1 ≤ Real.sqrt (9 - 4 * u) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [chargedLfp_branchShares h0 h2, inv_eq_one_div,
    div_le_div_iff₀ hd (by positivity)]
  nlinarith

/-- **The integral of `1 / (2 − u)` up to `2` diverges**: for every `a < 2`,
`∫_a^2 du / (2 − u) = ∞`. -/
theorem lintegral_inv_two_sub_eq_top {a : ℝ} (ha : a < 2) :
    ∫⁻ u in Ioo a 2, ENNReal.ofReal (2 - u)⁻¹ = ⊤ := by
  by_contra h
  have hint : IntegrableOn (fun u : ℝ => (2 - u)⁻¹) (Ioo a 2) := by
    refine ⟨(by fun_prop : Measurable fun u : ℝ => (2 - u)⁻¹).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact lt_top_iff_ne_top.2 h
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact inv_nonneg.2 (by linarith [hu.2])
  have hint' : IntervalIntegrable (fun u : ℝ => (u - 2)⁻¹) volume a 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le]
    refine hint.neg.congr_fun (fun u _ => ?_) measurableSet_Ioo
    simp only [Pi.neg_apply, ← inv_neg, neg_sub]
  rw [intervalIntegrable_sub_inv_iff] at hint'
  rcases hint' with h' | h'
  · exact ha.ne h'
  · exact h' (right_mem_uIcc)

/-- **A law on the segment is carried by share vectors.** The image of a law on `ℝ` carried by
`(0, 2)` under `u ↦ (u, 2 − u)` is carried by share vectors of `A → ⟨A⟩⟨A⟩ | ε`. -/
theorem ae_isShareVector_map {ν : Measure ℝ} (hν : ∀ᵐ u ∂ν, u ∈ Ioo 0 2) :
    ∀ᵐ m ∂(ν.map branchShares), treeSkeleton.IsShareVector m := by
  have ht : Measurable fun m : treeSkeleton.ProdFun => m () true :=
    (measurable_pi_apply _).comp (measurable_pi_apply ())
  have hf : Measurable fun m : treeSkeleton.ProdFun => m () false :=
    (measurable_pi_apply _).comp (measurable_pi_apply ())
  have hS : MeasurableSet {m : treeSkeleton.ProdFun |
      0 < m () true ∧ 0 < m () false ∧ m () true + m () false = 2} :=
    (measurableSet_lt measurable_const ht).inter ((measurableSet_lt measurable_const hf).inter
      (measurableSet_eq_fun (ht.add hf) measurable_const))
  have h := (ae_map_iff continuous_branchShares.measurable.aemeasurable hS).2
    (hν.mono fun u hu => ⟨hu.1, show 0 < 2 - u by linarith [hu.2], show u + (2 - u) = 2 by ring⟩)
  exact h.mono fun m hm => isShareVector_of_pos hm.1 hm.2.1 hm.2.2

/-- **The averaged law has infinite expected size.** Let `ν` be any law on `ℝ` carried by `(0, 2)`
that dominates a positive multiple of the length measure on some interval `(a, 2)`. Draw `u` by `ν`,
then a derivation from the pricing of `A → ⟨A⟩⟨A⟩ | ε` at the unit charge and shares `(u, 2 − u)`,
on either arm: the expected number of nodes of the drawn derivation is infinite. -/
theorem lintegral_nodeCount_bind_eq_top (cut : Bool) {ν : Measure ℝ}
    (hν : ∀ᵐ u ∂ν, u ∈ Ioo 0 2) {a : ℝ} (ha : a < 2) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hνc : c • volume.restrict (Ioo a 2) ≤ ν) :
    ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂((ν.map branchShares).bind fun m =>
      treeSkeleton.shareLaw cut treeSkeleton.unitCharge m ()) = ⊤ := by
  have hk := aemeasurable_shareLaw PooledWitness.isAdmissibleGrammar_unitCharge cut
    (ae_isShareVector_map hν)
  have hF : AEMeasurable (fun m => ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
      ∂treeSkeleton.shareLaw cut treeSkeleton.unitCharge m ()) (ν.map branchShares) :=
    (Measure.measurable_lintegral Measurable.of_discrete).comp_aemeasurable hk
  rw [Measure.lintegral_bind hk Measurable.of_discrete.aemeasurable,
    lintegral_map' hF continuous_branchShares.measurable.aemeasurable]
  refine eq_top_iff.2 ?_
  calc (⊤ : ℝ≥0∞) = c * ∫⁻ u in Ioo (max a 0) 2, ENNReal.ofReal (2 - u)⁻¹ := by
        rw [lintegral_inv_two_sub_eq_top (max_lt ha two_pos), ENNReal.mul_top hc]
    _ ≤ c * ∫⁻ u in Ioo a 2, ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂treeSkeleton.shareLaw cut treeSkeleton.unitCharge (branchShares u) () := by
        gcongr c * ?_
        refine (lintegral_mono_set (Ioo_subset_Ioo_left (le_max_left a 0))).trans' ?_
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have h0 : 0 < u := lt_of_le_of_lt (le_max_right a 0) hu.1
        rw [lintegral_nodeCount_shareLaw_branchShares cut h0 hu.2,
          ← chargedLfp_branchShares h0 hu.2]
        exact ENNReal.ofReal_le_ofReal (inv_two_sub_le_chargedLfp h0 hu.2)
    _ = ∫⁻ u, ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂treeSkeleton.shareLaw cut treeSkeleton.unitCharge (branchShares u) ()
            ∂(c • volume.restrict (Ioo a 2)) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ _ := lintegral_mono' hνc le_rfl

/-- **The uniform law on the share segment**: the image of the uniform law on `(0, 2)` under
`u ↦ (u, 2 − u)`, a law on the share vectors of `A → ⟨A⟩⟨A⟩ | ε`. -/
noncomputable def uniformSegmentLaw : Measure treeSkeleton.ProdFun :=
  ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioo (0 : ℝ) 2)).map branchShares

/-- The uniform law on `(0, 2)` is a probability law. -/
theorem isProbabilityMeasure_uniform_Ioo :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioo (0 : ℝ) 2)) := by
  constructor
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- **The uniform law on the share segment is a probability law carried by share vectors.** -/
theorem uniformSegmentLaw_isProbabilityMeasure_ae_isShareVector :
    IsProbabilityMeasure uniformSegmentLaw ∧
      ∀ᵐ m ∂uniformSegmentLaw, treeSkeleton.IsShareVector m := by
  have := isProbabilityMeasure_uniform_Ioo
  refine ⟨Measure.isProbabilityMeasure_map continuous_branchShares.measurable.aemeasurable,
    ae_isShareVector_map ?_⟩
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _

/-- **The witness.** On `A → ⟨A⟩⟨A⟩ | ε` at the unit charge, on either arm, the uniform law on the
share segment is a probability law carried by share vectors, so the averaged law is a probability
law on derivations; at almost every drawn share vector the derivation law has finite expected
size; and the averaged law does not. -/
theorem uniformSegmentLaw_witness (cut : Bool) :
    IsProbabilityMeasure uniformSegmentLaw ∧
      (∀ᵐ m ∂uniformSegmentLaw, treeSkeleton.IsShareVector m) ∧
      IsProbabilityMeasure (uniformSegmentLaw.bind fun m =>
        treeSkeleton.shareLaw cut treeSkeleton.unitCharge m ()) ∧
      (∀ᵐ m ∂uniformSegmentLaw,
        treeSkeleton.HasFiniteMeanSize (treeSkeleton.shareLaw cut treeSkeleton.unitCharge m ())) ∧
      ¬ treeSkeleton.HasFiniteMeanSize (uniformSegmentLaw.bind fun m =>
        treeSkeleton.shareLaw cut treeSkeleton.unitCharge m ()) := by
  obtain ⟨hP, hπ⟩ := uniformSegmentLaw_isProbabilityMeasure_ae_isShareVector
  refine ⟨hP, hπ, isProbabilityMeasure_bind_shareLaw PooledWitness.isAdmissibleGrammar_unitCharge
    cut hπ, hπ.mono fun m hm =>
      lintegral_nodeCount_shareLaw_ne_top PooledWitness.isAdmissibleGrammar_unitCharge cut hm,
    fun h => h ?_⟩
  refine lintegral_nodeCount_bind_eq_top cut ?_ (a := 0) two_pos (c := (2 : ℝ≥0∞)⁻¹)
    (by norm_num) le_rfl
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _

/-- **The averaged law is the derivation law of no pricing of the skeleton.** For every positive
charge, every share vector and either arm, the derivation law at those shares has finite expected
size, so it differs from the averaged law of the uniform law on the segment, which is drawn at the
unit charge. Here the skeleton is `A → ⟨A⟩⟨A⟩ | ε`. -/
theorem uniformSegmentLaw_bind_ne_shareLaw (cut cut' : Bool) {γ m : treeSkeleton.ProdFun}
    (hγ : treeSkeleton.IsPositiveCharge γ) (hm : treeSkeleton.IsShareVector m) :
    (uniformSegmentLaw.bind fun m' => treeSkeleton.shareLaw cut treeSkeleton.unitCharge m' ())
      ≠ treeSkeleton.shareLaw cut' γ m () := by
  have hadm : treeSkeleton.IsAdmissibleGrammar () γ :=
    ⟨PooledWitness.isAdmissibleGrammar_unitCharge.preconditioned,
      treeSkeleton_productive, hγ.isActiveCharge ()⟩
  intro h
  exact (uniformSegmentLaw_witness cut).2.2.2.2
    (h ▸ lintegral_nodeCount_shareLaw_ne_top hadm cut' hm)

/-- **The uniform law on `(0, 2)` meets the hypotheses on `ν` of
`lintegral_nodeCount_bind_eq_top`.** The uniform law on `(0, 2)` is a probability law carried by
`(0, 2)`, at least a positive multiple of the length measure on an interval `(a, 2)`, and its image
on the share vectors `(u, 2 − u)` of `A → ⟨A⟩⟨A⟩ | ε` is `uniformSegmentLaw`. -/
theorem uniformSegmentLaw_mem :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioo (0 : ℝ) 2)) ∧
      (∀ᵐ u ∂((2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioo (0 : ℝ) 2)), u ∈ Ioo 0 2) ∧
      (∃ a : ℝ, a < 2 ∧ ∃ c : ℝ≥0∞, c ≠ 0 ∧
        c • volume.restrict (Ioo a 2) ≤ (2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioo (0 : ℝ) 2)) ∧
      uniformSegmentLaw = ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioo (0 : ℝ) 2)).map branchShares := by
  refine ⟨isProbabilityMeasure_uniform_Ioo, ?_, ⟨0, two_pos, (2 : ℝ≥0∞)⁻¹,
    ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top, le_rfl⟩, rfl⟩
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _

end AveragedSizeWitness

end PricedGrammars
