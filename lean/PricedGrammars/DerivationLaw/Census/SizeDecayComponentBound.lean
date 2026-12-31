/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.DerivationLaw.Collision.PoweredComponentRadius
import PricedGrammars.DerivationLaw.Divergence.TwoLawComponentOrder
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Skeleton.ChargedDerivation

/-!
# The size decay rate is bounded by every reachable component radius

Fix proper, strictly positive, subcritical rows `Q` on a skeleton on which every rule is productive,
and a start `s`. The size decay rate `r = G.sizeDecayRate Q s = −𝒫(1)` is the exponential rate at
which the probability of a derivation of size `n` decays. This file proves that `r` never exceeds
`−ln ρ_C`, where `ρ_C` is the spectral radius of the block of the mean matrix `M_Q` on a cyclic
component `C` the start reaches: a large derivation can always be built by circulating inside one
reachable component, and that already decays no faster than `ρ_C^n`.

## Main results

* `Skeleton.sizeDecayRate_le_neg_log_componentRadius`: for proper, strictly positive,
  subcritical rows on a productive skeleton, and every cyclic component `C` with a rule in
  the down-closure of `s`, `r ≤ −ln ρ_C` in `EReal`.

## Modeling decisions

* The rows `Q` are any proper, strictly positive, subcritical assignment; no fixed point, charge
  or share vector is read. In particular the bound holds at the output of every priced grammar
  and at the drawn rows of every cut pricing, which are such assignments.
* `r` lives in `EReal` (it is `−` the pressure at order one, `Skeleton.sizeDecayRate_eq`),
  and the bound is against the coercion of the real `−ln ρ_C`; `ρ_C > 0` on a cyclic component at
  positive rows, so the real logarithm is the honest one.
* Reachability of `C` is the existence of one rule of `C` in `Condensation.downClosure G s`; the
  start need not reach every rule of the skeleton.
* The proof is a supersolution comparison: for `1 < z < e^r` the size transform at `z` is finite
  on the down-closure of `s`, its excess over one is a positive supersolution of `z·M_Q` there,
  and restricting to `C` gives `z·ρ_C ≤ 1`.

## Scope

* The bound is one-sided and non-strict. Equality on the path class is
  `PathClassPressure.sizeDecayRate_eq_neg_log_componentRadius`; the strict inequality, at drawn rows
  on a productive skeleton whose reach from the start is strongly connected and has a production
  with at least two references, is `BranchingGap.log_componentRadius_lt_pressure`. Neither is
  restated here.
* Strict positivity, properness and subcriticality of `Q` and productivity are
  hypotheses of the theorem and are not dropped.
* Nothing is said about cyclic components the start does not reach, nor about skeletons without a
  reachable cyclic component (where `r` may be `⊤`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The size decay rate is at most `−ln ρ_C` on every reachable cyclic component.** For proper,
strictly positive, subcritical rows on a productive skeleton, and every cyclic component
`C` with a rule below the start, `r ≤ −ln ρ(M_Q|_C)`, by a supersolution comparison built from the
size transform. -/
theorem sizeDecayRate_le_neg_log_componentRadius (hprod : G.Productive)
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G) {s : V}
    (hreach : ∃ R ∈ C, R ∈ Condensation.downClosure G s) :
    G.sizeDecayRate Q s ≤
      ((-Real.log (Matrix.componentRadius (G.meanMatrix Q) C) : ℝ) : EReal) := by
  set ρ := Matrix.componentRadius (G.meanMatrix Q) C with hρ
  have hρpos : 0 < ρ := by
    have h := componentRadius_meanMatrix_rpow_pos hQpos hQpos 1 hC
    simpa [Real.rpow_one, Real.rpow_zero] using h
  have hρlt : ρ < 1 := by
    have h := PoweredComponent.componentRadius_one_lt_one hQp hQsub C
    rwa [poweredMatrix_one] at h
  have hsub := isSubcritical_rowsLaw hQp hQsub
  obtain ⟨R₀, hR₀C, hR₀s⟩ := hreach
  have hCsub : C ⊆ Condensation.downClosure G s := fun R hR =>
    mem_downClosure_of_mem_cycComponents hC hR₀C hR₀s hR
  have hclosed : ∀ R ∈ Condensation.downClosure G s, ∀ (p : G.Production R) (S : V),
      G.mult R p S ≠ 0 → S ∈ Condensation.downClosure G s :=
    fun _ hR _ _ h => PoweredDivergence.mem_downClosure_of_mult hR h
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg fun R p => (hQpos R p).le
  have key : ∀ w : ℝ, 0 < w → (w : EReal) < G.sizeDecayRate Q s → w ≤ -Real.log ρ := by
    intro w hw hwr
    rw [sizeDecayRate_eq] at hwr
    have hlt : G.pressure Q s 1 < ((-w : ℝ) : EReal) := by
      rw [EReal.coe_neg]
      exact EReal.lt_neg_comm.mp hwr
    obtain ⟨t, hpt, htw⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have htw' : t < -w := EReal.coe_lt_coe_iff.mp htw
    have hz1 : 1 < Real.exp w := Real.one_lt_exp_iff.2 hw
    have hz0 : 0 < Real.exp w := Real.exp_pos w
    have hfin_s : BranchingGap.sizeTransform G Q (Real.exp w) s ≠ ⊤ :=
      BranchingGap.sizeTransform_ne_top_of_pressure_le hQp hz0 hpt.le
        (by rw [Real.log_exp]; linarith)
    have hfin : ∀ T ∈ Condensation.downClosure G s,
        BranchingGap.sizeTransform G Q (Real.exp w) T ≠ ⊤ := by
      intro T hT
      rcases (Condensation.mem_downClosure G s T).1 hT with rfl | h
      · exact hfin_s
      · exact sizeTransform_ne_top_of_reach hprod hQpos hz0 h hfin_s
    set u := BranchingGap.excess G Q (Real.exp w) (Condensation.downClosure G s) with hu
    have hu0 : ∀ T, 0 ≤ u T := BranchingGap.excess_nonneg hQp hsub hz1.le hfin
    have hupos : ∀ T ∈ C, 0 < u T := fun T hT =>
      lt_of_lt_of_le (sub_pos.2 hz1)
        (BranchingGap.sub_one_le_excess hQp hsub hz1.le hfin (hCsub hT))
    have hbound : ρ ≤ Real.exp (-w) := by
      refine Matrix.componentRadius_le_of_sum_comp_le hM ⟨R₀, hR₀C⟩ hupos (Real.exp_pos _).le ?_
      intro R hR
      have h1 := BranchingGap.le_excess hQpos hQp hsub hz1.le hclosed hfin (hCsub hR)
      have h2 : ∑ S ∈ C, G.meanMatrix Q R S * u S ≤ (G.meanMatrix Q).mulVec u R := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
          fun i _ _ => mul_nonneg (hM _ _) (hu0 _)
      rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ hz0]
      nlinarith
    have h := Real.log_le_log hρpos hbound
    rw [Real.log_exp] at h
    linarith
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨w, hw1, hw2⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
  have hw1' : -Real.log ρ < w := EReal.coe_lt_coe_iff.mp hw1
  have hlog : Real.log ρ < 0 := Real.log_neg hρpos hρlt
  have := key w (by linarith) hw2
  linarith

end Skeleton

end PricedGrammars
