/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Pricing.SizeTiltLimitSupport
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.Pricing.FinishingLawDecidable
import PricedGrammars.Pricing.SizeTiltLimitCutSkeleton

/-!
# Zero entries on the cut arm

The size tilt of a proper law `Q` with zero entries is formed on `G`; the shares are read on the
priced skeleton `G.cutIf cut`. This module carries the zero-entry transport of
`SizeTiltLimitSupport` to that read-off.

## Main results

* `Skeleton.chartInv_cutIf_sizeTiltRows_of_mem` — at a production of the support the read-off is
  `n_R/n′_R` times the read-off on the support skeleton of the cut skeleton, at the inherited
  charge.
* `Skeleton.chartInv_cutIf_sizeTiltRows_of_notMem` — at a production outside the support it is
  zero.
* `Skeleton.exists_tendsto_chartInv_cutIf_sizeTiltRows_of_support` — the limit exists when the
  support skeleton of `G` is productive and `ρ(M_Q) ≤ 1`.
* `Skeleton.exists_tendsto_chartInv_cutIf_sizeTiltRows_of_finishing` — the limit exists when `Q`
  finishes almost surely.

## Modeling decisions

* The tilt on the support is that of the support skeleton of `G`, as in the uncut statement; only
  the skeleton on which the shares are read is the cut one.

## Scope

Proper rows (zero entries allowed), a positive charge; the identities hold at every `x`.

## Tags

size tilt, share vector, support skeleton, cut skeleton
-/

@[expose] public section

open Filter Topology
open scoped Matrix ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The cut-arm read-off at a kept production** is, for rows `Q` that vanish off the kept set `K`,
the read-off on the kept subgraph of the cut skeleton, at the inherited charge, rescaled by
`n_R / maskDeg K R`. -/
theorem chartInv_cutIf_sizeTiltRows_of_mem (cut : Bool) (K : G.KeptSet) {Q : G.ProdFun}
    (hA : ∀ R p, p ∉ K R → Q R p = 0) (γ : G.ProdFun) (x : ℝ) {R : V}
    (q : (G.maskSub K).Production R) :
    (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R q.1 =
      ((G.n R : ℝ) / (G.maskDeg K R : ℝ)) *
        ((G.cutIf cut).maskSub K).chartInv ((G.cutIf cut).maskCharge γ K)
          ((G.maskSub K).sizeTiltRows (maskReadRows K Q) x) R q := by
  rw [sizeTiltRows_eq_maskExtend K hA x]
  exact (chartInv_maskExtend (G := G.cutIf cut) K γ _ R q.1).trans (by
    rw [(G.cutIf cut).maskExtend_of_mem K _ q.2]; rfl)

/-- **The cut-arm read-off at a removed production** is zero, for rows `Q` that vanish off the kept
set `K`. -/
theorem chartInv_cutIf_sizeTiltRows_of_notMem (cut : Bool) (K : G.KeptSet) {Q : G.ProdFun}
    (hA : ∀ R p, p ∉ K R → Q R p = 0) (γ : G.ProdFun) (x : ℝ) {R : V} {p : G.Production R}
    (h : p ∉ K R) : (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p = 0 := by
  rw [sizeTiltRows_eq_maskExtend K hA x]
  exact (chartInv_maskExtend (G := G.cutIf cut) K γ _ R p).trans (by
    rw [(G.cutIf cut).maskExtend_of_notMem K _ h, mul_zero])


/-- **The cut-arm limits transport**: if the read-off shares on the support skeleton of the cut
skeleton, of the restricted size tilt, converge, so do those of `G.cutIf cut` at every production.
Here `Q` is proper. -/
theorem exists_tendsto_cutIf_of_support (cut : Bool) {γ Q : G.ProdFun} {R : V}
    {p : G.Production R} (hQ : G.IsProperLaw Q) {F : Filter ℝ}
    (hlim : ∀ q : (G.maskSub hQ.support).Production R, q.1 = p →
      ∃ L, Tendsto
        (fun x => ((G.cutIf cut).maskSub hQ.support).chartInv
          ((G.cutIf cut).maskCharge γ hQ.support)
          ((G.maskSub hQ.support).sizeTiltRows (maskReadRows hQ.support Q) x) R q) F (𝓝 L)) :
    ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) F (𝓝 L) := by
  by_cases h : p ∈ hQ.support R
  · obtain ⟨L, hL⟩ := hlim ⟨p, h⟩ rfl
    refine ⟨((G.n R : ℝ) / (G.maskDeg hQ.support R : ℝ)) * L, ?_⟩
    refine (hL.const_mul ((G.n R : ℝ) / (G.maskDeg hQ.support R : ℝ))).congr fun x => ?_
    exact (chartInv_cutIf_sizeTiltRows_of_mem cut hQ.support (eq_zero_of_notMem_support hQ) γ x
      ⟨p, h⟩).symm
  · exact ⟨0, tendsto_const_nhds.congr fun x =>
      (chartInv_cutIf_sizeTiltRows_of_notMem cut hQ.support (eq_zero_of_notMem_support hQ) γ x
        h).symm⟩

/-- **Zero entries, cut arm.** On any finite skeleton, at proper nonnegative rows `Q` whose
support skeleton `G.maskSub hQ.support` is productive and with `ρ(M_Q) ≤ 1`, and a positive
charge, the read-off on `G.cutIf cut` of the size tilt of `G` has a limit at the wall, from below
when it is finite and at infinity otherwise. -/
theorem exists_tendsto_chartInv_cutIf_sizeTiltRows_of_support (cut : Bool) {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q)
    (hprod : (G.maskSub hQ.support).Productive) (hρ : (G.meanMatrix Q).realRadius ≤ 1) (R : V)
    (p : G.Production R) :
    (∀ w : ℝ, G.tiltWall Q = ENNReal.ofReal w →
      ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] w)
        (𝓝 L)) ∧
    (G.tiltWall Q = ⊤ →
      ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) atTop (𝓝 L)) := by
  have hA := eq_zero_of_notMem_support hQ
  have hwall := tiltWall_maskSub hQ.support hA
  have hρ' : ((G.maskSub hQ.support).meanMatrix (maskReadRows hQ.support Q)).realRadius ≤ 1 := by
    rw [← meanMatrix_eq_maskReadRows_support hQ]; exact hρ
  have main := fun q => exists_tendsto_chartInv_withMult_sizeTiltRows (G := G.maskSub hQ.support)
    (fun R q S => (G.cutIf cut).mult R q.1 S) (fun R q S => cutIf_mult_le G cut q.1 S) hprod
    (isPositiveCharge_maskCharge G γ hγ hQ.support) (isProperLaw_maskReadRows_support hQ)
    (isPositiveLaw_maskReadRows_support hQ) hρ' R q
  refine ⟨fun w hw => ?_, fun hw => ?_⟩
  · exact exists_tendsto_cutIf_of_support cut hQ fun q _ => (main q).1 w (hwall ▸ hw)
  · exact exists_tendsto_cutIf_of_support cut hQ fun q _ => (main q).2 (hwall ▸ hw)

/-- **Zero entries, cut arm, at a law that finishes.** At proper rows `Q` with `sizeTransform = 1`
at every rule, the read-off on `G.cutIf cut` of the size tilt of `G` has a limit at the wall. Here
`γ` is a positive charge. -/
theorem exists_tendsto_chartInv_cutIf_sizeTiltRows_of_finishing (cut : Bool) {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, BranchingGap.sizeTransform G Q 1 R = 1) (R : V) (p : G.Production R) :
    (∀ w : ℝ, G.tiltWall Q = ENNReal.ofReal w →
      ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] w)
        (𝓝 L)) ∧
    (G.tiltWall Q = ⊤ →
      ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) atTop (𝓝 L)) := by
  have hQ' := isProperLaw_maskReadRows_support hQ
  have hpos' := isPositiveLaw_maskReadRows_support hQ
  have hext : ∀ T, (G.maskSub hQ.support).extinctionVector (maskReadRows hQ.support Q) T = 1 :=
    fun T => by
      have h1 := hfin T
      rw [sizeTransform_maskSub hQ.support (eq_zero_of_notMem_support hQ),
        BranchingGap.sizeTransform_one,
        tsum_ofReal_prob_eq_ofReal_extinctionVector hQ'] at h1
      exact ENNReal.ofReal_eq_one.1 h1
  obtain ⟨hprod, hρ'⟩ := (forall_extinctionVector_eq_one_iff_productive hQ' hpos').1 hext
  refine exists_tendsto_chartInv_cutIf_sizeTiltRows_of_support cut hγ hQ hprod ?_ R p
  rw [meanMatrix_eq_maskReadRows_support hQ]; exact hρ'

end Skeleton

end PricedGrammars

end
