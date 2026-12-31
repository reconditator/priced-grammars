/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MartinDoobTransform
public import PricedGrammars.Classical.NonnegKernel.MinimalMartinBoundary
import PricedGrammars.Classical.NonnegKernel.DoobHarmonicCone
import PricedGrammars.Classical.NonnegKernel.MartinRepresentation

/-!
# The minimal Martin boundary under a Doob transform

For a nonnegative kernel `K` on a type `ι`, a reference measure `π` and a function `g : ι → [0, ∞]`
positive and finite at every state, the Martin compactification of `K` at `π` and that of the Doob
transform `K^g i j = K i j * g j / g i` at `π · g` are homeomorphic
(`NonnegKernel.MartinCompactification.doobTransformHomeomorph`), the extended Martin kernel being
divided by `g x`. This module shows that the homeomorphism carries the minimal Martin boundary onto
the minimal Martin boundary, that the image of the representing measure of a harmonic function `h`
is the representing measure of `h / g` for the transform, and that the transform's finite measures
on its minimal boundary represent the harmonic functions of `K` of finite reference mass through
`ν ↦ (x ↦ g x * ∫⁻ η, K^g_{π·g}(x, η) ∂ν)`. The statements on representing measures take `ι`
countable and `π` a Martin reference.

## Main results

* `NonnegKernel.isMinimalHarmonic_doobTransform_div_iff` — `g` positive and finite: `h / g` is
  minimal harmonic for `K^g` iff `h` is minimal harmonic for `K`; no hypothesis on `K`.
* `NonnegKernel.MartinCompactification.doobTransformHomeomorph_mem_minimalMartinBoundary_iff`,
  `NonnegKernel.MartinCompactification.image_doobTransformHomeomorph_minimalMartinBoundary` — the
  homeomorphism maps the minimal Martin boundary of `K` at `π` onto that of `K^g` at `π · g`; no
  hypothesis on `K`, `π` or `ι`.
* `NonnegKernel.MartinCompactification.lintegral_martinKernelAt_map_doobTransformHomeomorph` — the
  image of a measure represents the represented function divided by `g`.
* `NonnegKernel.martinRepresentingMeasure_doobTransform` — `ι` countable, `π` a Martin reference,
  `h` harmonic, finite, of finite reference mass: the representing measure of `h / g` for `K^g` at
  `π · g` is the image of that of `h` for `K` at `π`.
* `NonnegKernel.martinRepresentation_bijOn_doobTransform` — `ι` countable, `π` a Martin
  reference: `ν ↦ (x ↦ g x * ∫⁻ η, K^g_{π·g}(x, η) ∂ν)` is a bijection from the finite measures
  carried by the minimal Martin boundary of `K^g` at `π · g` onto the harmonic functions of `K` of
  finite reference mass.

## Modeling decisions

* The transforming function is positive and finite at every state (`hpos`, `hfin`, the
  hypotheses of `NonnegKernel.MartinCompactification.doobTransformHomeomorph`); it need not be
  excessive. The transform is taken at the matched reference `π · g`, under which the reference
  masses of `h` and of `h / g` agree (`NonnegKernel.tsum_mul_mul_div_eq`), so the normalisation of
  the minimal boundary is the same on both sides.
* Measures are carried from one compactification to the other by the image under the
  homeomorphism (`MeasureTheory.Measure.map`), which is a measurable equivalence on every index.

## Scope

* Only the matched references `π` and `π · g` are compared; no change of reference measure is
  treated.
* The representing measure is compared for harmonic functions; excessive functions, whose
  representing measures also give mass to embedded states, are not treated here.
* The path laws of the two chains, their convergence and their exit laws are not compared here.

## References

J. L. Doob, *Discrete potential theory and boundaries*, J. Math. Mech. 8 (1959) 433–458;
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

minimal Martin boundary, minimal harmonic function, Martin compactification, Doob transform,
h-transform, representing measure
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open MeasureTheory

namespace NonnegKernel

variable {ι : Type*} {K : NonnegKernel ι} {g : ι → ℝ≥0∞}

/-- **Minimal harmonic functions under a Doob transform**: for `g` positive and finite at every
state, `h / g` is minimal harmonic for the transformed kernel exactly when `h` is minimal harmonic
for `K`. -/
theorem isMinimalHarmonic_doobTransform_div_iff (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤)
    (u : ι → ℝ≥0∞) :
    IsMinimalHarmonic (K.doobTransform g) (fun j => u j / g j) ↔ IsMinimalHarmonic K u := by
  have hdm : ∀ v : ι → ℝ≥0∞, (fun j => v j * g j / g j) = v := fun v =>
    funext fun j => ENNReal.mul_div_cancel_right (hpos j) (hfin j)
  have hzero : (fun j => u j / g j) = 0 ↔ u = 0 := by
    simp only [funext_iff, Pi.zero_apply, ENNReal.div_eq_zero_iff, hfin, or_false]
  have htop : (∀ j, u j / g j ≠ ⊤) ↔ ∀ j, u j ≠ ⊤ := forall_congr' fun j => by
    simp [ENNReal.div_eq_top, hpos j, hfin j]
  refine ⟨fun h => ⟨(isHarmonic_doobTransform_div_iff hpos hfin u).1 h.1,
      fun h0 => h.2.1 (hzero.2 h0), htop.1 h.2.2.1, fun v hv hle => ?_⟩,
    fun h => ⟨(isHarmonic_doobTransform_div_iff hpos hfin u).2 h.1,
      fun h0 => h.2.1 (hzero.1 h0), htop.2 h.2.2.1, fun v hv hle => ?_⟩⟩
  · obtain ⟨c, hc⟩ := h.2.2.2 (fun j => v j / g j)
      ((isHarmonic_doobTransform_div_iff hpos hfin v).2 hv)
      (fun j => ENNReal.div_le_div_right (hle j) _)
    refine ⟨c, funext fun j => ?_⟩
    have e := congrArg (· * g j) (congrFun hc j)
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc] at e
    rwa [ENNReal.div_mul_cancel (hpos j) (hfin j), ENNReal.div_mul_cancel (hpos j) (hfin j)] at e
  · have hw : IsHarmonic K fun j => v j * g j :=
      (isHarmonic_doobTransform_div_iff hpos hfin _).1 (by rw [hdm]; exact hv)
    obtain ⟨c, hc⟩ := h.2.2.2 _ hw fun j => by
      calc v j * g j ≤ u j / g j * g j := mul_le_mul_left (hle j) _
        _ = u j := ENNReal.div_mul_cancel (hpos j) (hfin j)
    refine ⟨c, funext fun j => ?_⟩
    have e := congrArg (· / g j) (congrFun hc j)
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [ENNReal.mul_div_cancel_right (hpos j) (hfin j)] at e
    rw [e, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

namespace MartinCompactification

variable {π : ι → ℝ≥0∞} (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤)

/-- **The minimal Martin boundary under a Doob transform**: for `g` positive and finite at every
state, the homeomorphism of the compactifications sends a point into the minimal Martin boundary of
the transformed kernel at `π · g` exactly when the point is in the minimal Martin boundary of `K`
at `π`. -/
theorem doobTransformHomeomorph_mem_minimalMartinBoundary_iff (ξ : MartinCompactification K π) :
    doobTransformHomeomorph hpos hfin ξ ∈
        minimalMartinBoundary (K.doobTransform g) (fun o => π o * g o) ↔
      ξ ∈ minimalMartinBoundary K π :=
  and_congr (doobTransformHomeomorph_mem_martinBoundary_iff hpos hfin ξ)
    (and_congr (isMinimalHarmonic_doobTransform_div_iff hpos hfin fun x => martinKernelAt x ξ)
      (by
        simp only [martinKernelAt_doobTransformHomeomorph]
        rw [tsum_mul_mul_div_eq hpos hfin π fun x => martinKernelAt x ξ]))

/-- The homeomorphism of the compactifications maps the minimal Martin boundary of `K` at `π` onto
that of the transformed kernel at `π · g`. Here `g` is positive and finite at every state. -/
theorem image_doobTransformHomeomorph_minimalMartinBoundary :
    doobTransformHomeomorph hpos hfin '' minimalMartinBoundary K π =
      minimalMartinBoundary (K.doobTransform g) (fun o => π o * g o) := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext η
  rw [Set.mem_preimage, ← doobTransformHomeomorph_mem_minimalMartinBoundary_iff hpos hfin,
    Homeomorph.apply_symm_apply]

/-- The preimage of the minimal Martin boundary of the transformed kernel is the minimal Martin
boundary of `K`. Here `g` is positive and finite at every state. -/
theorem preimage_doobTransformHomeomorph_minimalMartinBoundary :
    doobTransformHomeomorph hpos hfin ⁻¹'
        minimalMartinBoundary (K.doobTransform g) (fun o => π o * g o) =
      minimalMartinBoundary K π := by
  ext ξ
  rw [Set.mem_preimage, doobTransformHomeomorph_mem_minimalMartinBoundary_iff hpos hfin]

/-- **Integrals of the extended Martin kernel under the image measure**: the image of a measure `ν`
under the homeomorphism represents `x ↦ (∫⁻ ξ, K_π(x, ξ) ∂ν) / g x` for the transformed kernel. Here
`g` is positive and finite at every state. -/
theorem lintegral_martinKernelAt_map_doobTransformHomeomorph
    (ν : Measure (MartinCompactification K π)) (x : ι) :
    ∫⁻ η, martinKernelAt x η ∂(ν.map (doobTransformHomeomorph hpos hfin)) =
      (∫⁻ ξ, martinKernelAt x ξ ∂ν) / g x := by
  rw [← coe_doobTransformMeasurableEquiv hpos hfin, lintegral_map_equiv]
  simp only [coe_doobTransformMeasurableEquiv, martinKernelAt_doobTransformHomeomorph,
    div_eq_mul_inv]
  exact lintegral_mul_const _ (measurable_martinKernelAt x)

/-- The image of a measure carried by the minimal Martin boundary of `K` at `π` is carried by the
minimal Martin boundary of the transformed kernel at `π · g`. Here `g` is positive and finite at
every state. -/
theorem map_doobTransformHomeomorph_compl_minimalMartinBoundary
    {ν : Measure (MartinCompactification K π)} (hν : ν (minimalMartinBoundary K π)ᶜ = 0) :
    ν.map (doobTransformHomeomorph hpos hfin)
      (minimalMartinBoundary (K.doobTransform g) (fun o => π o * g o))ᶜ = 0 := by
  rw [← coe_doobTransformMeasurableEquiv hpos hfin, MeasurableEquiv.map_apply,
    Set.preimage_compl, coe_doobTransformMeasurableEquiv,
    preimage_doobTransformHomeomorph_minimalMartinBoundary, hν]

end MartinCompactification

open MartinCompactification

variable {π : ι → ℝ≥0∞}

/-- **The representing measure under a Doob transform**: on a countable index, for a Martin
reference `π` of `K`, `g` positive and finite at every state and `h` harmonic, finite, of finite
reference mass, the representing measure of `h / g` for the transformed kernel at `π · g` is the
image under the homeomorphism of the compactifications of the representing measure of `h` for `K`
at `π`. -/
theorem martinRepresentingMeasure_doobTransform [Countable ι] (hpos : ∀ i, g i ≠ 0)
    (hfin : ∀ i, g i ≠ ⊤) (hπ : IsMartinReference K π) {h : ι → ℝ≥0∞} (hh : IsHarmonic K h)
    (hfinh : ∀ i, h i ≠ ⊤) (hm : ∑' o, π o * h o ≠ ⊤)
    (hh' : IsExcessive (K.doobTransform g) fun j => h j / g j) (hfin' : ∀ i, h i / g i ≠ ⊤) :
    martinRepresentingMeasure (K.doobTransform g) (fun o => π o * g o) hh' hfin' =
      (martinRepresentingMeasure K π hh.isExcessive hfinh).map
        (doobTransformHomeomorph hpos hfin) := by
  have := isFiniteMeasure_martinRepresentingMeasure hh.isExcessive hfinh hm
  refine martinRepresentingMeasure_eq_of_eq_lintegral (hπ.doobTransform hpos hfin)
    (map_doobTransformHomeomorph_compl_minimalMartinBoundary hpos hfin
      (hh.martinRepresentingMeasure_compl_minimalMartinBoundary hπ hfinh hm)) hh' hfin' fun x => ?_
  rw [lintegral_martinKernelAt_map_doobTransformHomeomorph,
    ← lintegral_martinKernelAt_martinRepresentingMeasure hπ hh.isExcessive hfinh hm x]

/-- **The cone isomorphism read through a Doob transform**: on a countable index, for a Martin
reference `π` of `K` and `g` positive and finite at every state,
`ν ↦ (x ↦ g x * ∫⁻ η, K^g_{π·g}(x, η) ∂ν)` is a bijection from the finite measures carried by the
minimal Martin boundary of the transformed kernel at `π · g` onto the harmonic functions of `K` of
finite reference mass. -/
theorem martinRepresentation_bijOn_doobTransform [Countable ι] (hpos : ∀ i, g i ≠ 0)
    (hfin : ∀ i, g i ≠ ⊤) (hπ : IsMartinReference K π) :
    Set.BijOn
      (fun (ν : Measure (MartinCompactification (K.doobTransform g) (fun o => π o * g o))) x =>
        g x * ∫⁻ η, martinKernelAt x η ∂ν)
      {ν | IsFiniteMeasure ν ∧
        ν (minimalMartinBoundary (K.doobTransform g) (fun o => π o * g o))ᶜ = 0}
      {h | IsHarmonic K h ∧ ∑' o, π o * h o ≠ ⊤} := by
  have hB := martinRepresentation_bijOn (hπ.doobTransform hpos hfin)
  have hdm : ∀ v : ι → ℝ≥0∞, (fun j => g j * v j / g j) = v := fun v =>
    funext fun j => by rw [mul_comm]; exact ENNReal.mul_div_cancel_right (hpos j) (hfin j)
  have hM : Set.BijOn (fun (v : ι → ℝ≥0∞) x => g x * v x)
      {v | IsHarmonic (K.doobTransform g) v ∧ ∑' o, π o * g o * v o ≠ ⊤}
      {h | IsHarmonic K h ∧ ∑' o, π o * h o ≠ ⊤} := by
    refine ⟨fun v hv => ⟨(isHarmonic_doobTransform_div_iff hpos hfin _).1 (by rw [hdm]; exact hv.1),
        by simpa only [mul_assoc] using hv.2⟩,
      fun v _ w _ e => funext fun x =>
        (ENNReal.mul_right_inj (hpos x) (hfin x)).1 (congrFun e x),
      fun h hh => ⟨fun j => h j / g j,
        ⟨(isHarmonic_doobTransform_div_iff hpos hfin h).2 hh.1, by
          rw [tsum_mul_mul_div_eq hpos hfin]; exact hh.2⟩,
        funext fun x => ENNReal.mul_div_cancel (hpos x) (hfin x)⟩⟩
  exact hM.comp hB

end NonnegKernel
