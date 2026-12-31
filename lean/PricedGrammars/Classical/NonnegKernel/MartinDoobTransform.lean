/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.DoobTransform
public import PricedGrammars.Classical.NonnegKernel.MartinCompactification
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import PricedGrammars.Classical.NonnegKernel.DoobHarmonicCone
import PricedGrammars.Classical.NonnegKernel.GreenSupport

/-!
# The Martin kernel and the Martin compactification under a Doob transform

For a nonnegative kernel `K` on a type `ι`, a reference measure `π` and a function
`g : ι → [0, ∞]` positive and finite at every state, the Doob transform
`K^g i j = K i j * g j / g i` has the Green measure `(π G) · g` at the reference `π · g`, and its
Martin kernel at `π · g` is `K_π(x, y) / g x`. The two Martin compactifications are therefore
homeomorphic by dividing the first coordinate by `g`; the homeomorphism fixes the embedded states,
keeps the boundary, and is measurable both ways.

When `g` vanishes on part of the index, as an excessive function `h` does, the transform is taken
on the set `C` where it is nonzero: the h-process of `h` is the Doob transform by `h` of the
restriction of `K` to `{h ≠ 0}`. No entry of `K` leads into that set from outside it. For any set
`C` with this property the restriction of `K` to `C` has, between states of `C`, the powers, the
Green kernel, the Green measure and the Martin kernel of `K`, and the Martin kernel of `K` vanishes
from outside `C` into `C`. Hence the Martin compactification of a Doob transform of the
restriction (by `g` positive and finite on `C`, at the reference `π · g`) sits in the
compactification of `K` as a closed subspace: the closure of the embedded set `C`, with the
extended Martin kernel multiplied by `g` on `C` and zero off `C`, and boundary points going to
boundary points.

## Main definitions

* `NonnegKernel.MartinCompactification.doobTransformHomeomorph` — for `g` positive and finite, the
  homeomorphism from the compactification of `K` at `π` to that of `K^g` at `π · g`;
  `NonnegKernel.MartinCompactification.doobTransformMeasurableEquiv` — the same map as a
  measurable equivalence.
* `NonnegKernel.MartinCompactification.ofRestrict` — for `C` never entered from outside, the map
  from the compactification of the restriction of `K` to `C` (at `π` on `C`) into that of `K`.
* `NonnegKernel.MartinCompactification.ofRestrictDoobTransform` — the same for the Doob transform
  by `g` (positive and finite on `C`) of the restriction, at the reference `π · g`.

## Main results

* `NonnegKernel.refGreen_doobTransform`, `NonnegKernel.isMartinReference_doobTransform_iff`,
  `NonnegKernel.martinKernel_doobTransform` — for `g` positive and finite at every state: the Green
  measure of `π · g` for `K^g` is `(π G) · g`; `π · g` is a Martin reference of `K^g` iff `π` is
  one of `K`; the Martin kernel of `K^g` at `π · g` is `K_π(x, y) / g x`. No row bound on `K` and
  no excessiveness of `g`.
* `NonnegKernel.isExcessive_doobTransform_div_iff` — `h / g` is `K^g`-excessive iff `h` is
  `K`-excessive (`g` positive and finite); `NonnegKernel.tsum_mul_mul_div_eq` — the reference
  masses agree, `∑' o, π o * g o * (h o / g o) = ∑' o, π o * h o`.
* `NonnegKernel.MartinCompactification.doobTransformHomeomorph_ofIndex`,
  `NonnegKernel.MartinCompactification.image_doobTransformHomeomorph_martinBoundary`,
  `NonnegKernel.MartinCompactification.martinKernelAt_doobTransformHomeomorph` — the homeomorphism
  fixes the embedded states, maps the boundary onto the boundary and divides the extended Martin
  kernel by `g x`; `NonnegKernel.MartinCompactification.measurable_doobTransformHomeomorph` and its
  inverse — measurable on every index.
* `NonnegKernel.pow_restrict_apply_of_noEntry`, `NonnegKernel.green_restrict_apply_of_noEntry`,
  `NonnegKernel.refGreen_restrict_of_noEntry`, `NonnegKernel.martinKernel_restrict_of_noEntry`,
  `NonnegKernel.green_apply_eq_zero_of_noEntry`,
  `NonnegKernel.martinKernel_apply_eq_zero_of_noEntry`,
  `NonnegKernel.IsMartinReference.restrict_of_noEntry` — for `C` never entered from outside.
* `NonnegKernel.martinKernel_restrict_doobTransform`,
  `NonnegKernel.IsMartinReference.restrict_doobTransform` — the same `C`, `g` positive and finite
  on `C`: the Martin kernel of the restricted transform at `π · g` is `K_π(x, y) / g x` on `C`, and
  `π · g` is a Martin reference of it whenever `π` is one of `K`.
* `NonnegKernel.MartinCompactification.isClosedEmbedding_ofRestrictDoobTransform`,
  `NonnegKernel.MartinCompactification.range_ofRestrictDoobTransform`,
  `NonnegKernel.MartinCompactification.ofRestrictDoobTransform_ofIndex`,
  `NonnegKernel.MartinCompactification.ofRestrictDoobTransform_mem_martinBoundary_iff`,
  `NonnegKernel.MartinCompactification.martinKernelAt_ofRestrictDoobTransform`,
  `NonnegKernel.MartinCompactification.martinKernelAt_ofRestrictDoobTransform_of_notMem` — a
  closed embedding onto the closure of the embedded `C`, fixing the embedded states of `C`,
  with boundary exactly over boundary, the extended kernel multiplied by `g` on `C` and zero off
  `C`; measurable, and a measurable embedding on a countable index. The same for
  `NonnegKernel.MartinCompactification.ofRestrict` (no `g`).
* `NonnegKernel.IsExcessive.entry_eq_zero_of_notMem_support` — the set where an excessive function
  is nonzero is never entered from outside; `NonnegKernel.IsExcessive.restrict_of_support_subset`,
  `NonnegKernel.IsHarmonic.restrict_of_support_subset`,
  `NonnegKernel.IsHarmonic.tsum_doobTransform_eq_one`, `NonnegKernel.tsum_subtype_mul_mul_div_eq`
  — the pieces of the h-process on that set.

## Modeling decisions

* The transforming function is positive and finite at every state (`hpos`, `hfin`, the hypotheses
  of `NonnegKernel.green_doobTransform`); none of the identities of the Green and Martin kernels or
  of the compactifications uses excessiveness. Excessiveness enters only to show that the support
  of a function is never entered from outside, and through the row bound of the transform.
* The reference of the transform is `π · g` (`fun o => π o * g o`): with
  `G^g(o, y) = G(o, y) * g y / g o` the factor `g o` cancels and `g y` remains.
* "Never entered from outside" is the hypothesis `∀ a b, a ∉ C → b ∈ C → K a b = 0`; on a
  restriction the reference is `π` on `C`, `fun o : C => π o`.
* The coordinates of a point of the restricted compactification are extended to `ι` by zero
  (`Function.extend Subtype.val · 0`); the Martin kernel of `K` vanishes from outside `C` into `C`,
  so the embedded states of `C` go to the embedded states of `K`.
* The compactifications carry the coordinate σ-algebras of the products; the maps are measurable
  on every index, and are measurable embeddings of the Borel σ-algebras on a countable index.

## Scope

* The statements on the powers, the Green and Martin kernels and the compactification of a
  restriction assume that `C` is never entered from outside; for any other set they are not claimed.
* The case of `g` positive everywhere is stated on `ι` itself, not as the restriction to the whole
  index.
* The h-process here is the kernel and its compactification; its path law, its convergence to the
  boundary and its exit law are not treated in this module.
* No change of reference measure is treated: both compactifications are taken at matched
  references, `π` and `π · g`.

## References

J. L. Doob, *Discrete potential theory and boundaries*, J. Math. Mech. 8 (1959) 433–458;
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

Martin kernel, Martin compactification, Martin boundary, Doob transform, h-process, h-transform,
excessive function
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter Set

namespace NonnegKernel

variable {ι : Type*}

/-! ## A Doob transform by a positive finite function -/

section DoobTransform

variable {K : NonnegKernel ι} {g : ι → ℝ≥0∞}

/-- **The Green measure under a Doob transform**: for `g` positive and finite at every state, the
Green measure of `π · g` for the transformed kernel is the Green measure of `π` for `K` times
`g`. -/
theorem refGreen_doobTransform (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤) (π : ι → ℝ≥0∞) :
    refGreen (K.doobTransform g) (fun o => π o * g o) = fun y => refGreen K π y * g y := by
  funext y
  simp only [refGreen_apply, green_doobTransform hpos hfin, doobTransform_apply,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun o => ?_
  rw [mul_assoc, ENNReal.mul_div_cancel (hpos o) (hfin o), mul_assoc]

/-- **A Martin reference under a Doob transform**: for `g` positive and finite at every state,
`π · g` is a Martin reference of the transformed kernel exactly when `π` is one of `K`. -/
theorem isMartinReference_doobTransform_iff (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤)
    (π : ι → ℝ≥0∞) :
    IsMartinReference (K.doobTransform g) (fun o => π o * g o) ↔ IsMartinReference K π := by
  simp only [IsMartinReference, refGreen_doobTransform hpos hfin, Ne, mul_eq_zero,
    ENNReal.mul_eq_top, hpos _, hfin _, or_false, and_false, false_or, not_false_eq_true,
    and_true]

/-- For `g` positive and finite at every state, a Martin reference `π` of `K` gives the Martin
reference `π · g` of the Doob transform of `K` by `g`. -/
theorem IsMartinReference.doobTransform {π : ι → ℝ≥0∞} (hπ : IsMartinReference K π)
    (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤) :
    IsMartinReference (K.doobTransform g) (fun o => π o * g o) :=
  (isMartinReference_doobTransform_iff hpos hfin π).2 hπ

/-- **The Martin kernel under a Doob transform**: for `g` positive and finite at every state, the
Martin kernel of the transformed kernel at the reference `π · g` is the Martin kernel of `K` at
`π` divided by `g` at the first argument. -/
theorem martinKernel_doobTransform (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤)
    (π : ι → ℝ≥0∞) (x y : ι) :
    martinKernel (K.doobTransform g) (fun o => π o * g o) x y = martinKernel K π x y / g x := by
  rw [martinKernel_apply, martinKernel_apply, refGreen_doobTransform hpos hfin,
    green_doobTransform hpos hfin, doobTransform_apply]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inr (hfin y)) (Or.inr (hpos y))]
  have hc : g y * (g y)⁻¹ = 1 := ENNReal.mul_inv_cancel (hpos y) (hfin y)
  calc green K x y * g y * (g x)⁻¹ * ((refGreen K π y)⁻¹ * (g y)⁻¹)
      = green K x y * (refGreen K π y)⁻¹ * (g x)⁻¹ * (g y * (g y)⁻¹) := by ring
    _ = green K x y * (refGreen K π y)⁻¹ * (g x)⁻¹ := by rw [hc, mul_one]

/-- **Excessive functions under a Doob transform**: for `g` positive and finite at every state,
`h / g` is excessive for the transformed kernel exactly when `h` is excessive for `K` (the
harmonic case is `NonnegKernel.isHarmonic_doobTransform_div_iff`). -/
theorem isExcessive_doobTransform_div_iff (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤)
    (h : ι → ℝ≥0∞) :
    IsExcessive (K.doobTransform g) (fun j => h j / g j) ↔ IsExcessive K h := by
  simp only [IsExcessive, Pi.le_def, doobTransform_smul_div hpos hfin]
  refine forall_congr' fun i => ⟨fun he => ?_, fun he => ENNReal.div_le_div_right he _⟩
  have h2 := mul_le_mul_left he (g i)
  simpa only [ENNReal.div_mul_cancel (hpos i) (hfin i)] using h2

/-- **Reference masses agree under a Doob transform**: for `g` positive and finite at every state,
the mass of `h / g` against `π · g` is the mass of `h` against `π`. -/
theorem tsum_mul_mul_div_eq (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤) (π h : ι → ℝ≥0∞) :
    ∑' o, π o * g o * (h o / g o) = ∑' o, π o * h o := by
  refine tsum_congr fun o => ?_
  rw [mul_assoc, ENNReal.mul_div_cancel (hpos o) (hfin o)]

end DoobTransform

/-! ## The compactification under a Doob transform -/

namespace MartinCompactification

variable {K : NonnegKernel ι} {π g : ι → ℝ≥0∞}

/-- The Martin embedding of the transform at `π · g` is that of `K` at `π` with the first coordinate
divided by `g`. Here `g` is positive and finite at every state. -/
theorem martinEmbedding_doobTransform (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤) (y : ι) :
    martinEmbedding (K.doobTransform g) (fun o => π o * g o) y =
      (fun x => (martinEmbedding K π y).1 x / g x, (martinEmbedding K π y).2) := by
  simp only [martinEmbedding, martinKernel_doobTransform hpos hfin]

/-- Dividing the first coordinate of the product by `g` is continuous (`g` positive). -/
theorem continuous_div_fst (hpos : ∀ i, g i ≠ 0) :
    Continuous fun p : (ι → ℝ≥0∞) × (ι → ℝ≥0∞) => ((fun x => p.1 x / g x), p.2) :=
  (continuous_pi fun x => (ENNReal.continuous_div_const _ (hpos x)).comp
    ((continuous_apply x).comp continuous_fst)).prodMk continuous_snd

/-- Multiplying the first coordinate of the product by `g` is continuous (`g` finite). -/
theorem continuous_mul_fst (hfin : ∀ i, g i ≠ ⊤) :
    Continuous fun p : (ι → ℝ≥0∞) × (ι → ℝ≥0∞) => ((fun x => p.1 x * g x), p.2) :=
  (continuous_pi fun x => (ENNReal.continuous_mul_const (hfin x)).comp
    ((continuous_apply x).comp continuous_fst)).prodMk continuous_snd

/-- **The Martin compactification under a Doob transform**: for `g` positive and finite at every
state, the compactification of `K` at `π` and that of the transformed kernel at `π · g` are
homeomorphic, the first coordinate of a point being divided by `g`. -/
def doobTransformHomeomorph (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤) :
    MartinCompactification K π ≃ₜ
      MartinCompactification (K.doobTransform g) (fun o => π o * g o) where
  toFun ξ := ⟨((fun x => (ξ : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).1 x / g x),
      (ξ : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).2),
    map_mem_closure (f := fun p : (ι → ℝ≥0∞) × (ι → ℝ≥0∞) => ((fun x => p.1 x / g x), p.2))
      (continuous_div_fst hpos) ξ.2 (by
      rintro _ ⟨y, rfl⟩
      exact ⟨y, martinEmbedding_doobTransform hpos hfin y⟩)⟩
  invFun η := ⟨((fun x => (η : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).1 x * g x),
      (η : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).2),
    map_mem_closure (f := fun p : (ι → ℝ≥0∞) × (ι → ℝ≥0∞) => ((fun x => p.1 x * g x), p.2))
      (continuous_mul_fst hfin) η.2 (by
      rintro _ ⟨y, rfl⟩
      refine ⟨y, ?_⟩
      rw [martinEmbedding_doobTransform hpos hfin]
      ext x
      · exact (ENNReal.div_mul_cancel (hpos x) (hfin x)).symm
      · rfl)⟩
  left_inv ξ := by
    apply Subtype.ext
    ext x
    · exact ENNReal.div_mul_cancel (hpos x) (hfin x)
    · rfl
  right_inv η := by
    apply Subtype.ext
    ext x
    · exact ENNReal.mul_div_cancel_right (hpos x) (hfin x)
    · rfl
  continuous_toFun :=
    ((continuous_div_fst hpos).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_mul_fst hfin).comp continuous_subtype_val).subtype_mk _

variable (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤)

theorem coe_doobTransformHomeomorph (ξ : MartinCompactification K π) :
    (doobTransformHomeomorph hpos hfin ξ : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)) =
      ((fun x => (ξ : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).1 x / g x), (ξ : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).2) :=
  rfl

theorem coe_doobTransformHomeomorph_symm
    (η : MartinCompactification (K.doobTransform g) (fun o => π o * g o)) :
    ((doobTransformHomeomorph hpos hfin).symm η : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)) =
      ((fun x => (η : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).1 x * g x), (η : (ι → ℝ≥0∞) × (ι → ℝ≥0∞)).2) :=
  rfl

/-- The homeomorphism `NonnegKernel.MartinCompactification.doobTransformHomeomorph` sends each
embedded state to the same embedded state. Here `g` is positive and finite at every state. -/
theorem doobTransformHomeomorph_ofIndex (y : ι) :
    doobTransformHomeomorph hpos hfin (ofIndex K π y) =
      ofIndex (K.doobTransform g) (fun o => π o * g o) y :=
  Subtype.ext (martinEmbedding_doobTransform hpos hfin y).symm

theorem doobTransformHomeomorph_symm_ofIndex (y : ι) :
    (doobTransformHomeomorph hpos hfin).symm (ofIndex (K.doobTransform g) (fun o => π o * g o) y) =
      ofIndex K π y := by
  rw [Homeomorph.symm_apply_eq, doobTransformHomeomorph_ofIndex]

/-- The homeomorphism `NonnegKernel.MartinCompactification.doobTransformHomeomorph` carries the
Martin boundary onto the Martin boundary. Here `g` is positive and finite at every state. -/
theorem doobTransformHomeomorph_mem_martinBoundary_iff (ξ : MartinCompactification K π) :
    doobTransformHomeomorph hpos hfin ξ ∈ martinBoundary (K.doobTransform g) (fun o => π o * g o) ↔
      ξ ∈ martinBoundary K π := by
  rw [mem_martinBoundary_iff, mem_martinBoundary_iff, coe_doobTransformHomeomorph]

/-- **The boundary goes onto the boundary**: the homeomorphism
`NonnegKernel.MartinCompactification.doobTransformHomeomorph` maps the Martin boundary of `K` at `π`
onto that of the transformed kernel at `π · g`. Here `g` is positive and finite at every state. -/
theorem image_doobTransformHomeomorph_martinBoundary :
    doobTransformHomeomorph hpos hfin '' martinBoundary K π =
      martinBoundary (K.doobTransform g) (fun o => π o * g o) := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext η
  rw [mem_preimage, ← doobTransformHomeomorph_mem_martinBoundary_iff hpos hfin,
    Homeomorph.apply_symm_apply]

/-- **The extended Martin kernel under a Doob transform** is divided by `g` at the first argument.
Here `g` is positive and finite at every state. -/
theorem martinKernelAt_doobTransformHomeomorph (x : ι) (ξ : MartinCompactification K π) :
    martinKernelAt x (doobTransformHomeomorph hpos hfin ξ) = martinKernelAt x ξ / g x :=
  rfl

theorem martinKernelAt_doobTransformHomeomorph_symm (x : ι)
    (η : MartinCompactification (K.doobTransform g) (fun o => π o * g o)) :
    martinKernelAt x ((doobTransformHomeomorph hpos hfin).symm η) = martinKernelAt x η * g x :=
  rfl

/-- Dividing the first coordinate of the product by `g` is measurable. -/
theorem measurable_div_fst :
    Measurable fun p : (ι → ℝ≥0∞) × (ι → ℝ≥0∞) => ((fun x => p.1 x / g x), p.2) :=
  (measurable_pi_lambda _ fun x => ((measurable_pi_apply x).comp measurable_fst).div_const _).prodMk
    measurable_snd

/-- Multiplying the first coordinate of the product by `g` is measurable. -/
theorem measurable_mul_fst :
    Measurable fun p : (ι → ℝ≥0∞) × (ι → ℝ≥0∞) => ((fun x => p.1 x * g x), p.2) :=
  (measurable_pi_lambda _ fun x => ((measurable_pi_apply x).comp measurable_fst).mul_const _).prodMk
    measurable_snd

/-- **The homeomorphism is measurable**:
`NonnegKernel.MartinCompactification.doobTransformHomeomorph` is measurable for the coordinate
σ-algebras, on every index. Here `g` is positive and finite at every state. -/
theorem measurable_doobTransformHomeomorph :
    Measurable (doobTransformHomeomorph (K := K) (π := π) hpos hfin) :=
  ((measurable_div_fst (g := g)).comp measurable_subtype_coe).subtype_mk

theorem measurable_doobTransformHomeomorph_symm :
    Measurable (doobTransformHomeomorph (K := K) (π := π) hpos hfin).symm :=
  ((measurable_mul_fst (g := g)).comp measurable_subtype_coe).subtype_mk

/-- The homeomorphism `NonnegKernel.MartinCompactification.doobTransformHomeomorph` as a measurable
equivalence of the coordinate σ-algebras, on every index. -/
def doobTransformMeasurableEquiv :
    MartinCompactification K π ≃ᵐ
      MartinCompactification (K.doobTransform g) (fun o => π o * g o) where
  toEquiv := (doobTransformHomeomorph hpos hfin).toEquiv
  measurable_toFun := measurable_doobTransformHomeomorph hpos hfin
  measurable_invFun := measurable_doobTransformHomeomorph_symm hpos hfin

theorem coe_doobTransformMeasurableEquiv :
    ⇑(doobTransformMeasurableEquiv (K := K) (π := π) hpos hfin) =
      doobTransformHomeomorph hpos hfin :=
  rfl

end MartinCompactification

/-! ## Restriction to a set that is never entered from outside -/

section Restrict

variable {K : NonnegKernel ι} {C : Set ι}

/-- **Paths into a set never entered from outside stay in it**: when no entry of `K` leads from
outside `C` into `C`, the powers of the restriction of `K` to `C` are those of `K` between states
of `C`. -/
theorem pow_restrict_apply_of_noEntry (hC : ∀ a b, a ∉ C → b ∈ C → K a b = 0) (n : ℕ)
    (i j : C) : (K.restrict C ^ n) i j = (K ^ n) i j := by
  induction n generalizing j with
  | zero =>
    by_cases h : i = j
    · subst h
      rw [pow_zero, pow_zero, one_apply_self, one_apply_self]
    · rw [pow_zero, pow_zero, one_apply_of_ne h, one_apply_of_ne (fun h' => h (Subtype.ext h'))]
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply, mul_apply]
    simp only [ih, restrict_apply]
    refine tsum_subtype_eq_of_support_subset (f := fun m => (K ^ n) i m * K m j) ?_
    intro m hm
    by_contra hmC
    exact (Function.mem_support.1 hm) (by rw [hC m j hmC j.2, mul_zero])

/-- When no entry of `K` leads from outside `C` into `C`, the Green kernel vanishes from a state
outside `C` to a state of `C`. -/
theorem green_apply_eq_zero_of_noEntry (hC : ∀ a b, a ∉ C → b ∈ C → K a b = 0) {a b : ι}
    (ha : a ∉ C) (hb : b ∈ C) : green K a b = 0 := by
  by_contra h
  have hr := (green_apply_ne_zero_iff K a b).1 h
  have key : ∀ c, Relation.ReflTransGen (fun a b => K a b ≠ 0) a c → c ∉ C := by
    intro c hc
    induction hc with
    | refl => exact ha
    | tail _ hcd ih => exact fun hd => hcd (hC _ _ ih hd)
  exact key b hr hb

/-- When no entry of `K` leads from outside `C` into `C`, the Green kernel of the restriction to
`C` is that of `K` between states of `C`. -/
theorem green_restrict_apply_of_noEntry (hC : ∀ a b, a ∉ C → b ∈ C → K a b = 0) (i j : C) :
    green (K.restrict C) i j = green K i j := by
  simp only [green_apply, pow_restrict_apply_of_noEntry hC]

/-- When no entry of `K` leads from outside `C` into `C`, the Green measure of the restriction of
`K` to `C`, from `π` read on `C`, is at every state of `C` the Green measure of `K` from `π`. -/
theorem refGreen_restrict_of_noEntry (hC : ∀ a b, a ∉ C → b ∈ C → K a b = 0)
    (π : ι → ℝ≥0∞) (j : C) : refGreen (K.restrict C) (fun o => π o) j = refGreen K π j := by
  simp only [refGreen_apply, green_restrict_apply_of_noEntry hC]
  refine tsum_subtype_eq_of_support_subset (f := fun o => π o * green K o j) ?_
  intro o ho
  by_contra hoC
  exact (Function.mem_support.1 ho) (by rw [green_apply_eq_zero_of_noEntry hC hoC j.2, mul_zero])

/-- When no entry of `K` leads from outside `C` into `C`, the Martin kernel of the restriction to
`C` at `π` restricted to `C` is that of `K` between states of `C`. -/
theorem martinKernel_restrict_of_noEntry (hC : ∀ a b, a ∉ C → b ∈ C → K a b = 0)
    (π : ι → ℝ≥0∞) (i j : C) :
    martinKernel (K.restrict C) (fun o => π o) i j = martinKernel K π i j := by
  rw [martinKernel_apply, martinKernel_apply, green_restrict_apply_of_noEntry hC,
    refGreen_restrict_of_noEntry hC]

/-- When no entry of `K` leads from outside `C` into `C`, the Martin kernel vanishes from a state
outside `C` to a state of `C`. -/
theorem martinKernel_apply_eq_zero_of_noEntry (hC : ∀ a b, a ∉ C → b ∈ C → K a b = 0)
    (π : ι → ℝ≥0∞) {a b : ι} (ha : a ∉ C) (hb : b ∈ C) : martinKernel K π a b = 0 := by
  rw [martinKernel_apply, green_apply_eq_zero_of_noEntry hC ha hb, ENNReal.zero_div]

/-- When no entry of `K` leads from outside `C` into `C`, a Martin reference of `K` restricted to
`C` is a Martin reference of the restriction of `K` to `C`. -/
theorem IsMartinReference.restrict_of_noEntry {π : ι → ℝ≥0∞} (hπ : IsMartinReference K π)
    (hC : ∀ a b, a ∉ C → b ∈ C → K a b = 0) :
    IsMartinReference (K.restrict C) (fun o => π o) := fun j => by
  rw [refGreen_restrict_of_noEntry hC]
  exact hπ j

/-- **The Martin kernel of a restricted Doob transform**: when no entry of `K` leads from outside
`C` into `C` and `g` is positive and finite on `C`, the Martin kernel of the Doob transform by `g`
of the restriction of `K` to `C`, at the reference `π · g`, is the Martin kernel of `K` at `π`
divided by `g` at the first argument. -/
theorem martinKernel_restrict_doobTransform (hC : ∀ a b, a ∉ C → b ∈ C → K a b = 0)
    {g : C → ℝ≥0∞} (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤) (π : ι → ℝ≥0∞) (i j : C) :
    martinKernel ((K.restrict C).doobTransform g) (fun o => π o * g o) i j =
      martinKernel K π i j / g i := by
  rw [martinKernel_doobTransform hpos hfin, martinKernel_restrict_of_noEntry hC]

/-- **A Martin reference of a restricted Doob transform**: when no entry of `K` leads from outside
`C` into `C` and `g` is positive and finite on `C`, `π · g` on `C` is a Martin reference of the
Doob transform by `g` of the restriction of `K` to `C`, for every Martin reference `π` of `K`. -/
theorem IsMartinReference.restrict_doobTransform {π : ι → ℝ≥0∞} (hπ : IsMartinReference K π)
    (hC : ∀ a b, a ∉ C → b ∈ C → K a b = 0) {g : C → ℝ≥0∞} (hpos : ∀ i, g i ≠ 0)
    (hfin : ∀ i, g i ≠ ⊤) :
    IsMartinReference ((K.restrict C).doobTransform g) (fun o => π o * g o) :=
  (isMartinReference_doobTransform_iff hpos hfin _).2 (hπ.restrict_of_noEntry hC)

end Restrict

/-! ## The compactification of a restriction inside that of `K` -/

namespace MartinCompactification

variable {K : NonnegKernel ι} {π : ι → ℝ≥0∞} {C : Set ι}

/-- Extending both coordinates from `C` to `ι` by zero is continuous. -/
theorem continuous_extend_val :
    Continuous fun p : (C → ℝ≥0∞) × (C → ℝ≥0∞) =>
      (Function.extend Subtype.val p.1 0, Function.extend Subtype.val p.2 0) := by
  have h : ∀ x : ι, Continuous fun q : C → ℝ≥0∞ => Function.extend Subtype.val q 0 x := by
    intro x
    by_cases hx : x ∈ C
    · have he : (fun q : C → ℝ≥0∞ => Function.extend Subtype.val q 0 x) =
          fun q => q ⟨x, hx⟩ :=
        funext fun q => Subtype.val_injective.extend_apply q 0 ⟨x, hx⟩
      rw [he]
      exact continuous_apply _
    · simp only [Function.extend_val_apply' hx, Pi.zero_apply]
      exact continuous_const
  exact (continuous_pi fun x => (h x).comp continuous_fst).prodMk
    (continuous_pi fun x => (h x).comp continuous_snd)

/-- Extending both coordinates from `C` to `ι` by zero is measurable. -/
theorem measurable_extend_val :
    Measurable fun p : (C → ℝ≥0∞) × (C → ℝ≥0∞) =>
      (Function.extend Subtype.val p.1 0, Function.extend Subtype.val p.2 0) := by
  have h : ∀ x : ι, Measurable fun q : C → ℝ≥0∞ => Function.extend Subtype.val q 0 x := by
    intro x
    by_cases hx : x ∈ C
    · have he : (fun q : C → ℝ≥0∞ => Function.extend Subtype.val q 0 x) =
          fun q => q ⟨x, hx⟩ :=
        funext fun q => Subtype.val_injective.extend_apply q 0 ⟨x, hx⟩
      rw [he]
      exact measurable_pi_apply _
    · simp only [Function.extend_val_apply' hx, Pi.zero_apply]
      exact measurable_const
  exact (measurable_pi_lambda _ fun x => (h x).comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun x => (h x).comp measurable_snd)

/-- When `C` is never entered from outside, the Martin embedding of a state of `C` for the
restriction, extended by zero, is its Martin embedding for `K`. -/
theorem martinEmbedding_restrict_extend (hC : ∀ a b, a ∉ C → b ∈ C → K a b = 0) (j : C) :
    (Function.extend Subtype.val (martinEmbedding (K.restrict C) (fun o => π o) j).1 0,
      Function.extend Subtype.val (martinEmbedding (K.restrict C) (fun o => π o) j).2 0) =
      martinEmbedding K π j := by
  ext x <;> dsimp only
  · by_cases hx : x ∈ C
    · rw [Function.extend_val_apply hx]
      exact martinKernel_restrict_of_noEntry hC π _ _
    · rw [Function.extend_val_apply' hx, Pi.zero_apply]
      exact (martinKernel_apply_eq_zero_of_noEntry hC π hx j.2).symm
  · by_cases hx : x ∈ C
    · rw [Function.extend_val_apply hx]
      change ({j} : Set C).indicator 1 ⟨x, hx⟩ = ({(j : ι)} : Set ι).indicator 1 x
      by_cases hxj : (⟨x, hx⟩ : C) = j
      · subst hxj
        rw [Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_mem (Set.mem_singleton _)]
        rfl
      · rw [Set.indicator_of_notMem (show (⟨x, hx⟩ : C) ∉ ({j} : Set C) from hxj),
          Set.indicator_of_notMem (show x ∉ ({(j : ι)} : Set ι) from fun h => hxj (Subtype.ext h))]
    · rw [Function.extend_val_apply' hx, Pi.zero_apply]
      have hne : x ∉ ({(j : ι)} : Set ι) := fun h => hx (h ▸ j.2)
      exact (Set.indicator_of_notMem hne _).symm

/-- **The compactification of a restriction inside that of `K`**: when no entry of `K` leads from
outside `C` into `C`, a point of the Martin compactification of the restriction of `K` to `C` (at
`π` restricted to `C`) goes to the point of the compactification of `K` whose coordinates agree on
`C` and vanish off `C`. -/
def ofRestrict (hC : ∀ a b, a ∉ C → b ∈ C → K a b = 0) :
    MartinCompactification (K.restrict C) (fun o => π o) → MartinCompactification K π :=
  fun ξ => ⟨(Function.extend Subtype.val (ξ : (C → ℝ≥0∞) × (C → ℝ≥0∞)).1 0,
      Function.extend Subtype.val (ξ : (C → ℝ≥0∞) × (C → ℝ≥0∞)).2 0),
    map_mem_closure (f := fun p : (C → ℝ≥0∞) × (C → ℝ≥0∞) =>
        (Function.extend Subtype.val p.1 0, Function.extend Subtype.val p.2 0))
      continuous_extend_val ξ.2 (by
        rintro _ ⟨j, rfl⟩
        exact ⟨j, (martinEmbedding_restrict_extend hC j).symm⟩)⟩

variable (hC : ∀ a b, a ∉ C → b ∈ C → K a b = 0)

/-- The map sends each embedded state of `C` to the same embedded state. Here the map is
`NonnegKernel.MartinCompactification.ofRestrict`, and no entry of `K` leads from outside `C` into
`C`. -/
theorem ofRestrict_ofIndex (j : C) :
    ofRestrict hC (ofIndex (K.restrict C) (fun o => π o) j) = ofIndex K π j :=
  Subtype.ext (martinEmbedding_restrict_extend hC j)

/-- On `C` the extended Martin kernel is unchanged by the map. Here the map is
`NonnegKernel.MartinCompactification.ofRestrict`, and no entry of `K` leads from outside `C` into
`C`. -/
theorem martinKernelAt_ofRestrict (x : C)
    (ξ : MartinCompactification (K.restrict C) (fun o => π o)) :
    martinKernelAt (x : ι) (ofRestrict hC ξ) = martinKernelAt x ξ :=
  Subtype.val_injective.extend_apply _ (0 : ι → ℝ≥0∞) x

/-- Off `C` the extended Martin kernel vanishes on the image of the map. Here the map is
`NonnegKernel.MartinCompactification.ofRestrict`, and no entry of `K` leads from outside `C` into
`C`. -/
theorem martinKernelAt_ofRestrict_of_notMem {x : ι} (hx : x ∉ C)
    (ξ : MartinCompactification (K.restrict C) (fun o => π o)) :
    martinKernelAt x (ofRestrict hC ξ) = 0 :=
  Function.extend_val_apply' hx

/-- The map carries boundary points to boundary points and no other point to the boundary. Here the
map is `NonnegKernel.MartinCompactification.ofRestrict`, and no entry of `K` leads from outside `C`
into `C`. -/
theorem ofRestrict_mem_martinBoundary_iff
    (ξ : MartinCompactification (K.restrict C) (fun o => π o)) :
    ofRestrict hC ξ ∈ martinBoundary K π ↔ ξ ∈ martinBoundary (K.restrict C) (fun o => π o) := by
  simp only [mem_martinBoundary_iff, ofRestrict]
  constructor
  · intro h
    funext x
    have := congrFun h x
    rwa [Subtype.val_injective.extend_apply] at this
  · intro h
    rw [h]
    funext x
    by_cases hx : x ∈ C
    · rw [Function.extend_val_apply hx]
      rfl
    · exact Function.extend_val_apply' hx

theorem continuous_ofRestrict : Continuous (ofRestrict (π := π) hC) :=
  (continuous_extend_val.comp continuous_subtype_val).subtype_mk _

theorem injective_ofRestrict : Function.Injective (ofRestrict (π := π) hC) := by
  intro ξ η h
  have h' := congrArg Subtype.val h
  simp only [ofRestrict, Prod.mk.injEq] at h'
  apply Subtype.ext
  ext x
  · have := congrFun h'.1 x
    rwa [Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply] at this
  · have := congrFun h'.2 x
    rwa [Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply] at this

/-- **The compactification of a restriction is a closed subspace of that of `K`**. Here no entry of
`K` leads from outside `C` into `C`. -/
theorem isClosedEmbedding_ofRestrict : Topology.IsClosedEmbedding (ofRestrict (π := π) hC) :=
  (continuous_ofRestrict hC).isClosedEmbedding (injective_ofRestrict hC)

/-- **The image of the map is the closure of the embedded set `C`** in the compactification of `K`.
Here the map is `NonnegKernel.MartinCompactification.ofRestrict`, and no entry of `K` leads from
outside `C` into `C`. -/
theorem range_ofRestrict :
    Set.range (ofRestrict (π := π) hC) = closure (ofIndex K π '' C) := by
  apply le_antisymm
  · rw [← Set.image_univ,
      ← (denseRange_ofIndex (K := K.restrict C) (π := fun o => π o)).closure_range]
    refine ((image_closure_subset_closure_image (continuous_ofRestrict hC)).trans
      (closure_mono ?_))
    rintro _ ⟨_, ⟨j, -, rfl⟩, rfl⟩
    exact ⟨j, j.2, (ofRestrict_ofIndex hC j).symm⟩
  · refine closure_minimal ?_ (isClosedEmbedding_ofRestrict hC).isClosed_range
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨_, ofRestrict_ofIndex hC ⟨j, hj⟩⟩

theorem measurable_ofRestrict : Measurable (ofRestrict (π := π) hC) :=
  (measurable_extend_val.comp measurable_subtype_coe).subtype_mk

/-- On a countable index the map is a measurable embedding of the Borel σ-algebras. Here the map is
`NonnegKernel.MartinCompactification.ofRestrict`, and no entry of `K` leads from outside `C` into
`C`. -/
theorem measurableEmbedding_ofRestrict [Countable ι] :
    MeasurableEmbedding (ofRestrict (π := π) hC) :=
  (isClosedEmbedding_ofRestrict hC).measurableEmbedding

end MartinCompactification

/-! ## The h-process of an excessive function vanishing somewhere -/

section HProcess

variable {K : NonnegKernel ι} {C : Set ι}

/-- **An excessive function is never entered from its zeros**: no entry of `K` leads from a zero of
an excessive function `h` to a state where `h` is nonzero. -/
theorem IsExcessive.entry_eq_zero_of_notMem_support {h : ι → ℝ≥0∞} (hh : IsExcessive K h) :
    ∀ a b, a ∉ Function.support h → b ∈ Function.support h → K a b = 0 := by
  intro a b ha hb
  rw [Function.notMem_support] at ha
  have h1 : (K • h) a = 0 := le_antisymm (ha ▸ hh a) zero_le
  rw [smul_apply, ENNReal.tsum_eq_zero] at h1
  exact (mul_eq_zero.1 (h1 b)).resolve_right hb

/-- For `h` vanishing off `C`, the restriction of `K` to `C` acts on `h` as `K` does, at every state
of `C`. -/
theorem restrict_smul_apply_of_support_subset {h : ι → ℝ≥0∞} (hs : Function.support h ⊆ C)
    (i : C) : (K.restrict C • fun j : C => h j) i = (K • h) i := by
  rw [smul_apply, smul_apply]
  exact tsum_subtype_eq_of_support_subset (f := fun j => K i j * h j)
    ((Function.support_mul_subset_right _ _).trans hs)

/-- The restriction to `C` of an excessive function vanishing off `C` is excessive for the
restriction of `K` to `C`. -/
theorem IsExcessive.restrict_of_support_subset {h : ι → ℝ≥0∞} (hh : IsExcessive K h)
    (hs : Function.support h ⊆ C) : IsExcessive (K.restrict C) fun j : C => h j := fun i => by
  rw [restrict_smul_apply_of_support_subset hs]
  exact hh i

/-- The restriction to `C` of a harmonic function vanishing off `C` is harmonic for the restriction
of `K` to `C`. -/
theorem IsHarmonic.restrict_of_support_subset {h : ι → ℝ≥0∞} (hh : IsHarmonic K h)
    (hs : Function.support h ⊆ C) : IsHarmonic (K.restrict C) fun j : C => h j := by
  funext i
  rw [restrict_smul_apply_of_support_subset hs, hh]

/-- **The Doob transform by a harmonic function has row sums one** at every state where the
function is positive and finite. -/
theorem IsHarmonic.tsum_doobTransform_eq_one {h : ι → ℝ≥0∞} (hh : IsHarmonic K h) {i : ι}
    (h0 : h i ≠ 0) (htop : h i ≠ ⊤) : ∑' j, K.doobTransform h i j = 1 := by
  rw [tsum_doobTransform, hh, ENNReal.div_self h0 htop]

/-- **Reference masses agree under a restricted Doob transform**: for `g` positive and finite on
`C` and `h` vanishing off `C`, the mass of `h / g` against `π · g` on `C` is the mass of `h` against
`π`. -/
theorem tsum_subtype_mul_mul_div_eq {g : C → ℝ≥0∞} (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤)
    (π : ι → ℝ≥0∞) {h : ι → ℝ≥0∞} (hs : Function.support h ⊆ C) :
    ∑' o : C, π o * g o * (h o / g o) = ∑' o, π o * h o := by
  rw [tsum_mul_mul_div_eq hpos hfin (fun o : C => π o) (fun o : C => h o)]
  exact tsum_subtype_eq_of_support_subset (f := fun o => π o * h o)
    ((Function.support_mul_subset_right _ _).trans hs)

namespace MartinCompactification

variable {π : ι → ℝ≥0∞} (hC : ∀ a b, a ∉ C → b ∈ C → K a b = 0) {g : C → ℝ≥0∞}
  (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤)

/-- **The compactification of a restricted Doob transform inside that of `K`**: when no entry of
`K` leads from outside `C` into `C` and `g` is positive and finite on `C`, a point of the Martin
compactification of the Doob transform by `g` of the restriction of `K` to `C` (at the reference
`π · g`) goes to the point of the compactification of `K` whose first coordinate is multiplied by
`g` on `C` and vanishes off `C`. -/
def ofRestrictDoobTransform :
    MartinCompactification ((K.restrict C).doobTransform g) (fun o => π o * g o) →
      MartinCompactification K π :=
  ofRestrict hC ∘ (doobTransformHomeomorph (K := K.restrict C) (π := fun o => π o) hpos hfin).symm

/-- The map sends each embedded state of `C` to the same embedded state. Here the map is
`NonnegKernel.MartinCompactification.ofRestrictDoobTransform`, no entry of `K` leads from outside
`C` into `C` and `g` is positive and finite on `C`. -/
theorem ofRestrictDoobTransform_ofIndex (j : C) :
    ofRestrictDoobTransform hC hpos hfin
        (ofIndex ((K.restrict C).doobTransform g) (fun o => π o * g o) j) = ofIndex K π j := by
  simp only [ofRestrictDoobTransform, Function.comp_apply]
  rw [doobTransformHomeomorph_symm_ofIndex, ofRestrict_ofIndex]

/-- **The extended Martin kernel under the map**: on `C` it is multiplied by `g`. Here the map is
`NonnegKernel.MartinCompactification.ofRestrictDoobTransform`, no entry of `K` leads from outside
`C` into `C` and `g` is positive and finite on `C`. -/
theorem martinKernelAt_ofRestrictDoobTransform (x : C)
    (η : MartinCompactification ((K.restrict C).doobTransform g) (fun o => π o * g o)) :
    martinKernelAt (x : ι) (ofRestrictDoobTransform hC hpos hfin η) = martinKernelAt x η * g x :=
  martinKernelAt_ofRestrict hC x _

/-- Off `C` the extended Martin kernel vanishes on the image of the map. Here the map is
`NonnegKernel.MartinCompactification.ofRestrictDoobTransform`, no entry of `K` leads from outside
`C` into `C` and `g` is positive and finite on `C`. -/
theorem martinKernelAt_ofRestrictDoobTransform_of_notMem {x : ι} (hx : x ∉ C)
    (η : MartinCompactification ((K.restrict C).doobTransform g) (fun o => π o * g o)) :
    martinKernelAt x (ofRestrictDoobTransform hC hpos hfin η) = 0 :=
  martinKernelAt_ofRestrict_of_notMem hC hx _

/-- The map carries boundary points to boundary points and no other point to the boundary. Here the
map is `NonnegKernel.MartinCompactification.ofRestrictDoobTransform`, no entry of `K` leads from
outside `C` into `C` and `g` is positive and finite on `C`. -/
theorem ofRestrictDoobTransform_mem_martinBoundary_iff
    (η : MartinCompactification ((K.restrict C).doobTransform g) (fun o => π o * g o)) :
    ofRestrictDoobTransform hC hpos hfin η ∈ martinBoundary K π ↔
      η ∈ martinBoundary ((K.restrict C).doobTransform g) (fun o => π o * g o) := by
  rw [ofRestrictDoobTransform, Function.comp_apply, ofRestrict_mem_martinBoundary_iff,
    mem_martinBoundary_iff, mem_martinBoundary_iff, coe_doobTransformHomeomorph_symm]

/-- **The compactification of a restricted Doob transform is a closed subspace of that of `K`**.
Here no entry of `K` leads from outside `C` into `C` and `g` is positive and finite on `C`. -/
theorem isClosedEmbedding_ofRestrictDoobTransform :
    Topology.IsClosedEmbedding (ofRestrictDoobTransform (π := π) hC hpos hfin) :=
  (isClosedEmbedding_ofRestrict hC).comp (Homeomorph.isClosedEmbedding _)

/-- **The image of the map is the closure of the embedded set `C`** in the compactification of `K`.
Here the map is `NonnegKernel.MartinCompactification.ofRestrictDoobTransform`, no entry of `K` leads
from outside `C` into `C` and `g` is positive and finite on `C`. -/
theorem range_ofRestrictDoobTransform :
    Set.range (ofRestrictDoobTransform (π := π) hC hpos hfin) = closure (ofIndex K π '' C) := by
  rw [ofRestrictDoobTransform, Set.range_comp, Homeomorph.range_coe, Set.image_univ,
    range_ofRestrict]

theorem measurable_ofRestrictDoobTransform :
    Measurable (ofRestrictDoobTransform (π := π) hC hpos hfin) :=
  (measurable_ofRestrict hC).comp (measurable_doobTransformHomeomorph_symm hpos hfin)

/-- On a countable index the map is a measurable embedding of the Borel σ-algebras. Here the map is
`NonnegKernel.MartinCompactification.ofRestrictDoobTransform`, no entry of `K` leads from outside
`C` into `C` and `g` is positive and finite on `C`. -/
theorem measurableEmbedding_ofRestrictDoobTransform [Countable ι] :
    MeasurableEmbedding (ofRestrictDoobTransform (π := π) hC hpos hfin) :=
  (isClosedEmbedding_ofRestrictDoobTransform hC hpos hfin).measurableEmbedding

end MartinCompactification

end HProcess

end NonnegKernel
