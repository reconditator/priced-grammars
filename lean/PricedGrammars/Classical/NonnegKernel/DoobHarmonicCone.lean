/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.DoobTransform
public import PricedGrammars.Classical.NonnegKernel.Irreducible
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The harmonic cone under a Doob transform

For a nonnegative kernel `K` on an arbitrary type `ι` and a function `x : ι → [0, ∞]` positive and
finite at every index, the Doob transform `K^x i j = K i j * x j / x i` carries the harmonic
functions of `K` to those of `K^x` by division by `x`: `h` is `K`-harmonic iff `h / x` is
`K^x`-harmonic. Division by `x` is therefore a bijection from the finite nonnegative `K`-harmonic
functions onto the finite nonnegative `K^x`-harmonic functions, with inverse multiplication by
`x`. The transform also keeps irreducibility and the finiteness of the Green kernel.

## Main results

Standing: `x` positive and finite at every index; `ι` arbitrary.

* `NonnegKernel.doobTransform_smul_div` — `(K^x • (h / x)) i = (K • h) i / x i`, for every
  `h : ι → [0, ∞]`.
* `NonnegKernel.isHarmonic_doobTransform_div_iff` — `h / x` is `K^x`-harmonic iff `h` is
  `K`-harmonic.
* `NonnegKernel.bijOn_div_isHarmonic_doobTransform` — division by `x` is a bijection from the
  finite `K`-harmonic functions onto the finite `K^x`-harmonic functions, inverse to
  multiplication by `x`.
* `NonnegKernel.doobTransform_ne_zero_iff`, `NonnegKernel.isIrreducible_doobTransform_iff` —
  `K^x` has the zero entries of `K`, so it is irreducible iff `K` is.
* `NonnegKernel.green_doobTransform_ne_top_iff` — the Green kernel of `K^x` is finite at
  `(i, j)` iff that of `K` is.
* `NonnegKernel.isHarmonic_tsum` — any kernel, no hypothesis on `x`: a pointwise sum of a family
  of harmonic functions is harmonic.
* `ENNReal.tsum_div_mul_tsum_div_mul` — for `F = Σ_i f i` finite,
  `(F / c)·Σ_i (f i / F)·g i = Σ_i (f i / c)·g i`: the sum splits along the parts of `F`.

## Modeling decisions

* Functions take values in `[0, ∞]`; "finite" means `≠ ⊤` at every index. Division by `x` is
  pointwise, so it is additive and commutes with nonnegative scalars; together with the
  bijection it identifies the two cones as ordered cones.
* No hypothesis on `K` (no row bound, no irreducibility) is needed for the harmonic statements;
  the positivity and finiteness of `x` at every index is used to cancel `x j / x j`.

## Scope

* Only the harmonic cones are compared; the excessive functions, the Martin boundaries of the
  two kernels and the integral representation of the cones are not stated here (the boundaries
  correspond by `NonnegKernel.MartinCompactification.doobTransformHomeomorph`, the
  representations by `NonnegKernel.martinRepresentation_bijOn_doobTransform`).
* `x` is assumed positive and finite at every index; at an index where `x` vanishes or is
  infinite the transform loses the row or the column and the statements are not claimed.

## References

J. L. Doob, *Discrete potential theory and boundaries*, J. Math. Mech. 8 (1959) 433–458;
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

nonnegative kernel, Doob transform, h-transform, harmonic function, cone, irreducible, Green kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace ENNReal

/-- Splitting a sum of products along the parts of a sum: for `F = Σ_i f i` finite,
`(F / c) · Σ_i (f i / F) · g i = Σ_i (f i / c) · g i` in `[0, ∞]` (both sides vanish when `F = 0`).
-/
theorem tsum_div_mul_tsum_div_mul {κ : Type*} (f g : κ → ℝ≥0∞) (c : ℝ≥0∞)
    (hF : ∑' j, f j ≠ ⊤) :
    (∑' j, f j) / c * ∑' i, f i / (∑' j, f j) * g i = ∑' i, f i / c * g i := by
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  by_cases h0 : ∑' j, f j = 0
  · have hi : f i = 0 := ENNReal.tsum_eq_zero.mp h0 i
    simp [h0, hi]
  · simp only [div_eq_mul_inv]
    calc (∑' j, f j) * c⁻¹ * (f i * (∑' j, f j)⁻¹ * g i)
        = f i * c⁻¹ * g i * ((∑' j, f j) * (∑' j, f j)⁻¹) := by ring
      _ = f i * c⁻¹ * g i := by rw [ENNReal.mul_inv_cancel h0 hF, mul_one]

end ENNReal

namespace NonnegKernel

variable {ι : Type*} {K : NonnegKernel ι} {x : ι → ℝ≥0∞}

/-- **A sum of harmonic functions is harmonic**: for any family `h : κ → ι → [0, ∞]` of
`K`-harmonic functions, the pointwise sum `Σ_k h k` (in `[0, ∞]`) is `K`-harmonic. -/
theorem isHarmonic_tsum {κ : Type*} (h : κ → ι → ℝ≥0∞) (hh : ∀ k, IsHarmonic K (h k)) :
    IsHarmonic K fun i => ∑' k, h k i := by
  rw [IsHarmonic, smul_tsum]
  exact funext fun i => tsum_congr fun k => congrFun (hh k) i

/-- The Doob transform acting on `h / x` is `(K • h) / x`, for `x` positive and finite at every
index. -/
theorem doobTransform_smul_div (hpos : ∀ i, x i ≠ 0) (hfin : ∀ i, x i ≠ ⊤) (h : ι → ℝ≥0∞)
    (i : ι) : (doobTransform K x • fun j => h j / x j) i = (K • h) i / x i := by
  rw [smul_apply, smul_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun j => ?_
  rw [doobTransform_apply]
  have hc : x j * (x j)⁻¹ = 1 := ENNReal.mul_inv_cancel (hpos j) (hfin j)
  simp only [div_eq_mul_inv]
  calc K i j * x j * (x i)⁻¹ * (h j * (x j)⁻¹) = K i j * h j * (x i)⁻¹ * (x j * (x j)⁻¹) := by
        ring
    _ = K i j * h j * (x i)⁻¹ := by rw [hc, mul_one]

/-- **The Doob transform carries harmonic functions to harmonic functions**: for `x` positive and
finite at every index, `h / x` is harmonic for `K^x` iff `h` is harmonic for `K`. -/
theorem isHarmonic_doobTransform_div_iff (hpos : ∀ i, x i ≠ 0) (hfin : ∀ i, x i ≠ ⊤)
    (h : ι → ℝ≥0∞) :
    IsHarmonic (doobTransform K x) (fun j => h j / x j) ↔ IsHarmonic K h := by
  simp only [IsHarmonic, funext_iff, doobTransform_smul_div hpos hfin]
  refine forall_congr' fun i => ⟨fun he => ?_, fun he => by rw [he]⟩
  have h2 := congrArg (· * x i) he
  simpa only [ENNReal.div_mul_cancel (hpos i) (hfin i)] using h2

/-- **The harmonic cones of `K` and of its Doob transform agree up to division by `x`**: for `x`
positive and finite at every index, `h ↦ h / x` is a bijection from the finite `K`-harmonic
functions onto the finite `K^x`-harmonic functions, and `g ↦ g * x` is its inverse. -/
theorem bijOn_div_isHarmonic_doobTransform (hpos : ∀ i, x i ≠ 0) (hfin : ∀ i, x i ≠ ⊤) :
    Set.BijOn (fun h j => h j / x j) {h | IsHarmonic K h ∧ ∀ i, h i ≠ ⊤}
        {g | IsHarmonic (doobTransform K x) g ∧ ∀ i, g i ≠ ⊤} ∧
      Set.InvOn (fun g j => g j * x j) (fun h j => h j / x j)
        {h | IsHarmonic K h ∧ ∀ i, h i ≠ ⊤}
        {g | IsHarmonic (doobTransform K x) g ∧ ∀ i, g i ≠ ⊤} := by
  have hinv : Set.InvOn (fun g j => g j * x j) (fun h j => h j / x j)
      {h | IsHarmonic K h ∧ ∀ i, h i ≠ ⊤}
      {g | IsHarmonic (doobTransform K x) g ∧ ∀ i, g i ≠ ⊤} :=
    ⟨fun h _ => funext fun j => ENNReal.div_mul_cancel (hpos j) (hfin j),
      fun g _ => funext fun j => ENNReal.mul_div_cancel_right (hpos j) (hfin j)⟩
  have hmaps : Set.MapsTo (fun h j => h j / x j) {h | IsHarmonic K h ∧ ∀ i, h i ≠ ⊤}
      {g | IsHarmonic (doobTransform K x) g ∧ ∀ i, g i ≠ ⊤} := fun h hh =>
    ⟨(isHarmonic_doobTransform_div_iff hpos hfin h).mpr hh.1,
      fun i => ENNReal.div_ne_top (hh.2 i) (hpos i)⟩
  have hback : Set.MapsTo (fun g j => g j * x j)
      {g | IsHarmonic (doobTransform K x) g ∧ ∀ i, g i ≠ ⊤}
      {h | IsHarmonic K h ∧ ∀ i, h i ≠ ⊤} := fun g hg => by
    refine ⟨(isHarmonic_doobTransform_div_iff hpos hfin _).mp ?_,
      fun i => ENNReal.mul_ne_top (hg.2 i) (hfin i)⟩
    have he : (fun j => g j * x j / x j) = g :=
      funext fun j => ENNReal.mul_div_cancel_right (hpos j) (hfin j)
    simpa only [he] using hg.1
  exact ⟨hinv.bijOn hmaps hback, hinv⟩

/-- An entry of the Doob transform vanishes exactly where the entry of `K` does, for `x` positive
and finite at every index. -/
theorem doobTransform_ne_zero_iff (hpos : ∀ i, x i ≠ 0) (hfin : ∀ i, x i ≠ ⊤) (i j : ι) :
    doobTransform K x i j ≠ 0 ↔ K i j ≠ 0 := by
  rw [doobTransform_apply, Ne, ENNReal.div_eq_zero_iff, mul_eq_zero]
  simp [hpos j, hfin i]

/-- **The Doob transform keeps irreducibility**: for `x` positive and finite at every index, `K^x`
is irreducible iff `K` is. -/
theorem isIrreducible_doobTransform_iff (hpos : ∀ i, x i ≠ 0) (hfin : ∀ i, x i ≠ ⊤) :
    IsIrreducible (doobTransform K x) ↔ IsIrreducible K := by
  have hrel : (fun a b => doobTransform K x a b ≠ 0) = fun a b => K a b ≠ 0 :=
    funext fun a => funext fun b => propext (doobTransform_ne_zero_iff hpos hfin a b)
  simp only [IsIrreducible, hrel]

/-- **The Doob transform keeps transience**: for `x` positive and finite at every index, the Green
kernel of `K^x` is finite at `(i, j)` iff the Green kernel of `K` is. -/
theorem green_doobTransform_ne_top_iff (hpos : ∀ i, x i ≠ 0) (hfin : ∀ i, x i ≠ ⊤) (i j : ι) :
    green (doobTransform K x) i j ≠ ⊤ ↔ green K i j ≠ ⊤ := by
  rw [green_doobTransform hpos hfin, doobTransform_apply, Ne, Ne,
    ENNReal.div_eq_top, ENNReal.mul_eq_top]
  simp [hpos i, hpos j, hfin i, hfin j]

end NonnegKernel
