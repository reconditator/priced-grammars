/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Classical.NonnegKernel.Transpose

/-!
# The resolvent iteration started at a harmonic function; the potential of a point mass

For a nonnegative kernel `K` on any index type and a source `d`, the iteration `y ↦ d + K • y`
started at `0` climbs to the potential `G d` (the least solution of `y = d + K • y`). Started at a
harmonic function `h` instead, it converges to `G d + h`; the least solution is `G d`. The module
also reads the potential of the transposed kernel at a point mass as a row of the Green kernel,
`(Kᵀ)` potential of `𝟙_i` at `j` equal to `G(i, j)`: the measure-side form of the Green kernel.

## Main results

* `NonnegKernel.iterate_affineOrderHom_of_isHarmonic` — `n` steps of the iteration from a
  harmonic `h` give `Σ_{k<n} K^k • d + h`; no finiteness.
* `NonnegKernel.tendsto_iterate_affineOrderHom_of_isHarmonic` — from a harmonic `h` the iteration
  converges, coordinatewise, to `G d + h`; no finiteness.
* `NonnegKernel.potential_transpose_single` — `Kᵀ`'s potential at the point mass `𝟙_i` is the
  row `j ↦ G(i, j)` of the Green kernel of `K`.

## Modeling decisions

* Values lie in `[0, ∞]`; the harmonic function may take the value `∞`, and the statements hold
  as they stand.
* The point mass is `Pi.single i 1`, read under a given decidable equality on the index type.

## Scope

* Nothing is said about convergence from an initial vector that is neither `0` nor harmonic.

## Tags

nonnegative kernel, potential, harmonic function, Green kernel, iteration
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **The iteration from a harmonic function**: `n` steps of `y ↦ d + K • y` started at a
harmonic `h` give `Σ_{k<n} K^k • d + h`. -/
theorem iterate_affineOrderHom_of_isHarmonic (K : NonnegKernel ι) (d : ι → ℝ≥0∞)
    {h : ι → ℝ≥0∞} (hh : K.IsHarmonic h) (n : ℕ) :
    (affineOrderHom K d)^[n] h = ∑ k ∈ Finset.range n, K ^ k • d + h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, affineOrderHom_apply, smul_add, hh, Finset.smul_sum,
      Finset.sum_range_succ']
    simp only [pow_zero, one_smul, (pow_succ_smul K _ d).2]
    rw [add_comm _ d, add_assoc]

/-- **From a harmonic function the iteration converges to the potential plus that function**: `(d +
K •)^n h → G d + h` coordinatewise, so from `h` it does not converge to the least solution `G d` at
a coordinate where `G d + h ≠ G d`. -/
theorem tendsto_iterate_affineOrderHom_of_isHarmonic (K : NonnegKernel ι) (d : ι → ℝ≥0∞)
    {h : ι → ℝ≥0∞} (hh : K.IsHarmonic h) (i : ι) :
    Filter.Tendsto (fun n => ((affineOrderHom K d)^[n] h) i) Filter.atTop
      (nhds (K.potential d i + h i)) := by
  simp_rw [iterate_affineOrderHom_of_isHarmonic K d hh, Pi.add_apply, Finset.sum_apply,
    potential_apply]
  exact (ENNReal.tendsto_nat_tsum _).add tendsto_const_nhds

/-- **The potential of the transpose at a point mass is a row of the Green kernel**:
`(Kᵀ) potential of 𝟙_i` at `j` is `G(i, j) = Σ_n K^n(i, j)`. -/
theorem potential_transpose_single [DecidableEq ι] (K : NonnegKernel ι) (i j : ι) :
    K.transpose.potential (Pi.single i 1) j = K.green i j := by
  rw [potential_apply, green_apply]
  refine tsum_congr fun n => ?_
  rw [smul_apply, ← pow_transpose_apply]
  rw [tsum_eq_single i fun k hk => by simp [hk]]
  simp

end NonnegKernel
