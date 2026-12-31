/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Classical.NonnegKernel.TabooSeries

/-!
# The action of a taboo kernel, and harmonic functions of the killed kernel

The taboo kernel `taboo K H` keeps the entries of `K` into the complement of `H` and kills the
entries into `H`. Its action on a function `v` is the action of `K` on `v` cut to the
complement of `H`. A function harmonic for the taboo kernel restricts, on the complement of `H`,
to a harmonic function of the kernel `K` restricted to the complement (the killed kernel).

## Main results

* `NonnegKernel.taboo_smul_eq_smul_indicator_compl` — `taboo K H • v = K • Hᶜ.indicator v`; no
  hypothesis.
* `NonnegKernel.IsHarmonic.restrict_compl` — if `v` is harmonic for `taboo K H`, its restriction
  to `Hᶜ` is harmonic for `K.restrict Hᶜ`; no hypothesis.

## Modeling decisions

* Values in `[0, ∞]` (`NonnegKernel`); every series is an unconditional sum, so no summability
  hypothesis is needed.

## Scope

* Only these two identities are proved; the values of a taboo-harmonic function on `H` are
  determined by its values off `H` (the first identity at a point of `H`), and nothing further is
  said about them.

## Tags

nonnegative kernel, taboo kernel, killed kernel, harmonic function
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **The taboo kernel acts through the complement**: `taboo K H • v = K • Hᶜ.indicator v`. -/
theorem taboo_smul_eq_smul_indicator_compl (K : NonnegKernel ι) (H : Set ι) (v : ι → ℝ≥0∞) :
    taboo K H • v = K • Hᶜ.indicator v := by
  funext i
  rw [smul_apply, smul_apply]
  refine tsum_congr fun j => ?_
  by_cases hj : j ∈ H
  · rw [taboo_apply_of_mem K hj, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hj),
      zero_mul, mul_zero]
  · rw [taboo_apply_of_notMem K hj, Set.indicator_of_mem (Set.mem_compl hj)]

/-- **A taboo-harmonic function is harmonic for the killed kernel** on the complement of the
taboo set. -/
theorem IsHarmonic.restrict_compl {K : NonnegKernel ι} {H : Set ι} {v : ι → ℝ≥0∞}
    (hv : (taboo K H).IsHarmonic v) : (K.restrict Hᶜ).IsHarmonic fun i : (Hᶜ : Set ι) => v i := by
  funext i
  have h := congrFun hv i
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply] at h
  rw [smul_apply, ← h]
  simp_rw [restrict_apply]
  rw [tsum_subtype (Hᶜ : Set ι) (fun j => K i j * v j)]
  refine tsum_congr fun j => ?_
  rw [Set.indicator_mul_right]

end NonnegKernel
