/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.DoobTransform
import PricedGrammars.Classical.NonnegKernel.MartinDoobTransform

/-!
# The powers of a kernel on an excessive function

The powers of a nonnegative kernel applied to an excessive function decrease to its harmonic part,
which is defined as their infimum. The Doob transform by an excessive function has a zero row at a
state where the function vanishes. The harmonic part of the constant one is at most one. On one
state with the kernel `1` and the source `1` the equation `y = d + M y` has no finite solution,
although every finite constant is harmonic.

## Main results

* `NonnegKernel.IsExcessive.tendsto_pow_smul_harmonicPart` — `(M^n h)(i)` tends to the harmonic
  part of an excessive `h` at every index.
* `NonnegKernel.IsExcessive.doobTransform_apply_eq_zero` — the row of the Doob transform by an
  excessive function at one of its zeros is zero.
* `NonnegKernel.harmonicPart_one_le_one` — the harmonic part of the constant one is at most one,
  for every kernel.
* `NonnegKernel.oneState_no_finite_solution` — on one state with `M = 1` and `d = 1` the potential
  of `d` is infinite, `y = d + M y` has no finite solution, every constant is harmonic, and the
  potential plus any constant is infinite.

## Modeling decisions

* Kernels and functions take values in `[0, ∞]`; the harmonic part is `NonnegKernel.harmonicPart`,
  the infimum of the powers.

## Scope

* The limit is stated for excessive functions only.

## Tags

nonnegative kernel, excessive function, harmonic part, Riesz decomposition
-/

@[expose] public section

open scoped ENNReal Topology

open Filter

namespace NonnegKernel

variable {ι : Type*} {K : NonnegKernel ι}

/-- **The powers of a kernel on an excessive function tend to its harmonic part**, at every
index. -/
theorem IsExcessive.tendsto_pow_smul_harmonicPart {h : ι → ℝ≥0∞} (hh : IsExcessive K h) (i : ι) :
    Tendsto (fun n => (K ^ n • h) i) atTop (𝓝 (harmonicPart K h i)) := by
  rw [harmonicPart_apply]
  exact tendsto_atTop_iInf fun _ _ hmn => hh.antitone_pow_smul hmn i

/-- **The Doob transform by an excessive function has a zero row** at every state where the function
vanishes. -/
theorem IsExcessive.doobTransform_apply_eq_zero {h : ι → ℝ≥0∞} (hh : IsExcessive K h) {i : ι}
    (hi : h i = 0) (j : ι) : K.doobTransform h i j = 0 := by
  have h0 : K i j * h j = 0 := by
    by_cases hj : h j = 0
    · rw [hj, mul_zero]
    · rw [hh.entry_eq_zero_of_notMem_support i j (fun hs => hs hi) hj, zero_mul]
  rw [doobTransform_apply, h0, ENNReal.zero_div]

/-- **The harmonic part of the constant one is at most one**, for every kernel. -/
theorem harmonicPart_one_le_one (K : NonnegKernel ι) (i : ι) :
    harmonicPart K (1 : ι → ℝ≥0∞) i ≤ 1 := by
  rw [harmonicPart_apply]
  refine (iInf_le _ 0).trans ?_
  rw [pow_zero, one_smul]
  rfl

/-- **A source of infinite potential has no finite solution**: on one state with the kernel `1` and
the source `1`, the potential of the source is infinite, `y = d + M y` has no finite solution, every
constant is harmonic, and the potential plus any constant is infinite. -/
theorem oneState_no_finite_solution :
    potential (1 : NonnegKernel Unit) 1 () = ⊤ ∧
      (¬ ∃ y : Unit → ℝ≥0∞, y = 1 + (1 : NonnegKernel Unit) • y ∧ y () ≠ ⊤) ∧
      ∀ h : Unit → ℝ≥0∞, IsHarmonic (1 : NonnegKernel Unit) h ∧
        (potential (1 : NonnegKernel Unit) 1 + h) () = ⊤ := by
  have hp : potential (1 : NonnegKernel Unit) 1 () = ⊤ := by
    rw [potential_apply]
    simp only [one_pow, one_smul, Pi.one_apply]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  refine ⟨hp, ?_, fun h => ⟨one_smul _ h, by rw [Pi.add_apply, hp, top_add]⟩⟩
  rintro ⟨y, hy, hfin⟩
  have h := congrFun hy ()
  rw [one_smul, Pi.add_apply, Pi.one_apply] at h
  exact (ENNReal.lt_add_right hfin one_ne_zero).ne (h.trans (add_comm _ _))

end NonnegKernel
