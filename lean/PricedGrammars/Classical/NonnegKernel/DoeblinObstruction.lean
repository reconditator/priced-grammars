/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin

/-!
# An obstruction to the Doeblin condition

The Doeblin condition `(Dn)` asks for `n ≥ 1`, `c > 0` and a probability `𝔡` with
`c 𝔡(j) ≤ Kⁿ(i, j)` at every pair. If at every index `j` some sequence of starting indices sends
`Kⁿ(·, j)` to zero, no such `c` and `𝔡` exist at that `n`: an index `j` with `𝔡(j) > 0` would
force `c 𝔡(j) ≤ 0`.

## Main results

* `NonnegKernel.not_isDoeblin_of_tendsto` — if for every `j` there are starting indices `f k` with
  `Kⁿ(f k, j) → 0`, then `K` satisfies the Doeblin condition at `n` for no `c` and `𝔡`.

## Modeling decisions

* The hypothesis is stated at one power `n`; a kernel satisfying it at every `n` satisfies the
  Doeblin condition at no `n`.

## Scope

* Only this sufficient condition for the failure is stated.

## Tags

nonnegative kernel, Doeblin condition, minorisation
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **No Doeblin minorisation when columns vanish along a sequence**: if at every index `j` some
starting indices `f k` have `Kⁿ(f k, j) → 0`, then no `c` and no probability `𝔡` satisfy the
Doeblin condition at the power `n`. -/
theorem not_isDoeblin_of_tendsto {K : NonnegKernel ι} {n : ℕ}
    (h : ∀ j, ∃ f : ℕ → ι, Tendsto (fun k => (K ^ n) (f k) j) atTop (𝓝 0)) (c : ℝ≥0∞)
    (𝔡 : PMF ι) : ¬ K.IsDoeblin n c 𝔡 := by
  rintro ⟨-, hc, hD⟩
  obtain ⟨j, hj⟩ := 𝔡.support_nonempty
  obtain ⟨f, hf⟩ := h j
  have hle : c * 𝔡 j ≤ 0 := ge_of_tendsto' hf fun k => hD (f k) j
  rcases mul_eq_zero.1 (le_antisymm hle zero_le) with h0 | h0
  · exact hc.ne' h0
  · exact hj h0

end NonnegKernel
