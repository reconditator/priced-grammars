/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Basic

/-!
# A function dominated by its own image under a kernel vanishes where the iterates do

For a nonnegative kernel `K` on an arbitrary type `ι`, a function `f : ι → [0, ∞]` with
`f ≤ K • f` (a *subharmonic* function, dominated by its own image) is dominated by every image
`K ^ n • f`. When `f` lies below a function `g` whose iterates `K ^ n • g` tend to `0` at an index,
`f` vanishes at that index. This is the countable, `[0, ∞]`-valued form of the vanishing of
subharmonic vectors of a nonnegative matrix whose powers tend to zero.

## Main results

* `NonnegKernel.le_pow_smul_of_le_smul` — `f ≤ K • f` gives `f ≤ K ^ n • f` for every `n`; no
  hypothesis.
* `NonnegKernel.eq_zero_of_le_smul` — if `f ≤ K • f`, `f ≤ g` and `K ^ n • g → 0` at an index `i`,
  then `f i = 0`; no finiteness or countability hypothesis.

## Modeling decisions

* Kernels and functions take values in `[0, ∞]` (`NonnegKernel`), so the domination needs no
  summability side condition; the decay hypothesis is pointwise, at the index where vanishing is
  claimed.

## Scope

* No spectral radius is read: the decay of `K ^ n • g` is a hypothesis, not derived from a bound on
  the kernel.
* Only the vanishing is proved; nothing is said about functions with `f ≤ K • f` that are not
  dominated by such a `g`.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 5–6.

## Tags

nonnegative kernel, subharmonic function, vanishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter

namespace NonnegKernel

variable {ι : Type*}

/-- A function dominated by its image under `K` is dominated by every image under `K ^ n`. -/
theorem le_pow_smul_of_le_smul {K : NonnegKernel ι} {f : ι → ℝ≥0∞} (hf : f ≤ K • f) (n : ℕ) :
    f ≤ K ^ n • f := by
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih =>
    rw [(pow_succ_smul K n f).1]
    exact ih.trans (smul_mono_right _ hf)

/-- **A subharmonic function vanishes where the iterates of a dominating function do.** If
`f ≤ K • f`, `f ≤ g` and `K ^ n • g → 0` at `i`, then `f i = 0`. -/
theorem eq_zero_of_le_smul {K : NonnegKernel ι} {f g : ι → ℝ≥0∞} (hf : f ≤ K • f) (hfg : f ≤ g)
    {i : ι} (hg : Tendsto (fun n => (K ^ n • g) i) atTop (𝓝 0)) : f i = 0 :=
  le_antisymm (ge_of_tendsto hg (Eventually.of_forall fun n =>
    (le_pow_smul_of_le_smul hf n i).trans (smul_mono_right _ hfg i))) bot_le

end NonnegKernel
