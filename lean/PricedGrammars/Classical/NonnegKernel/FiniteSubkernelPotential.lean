/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
import PricedGrammars.Classical.NonnegKernel.FiniteApproximation
import PricedGrammars.Classical.NonnegKernel.FiniteIndex
import PricedGrammars.Classical.NonnegKernel.GlobalRate
import PricedGrammars.Classical.NonnegKernel.ScaledRadius
import PricedGrammars.Classical.NonnegKernel.SubsolutionBound

/-!
# Finite subkernels of a kernel of convergence norm at most one: a scaled potential is finite

Let `K` be a nonnegative kernel on any index whose convergence norm is at most one at the indices
of a finite set `F`, and let `B` be a kernel on `F` with finite entries lying below `K` there.
Then, for every `c ∈ (0, 1)` and every `d` finite and positive on `F`, the potential
`Σ_n c^{n+1} B^n d` is finite: the spectral radius of `B` is the largest convergence norm of `B`
on its finite index, which is at most the convergence norm of the truncation of `K` to `F`, hence
at most one, and so below `1/c`.

## Main results

* `NonnegKernel.realRadius_toMatrix_le_one_of_le_restrict` — `B ≤ K` on `F`, finite entries,
  convergence norm of `K` at most one on `F`: `ρ(B) ≤ 1`.
* `NonnegKernel.potential_smul_ne_top_of_le_restrict` — under the same hypotheses, the potential
  of `c • B` at `c • d` is finite at every index of `F`, for `0 < c < 1` and `d` finite and
  positive.

## Modeling decisions

* `F` is a `Finset` of the index and `B` a kernel on its subtype, so that the spectral radius is
  the real spectral radius of `NonnegKernel.toMatrix B`.

## Scope

* The convergence norm of `K` enters only at the indices of `F`; no irreducibility is used.

## Tags

nonnegative kernel, convergence norm, spectral radius, truncation, potential
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **A finite subkernel has spectral radius at most one**: a kernel `B` on a finite set `F` of
indices, with finite entries, below `K` on `F`, where `K` has convergence norm at most one at the
indices of `F`, has `ρ(B) ≤ 1`. -/
theorem realRadius_toMatrix_le_one_of_le_restrict [DecidableEq ι] (K : NonnegKernel ι)
    {F : Finset ι}
    (B : NonnegKernel F) (hB : ∀ i j, B i j ≤ K i j) (hBfin : ∀ i j, B i j ≠ ⊤)
    (hK : ∀ i ∈ F, K.convergenceNorm i ≤ 1) : (toMatrix B).realRadius ≤ 1 := by
  have h : ENNReal.ofReal (toMatrix B).realRadius ≤ 1 := by
    rw [← iSup_convergenceNorm_eq_ofReal_realRadius hBfin]
    refine iSup_le fun i => ?_
    calc B.convergenceNorm i ≤ (K.restrict (F : Set ι)).convergenceNorm i :=
          convergenceNorm_mono (fun a b => hB a b) i
      _ = (K.truncation F).convergenceNorm i := convergenceNorm_restrict_eq_truncation K F i
      _ ≤ K.convergenceNorm i := convergenceNorm_mono (truncation_le K F) i
      _ ≤ 1 := hK i i.2
  exact (ENNReal.ofReal_le_one).1 h

/-- **A scaled potential of a finite subkernel is finite**: under the hypotheses of
`NonnegKernel.realRadius_toMatrix_le_one_of_le_restrict`, for `0 < c < 1` and `d` finite and
positive on `F`, the potential of `c • B` at `c • d` is finite at every index of `F`. -/
theorem potential_smul_ne_top_of_le_restrict (K : NonnegKernel ι) {F : Finset ι}
    (B : NonnegKernel F) (hB : ∀ i j, B i j ≤ K i j) (hBfin : ∀ i j, B i j ≠ ⊤)
    (hK : ∀ i ∈ F, K.convergenceNorm i ≤ 1) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc1 : c < 1)
    {d : F → ℝ≥0∞} (hd0 : ∀ i, d i ≠ 0) (hd : ∀ i, d i ≠ ⊤) (i : F) :
    (c • B).potential (c • d) i ≠ ⊤ := by
  classical
  have hr := realRadius_toMatrix_le_one_of_le_restrict K B hB hBfin hK
  have key := (potential_inv_smul_ne_top_iff hBfin hd0 hd (s := c⁻¹) (ENNReal.inv_ne_zero.2
    (ne_top_of_lt hc1)) (ENNReal.inv_ne_top.2 hc0)).2 ?_ i
  · rwa [inv_inv] at key
  · calc ENNReal.ofReal (toMatrix B).realRadius ≤ 1 := ENNReal.ofReal_le_one.2 hr
      _ < c⁻¹ := ENNReal.one_lt_inv.2 hc1

end NonnegKernel

end
