/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Potential
import PricedGrammars.Classical.Order.FixedPointCertificates

/-!
# Graded certificates for the potential of a nonnegative kernel

For a nonnegative kernel `K` on an arbitrary type `ι` and a source `d`, the potential
`Σ_k K^k d` is the least fixed point of the affine map `y ↦ d + K y`. A lower bound
`a ≤ (Σ_k K^k d)(i)` is therefore certified by a graded sequence: `g 0 = 0`,
`g (k + 1) ≤ d + K g k`, with `a ≤ sup_k g k i`; such a sequence stays below the potential, and the
iterates from `0` are one reaching it. In particular the potential is infinite at `i` exactly when
some graded sequence is unbounded at `i`.

## Main results

* `NonnegKernel.le_potential_apply_iff_exists_graded` — `a ≤ (Σ_k K^k d)(i)` iff some graded
  sequence has `a ≤ sup_k g k i`; no hypothesis.
* `NonnegKernel.potential_apply_eq_top_iff_exists_graded` — the potential is infinite at `i` iff
  some graded sequence is unbounded at `i`; no hypothesis.

## Modeling decisions

* Values lie in `[0, ∞]`; soundness is `OrderHom.le_lfp_apply_of_graded` for
  `NonnegKernel.affineOrderHom`, completeness the potential as the supremum of the iterates from
  `0` (`NonnegKernel.potential_eq_iSup_iterate`).

## Scope

* Upper bounds on the potential are certified by supersolutions (`NonnegKernel.potential_le_of_le`)
  and are not restated here.

## References

D. Park, *Fixpoint induction and proofs of program properties* (1969).

## Tags

nonnegative kernel, potential, least fixed point, graded certificate
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **Graded certificates for the potential**: `a ≤ (Σ_k K^k d)(i)` iff some sequence with
`g 0 = 0` and `g (k + 1) ≤ d + K g k` has `a ≤ ⨆ k, g k i`. -/
theorem le_potential_apply_iff_exists_graded (K : NonnegKernel ι) (d : ι → ℝ≥0∞) (i : ι)
    (a : ℝ≥0∞) :
    a ≤ K.potential d i ↔
      ∃ g : ℕ → ι → ℝ≥0∞, g 0 = 0 ∧ (∀ k, g (k + 1) ≤ d + K • g k) ∧ a ≤ ⨆ k, g k i := by
  set F := K.affineOrderHom d
  refine ⟨fun h => ⟨fun k => F^[k] 0, rfl, fun k => ?_, ?_⟩, fun ⟨g, h0, hstep, ha⟩ => ?_⟩
  · exact (Function.iterate_succ_apply' F k 0).le
  · rwa [potential_eq_iSup_iterate, iSup_apply] at h
  · rw [← lfp_affineOrderHom]
    exact ha.trans (OrderHom.le_lfp_apply_of_graded F h0 hstep i)

/-- **An infinite potential has a graded certificate**: `(Σ_k K^k d)(i) = ∞` iff some sequence
with `g 0 = 0` and `g (k + 1) ≤ d + K g k` is unbounded at `i`. -/
theorem potential_apply_eq_top_iff_exists_graded (K : NonnegKernel ι) (d : ι → ℝ≥0∞) (i : ι) :
    K.potential d i = ⊤ ↔
      ∃ g : ℕ → ι → ℝ≥0∞, g 0 = 0 ∧ (∀ k, g (k + 1) ≤ d + K • g k) ∧ ⨆ k, g k i = ⊤ := by
  simp_rw [← top_le_iff]
  exact K.le_potential_apply_iff_exists_graded d i ⊤

end NonnegKernel
