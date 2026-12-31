/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
import PricedGrammars.Classical.NonnegKernel.FiniteIndex
import PricedGrammars.Classical.NonnegKernel.SubsolutionBound

/-!
# A finitely supported function that a kernel increases gives a rate above one

If a nonnegative kernel increases strictly, at every point of a nonempty finite set, a function that
is positive and finite there and zero elsewhere, then the convergence norm of the kernel exceeds one
at some point of the set.

## Main results

* `NonnegKernel.exists_one_lt_convergenceNorm_of_lt_smul` — the statement.

## Modeling decisions

* The function takes values in `[0, ∞]`; the convergence norm is that of the whole kernel, which
  dominates that of its truncation to the finite set.

## Scope

* The point at which the convergence norm exceeds one is not identified.

## Tags

nonnegative kernel, convergence norm, subharmonic function, finite support
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **A finitely supported function that the kernel increases strictly on its support** gives a
point of the support at which the convergence norm exceeds one. Here the function is finite on its
support. -/
theorem exists_one_lt_convergenceNorm_of_lt_smul {K : NonnegKernel ι} {F : Finset ι}
    (hF : F.Nonempty) {v : ι → ℝ≥0∞} (hv0 : ∀ i ∈ F, v i ≠ 0) (hvT : ∀ i ∈ F, v i ≠ ⊤)
    (hout : ∀ i ∉ F, v i = 0) (h : ∀ i ∈ F, v i < (K • v) i) :
    ∃ i ∈ F, 1 < K.convergenceNorm i := by
  classical
  set r : ℝ≥0∞ := F.inf' hF fun i => (K • v) i / v i with hr
  have hr1 : 1 < r := (Finset.lt_inf'_iff hF).2 fun i hi => by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (hv0 i hi)) (Or.inl (hvT i hi)), one_mul]
    exact h i hi
  have hsum : ∀ i : F, (K.restrict (F : Set ι) • fun j : F => v j) i = (K • v) i := fun i => by
    rw [NonnegKernel.smul_apply, NonnegKernel.smul_apply]
    refine (tsum_subtype_eq_of_support_subset (f := fun j => K i j * v j) (s := (F : Set ι))
      fun j hj => ?_)
    by_contra hjF
    exact hj (by simp only [hout j hjF, mul_zero])
  obtain ⟨i, hi⟩ := exists_le_convergenceNorm_of_le_smul (K := K.restrict (F : Set ι))
    (v := fun j : (F : Set ι) => v j) (r := r) (fun j => hvT j j.2)
    (by obtain ⟨i, hi⟩ := hF; exact ⟨⟨i, hi⟩, hv0 i hi⟩) fun i => by
      refine le_trans ?_ (hsum i).ge
      rw [Pi.smul_apply, smul_eq_mul]
      calc r * v i ≤ (K • v) i / v i * v i := by gcongr; exact Finset.inf'_le _ i.2
        _ = (K • v) i := ENNReal.div_mul_cancel (hv0 i i.2) (hvT i i.2)
  refine ⟨i, i.2, hr1.trans_le (hi.trans ?_)⟩
  rw [convergenceNorm_restrict_eq_truncation K F i]
  exact convergenceNorm_mono (truncation_le K F) i

end NonnegKernel

end
