/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.Rates
import PricedGrammars.Classical.NonnegKernel.ExcessiveIrreducible
import PricedGrammars.Classical.NonnegKernel.Transpose

/-!
# Subharmonic vectors of a finite irreducible kernel of convergence norm at most one

For a nonnegative kernel `K` on a finite index, irreducible and of convergence norm at most one, a
finite vector `u` lying below its image (`u ≤ K • u`, a subharmonic vector) is harmonic
(`K • u = u`), and a nonzero one vanishes nowhere. This is the strict monotonicity half of the
Perron–Frobenius theory read through the convergence norm: a finite irreducible kernel that lifts
a nonzero finite vector somewhere strictly has convergence norm above one.

## Main results

* `NonnegKernel.IsIrreducible.smul_eq_of_le_smul` — finite index, `K` irreducible, convergence
  norm at most one at some index, `u` finite with `u ≤ K • u`: `K • u = u`.
* `NonnegKernel.IsIrreducible.ne_zero_of_le_smul` — the same hypotheses and `u` nonzero at some
  index: `u` is nonzero at every index.

## Modeling decisions

* Values in `[0, ∞]`; the convergence norm is `NonnegKernel.convergenceNorm`, equal at every
  index of an irreducible kernel, so the hypothesis is read at one index.
* The argument pairs `u` with a positive finite subinvariant measure of the transpose, which
  `NonnegKernel.IsIrreducible.isLeast_convergenceNorm_transpose` supplies at the convergence norm.

## Scope

* Finite index only: on an infinite index the pairing series may diverge, and the statement is not
  treated there.
* Finite vectors only; a vector with an infinite entry is not treated.

## Tags

nonnegative kernel, subharmonic, harmonic, irreducible, convergence norm, Perron–Frobenius
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*} [Finite ι] {K : NonnegKernel ι}

/-- **A subharmonic finite vector of a finite irreducible kernel of convergence norm at most one is
harmonic**: `u ≤ K • u` with `u` finite forces `K • u = u`. -/
theorem IsIrreducible.smul_eq_of_le_smul (hK : K.IsIrreducible) {o : ι}
    (hρ : K.convergenceNorm o ≤ 1) {u : ι → ℝ≥0∞} (hu : ∀ i, u i ≠ ⊤) (hle : u ≤ K • u) :
    K • u = u := by
  have := Fintype.ofFinite ι
  obtain ⟨μ, hμ0, hμt, hμ⟩ := (hK.isLeast_convergenceNorm_transpose o).1
  have hμ1 : K.transpose • μ ≤ μ := fun j =>
    (hμ j).trans (by
      rw [Pi.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_left' hρ)
  -- the pairing of `μ` with `K • u` is at most its pairing with `u`
  have hpair : ∑ i, μ i * (K • u) i ≤ ∑ j, μ j * u j := by
    calc ∑ i, μ i * (K • u) i = ∑ j, (K.transpose • μ) j * u j := by
          simp only [smul_apply, tsum_fintype, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
            change _ = K i j * μ i * u j
            ring
      _ ≤ ∑ j, μ j * u j := Finset.sum_le_sum fun j _ => mul_le_mul' (hμ1 j) le_rfl
  have hfin : ∑' j, μ j * u j ≠ ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun j _ => ENNReal.mul_ne_top (hμt j) (hu j)
  funext i
  refine le_antisymm ?_ (hle i)
  by_contra hlt
  have hlt' : μ i * u i < μ i * (K • u) i :=
    ENNReal.mul_lt_mul_right (hμ0 i) (hμt i) (not_le.1 hlt)
  have := ENNReal.tsum_lt_tsum hfin (fun j => mul_le_mul' le_rfl (hle j)) hlt'
  rw [tsum_fintype, tsum_fintype] at this
  exact absurd hpair (not_le.2 this)

/-- **A nonzero subharmonic finite vector of a finite irreducible kernel of convergence norm at most
one vanishes nowhere.** -/
theorem IsIrreducible.ne_zero_of_le_smul (hK : K.IsIrreducible) {o : ι}
    (hρ : K.convergenceNorm o ≤ 1) {u : ι → ℝ≥0∞} (hu : ∀ i, u i ≠ ⊤) (hle : u ≤ K • u)
    {a : ι} (ha : u a ≠ 0) (i : ι) : u i ≠ 0 := by
  intro hi
  have hexc : K.IsExcessive u := (hK.smul_eq_of_le_smul hρ hu hle).le
  exact ha (congrFun (hK.eq_zero_of_isExcessive hexc hi) a)

end NonnegKernel

end
