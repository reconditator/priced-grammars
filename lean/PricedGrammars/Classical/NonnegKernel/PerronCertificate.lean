/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.FiniteApproximation
import PricedGrammars.Classical.NonnegKernel.FiniteIndex
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.ScaledKernel

/-!
# Perron vectors as certificates: growth above a level, and a rate never attained

Two facts on a nonnegative kernel `K` on a type `ι`.

*A finite irreducible kernel certifies its growth by a vector.* With finitely many states and `K`
irreducible, the convergence norm exceeds a level `a` exactly when some vector `v`, positive and
finite at every state, and some factor `r > a` have `r v ≤ K v`. The entries of `K` may be infinite.
At finite entries the Perron vector is such a `v`; in general the Perron vector of `K` with its
entries capped at a large enough number is.

*A bounded Perron vector forbids attainment.* If `K v = ρ v` with `0 < inf v ≤ sup v < ∞` and
`0 < ρ < ∞`, then `ρ^{−n}(K^n 𝟙)(i) ≥ v_i / sup v` for every `n`, so the series
`Σ_n ρ^{−n}(K^n 𝟙)(i)` diverges: the row growth rate `ρ` is attained at no state.

## Main results

* `NonnegKernel.IsIrreducible.lt_convergenceNorm_iff_exists_le_smul` — finitely many states,
  irreducible, infinite entries allowed: `a < ρ_loc(i)` iff some positive finite `v` and `r > a`
  have `r v ≤ K v`.
* `NonnegKernel.BoundedPerronVector.not_isRowGrowthRateAttained` — a bounded Perron vector of
  eigenvalue in `(0, ∞)`: the row growth rate is attained at no state.

## Modeling decisions

* Values lie in `[0, ∞]`; attainment is `NonnegKernel.IsRowGrowthRateAttained` (finiteness of
  `Σ_n ρ^{−n}(K^n 𝟙)(i)` at the row growth rate `ρ`).

## Scope

* The vector certificate is stated for finitely many states and an irreducible kernel.
* At eigenvalue `0` or `∞` the attainment conventions of `NonnegKernel.IsRowGrowthRateAttained`
  apply and nothing is claimed.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, §1 and §6.

## Tags

nonnegative kernel, Perron vector, convergence norm, certificate, row growth rate, attainment
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries

namespace NonnegKernel

variable {ι : Type*}

/-- **A finite irreducible kernel certifies its growth above a level by a vector**: with finitely
many states, at an irreducible kernel, `a < ρ_loc(i)` iff some vector positive and finite at every
state and some factor `r > a` have `r v ≤ K v`. The entries may be infinite. -/
theorem IsIrreducible.lt_convergenceNorm_iff_exists_le_smul [Finite ι] [Nonempty ι]
    {K : NonnegKernel ι} (hK : K.IsIrreducible) (a : ℝ≥0∞) (i : ι) :
    a < K.convergenceNorm i ↔ ∃ (v : ι → ℝ≥0∞) (r : ℝ≥0∞), (∀ j, v j ≠ 0) ∧ (∀ j, v j ≠ ⊤) ∧
      a < r ∧ r • v ≤ K • v := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · -- capped at `n + 1` the kernel stays irreducible, and for large `n` its norm passes `a`
    intro h
    set L : ℕ → NonnegKernel ι := fun n j k => min (K j k) (n + 1 : ℕ) with hL
    have hcap : ∀ j k, ⨆ n, L n j k = K j k := fun j k => by
      rw [hL, ← inf_iSup_eq, show ⨆ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) = ⊤ from
        iSup_eq_top.2 fun b hb => (ENNReal.exists_nat_gt hb.ne).imp fun n hn =>
          hn.trans (by exact_mod_cast n.lt_succ_self), inf_top_eq]
    rw [convergenceNorm_eq_iSup_of_monotone L
      (fun m n hmn j k => min_le_min_left _ (by exact_mod_cast Nat.succ_le_succ hmn)) hcap i,
      lt_iSup_iff] at h
    obtain ⟨n, hn⟩ := h
    have hfin : ∀ j k, L n j k ≠ ⊤ := fun j k =>
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (min_le_right _ _)
    have hirr : (L n).IsIrreducible := fun j k => Relation.TransGen.mono (fun x y hxy =>
      (lt_min (pos_iff_ne_zero.2 hxy) (by exact_mod_cast n.succ_pos)).ne') j k (hK j k)
    obtain ⟨v, hv0, hvt, hv⟩ := hirr.exists_perron hfin
    refine ⟨v, ENNReal.ofReal (L n).toMatrix.realRadius, hv0, hvt, ?_, hv.symm.le.trans fun j => ?_⟩
    · rwa [← hirr.convergenceNorm_eq_realRadius hfin i]
    · rw [smul_apply, smul_apply]
      exact ENNReal.tsum_le_tsum fun k => mul_le_mul_left (min_le_left _ _) _
  · rintro ⟨v, r, hv0, hvt, har, hv⟩
    obtain ⟨j⟩ := ‹Nonempty ι›
    obtain ⟨k, hk⟩ := exists_le_convergenceNorm_of_le_smul hvt ⟨j, hv0 j⟩ hv
    exact har.trans_le (hk.trans_eq (hK.convergenceNorm_eq k i))

/-- **A bounded Perron vector forbids attainment**: if `K` has a bounded Perron vector of
eigenvalue `ρ ∈ (0, ∞)`, the row growth rate is attained at no state. -/
theorem BoundedPerronVector.not_isRowGrowthRateAttained {K : NonnegKernel ι}
    (P : K.BoundedPerronVector) (h0 : P.radius ≠ 0) (htop : P.radius ≠ ⊤) (i : ι) :
    ¬ K.IsRowGrowthRateAttained i := by
  rw [isRowGrowthRateAttained_iff, P.rowGrowthRate_eq i, not_not, evalENNReal_apply]
  set a : ℝ≥0∞ := (⨆ j, P.vec j)⁻¹ * P.vec i with ha
  have ha0 : a ≠ 0 :=
    mul_ne_zero (ENNReal.inv_ne_zero.2 P.iSup_vec_ne_top) (P.vec_pos i).ne'
  refine top_le_iff.1 ((ENNReal.tsum_const_eq_top_of_ne_zero ha0).symm.le.trans
    (ENNReal.tsum_le_tsum fun n => ?_))
  rw [coeff_rowSumSeries]
  calc a = (⨆ j, P.vec j)⁻¹ * (P.radius ^ n * P.vec i) * P.radius⁻¹ ^ n := by
        rw [ha, mul_assoc, mul_comm (P.radius ^ n), mul_assoc, ← mul_pow,
          ENNReal.mul_inv_cancel h0 htop, one_pow, mul_one]
    _ ≤ (K ^ n • fun _ => (1 : ℝ≥0∞)) i * P.radius⁻¹ ^ n :=
        mul_le_mul' (P.le_pow_smul_one n i) le_rfl

end NonnegKernel
