/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.NonnegKernel.RClassification

/-!
# Finite approximation of the convergence norm

For a nonnegative kernel `K` on an arbitrary type `ι`, the entries of the powers of `K` are the
increasing limits of the entries of the powers of any directed family of kernels increasing to `K`,
and so the convergence norm of `K` at a state is the supremum of theirs. The truncations of `K` to
finite sets (Seneta's truncations) are such a family (Seneta; Pruitt). The truncations with capped
entries give Maillard–Tough's inequality: the convergence norm is at most the bounded
Collatz–Wielandt number. None of these results needs irreducibility, finite entries or countability.

## Main definitions

* `NonnegKernel.truncation K F` — `K` with every transition from or to a state outside the finite
  set `F` deleted.

## Main results

* `NonnegKernel.pow_apply_eq_iSup_of_monotone` — for a monotone directed family `Q` with
  `⨆ a, Q a i j = K i j`, `⨆ a, (Q a ^ n) i j = (K ^ n) i j`.
* `NonnegKernel.convergenceNorm_eq_iSup_of_monotone` — for such a family,
  `convergenceNorm K o = ⨆ a, convergenceNorm (Q a) o`.
* `NonnegKernel.convergenceNorm_eq_iSup_truncation` — **Seneta–Pruitt**:
  `convergenceNorm K o = ⨆ F, convergenceNorm (truncation K F) o`, over all finite sets (the
  terms with `o ∉ F` are `0`).
* `NonnegKernel.convergenceNorm_le_boundedCollatzWielandt` — **Maillard–Tough Thm 2.2**: the
  convergence norm at `o` is at most the bounded Collatz–Wielandt number at `o`, for every kernel.

## Modeling decisions

* A truncation keeps the index type `ι` (the deleted transitions become `0`), so it is compared
  with `K` entrywise and its powers are computed in the same algebra.
* The bounded test function behind Maillard–Tough's inequality is a finite sum
  `∑_{k ≤ m} b^(m - k) (Q ^ k) i o` for a truncation `Q` of `K` with entries capped at a natural
  number, which keeps it bounded even when `K` has infinite entries or infinite rows.

## Scope

* The identification, on a finite set with finite entries, of the convergence norm of a
  truncation with the spectral radius of the class of `o` is not given here (on an irreducible
  finite kernel it is `NonnegKernel.IsIrreducible.convergenceNorm_eq_realRadius`).

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, §6.3 (truncations);
W. E. Pruitt, *Eigenvalues of non-negative matrices*, Ann. Math. Statist. 35 (1964);
P. Maillard, O. Tough (generalised principal eigenvalues of nonnegative kernels), Thm 2.2.

## Tags

nonnegative kernel, truncation, convergence norm, Collatz–Wielandt, finite approximation

-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter

namespace NonnegKernel

variable {ι : Type*}

/-- **Powers of an increasing directed family**: if `Q` is monotone on a directed index and
`⨆ a, Q a i j = K i j`, then `⨆ a, (Q a ^ n) i j = (K ^ n) i j`. -/
theorem pow_apply_eq_iSup_of_monotone {α : Type*} [Preorder α] [IsDirectedOrder α] [Nonempty α]
    {K : NonnegKernel ι} (Q : α → NonnegKernel ι) (hQ : Monotone Q)
    (hK : ∀ i j, ⨆ a, Q a i j = K i j) (n : ℕ) (i j : ι) : ⨆ a, (Q a ^ n) i j = (K ^ n) i j := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have hprod : ∀ l, ⨆ a, (Q a ^ n) i l * Q a l j = (K ^ n) i l * K l j := by
      intro l
      rw [← ih l, ← hK l j]
      refine le_antisymm ENNReal.iSup_mul_le ?_
      rw [ENNReal.iSup_mul]
      refine iSup_le fun a => ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun b => ?_
      obtain ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) a b
      exact le_iSup_of_le c (mul_le_mul' (pow_le_pow_of_le (hQ hac) n i l) (hQ hbc l j))
    simp only [pow_succ, mul_apply]
    rw [← ENNReal.tsum_iSup_of_monotone]
    · exact tsum_congr hprod
    · exact fun l a b hab => mul_le_mul' (pow_le_pow_of_le (hQ hab) n i l) (hQ hab l j)

/-- The **truncation** of `K` to a finite set `F`: the transitions from or to a state outside `F`
deleted. -/
def truncation (K : NonnegKernel ι) (F : Finset ι) : NonnegKernel ι :=
  fun i j => @ite _ (i ∈ F ∧ j ∈ F) (Classical.dec _) (K i j) 0

theorem truncation_apply_of_mem (K : NonnegKernel ι) {F : Finset ι} {i j : ι} (hi : i ∈ F)
    (hj : j ∈ F) : truncation K F i j = K i j := by
  simp [truncation, hi, hj]

theorem truncation_le (K : NonnegKernel ι) (F : Finset ι) : truncation K F ≤ K := fun i j => by
  unfold truncation
  split_ifs
  · exact le_rfl
  · exact zero_le

theorem truncation_mono (K : NonnegKernel ι) : Monotone (truncation K) := fun F G h i j => by
  unfold truncation
  split_ifs with hF hG hG
  · exact le_rfl
  · exact absurd ⟨h hF.1, h hF.2⟩ hG
  · exact zero_le
  · exact le_rfl

theorem iSup_truncation_apply (K : NonnegKernel ι) (i j : ι) :
    ⨆ F : Finset ι, truncation K F i j = K i j := by
  classical
  refine le_antisymm (iSup_le fun F => truncation_le K F i j) ?_
  refine le_iSup_of_le {i, j} ?_
  rw [truncation_apply_of_mem K (by simp) (by simp)]

/-- **The convergence norm along an increasing directed family**: if `Q` is monotone on a directed
index and `⨆ a, Q a i j = K i j`, then `convergenceNorm K o = ⨆ a, convergenceNorm (Q a) o`. The
entries of `K` may be infinite. -/
theorem convergenceNorm_eq_iSup_of_monotone {α : Type*} [Preorder α] [IsDirectedOrder α]
    [Nonempty α] {K : NonnegKernel ι} (Q : α → NonnegKernel ι) (hQ : Monotone Q)
    (hK : ∀ i j, ⨆ a, Q a i j = K i j) (o : ι) :
    convergenceNorm K o = ⨆ a, convergenceNorm (Q a) o := by
  refine le_antisymm ?_ (iSup_le fun a => convergenceNorm_mono
    (fun i j => (le_iSup (fun a => Q a i j) a).trans_eq (hK i j)) o)
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  obtain ⟨n, hbn, hn⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault) hb).and_eventually
    (eventually_ge_atTop 1)).exists
  have hn0 : n ≠ 0 := by omega
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hlt : b ^ n < (K ^ n) o o := by
    calc b ^ n < ((K ^ n) o o ^ (1 / (n : ℝ))) ^ n := by gcongr
      _ = (K ^ n) o o := by rw [one_div, ENNReal.rpow_inv_natCast_pow hn0]
  rw [← pow_apply_eq_iSup_of_monotone Q hQ hK n o o, lt_iSup_iff] at hlt
  obtain ⟨a, ha⟩ := hlt
  refine le_iSup_of_le a (le_trans (le_of_lt ?_) (pow_apply_self_rpow_le_convergenceNorm _ o hn0))
  calc b = (b ^ n) ^ (1 / (n : ℝ)) := by rw [one_div, ENNReal.pow_rpow_inv_natCast hn0]
    _ < ((Q a ^ n) o o) ^ (1 / (n : ℝ)) := ENNReal.rpow_lt_rpow ha hpos

/-- **Seneta–Pruitt**: the convergence norm at `o` is the supremum of the convergence norms at `o`
of the truncations of `K` to finite sets; for every kernel. -/
theorem convergenceNorm_eq_iSup_truncation (K : NonnegKernel ι) (o : ι) :
    convergenceNorm K o = ⨆ F : Finset ι, convergenceNorm (truncation K F) o := by
  classical
  exact convergenceNorm_eq_iSup_of_monotone _ (truncation_mono K) (iSup_truncation_apply K) o

/-! ## Maillard–Tough's inequality -/

/-- **Maillard–Tough Thm 2.2**: the convergence norm at `o` is at most the bounded Collatz–Wielandt
number at `o`; for every kernel. -/
theorem convergenceNorm_le_boundedCollatzWielandt (K : NonnegKernel ι) (o : ι) :
    convergenceNorm K o ≤ boundedCollatzWielandt K o := by
  classical
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  rcases eq_or_ne b 0 with rfl | hb0
  · exact zero_le
  have hbtop : b ≠ ⊤ := hb.ne_top
  obtain ⟨n, hbn, hn⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault) hb).and_eventually
    (eventually_ge_atTop 1)).exists
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hlt : b ^ (m + 1) < (K ^ (m + 1)) o o := by
    calc b ^ (m + 1) < ((K ^ (m + 1)) o o ^ (1 / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) := by gcongr
      _ = (K ^ (m + 1)) o o := by rw [one_div, ENNReal.rpow_inv_natCast_pow (by omega)]
  -- truncations with capped entries
  set Q : Finset ι × ℕ → NonnegKernel ι := fun p i j =>
    @ite _ (i ∈ p.1 ∧ j ∈ p.1) (Classical.dec _) (min (K i j) (p.2 : ℝ≥0∞)) 0 with hQdef
  have hQmono : Monotone Q := fun p q hpq i j => by
    simp only [hQdef]
    split_ifs with hp hq hq
    · exact min_le_min le_rfl (by exact_mod_cast hpq.2)
    · exact absurd ⟨hpq.1 hp.1, hpq.1 hp.2⟩ hq
    · exact zero_le
    · exact le_rfl
  have hQle : ∀ p, Q p ≤ K := fun p i j => by
    simp only [hQdef]
    split_ifs
    · exact min_le_left _ _
    · exact zero_le
  have hQsup : ∀ i j, ⨆ p, Q p i j = K i j := fun i j => by
    refine le_antisymm (iSup_le fun p => hQle p i j) ?_
    have h1 : ⨆ M : ℕ, min (K i j) (M : ℝ≥0∞) = K i j := by
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    rw [← h1]
    refine iSup_le fun M => le_iSup_of_le (({i, j} : Finset ι), M) ?_
    simp [hQdef]
  rw [← pow_apply_eq_iSup_of_monotone Q hQmono hQsup (m + 1) o o, lt_iSup_iff] at hlt
  obtain ⟨⟨F, M⟩, hFM⟩ := hlt
  set P := Q (F, M) with hP
  -- the bounded test function
  set u : ι → ℝ≥0∞ := fun i => ∑ k ∈ Finset.range (m + 1), b ^ (m - k) * (P ^ k) i o with hu
  have hPu : ∀ i, (P • u) i = ∑ k ∈ Finset.range (m + 1), b ^ (m - k) * (P ^ (k + 1)) i o := by
    intro i
    rw [smul_apply]
    simp only [hu, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ', mul_apply, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun j => by ring
  have hbu : b • u ≤ P • u := fun i => by
    rw [hPu, Pi.smul_apply, smul_eq_mul, hu, Finset.mul_sum, Finset.sum_range_succ',
      Finset.sum_range_succ, Nat.sub_self, Nat.sub_zero]
    simp only [pow_zero, one_mul]
    have hterm : ∀ k ∈ Finset.range m, b * (b ^ (m - (k + 1)) * (P ^ (k + 1)) i o) =
        b ^ (m - k) * (P ^ (k + 1)) i o := fun k hk => by
      have hk' := Finset.mem_range.1 hk
      rw [← mul_assoc, ← pow_succ', show m - (k + 1) + 1 = m - k by omega]
    rw [Finset.sum_congr rfl hterm]
    gcongr
    by_cases hio : i = o
    · subst hio
      rw [one_apply_self, mul_one, ← pow_succ']
      exact hFM.le
    · rw [one_apply_of_ne hio, mul_zero, mul_zero]
      exact zero_le
  have huo : u o ≠ 0 := by
    intro h0
    have hle : b ^ (m - 0) * (P ^ 0) o o ≤ u o :=
      Finset.single_le_sum (f := fun k => b ^ (m - k) * (P ^ k) o o) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.succ_pos m))
    rw [h0, pow_zero, one_apply_self, mul_one, nonpos_iff_eq_zero] at hle
    exact pow_ne_zero _ hb0 hle
  -- boundedness
  have hrow : ∀ i, ∑' j, P i j ≤ F.card * (M : ℝ≥0∞) := fun i => by
    rw [tsum_eq_sum (s := F) fun j hj => by simp [hP, hQdef, hj]]
    calc ∑ j ∈ F, P i j ≤ ∑ _j ∈ F, (M : ℝ≥0∞) := Finset.sum_le_sum fun j _ => by
          simp only [hP, hQdef]; split_ifs
          · exact min_le_right _ _
          · exact zero_le
      _ = F.card * (M : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hC : linftyNorm P ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)) (iSup_le hrow)
  have hbound : ∀ i, u i ≤ ∑ k ∈ Finset.range (m + 1), b ^ (m - k) * linftyNorm P ^ k :=
    fun i => Finset.sum_le_sum fun k _ => by
      gcongr
      exact (apply_le_linftyNorm _ i o).trans (linftyNorm_pow_le P k)
  have hubdd : (⨆ i, u i) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun k _ =>
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hbtop) (ENNReal.pow_ne_top hC)) (iSup_le hbound)
  exact le_boundedCollatzWielandt hubdd huo (hbu.trans (smul_mono_left (hQle (F, M)) u))

end NonnegKernel
