/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import PricedGrammars.Classical.Order.TsumMax

/-!
# Limits of series in `[0, ∞]`

Series of nonnegative extended reals indexed by an arbitrary type, and the three limit theorems
for them: the monotone convergence theorem (a series of a directed supremum is the supremum of
the series), its decreasing form (a series of a decreasing infimum is the infimum of the series,
once one series of the sequence is finite), and the dominated convergence theorem along any
filter (termwise convergence under a dominating family of finite sum).

## Main results

* `ENNReal.tsum_iSup` — `∑' a, ⨆ i, f a i = ⨆ i, ∑' a, f a i` for a family directed in `i`
  (any index type, no finiteness).
* `ENNReal.tsum_iSup_of_monotone` — the same for a family monotone along a directed order.
* `ENNReal.tsum_iInf_of_antitone` — `∑' a, ⨅ n, f a n = ⨅ n, ∑' a, f a n` for a family
  antitone in `n : ℕ`, under `∑' a, f a 0 ≠ ⊤`.
* `ENNReal.tsum_sub_of_le` — `∑' a, (f a - g a) = ∑' a, f a - ∑' a, g a` for `g ≤ f` with
  `∑' a, g a ≠ ⊤`, on any index type.
* `ENNReal.tendsto_tsum_of_dominated_convergence` — along any filter, termwise convergence
  `f n a → g a` with `f n ≤ b` eventually and `∑' a, b a ≠ ⊤` gives
  `∑' a, f n a → ∑' a, g a`.
* `ENNReal.tsum_option` — a series over `Option α` is its value at `none` plus its series over
  `α`; no hypothesis.
* `ENNReal.eq_one_of_tsum_mul_eq_one` — if a mean `∑' i, p i * T i` of numbers `T i ≤ 1` with
  `∑' i, p i ≤ 1` is one, then `∑' i, p i = 1` and `T i = 1` wherever `p i ≠ 0`.
* `ENNReal.tsum_inv_two_pow_add_one` — `∑' n, 2⁻¹ ^ (n + 1) = 1`, and
  `ENNReal.inv_two_pow_add_one_add_self` — `2⁻¹ ^ (n + 1) + 2⁻¹ ^ (n + 1) = 2⁻¹ ^ n`.

## Modeling decisions

* Every sum is the unconditional sum `∑'` of `[0, ∞]`, which exists for every family; no
  summability hypothesis appears, and the index types are arbitrary (not assumed countable).
* The family is written `f a i` with the summation variable first, as in Mathlib's finite form
  `ENNReal.finsetSum_iSup_of_monotone`; in the dominated convergence theorem the filter variable
  comes first (`f n a`), as in Mathlib's `tendsto_tsum_of_dominated_convergence` for normed
  groups.

## Scope

* The decreasing form needs a finite series: with `f a n = 1` for `a ≥ n` and `0` otherwise
  (`a n : ℕ`), every series `∑' a, f a n` is `⊤` while `⨅ n, f a n = 0` for every `a`, so the
  left side is `0` and the right side `⊤`. The decreasing form is stated along `ℕ` only.
* Dominated convergence is stated for an everywhere-eventual domination (`∀ᶠ n, ∀ a`), not a
  termwise-eventual one, and for a dominating family of finite sum; no rate is given.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw–Hill, 1987, Theorems 1.26 and 1.34
  (for counting measure).

## Tags

series, monotone convergence, dominated convergence, extended nonnegative reals
-/

@[expose] public section

noncomputable section

open Filter
open scoped ENNReal Topology

namespace ENNReal

variable {α ι : Type*}

/-- **Monotone convergence for series in `[0, ∞]`, directed form.** If the family `i ↦ f · i`
is directed upward (any two indices are dominated by a third, at every term simultaneously),
then the series of the suprema is the supremum of the series. -/
theorem tsum_iSup {f : α → ι → ℝ≥0∞}
    (hf : ∀ i j, ∃ k, ∀ a, f a i ≤ f a k ∧ f a j ≤ f a k) :
    ∑' a, ⨆ i, f a i = ⨆ i, ∑' a, f a i := by
  simp_rw [ENNReal.tsum_eq_iSup_sum, ENNReal.finsetSum_iSup hf]
  exact iSup_comm

/-- **Monotone convergence for series in `[0, ∞]`.** For a family monotone along a directed
order, the series of the suprema is the supremum of the series. -/
theorem tsum_iSup_of_monotone [Preorder ι] [IsDirectedOrder ι] {f : α → ι → ℝ≥0∞}
    (hf : ∀ a, Monotone (f a)) : ∑' a, ⨆ i, f a i = ⨆ i, ∑' a, f a i := by
  refine tsum_iSup fun i j ↦ ?_
  obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
  exact ⟨k, fun a ↦ ⟨hf a hik, hf a hjk⟩⟩

/-- **The sum of a difference** of two families in `[0, ∞]` is the difference of the sums when
the subtracted family is termwise smaller and has a finite sum (any index type). -/
theorem tsum_sub_of_le {f g : α → ℝ≥0∞} (hg : ∑' a, g a ≠ ∞) (hgf : g ≤ f) :
    ∑' a, (f a - g a) = ∑' a, f a - ∑' a, g a := by
  have h : ∀ a, f a - g a + g a = f a := fun a ↦ tsub_add_cancel_of_le (hgf a)
  exact ENNReal.eq_sub_of_add_eq hg <| by simp only [← ENNReal.tsum_add, h]

/-- **Monotone convergence for series in `[0, ∞]`, decreasing form.** For a family decreasing
in `n : ℕ` whose first series is finite, the series of the infima is the infimum of the
series. The finiteness cannot be dropped (see the module's Scope). -/
theorem tsum_iInf_of_antitone {f : α → ℕ → ℝ≥0∞} (hf : ∀ a, Antitone (f a))
    (h0 : ∑' a, f a 0 ≠ ∞) : ∑' a, ⨅ n, f a n = ⨅ n, ∑' a, f a n := by
  refine le_antisymm (le_iInf fun n ↦ ENNReal.tsum_le_tsum fun a ↦ iInf_le _ n) ?_
  have hle : ∀ n, (fun a ↦ f a n) ≤ fun a ↦ f a 0 := fun n a ↦ hf a (Nat.zero_le n)
  have hfin : ∀ n, ∑' a, f a n ≠ ∞ := fun n ↦
    ne_top_of_le_ne_top h0 (ENNReal.tsum_le_tsum (hle n))
  have hinf_le : (fun a ↦ ⨅ n, f a n) ≤ fun a ↦ f a 0 := fun a ↦ iInf_le _ 0
  have hinf_fin : ∑' a, ⨅ n, f a n ≠ ∞ := ne_top_of_le_ne_top h0 (ENNReal.tsum_le_tsum hinf_le)
  have hmono : ∀ a, Monotone fun n ↦ f a 0 - f a n := fun a _ _ hnm ↦
    tsub_le_tsub_left (hf a hnm) _
  have key : ∑' a, (f a 0 - ⨅ n, f a n) = ⨆ n, ∑' a, (f a 0 - f a n) := by
    simp_rw [ENNReal.sub_iInf]
    exact tsum_iSup_of_monotone hmono
  rw [tsum_sub_of_le hinf_fin hinf_le] at key
  simp_rw [tsum_sub_of_le (hfin _) (hle _)] at key
  rw [← ENNReal.sub_iInf] at key
  have hiInf_le : ⨅ n, ∑' a, f a n ≤ ∑' a, f a 0 := iInf_le _ 0
  have hsum_le : ∑' a, ⨅ n, f a n ≤ ∑' a, f a 0 := ENNReal.tsum_le_tsum hinf_le
  have := (ENNReal.sub_right_inj h0 hsum_le hiInf_le).1 key
  exact this.symm.le

/-- **Dominated convergence for series in `[0, ∞]`.** Along any filter, if every term converges
and the terms are eventually dominated by a family of finite sum, the series converge to the
series of the limits. -/
theorem tendsto_tsum_of_dominated_convergence {β : Type*} {l : Filter β} {f : β → α → ℝ≥0∞}
    {g b : α → ℝ≥0∞} (hb : ∑' a, b a ≠ ∞) (hfb : ∀ᶠ n in l, ∀ a, f n a ≤ b a)
    (hlim : ∀ a, Tendsto (fun n ↦ f n a) l (𝓝 (g a))) :
    Tendsto (fun n ↦ ∑' a, f n a) l (𝓝 (∑' a, g a)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hbt : ∀ a, b a ≠ ∞ := fun a ↦ (ENNReal.lt_top_of_tsum_ne_top hb a).ne
  have hgb : g ≤ b := fun a ↦ le_of_tendsto (hlim a) (hfb.mono fun n hn ↦ hn a)
  have hgfin : ∑' a, g a ≠ ∞ := ne_top_of_le_ne_top hb (ENNReal.tsum_le_tsum hgb)
  have hlim' : ∀ a, Tendsto (fun n ↦ b a - f n a) l (𝓝 (b a - g a)) := fun a ↦
    ENNReal.Tendsto.sub tendsto_const_nhds (hlim a) (Or.inl (hbt a))
  refine tendsto_order.2 ⟨fun K hK ↦ ENNReal.eventually_lt_tsum_of_tendsto hlim hK, fun K hK ↦ ?_⟩
  rcases lt_or_ge (∑' a, b a) K with hbK | hKb
  · filter_upwards [hfb] with n hn
    exact (ENNReal.tsum_le_tsum hn).trans_lt hbK
  have hiff : ∀ c, ∑' a, b a - K < ∑' a, b a - c ↔ c < K := fun c ↦
    (ENNReal.cancel_of_ne hb).tsub_lt_tsub_iff_left_of_le
      (ENNReal.cancel_of_ne (ne_top_of_le_ne_top hb hKb)) hKb
  have hlt := (hiff _).2 hK
  rw [← tsum_sub_of_le hgfin hgb] at hlt
  filter_upwards [hfb, ENNReal.eventually_lt_tsum_of_tendsto hlim' hlt] with n hn hn'
  rw [tsum_sub_of_le (ne_top_of_le_ne_top hb (ENNReal.tsum_le_tsum hn)) hn] at hn'
  exact (hiff _).1 hn'

/-- A series over `Option α` in `[0, ∞]` is its value at `none` plus its series over `α`. -/
theorem tsum_option {α : Type*} (f : Option α → ℝ≥0∞) :
    ∑' o, f o = f none + ∑' a, f (some a) := by
  rw [ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  have h := Function.Injective.tsum_eq (α := ℝ≥0∞) (g := Option.some) (Option.some_injective α)
    (f := fun o => if o = none then 0 else f o) (by
      intro o ho
      cases o with
      | none => simp at ho
      | some a => exact ⟨a, rfl⟩)
  simp only [reduceCtorEq, if_false] at h
  rw [h]; congr 1; ext o; congr 1

/-- A mean of numbers in `[0, 1]` with a total mass at most one is one only if every number of
positive weight is one, and then the mass is one. -/
theorem eq_one_of_tsum_mul_eq_one {ι : Type*} {p T : ι → ℝ≥0∞} (hp : ∑' i, p i ≤ 1)
    (hT : ∀ i, T i ≤ 1) (h : ∑' i, p i * T i = 1) :
    ∑' i, p i = 1 ∧ ∀ i, p i ≠ 0 → T i = 1 := by
  have hle : ∀ i, p i * T i ≤ p i := fun i => mul_le_of_le_one_right' (hT i)
  have h1 : ∑' i, p i = 1 := le_antisymm hp (h ▸ ENNReal.tsum_le_tsum hle)
  refine ⟨h1, fun i hi => ?_⟩
  by_contra hne
  have hlt : p i * T i < p i := by
    have hpi : p i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum i).trans hp)
    calc p i * T i < p i * 1 := ENNReal.mul_lt_mul_right hi hpi (lt_of_le_of_ne (hT i) hne)
      _ = p i := mul_one _
  have := ENNReal.tsum_lt_tsum (by rw [h]; exact ENNReal.one_ne_top) hle hlt
  rw [h, h1] at this
  exact lt_irrefl _ this

/-- The halves add to one: `∑' n, 2⁻¹ ^ (n + 1) = 1`. -/
theorem tsum_inv_two_pow_add_one : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Twice a power of one half is the power before it. -/
theorem inv_two_pow_add_one_add_self (n : ℕ) :
    (2⁻¹ : ℝ≥0∞) ^ (n + 1) + 2⁻¹ ^ (n + 1) = 2⁻¹ ^ n := by
  rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

end ENNReal
