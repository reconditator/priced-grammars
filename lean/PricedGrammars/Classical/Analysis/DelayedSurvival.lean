/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The survival recursion of a critical block law with delays

A block law `p` gives each block `b` a height `h b` and a finite multiset `s b` of delays, each
between one and the height. The survival probabilities `u n` at depth `n` of the process in which
each delay `d` of a block starts a block again, `d` levels lower, solve
`u n = Σ_b p_b (1 - 1[h b ≤ n] · Π_{d ∈ s b} (1 - u (n - d)))`. This module finds the limit of
`n · u n` for a critical block law (mean number of delays one, second factorial moment `vr`) by
comparing `u` with hyperbolas `c / (n + L)` above and below. The module is about real sequences; no
grammar appears.

## Main definitions

* `DelayedSurvival.cappedInv` — the capped hyperbola `c / max c x`.
* `DelayedSurvival.IsDelayedSurvival` — the recursion with its standing hypotheses.

## Main results

* `DelayedSurvival.tendsto_sq_mul_tsum_sub` — the recursion moves `c / n` by
  `(c·mdl - c²·vr/2) / n²` to second order, `mdl` the mean total delay, where the expected number of
  delays at least `n` is `o(n^{-2})`.
* `DelayedSurvival.IsDelayedSurvival.tendsto_zero` — `u n → 0` where `vr ≠ 0`; no condition on the
  tails.
* `DelayedSurvival.IsDelayedSurvival.tendsto_mul` — for `vr ≠ 0`, `n · u n → 2 · mdl / vr` where the
  height tail and the expected number of delays at least `n` are `o(n^{-2})`.
* `DelayedSurvival.IsDelayedSurvival.tendsto_mul_of_height` — with `n² · P(h ≥ n) → htc` in place of
  the condition on the height tail, `n · u n → (mdl + √(mdl² + 2·htc·vr)) / vr`.
* `DelayedSurvival.IsDelayedSurvival.eventually_lt_mul` — a lower bound without a condition on the
  tails.
* `DelayedSurvival.IsDelayedSurvival.tsum_height_le`,
  `DelayedSurvival.IsDelayedSurvival.tendsto_mul_atTop` — the height tail is at most of the order of
  `u n · E[number of delays; h > n] + (u n)²`, so a height tail heavier than `n^{-2}` gives
  `n · u n → ∞` where `vr ≠ 0` and the blocks of large height have boundedly many delays in the
  mean.

## Modeling decisions

* The hyperbola is capped at one and read on the whole line, so one inequality at large arguments
  serves the comparison at every depth: delays that reach above the root read the value one.
* The lower comparison cuts the delays at a level `J` and needs their tails nowhere; the upper one
  starts where `u` is already small, which `tendsto_zero` gives.
* A height is not required to be the largest delay: a block may be high with no late delay, and its
  height then enters through the indicator `1[h b ≤ n]` alone.

## Scope

* The second factorial moment is finite. Where the expected number of delays at least `n` is not
  `o(n^{-2})`, only the lower bounds are proved.
* No rate of convergence is proved, and no law of the process given survival.

## Tags

renewal, delay, critical, survival probability, branching process, supersolution
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace DelayedSurvival

/-- **The capped hyperbola** `c / max c x`: for `c > 0` one up to `c` and `c / x` beyond. -/
def cappedInv (c x : ℝ) : ℝ := c / max c x

section cappedInv

variable {c : ℝ}

theorem cappedInv_pos (hc : 0 < c) (x : ℝ) : 0 < cappedInv c x :=
  div_pos hc (hc.trans_le (le_max_left _ _))

theorem cappedInv_le_one (hc : 0 < c) (x : ℝ) : cappedInv c x ≤ 1 :=
  div_le_one_of_le₀ (le_max_left _ _) (hc.le.trans (le_max_left _ _))

theorem cappedInv_anti (hc : 0 < c) : Antitone (cappedInv c) := fun _ _ h =>
  div_le_div_of_nonneg_left hc.le (hc.trans_le (le_max_left _ _)) (max_le_max le_rfl h)

theorem cappedInv_of_le {x : ℝ} (h : c ≤ x) : cappedInv c x = c / x := by
  rw [cappedInv, max_eq_right h]

theorem cappedInv_of_ge (hc : 0 < c) {x : ℝ} (h : x ≤ c) : cappedInv c x = 1 := by
  rw [cappedInv, max_eq_left h, div_self hc.ne']

end cappedInv

/-! ### Products over a multiset -/

/-- A product of factors in `[0, 1]` lies in `[0, 1]`. -/
theorem prod_map_mem_Icc {α : Type*} {f : α → ℝ} (s : Multiset α)
    (hf : ∀ d ∈ s, 0 ≤ f d ∧ f d ≤ 1) :
    0 ≤ (s.map f).prod ∧ (s.map f).prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨h0, h1⟩ := ih fun d hd => hf d (Multiset.mem_cons_of_mem hd)
    obtain ⟨a0, a1⟩ := hf a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact ⟨mul_nonneg a0 h0, mul_le_one₀ a1 h0 h1⟩

/-- The union bound: `1 - Π (1 - f) ≤ Σ f` for factors in `[0, 1]`. -/
theorem one_sub_prod_le_sum {α : Type*} {f : α → ℝ} (s : Multiset α)
    (hf : ∀ d ∈ s, 0 ≤ f d ∧ f d ≤ 1) :
    1 - (s.map fun d => 1 - f d).prod ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs : ∀ d ∈ s, 0 ≤ f d ∧ f d ≤ 1 := fun d hd => hf d (Multiset.mem_cons_of_mem hd)
    obtain ⟨h0, h1⟩ := prod_map_mem_Icc s (f := fun d => 1 - f d)
      fun d hd => ⟨by linarith [(hs d hd).2], by linarith [(hs d hd).1]⟩
    obtain ⟨a0, a1⟩ := hf a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    nlinarith [ih hs]

/-- The second-order bound `(1 - a)^N ≤ 1 - N a + N (N - 1) / 2 · a²` on `[0, 1]`. -/
theorem one_sub_pow_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (N : ℕ) :
    (1 - a) ^ N ≤ 1 - N * a + N * (N - 1) / 2 * a ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hb : 1 + (N : ℝ) * (-a) ≤ (1 + -a) ^ N := one_add_mul_le_pow (by linarith) N
    rw [pow_succ]
    push_cast
    rw [show (1 : ℝ) + -a = 1 - a by ring] at hb
    nlinarith [mul_le_mul_of_nonneg_left hb h0]

/-- The Bonferroni bound below for factors `f` with `0 ≤ a ≤ f ≤ 1`:
`N a - N (N - 1) / 2 · a² ≤ 1 - Π (1 - f)`, `N` the number of factors. -/
theorem le_one_sub_prod {α : Type*} {f : α → ℝ} (s : Multiset α) {a : ℝ} (h0 : 0 ≤ a)
    (hf : ∀ d ∈ s, a ≤ f d ∧ f d ≤ 1) :
    s.card * a - s.card * (s.card - 1) / 2 * a ^ 2 ≤ 1 - (s.map fun d => 1 - f d).prod := by
  rcases s.empty_or_exists_mem with rfl | ⟨d₀, hd₀⟩
  · simp
  have h1 : a ≤ 1 := (hf d₀ hd₀).1.trans (hf d₀ hd₀).2
  have h := Multiset.prod_map_le_prod_map₀ (s := s) (fun d => 1 - f d) (fun _ => 1 - a)
    (fun d hd => by linarith [(hf d hd).2]) fun d hd => by linarith [(hf d hd).1]
  rw [Multiset.map_const', Multiset.prod_replicate] at h
  linarith [one_sub_pow_le h0 h1 s.card]

/-! ### Dominated convergence with a vanishing excess -/

/-- **Dominated convergence of series with a vanishing excess**: if `|f n b| ≤ g b + e n b`, the
bound `g` summable and the series of the excesses `e n` tending to zero, a pointwise limit of `f`
passes to the series. -/
theorem tendsto_tsum_of_le_add {ι : Type*} {f e : ℕ → ι → ℝ} {g ℓ : ι → ℝ} (hg : Summable g)
    (he0 : ∀ n b, 0 ≤ e n b) (hes : ∀ᶠ n in atTop, Summable (e n))
    (he : Tendsto (fun n => ∑' b, e n b) atTop (𝓝 0))
    (hfg : ∀ᶠ n in atTop, ∀ b, |f n b| ≤ g b + e n b)
    (hf : ∀ b, Tendsto (fun n => f n b) atTop (𝓝 (ℓ b))) :
    Tendsto (fun n => ∑' b, f n b) atTop (𝓝 (∑' b, ℓ b)) := by
  have heb : ∀ b, Tendsto (fun n => e n b) atTop (𝓝 0) := fun b =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun n => he0 n b)
      (hes.mono fun n hn => hn.le_tsum b fun b' _ => he0 n b')
  have hℓ : ∀ b, |ℓ b| ≤ g b := fun b => by
    have := le_of_tendsto_of_tendsto (hf b).abs ((heb b).const_add (g b))
      (hfg.mono fun n hn => hn b)
    simpa using this
  have hg0 : ∀ b, 0 ≤ g b := fun b => (abs_nonneg _).trans (hℓ b)
  set f' : ℕ → ι → ℝ := fun n b => max (-g b) (min (g b) (f n b)) with hf'
  have hf'g : ∀ n b, |f' n b| ≤ g b := fun n b => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [hg0 b]) (min_le_left _ _)⟩
  have h1 : Tendsto (fun n => ∑' b, f' n b) atTop (𝓝 (∑' b, ℓ b)) := by
    refine tendsto_tsum_of_dominated_convergence hg (fun b => ?_)
      (Eventually.of_forall fun n b => hf'g n b)
    have := (tendsto_const_nhds (x := -g b)).max ((tendsto_const_nhds (x := g b)).min (hf b))
    rwa [min_eq_right (abs_le.1 (hℓ b)).2, max_eq_right (abs_le.1 (hℓ b)).1] at this
  have hdiff : ∀ᶠ n in atTop, |∑' b, f n b - ∑' b, f' n b| ≤ ∑' b, e n b := by
    filter_upwards [hes, hfg] with n hn hb
    have hsf : Summable (f n) :=
      Summable.of_norm_bounded (g := fun b => g b + e n b) (hg.add hn) fun b => by
        rw [Real.norm_eq_abs]; exact hb b
    have hsf' : Summable (f' n) := Summable.of_norm_bounded hg (hf'g n)
    rw [← hsf.tsum_sub hsf', ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hn.hasSum fun b => ?_
    rw [Real.norm_eq_abs]
    have h2 := abs_le.1 (hb b)
    simp only [hf']
    have h3 := he0 n b
    have h4 := hg0 b
    rcases le_total (g b) (f n b) with h5 | h5
    · rw [min_eq_left h5, max_eq_right (by linarith), abs_le]
      constructor <;> linarith
    · rw [min_eq_right h5]
      rcases le_total (-g b) (f n b) with h6 | h6
      · rw [max_eq_right h6, sub_self, abs_zero]; exact h3
      · rw [max_eq_left h6, abs_le]
        constructor <;> linarith
  have h2 : Tendsto (fun n => ∑' b, f n b - ∑' b, f' n b) atTop (𝓝 0) :=
    squeeze_zero_norm' (hdiff.mono fun n hn => by rwa [Real.norm_eq_abs]) he
  simpa using h2.add h1

/-! ### The capped hyperbola through the recursion -/

theorem tendsto_mul_cappedInv {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Tendsto (fun x : ℝ => x * cappedInv c (x - d)) atTop (𝓝 c) := by
  have h : Tendsto (fun x : ℝ => c + c * d / (x - d)) atTop (𝓝 (c + 0)) :=
    (Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ (-d) tendsto_id) _).const_add c
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (c + d)] with x hx
  have : 0 < x - d := by linarith
  rw [cappedInv_of_le (by linarith)]
  field_simp
  ring

theorem tendsto_sq_mul_cappedInv_sub {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Tendsto (fun x : ℝ => x ^ 2 * (cappedInv c (x - d) - cappedInv c x)) atTop (𝓝 (c * d)) := by
  have h := (tendsto_mul_cappedInv hc d).mul_const d
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (c + d), eventually_ge_atTop c] with x hx hx'
  have h1 : 0 < x - d := by linarith
  have h2 : 0 < x := by linarith
  rw [cappedInv_of_le (by linarith), cappedInv_of_le hx']
  field_simp
  ring

/-- The first two orders of the product over the delays of one block, in the capped hyperbola
`c / max c x` with `c > 0`. -/
theorem tendsto_mul_one_sub_prod {c : ℝ} (hc : 0 < c) (s : Multiset ℕ) :
    Tendsto (fun x : ℝ => x * (1 - (s.map fun d : ℕ => 1 - cappedInv c (x - d)).prod)) atTop
        (𝓝 (c * s.card)) ∧
      Tendsto (fun x : ℝ => x ^ 2 * (1 - (s.map fun d : ℕ => 1 - cappedInv c (x - d)).prod -
        s.card * cappedInv c x)) atTop
        (𝓝 (c * s.sum - c ^ 2 * (s.card * (s.card - 1)) / 2)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨h1, h2⟩ := ih
    have ha := tendsto_mul_cappedInv hc (a : ℝ)
    have ha2 := tendsto_sq_mul_cappedInv_sub hc (a : ℝ)
    have hP : Tendsto (fun x : ℝ => cappedInv c (x - a)) atTop (𝓝 0) := by
      have := ha.mul tendsto_inv_atTop_zero
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      field_simp
    constructor
    · have := (h1.add ha).sub (h1.mul hP)
      refine (this.congr fun x => ?_).trans (le_of_eq ?_)
      · rw [Multiset.map_cons, Multiset.prod_cons]; ring
      · congr 1; rw [Multiset.card_cons]; push_cast; ring
    · have := (h2.add ha2).sub (ha.mul h1)
      refine (this.congr fun x => ?_).trans (le_of_eq ?_)
      · rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]; push_cast; ring
      · congr 1; rw [Multiset.card_cons, Multiset.sum_cons]; push_cast; ring

theorem countP_eq_sum_map (s : Multiset ℕ) (q : ℕ → Prop) [DecidablePred q] :
    (s.countP q : ℝ) = (s.map fun d => if q d then (1 : ℝ) else 0).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.countP_cons, Multiset.map_cons, Multiset.sum_cons, ← ih]
    split_ifs <;> push_cast <;> ring

/-- The two-sided bound of the second-order term of one block, with the late delays as excess, for
the capped hyperbola with `c > 0` at `n ≥ 2 c`. -/
theorem abs_sq_mul_le {c : ℝ} (hc : 0 < c) (s : Multiset ℕ) {n : ℕ} (hn : 2 * c ≤ n) :
    |(n : ℝ) ^ 2 * (1 - (s.map fun d : ℕ => 1 - cappedInv c (n - d)).prod -
        s.card * cappedInv c n)| ≤
      (2 * c * s.sum + c ^ 2 / 2 * (s.card * (s.card - 1))) +
        4 * (((n + 1) / 2 : ℕ) ^ 2 * s.countP ((n + 1) / 2 ≤ ·)) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hf : ∀ d ∈ s, 0 ≤ cappedInv c ((n : ℝ) - (d : ℕ)) ∧ cappedInv c ((n : ℝ) - (d : ℕ)) ≤ 1 :=
    fun d _ => ⟨(cappedInv_pos hc _).le, cappedInv_le_one hc _⟩
  have hcard : 0 ≤ (s.card : ℝ) * (s.card - 1) := by
    rcases Nat.eq_zero_or_pos s.card with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ s.card := by exact_mod_cast h
      exact mul_nonneg (by positivity) (by linarith)
  have hsum0 : (0 : ℝ) ≤ s.sum := Nat.cast_nonneg _
  have hcnt0 : (0 : ℝ) ≤ 4 * (((n + 1) / 2 : ℕ) ^ 2 * s.countP ((n + 1) / 2 ≤ ·)) := by positivity
  have hk : (n : ℝ) ^ 2 ≤ 4 * ((n + 1) / 2 : ℕ) ^ 2 := by
    have : n ≤ 2 * ((n + 1) / 2) := by omega
    have : (n : ℝ) ≤ 2 * ((n + 1) / 2 : ℕ) := by exact_mod_cast this
    nlinarith
  rw [abs_le]
  constructor
  · have h := le_one_sub_prod s (cappedInv_pos hc n).le
      (f := fun d : ℕ => cappedInv c (n - d)) fun d hd =>
        ⟨cappedInv_anti hc (by linarith [Nat.cast_nonneg (α := ℝ) d]), (hf d hd).2⟩
    have h2 : (n : ℝ) ^ 2 * (s.card * (s.card - 1) / 2 * cappedInv c n ^ 2) =
        c ^ 2 / 2 * (s.card * (s.card - 1)) := by
      rw [cappedInv_of_le (by linarith)]
      field_simp
    have h3 := mul_le_mul_of_nonneg_left h (sq_nonneg (n : ℝ))
    have h4 : 0 ≤ 2 * c * (s.sum : ℝ) := by positivity
    nlinarith
  · have h := one_sub_prod_le_sum s hf
    have h1 : (s.map fun d : ℕ => cappedInv c ((n : ℝ) - d)).sum ≤
        (s.map fun d : ℕ => cappedInv c n + (2 * c / n ^ 2 * d +
          if (n + 1) / 2 ≤ d then 1 else 0)).sum := by
      refine Multiset.sum_map_le_sum_map _ _ fun d hd => ?_
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      split_ifs with hlt
      · have : 0 ≤ 2 * c / (n : ℝ) ^ 2 * d := by positivity
        linarith [(hf d hd).2, (cappedInv_pos hc n).le]
      · have h2 : 2 * (d : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * d ≤ n)
        have h3 : 0 < (n : ℝ) - d := by linarith
        rw [cappedInv_of_le (by linarith), cappedInv_of_le (by linarith), add_zero,
          ← sub_nonneg]
        have : c / n + 2 * c / (n : ℝ) ^ 2 * d - c / (n - d) =
            c * d * (n - 2 * d) / (n ^ 2 * (n - d)) := by
          field_simp
          ring
        rw [this]
        have : 0 ≤ (n : ℝ) - 2 * d := by linarith
        positivity
    rw [Multiset.sum_map_add, Multiset.sum_map_add, ← countP_eq_sum_map, Multiset.map_const',
      Multiset.sum_replicate, nsmul_eq_mul, Multiset.sum_map_mul_left,
      ← Nat.cast_multiset_sum] at h1
    have h2 : (n : ℝ) ^ 2 * (2 * c / n ^ 2 * s.sum) = 2 * c * s.sum := by field_simp
    have h3 := mul_le_mul_of_nonneg_left (h.trans h1) (sq_nonneg (n : ℝ))
    have h4 := mul_le_mul_of_nonneg_right hk
      (Nat.cast_nonneg (α := ℝ) (s.countP ((n + 1) / 2 ≤ ·)))
    have h5 : 0 ≤ c ^ 2 / 2 * (s.card * (s.card - 1) : ℝ) := by positivity
    nlinarith

variable {ι : Type*} {p : ι → ℝ} {s : ι → Multiset ℕ} {vr mdl : ℝ}

/-- **The capped hyperbola through a block law**: for block probabilities `p`, delays `s` with mean
number of delays one, second factorial moment `vr`, mean total delay `mdl` and an expected number of
delays at least `n` that is `o(n^{-2})`, the map `f ↦ Σ_b p_b (1 - Π_{d ∈ s_b} (1 - f(· - d)))`
moves the capped hyperbola `c / max c n`, `c > 0`, by `(c·mdl - c²·vr/2) / n²` to second order. -/
theorem tendsto_sq_mul_tsum_sub {c : ℝ} (hc : 0 < c) (hp0 : ∀ b, 0 ≤ p b) (hp : Summable p)
    (hcard : HasSum (fun b => p b * (s b).card) 1)
    (hvr : HasSum (fun b => p b * ((s b).card * ((s b).card - 1))) vr)
    (hmdl : HasSum (fun b => p b * (s b).sum) mdl)
    (htail : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ∑' b, p b * (s b).countP (n ≤ ·)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 *
      (∑' b, p b * (1 - ((s b).map fun d : ℕ => 1 - cappedInv c (n - d)).prod) - cappedInv c n))
      atTop (𝓝 (c * mdl - c ^ 2 * vr / 2)) := by
  have hcnt : ∀ k : ℕ, Summable fun b => p b * ((s b).countP (k ≤ ·) : ℝ) := fun k =>
    Summable.of_nonneg_of_le (fun b => mul_nonneg (hp0 b) (Nat.cast_nonneg _))
      (fun b => mul_le_mul_of_nonneg_left (by exact_mod_cast Multiset.countP_le_card _ _) (hp0 b))
      hcard.summable
  have hhalf : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩
  have key := tendsto_tsum_of_le_add
    (f := fun n b => p b * ((n : ℝ) ^ 2 * (1 -
      ((s b).map fun d : ℕ => 1 - cappedInv c (n - d)).prod - (s b).card * cappedInv c n)))
    (e := fun n b => 4 * ((((n + 1) / 2 : ℕ) : ℝ) ^ 2 * (p b * (s b).countP ((n + 1) / 2 ≤ ·))))
    (g := fun b => 2 * c * (p b * (s b).sum) + c ^ 2 / 2 * (p b * ((s b).card * ((s b).card - 1))))
    (ℓ := fun b => p b * (c * (s b).sum - c ^ 2 * ((s b).card * ((s b).card - 1)) / 2))
    ((hmdl.summable.mul_left _).add (hvr.summable.mul_left _))
    (fun n b => by have := hp0 b; positivity)
    (Eventually.of_forall fun n => ((hcnt _).mul_left _).mul_left _)
    (by
      simp only [tsum_mul_left]
      simpa using (htail.comp hhalf).const_mul 4)
    (by
      filter_upwards [eventually_ge_atTop ⌈2 * c⌉₊] with n hn b
      rw [abs_mul, abs_of_nonneg (hp0 b)]
      refine (mul_le_mul_of_nonneg_left (abs_sq_mul_le hc (s b) (Nat.ceil_le.1 hn)) (hp0 b)).trans
        (le_of_eq ?_)
      ring)
    (fun b => (((tendsto_mul_one_sub_prod hc (s b)).2.comp
      tendsto_natCast_atTop_atTop).const_mul (p b)))
  have hlim : ∑' b, p b * (c * (s b).sum - c ^ 2 * ((s b).card * ((s b).card - 1)) / 2) =
      c * mdl - c ^ 2 * vr / 2 := by
    rw [show c * mdl - c ^ 2 * vr / 2 = c * mdl - c ^ 2 / 2 * vr by ring,
      ← ((hmdl.mul_left c).sub (hvr.mul_left (c ^ 2 / 2))).tsum_eq]
    exact tsum_congr fun b => by ring
  rw [hlim] at key
  refine key.congr fun n => ?_
  have hs1 : Summable fun b =>
      p b * (1 - ((s b).map fun d : ℕ => 1 - cappedInv c (n - d)).prod) := by
    refine Summable.of_nonneg_of_le (fun b => mul_nonneg (hp0 b) ?_)
      (fun b => mul_le_of_le_one_right (hp0 b) ?_) hp
    all_goals
      have := prod_map_mem_Icc (s b) (f := fun d : ℕ => 1 - cappedInv c ((n : ℝ) - d)) fun d _ =>
        ⟨by linarith [cappedInv_le_one hc ((n : ℝ) - d)],
          by linarith [cappedInv_pos hc ((n : ℝ) - d)]⟩
      linarith [this.1, this.2]
  have hs2 := hcard.mul_right (cappedInv c n)
  rw [one_mul] at hs2
  conv_rhs => rw [← hs2.tsum_eq, ← hs1.tsum_sub hs2.summable, ← tsum_mul_left]
  exact tsum_congr fun b => by ring

/-! ### The recursion of the survival probabilities -/

/-- **A delayed survival recursion**: `u` is a nonincreasing sequence in `[0, 1]` with
`u n = Σ_b p_b (1 - 1[h_b ≤ n] · Π_{d ∈ s_b} (1 - u (n - d)))`, for block probabilities `p`, block
heights `h` and finite multisets `s` of delays between one and the height, the mean number of delays
one and its second factorial moment `vr`. -/
structure IsDelayedSurvival (p : ι → ℝ) (h : ι → ℕ) (s : ι → Multiset ℕ) (vr : ℝ) (u : ℕ → ℝ) :
    Prop where
  nonneg_prob : ∀ b, 0 ≤ p b
  hasSum_prob : HasSum p 1
  hasSum_card : HasSum (fun b => p b * (s b).card) 1
  hasSum_factorial : HasSum (fun b => p b * ((s b).card * ((s b).card - 1))) vr
  one_le_delay : ∀ b, ∀ d ∈ s b, 1 ≤ d
  delay_le : ∀ b, ∀ d ∈ s b, d ≤ h b
  nonneg : ∀ n, 0 ≤ u n
  le_one : ∀ n, u n ≤ 1
  antitone : Antitone u
  recursion : ∀ n, u n =
    ∑' b, p b * (1 - if h b ≤ n then ((s b).map fun d => 1 - u (n - d)).prod else 0)

namespace IsDelayedSurvival

variable {h : ι → ℕ} {u : ℕ → ℝ}

/-- In a delayed survival recursion the gains `p_b (1 − F_b)` of the blocks are summable for factors
`F_b` in `[0, 1]`. -/
theorem summable_mul_one_sub (H : IsDelayedSurvival p h s vr u) {F : ι → ℝ}
    (hF : ∀ b, 0 ≤ F b ∧ F b ≤ 1) : Summable fun b => p b * (1 - F b) :=
  Summable.of_nonneg_of_le
    (fun b => mul_nonneg (H.nonneg_prob b) (by linarith [(hF b).2]))
    (fun b => mul_le_of_le_one_right (H.nonneg_prob b) (by linarith [(hF b).1]))
    H.hasSum_prob.summable

theorem factor_mem (H : IsDelayedSurvival p h s vr u) (n : ℕ) (b : ι) :
    0 ≤ (if h b ≤ n then ((s b).map fun d => 1 - u (n - d)).prod else 0) ∧
      (if h b ≤ n then ((s b).map fun d => 1 - u (n - d)).prod else 0) ≤ 1 := by
  split_ifs
  · exact prod_map_mem_Icc _ fun d _ =>
      ⟨by linarith [H.le_one (n - d)], by linarith [H.nonneg (n - d)]⟩
  · simp

/-- In a delayed survival recursion the mean of the total of the delays cut off at `J` is a
convergent series. -/
theorem summable_sum_min (H : IsDelayedSurvival p h s vr u) (J : ℕ) :
    Summable fun b => p b * (((s b).map (min · J)).sum : ℝ) := by
  refine Summable.of_nonneg_of_le (fun b => mul_nonneg (H.nonneg_prob b) (Nat.cast_nonneg _))
    (fun b => ?_) (H.hasSum_card.summable.mul_right (J : ℝ))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (H.nonneg_prob b)
  have : ((s b).map (min · J)).sum ≤ (s b).card * J := by
    have := Multiset.sum_le_card_nsmul ((s b).map (min · J)) J fun x hx => by
      obtain ⟨d, _, rfl⟩ := Multiset.mem_map.1 hx
      exact min_le_right _ _
    simpa using this
  exact_mod_cast this

/-- **The lower comparison**, without a condition on the tails: in a delayed survival recursion `u`,
a constant `c > 0` with `c · vr / 2` below the mean total of the delays cut off at some `J` gives a
capped hyperbola below `u`. -/
theorem exists_cappedInv_le (H : IsDelayedSurvival p h s vr u) {c : ℝ} (hc : 0 < c) (J : ℕ)
    (hJ : c * vr / 2 < ∑' b, p b * (((s b).map (min · J)).sum : ℝ)) :
    ∃ L : ℕ, ∀ n : ℕ, cappedInv c ((n : ℝ) + L) ≤ u n := by
  have hlim := tendsto_sq_mul_tsum_sub (s := fun b => (s b).map (min · J)) hc H.nonneg_prob
    H.hasSum_prob.summable (by simpa using H.hasSum_card) (by simpa using H.hasSum_factorial)
    (H.summable_sum_min J).hasSum (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop J] with n hn
      have : ∀ b, ((s b).map (min · J)).countP (n ≤ ·) = 0 := fun b => by
        rw [Multiset.countP_eq_zero]
        intro x hx
        obtain ⟨d, _, rfl⟩ := Multiset.mem_map.1 hx
        exact not_le.2 ((min_le_right _ _).trans_lt hn)
      simp [this])
  have hpos : 0 < c * (∑' b, p b * (((s b).map (min · J)).sum : ℝ)) - c ^ 2 * vr / 2 := by
    nlinarith
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((hlim.eventually (lt_mem_nhds hpos)))
  refine ⟨L, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := hL (n + L) (Nat.le_add_left _ _)
    have h2 := le_of_lt (sub_pos.1 (pos_of_mul_pos_right h1 (sq_nonneg _)))
    push_cast at h2
    refine h2.trans ?_
    rw [H.recursion n]
    have hmem : ∀ x : ℝ, 0 ≤ 1 - cappedInv c x ∧ 1 - cappedInv c x ≤ 1 := fun x =>
      ⟨by linarith [cappedInv_le_one hc x], by linarith [cappedInv_pos hc x]⟩
    refine Summable.tsum_le_tsum (fun b => mul_le_mul_of_nonneg_left ?_ (H.nonneg_prob b))
      (H.summable_mul_one_sub fun b => prod_map_mem_Icc _ fun d _ => hmem _)
      (H.summable_mul_one_sub (H.factor_mem n))
    refine sub_le_sub_left ?_ _
    split_ifs with hb
    · rw [Multiset.map_map]
      refine Multiset.prod_map_le_prod_map₀ _ _
        (fun d hd => by linarith [H.le_one (n - d)]) fun d hd => ?_
      have hdn := (H.delay_le b d hd).trans hb
      have h3 := ih (n - d) (by have := H.one_le_delay b d hd; omega)
      rw [Nat.cast_sub hdn] at h3
      refine sub_le_sub_left ((cappedInv_anti hc ?_).trans h3) _
      have : ((min d J : ℕ) : ℝ) ≤ d := by exact_mod_cast min_le_left _ _
      linarith
    · exact (prod_map_mem_Icc _ fun d _ => hmem _).1

/-- **The upper comparison**: where the survival tends to zero, `n² · P(h ≥ n) → htc` and the delays
have the tail `o(n^{-2})`, in a delayed survival recursion `u` with mean total delay `mdl`, a
constant `c > 0` with `c · mdl + htc < c² · vr / 2` gives a capped hyperbola above `u`. -/
theorem exists_le_cappedInv (H : IsDelayedSurvival p h s vr u) (hu : Tendsto u atTop (𝓝 0))
    {mdl htc : ℝ} (hmdl : HasSum (fun b => p b * (s b).sum) mdl)
    (hheight : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ∑' b, p b * if n ≤ h b then 1 else 0) atTop
      (𝓝 htc))
    (htail : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ∑' b, p b * (s b).countP (n ≤ ·)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hlt : c * mdl + htc < c ^ 2 * vr / 2) :
    ∃ A : ℕ, ∀ n : ℕ, u n ≤ cappedInv c ((n : ℝ) - A) := by
  have hlim := (tendsto_sq_mul_tsum_sub hc H.nonneg_prob H.hasSum_prob.summable H.hasSum_card
    H.hasSum_factorial hmdl htail).add hheight
  have hneg : c * mdl - c ^ 2 * vr / 2 + htc < 0 := by linarith
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hneg))
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds (cappedInv_pos hc (L : ℝ))))
  refine ⟨A, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases le_total n A with h1 | h1
    · rw [cappedInv_of_ge hc]
      · exact H.le_one n
      · have : (n : ℝ) ≤ A := by exact_mod_cast h1
        linarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
      push_cast
      rw [add_sub_cancel_left]
      rcases le_total m L with h2 | h2
      · exact (hA _ h1).le.trans (cappedInv_anti hc (by exact_mod_cast h2))
      · have h3 := hL m h2
        rw [← mul_add] at h3
        have h4 := le_of_lt (neg_of_mul_neg_right h3 (sq_nonneg _))
        suffices hsuff : u (A + m) ≤
            ∑' b, p b * (1 - ((s b).map fun d : ℕ => 1 - cappedInv c ((m : ℝ) - d)).prod) +
              ∑' b, p b * (if m ≤ h b then (1 : ℝ) else 0) by linarith
        rw [H.recursion]
        have hmem : ∀ x : ℝ, 0 ≤ 1 - cappedInv c x ∧ 1 - cappedInv c x ≤ 1 := fun x =>
          ⟨by linarith [cappedInv_le_one hc x], by linarith [cappedInv_pos hc x]⟩
        have hs1 := H.summable_mul_one_sub
          (F := fun b => ((s b).map fun d : ℕ => 1 - cappedInv c ((m : ℝ) - d)).prod)
          fun b => prod_map_mem_Icc _ fun d _ => hmem _
        have hs2 : Summable fun b => p b * (if m ≤ h b then (1 : ℝ) else 0) :=
          Summable.of_nonneg_of_le
            (fun b => mul_nonneg (H.nonneg_prob b) (by split_ifs <;> norm_num))
            (fun b => mul_le_of_le_one_right (H.nonneg_prob b) (by split_ifs <;> norm_num))
            H.hasSum_prob.summable
        rw [← hs1.tsum_add hs2]
        refine Summable.tsum_le_tsum (fun b => ?_)
          (H.summable_mul_one_sub (H.factor_mem _)) (hs1.add hs2)
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (H.nonneg_prob b)
        have hprod := prod_map_mem_Icc (s b)
          (f := fun d : ℕ => 1 - cappedInv c ((m : ℝ) - d)) fun d _ => hmem _
        by_cases hb : h b ≤ A + m
        · rw [if_pos hb]
          have : (((s b).map fun d : ℕ => 1 - cappedInv c ((m : ℝ) - d)).prod) ≤
              ((s b).map fun d => 1 - u (A + m - d)).prod := by
            refine Multiset.prod_map_le_prod_map₀ _ _ (fun d hd => (hmem _).1) fun d hd => ?_
            have hdn := (H.delay_le b d hd).trans hb
            have h5 := ih (A + m - d) (by have := H.one_le_delay b d hd; omega)
            rw [Nat.cast_sub hdn] at h5
            push_cast at h5
            rw [show (A : ℝ) + m - d - A = m - d by ring] at h5
            linarith
          have h6 : (0 : ℝ) ≤ if m ≤ h b then 1 else 0 := by split_ifs <;> norm_num
          linarith
        · rw [if_neg hb, if_pos (by omega : m ≤ h b)]
          linarith [hprod.2]

/-- The expected number of delays of the blocks of height at least `n` is `o(1/n)` in a delayed
survival recursion where `n² · P(h ≥ n)` has a limit. -/
theorem tendsto_mul_card_height (H : IsDelayedSurvival p h s vr u) {htc : ℝ}
    (hheight : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ∑' b, p b * if n ≤ h b then 1 else 0) atTop
      (𝓝 htc)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∑' b, p b * (if n ≤ h b then ((s b).card : ℝ) else 0)) atTop
      (𝓝 0) := by
  have hsq : Summable fun b => p b * ((s b).card : ℝ) ^ 2 :=
    (H.hasSum_factorial.summable.add H.hasSum_card.summable).congr fun b => by ring
  have hcut : Tendsto (fun n : ℕ => ∑' b, p b * (if n ≤ h b then ((s b).card : ℝ) ^ 2 else 0))
      atTop (𝓝 0) := by
    suffices hz : Tendsto (fun n : ℕ => ∑' b, p b * (if n ≤ h b then ((s b).card : ℝ) ^ 2 else 0))
        atTop (𝓝 (∑' _ : ι, (0 : ℝ))) by rwa [tsum_zero] at hz
    refine tendsto_tsum_of_dominated_convergence hsq (fun b => ?_)
      (Eventually.of_forall fun n b => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (h b)] with n hn
      rw [if_neg (by omega), mul_zero]
    · rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (H.nonneg_prob b) (by split_ifs <;> positivity))]
      exact mul_le_mul_of_nonneg_left (by split_ifs; exacts [le_rfl, sq_nonneg _])
        (H.nonneg_prob b)
  have hs1 : ∀ n : ℕ, Summable fun b => p b * (if n ≤ h b then (1 : ℝ) else 0) := fun n =>
    Summable.of_nonneg_of_le (fun b => mul_nonneg (H.nonneg_prob b) (by split_ifs <;> norm_num))
      (fun b => mul_le_of_le_one_right (H.nonneg_prob b) (by split_ifs <;> norm_num))
      H.hasSum_prob.summable
  have hs2 : ∀ n : ℕ, Summable fun b => p b * (if n ≤ h b then ((s b).card : ℝ) ^ 2 else 0) :=
    fun n => Summable.of_nonneg_of_le
      (fun b => mul_nonneg (H.nonneg_prob b) (by split_ifs <;> positivity))
      (fun b => mul_le_mul_of_nonneg_left (by split_ifs; exacts [le_rfl, sq_nonneg _])
        (H.nonneg_prob b)) hsq
  have hs3 : ∀ n : ℕ, Summable fun b => p b * (if n ≤ h b then ((s b).card : ℝ) else 0) :=
    fun n => Summable.of_nonneg_of_le
      (fun b => mul_nonneg (H.nonneg_prob b) (by split_ifs <;> positivity))
      (fun b => mul_le_mul_of_nonneg_left (by split_ifs; exacts [le_rfl, Nat.cast_nonneg _])
        (H.nonneg_prob b)) H.hasSum_card.summable
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
    (mul_nonneg (Nat.cast_nonneg n) (tsum_nonneg fun b =>
      mul_nonneg (H.nonneg_prob b) (by split_ifs <;> positivity))), fun a ha => ?_⟩
  have hhtc : 0 ≤ htc := ge_of_tendsto' hheight fun n => mul_nonneg (sq_nonneg _)
    (tsum_nonneg fun b => mul_nonneg (H.nonneg_prob b) (by split_ifs <;> norm_num))
  set δ : ℝ := a / (htc + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hlim := ((hheight.const_mul δ).add (hcut.const_mul δ⁻¹)).const_mul (1 / 2)
  have hlt : 1 / 2 * (δ * htc + δ⁻¹ * 0) < a := by
    have : δ * (htc + 1) = a := by rw [hδ]; field_simp
    nlinarith
  filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with n hn
  refine lt_of_le_of_lt ?_ hn
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (((hs1 n).mul_left _).mul_left _) ((hs2 n).mul_left _), ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun b => ?_) ((hs3 n).mul_left _)
    ((((hs1 n).mul_left _).mul_left _).add ((hs2 n).mul_left _) |>.mul_left _)
  have hb := H.nonneg_prob b
  split_ifs
  · have key : (n : ℝ) * (s b).card ≤ 1 / 2 * (δ * n ^ 2 + δ⁻¹ * (s b).card ^ 2) := by
      have : 1 / 2 * (δ * n ^ 2 + δ⁻¹ * (s b).card ^ 2) - (n : ℝ) * (s b).card =
          1 / 2 * δ⁻¹ * (δ * n - (s b).card) ^ 2 := by
        field_simp
        ring
      have h2 : 0 ≤ 1 / 2 * δ⁻¹ * (δ * n - (s b).card) ^ 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left key hb
    nlinarith
  · simp

/-- **The lower comparison with a height tail of order `n^{-2}`**: where `n² · P(h ≥ n) → htc` and
the delays have the tail `o(n^{-2})`, in a delayed survival recursion `u` with mean total delay
`mdl`, a constant `c > 0` with `c² · vr / 2 < c · mdl + htc` gives a capped hyperbola below `u`. -/
theorem exists_cappedInv_le_of_height (H : IsDelayedSurvival p h s vr u)
    {mdl htc : ℝ} (hmdl : HasSum (fun b => p b * (s b).sum) mdl)
    (hheight : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ∑' b, p b * if n ≤ h b then 1 else 0) atTop
      (𝓝 htc))
    (htail : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ∑' b, p b * (s b).countP (n ≤ ·)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hlt : c ^ 2 * vr / 2 < c * mdl + htc) :
    ∃ L : ℕ, ∀ n : ℕ, cappedInv c ((n : ℝ) + L) ≤ u n := by
  have hmem : ∀ x : ℝ, 0 ≤ 1 - cappedInv c x ∧ 1 - cappedInv c x ≤ 1 := fun x =>
    ⟨by linarith [cappedInv_le_one hc x], by linarith [cappedInv_pos hc x]⟩
  have hhalf : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩
  set P : ℕ → ι → ℝ := fun m b => ((s b).map fun d : ℕ => 1 - cappedInv c ((m : ℝ) - d)).prod
    with hP
  have hPm : ∀ m b, 0 ≤ P m b ∧ P m b ≤ 1 := fun m b => prod_map_mem_Icc _ fun d _ => hmem _
  have hs1 : ∀ m : ℕ, Summable fun b => p b * (if m ≤ h b then (1 : ℝ) else 0) := fun n =>
    Summable.of_nonneg_of_le (fun b => mul_nonneg (H.nonneg_prob b) (by split_ifs <;> norm_num))
      (fun b => mul_le_of_le_one_right (H.nonneg_prob b) (by split_ifs <;> norm_num))
      H.hasSum_prob.summable
  have hs2 : ∀ m : ℕ, Summable fun b => p b * (if m ≤ h b then 1 - P m b else 0) := fun m =>
    Summable.of_nonneg_of_le
      (fun b => mul_nonneg (H.nonneg_prob b) (by split_ifs <;> linarith [(hPm m b).2]))
      (fun b => mul_le_of_le_one_right (H.nonneg_prob b) (by split_ifs <;> linarith [(hPm m b).1]))
      H.hasSum_prob.summable
  have hs3 : ∀ n : ℕ, Summable fun b => p b * (if n ≤ h b then ((s b).card : ℝ) else 0) :=
    fun n => Summable.of_nonneg_of_le
      (fun b => mul_nonneg (H.nonneg_prob b) (by split_ifs <;> positivity))
      (fun b => mul_le_mul_of_nonneg_left (by split_ifs; exacts [le_rfl, Nat.cast_nonneg _])
        (H.nonneg_prob b)) H.hasSum_card.summable
  have hs4 : ∀ k : ℕ, Summable fun b => p b * ((s b).countP (k ≤ ·) : ℝ) := fun k =>
    Summable.of_nonneg_of_le (fun b => mul_nonneg (H.nonneg_prob b) (Nat.cast_nonneg _))
      (fun b => mul_le_mul_of_nonneg_left (by exact_mod_cast Multiset.countP_le_card _ _)
        (H.nonneg_prob b)) H.hasSum_card.summable
  -- the gain already counted at the blocks of large height is of smaller order
  have hrest : Tendsto (fun m : ℕ => (m : ℝ) ^ 2 *
      ∑' b, p b * (if m ≤ h b then 1 - P m b else 0)) atTop (𝓝 0) := by
    have hup := ((H.tendsto_mul_card_height hheight).const_mul (2 * c)).add
      ((htail.comp hhalf).const_mul 4)
    rw [mul_zero, mul_zero, add_zero] at hup
    refine squeeze_zero' (Eventually.of_forall fun m => mul_nonneg (sq_nonneg _)
      (tsum_nonneg fun b => mul_nonneg (H.nonneg_prob b)
        (by split_ifs <;> linarith [(hPm m b).2]))) ?_ hup
    filter_upwards [eventually_ge_atTop ⌈2 * c⌉₊] with m hm
    have hm' : 2 * c ≤ m := Nat.ceil_le.1 hm
    have hm0 : (0 : ℝ) < m := by linarith
    have hk : (m : ℝ) ^ 2 ≤ 4 * ((m + 1) / 2 : ℕ) ^ 2 := by
      have : m ≤ 2 * ((m + 1) / 2) := by omega
      have : (m : ℝ) ≤ 2 * ((m + 1) / 2 : ℕ) := by exact_mod_cast this
      nlinarith
    simp only [Function.comp_apply]
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add (((hs3 m).mul_left _).mul_left _) (((hs4 _).mul_left _).mul_left _)]
    refine Summable.tsum_le_tsum (fun b => ?_) ((hs2 m).mul_left _)
      ((((hs3 m).mul_left _).mul_left _).add (((hs4 _).mul_left _).mul_left _))
    have hb := H.nonneg_prob b
    have hcnt : (0 : ℝ) ≤ (s b).countP ((m + 1) / 2 ≤ ·) := Nat.cast_nonneg _
    split_ifs with hbm
    · have h1 : 1 - P m b ≤ (s b).card * (2 * c / m) + (s b).countP ((m + 1) / 2 ≤ ·) := by
        refine (one_sub_prod_le_sum (s b) fun d _ =>
          ⟨(cappedInv_pos hc _).le, cappedInv_le_one hc _⟩).trans ?_
        have h2 : ((s b).map fun d : ℕ => cappedInv c ((m : ℝ) - d)).sum ≤
            ((s b).map fun d : ℕ => 2 * c / m + if (m + 1) / 2 ≤ d then (1 : ℝ) else 0).sum := by
          refine Multiset.sum_map_le_sum_map _ _ fun d _ => ?_
          split_ifs with hlt
          · have : 0 ≤ 2 * c / (m : ℝ) := by positivity
            linarith [cappedInv_le_one hc ((m : ℝ) - d)]
          · have h3 : 2 * (d : ℝ) ≤ m := by exact_mod_cast (by omega : 2 * d ≤ m)
            rw [add_zero, cappedInv_of_le (by linarith), div_le_div_iff₀ (by linarith) hm0]
            nlinarith
        rwa [Multiset.sum_map_add, ← countP_eq_sum_map, Multiset.map_const',
          Multiset.sum_replicate, nsmul_eq_mul] at h2
      have h3 : (m : ℝ) ^ 2 * ((s b).card * (2 * c / m) + (s b).countP ((m + 1) / 2 ≤ ·)) ≤
          2 * c * (m * (s b).card) + 4 * (((m + 1) / 2 : ℕ) ^ 2 *
            (s b).countP ((m + 1) / 2 ≤ ·)) := by
        have h4 := mul_le_mul_of_nonneg_right hk hcnt
        have h5 : (m : ℝ) ^ 2 * ((s b).card * (2 * c / m)) = 2 * c * (m * (s b).card) := by
          field_simp
        nlinarith
      have h6 := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left h1 (sq_nonneg (m : ℝ))).trans h3) hb
      calc (m : ℝ) ^ 2 * (p b * (1 - P m b)) = p b * ((m : ℝ) ^ 2 * (1 - P m b)) := by ring
        _ ≤ _ := h6
        _ = _ := by ring
    · simp only [mul_zero, zero_add]
      positivity
  have hlim := ((tendsto_sq_mul_tsum_sub hc H.nonneg_prob H.hasSum_prob.summable H.hasSum_card
    H.hasSum_factorial hmdl htail).add hheight).sub hrest
  have hpos : 0 < c * mdl - c ^ 2 * vr / 2 + htc - 0 := by linarith
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds hpos))
  refine ⟨L + 1, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := hL (n + (L + 1)) (by omega)
    rw [← mul_add, ← mul_sub] at h1
    have h2 := pos_of_mul_pos_right h1 (sq_nonneg _)
    rw [show (n : ℝ) + ((L + 1 : ℕ) : ℝ) = ((n + (L + 1) : ℕ) : ℝ) by push_cast; ring]
    set m := n + (L + 1) with hm
    have hsP := H.summable_mul_one_sub (hPm m)
    suffices hsuff : ∑' b, p b * (1 - P m b) + ∑' b, p b * (if m ≤ h b then (1 : ℝ) else 0) -
        ∑' b, p b * (if m ≤ h b then 1 - P m b else 0) ≤ u n by linarith
    rw [H.recursion n, ← hsP.tsum_add (hs1 m), ← (hsP.add (hs1 m)).tsum_sub (hs2 m)]
    refine Summable.tsum_le_tsum (fun b => ?_) ((hsP.add (hs1 m)).sub (hs2 m))
      (H.summable_mul_one_sub (H.factor_mem n))
    rw [← mul_add, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (H.nonneg_prob b)
    by_cases hb : h b ≤ n
    · rw [if_pos hb, if_neg (by omega : ¬ m ≤ h b), if_neg (by omega : ¬ m ≤ h b)]
      have : ((s b).map fun d => 1 - u (n - d)).prod ≤ P m b := by
        refine Multiset.prod_map_le_prod_map₀ _ _
          (fun d hd => by linarith [H.le_one (n - d)]) fun d hd => ?_
        have hdn := (H.delay_le b d hd).trans hb
        have h3 := ih (n - d) (by have := H.one_le_delay b d hd; omega)
        rw [Nat.cast_sub hdn] at h3
        refine sub_le_sub_left (le_trans (le_of_eq ?_) h3) _
        congr 1
        rw [hm]
        push_cast
        ring
      linarith
    · rw [if_neg hb]
      split_ifs <;> linarith [(hPm m b).1]

/-- **The survival tends to zero** in a delayed survival recursion at a critical block law whose
number of delays is not almost surely one. -/
theorem tendsto_zero (H : IsDelayedSurvival p h s vr u) (hvr : vr ≠ 0) :
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, Tendsto u atTop (𝓝 ℓ) :=
    ⟨_, tendsto_atTop_ciInf H.antitone ⟨0, by rintro _ ⟨n, rfl⟩; exact H.nonneg n⟩⟩
  have h0 : 0 ≤ ℓ := ge_of_tendsto' hℓ H.nonneg
  have h1 : ℓ ≤ 1 := le_of_tendsto' hℓ H.le_one
  have hrec : Tendsto u atTop (𝓝 (∑' b, p b * (1 - (1 - ℓ) ^ (s b).card))) := by
    rw [show u = fun n => ∑' b, p b *
      (1 - if h b ≤ n then ((s b).map fun d => 1 - u (n - d)).prod else 0) from
      funext H.recursion]
    refine tendsto_tsum_of_dominated_convergence H.hasSum_prob.summable (fun b => ?_)
      (Eventually.of_forall fun n b => ?_)
    · have h2 : Tendsto (fun n => ((s b).map fun d => 1 - u (n - d)).prod) atTop
          (𝓝 ((s b).map fun _ => 1 - ℓ).prod) :=
        tendsto_multiset_prod _ fun d _ =>
          (hℓ.comp (tendsto_sub_atTop_nat d)).const_sub 1
      rw [Multiset.map_const', Multiset.prod_replicate] at h2
      refine ((h2.const_sub 1).const_mul (p b)).congr' ?_
      filter_upwards [eventually_ge_atTop (h b)] with n hn
      rw [if_pos hn]
    · have := H.factor_mem n b
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (H.nonneg_prob b) (by linarith [this.2]))]
      exact mul_le_of_le_one_right (H.nonneg_prob b) (by linarith [this.1])
  have hfix := tendsto_nhds_unique hℓ hrec
  suffices ℓ = 0 by rwa [this] at hℓ
  by_contra hne
  have hpos : 0 < ℓ := lt_of_le_of_ne h0 (Ne.symm hne)
  -- the second-order defect of the generating function
  have hdef : ∀ N : ℕ, 0 ≤ N * ℓ - 1 + (1 - ℓ) ^ N ∧
      (2 ≤ N → ℓ ^ 2 ≤ N * ℓ - 1 + (1 - ℓ) ^ N) := by
    intro N
    have hB : ∀ N : ℕ, 0 ≤ N * ℓ - 1 + (1 - ℓ) ^ N := fun N => by
      have := one_add_mul_le_pow (a := -ℓ) (by linarith) N
      rw [← sub_eq_add_neg] at this
      linarith
    refine ⟨hB N, fun hN => ?_⟩
    induction N, hN using Nat.le_induction with
    | base => push_cast; nlinarith
    | succ N hN ih =>
      have : (1 - ℓ) ^ N ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      rw [pow_succ (1 - ℓ) N]
      push_cast
      nlinarith
  have hs1 : Summable fun b => p b * (1 - (1 - ℓ) ^ (s b).card) :=
    H.summable_mul_one_sub fun b =>
      ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
  have hs2 := H.hasSum_card.mul_right ℓ
  rw [one_mul] at hs2
  have hzero : HasSum (fun b => p b * ((s b).card * ℓ - 1 + (1 - ℓ) ^ (s b).card)) 0 := by
    have h3 := hs2.sub hs1.hasSum
    rw [← hfix, sub_self] at h3
    exact h3.congr_fun fun b => by ring
  have hall := (hasSum_zero_iff_of_nonneg
    fun b => mul_nonneg (H.nonneg_prob b) (hdef _).1).1 hzero
  refine hvr (H.hasSum_factorial.unique ?_)
  convert hasSum_zero (α := ℝ) (β := ι) using 2 with b
  have hb := congrFun hall b
  simp only [Pi.zero_apply] at hb
  rcases mul_eq_zero.1 hb with hb | hb
  · rw [hb, zero_mul]
  · have : ¬ 2 ≤ (s b).card := fun h2 => by
      have := (hdef _).2 h2
      nlinarith [pow_pos hpos 2]
    obtain h2 | h2 : (s b).card = 0 ∨ (s b).card = 1 := by omega
    all_goals rw [h2]; simp

/-- **The lower bound of the scaled survival**, without a condition on the tails: in a delayed
survival recursion `u`, `n · u n` eventually exceeds every `a ≥ 0` with `a · vr / 2` below the mean
total of the delays cut off at some `J`. -/
theorem eventually_lt_mul (H : IsDelayedSurvival p h s vr u) {a : ℝ} (ha : 0 ≤ a) (J : ℕ)
    (hJ : a * vr / 2 < ∑' b, p b * (((s b).map (min · J)).sum : ℝ)) :
    ∀ᶠ n : ℕ in atTop, a < n * u n := by
  obtain ⟨c, hac, hcJ⟩ : ∃ c, a < c ∧
      c * vr / 2 < ∑' b, p b * (((s b).map (min · J)).sum : ℝ) := by
    have : Tendsto (fun c : ℝ => c * vr / 2) (𝓝[>] a) (𝓝 (a * vr / 2)) :=
      (Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds
    obtain ⟨c, h1, h2⟩ := ((this.eventually (gt_mem_nhds hJ)).and self_mem_nhdsWithin).exists
    exact ⟨c, h2, h1⟩
  have hc : 0 < c := ha.trans_lt hac
  obtain ⟨L, hL⟩ := H.exists_cappedInv_le hc J hcJ
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * cappedInv c ((n : ℝ) + L)) atTop (𝓝 c) := by
    have := (tendsto_mul_cappedInv hc (-(L : ℝ))).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  filter_upwards [hlim.eventually (lt_mem_nhds hac)] with n hn
  exact hn.trans_le (mul_le_mul_of_nonneg_left (hL n) (Nat.cast_nonneg n))

/-- **The scaled survival with a height tail of order `n^{-2}`**: in a delayed survival recursion
`u` with a mean total delay `mdl`, `vr ≠ 0`, `n² · P(h ≥ n) → htc` and an expected number of delays
at least `n` that is `o(n^{-2})`, `n · u n → (mdl + √(mdl² + 2 · htc · vr)) / vr`. -/
theorem tendsto_mul_of_height (H : IsDelayedSurvival p h s vr u) (hvr : vr ≠ 0)
    {mdl htc : ℝ} (hmdl : HasSum (fun b => p b * (s b).sum) mdl)
    (hheight : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ∑' b, p b * if n ≤ h b then 1 else 0) atTop
      (𝓝 htc))
    (htail : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ∑' b, p b * (s b).countP (n ≤ ·)) atTop
      (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop
      (𝓝 ((mdl + √(mdl ^ 2 + 2 * htc * vr)) / vr)) := by
  have hcardpos : ∀ k : ℕ, 0 ≤ (k : ℝ) * (k - 1) := fun k => by
    cases k with
    | zero => simp
    | succ k => push_cast; ring_nf; positivity
  have hvr0 : 0 < vr := lt_of_le_of_ne (H.hasSum_factorial.nonneg fun b =>
    mul_nonneg (H.nonneg_prob b) (hcardpos _)) hvr.symm
  have hmdl0 : 0 ≤ mdl := hmdl.nonneg fun b => mul_nonneg (H.nonneg_prob b) (Nat.cast_nonneg _)
  have hhtc : 0 ≤ htc := ge_of_tendsto' hheight fun n => mul_nonneg (sq_nonneg _)
    (tsum_nonneg fun b => mul_nonneg (H.nonneg_prob b) (by split_ifs <;> norm_num))
  have hin : 0 ≤ mdl ^ 2 + 2 * htc * vr := by positivity
  set S := √(mdl ^ 2 + 2 * htc * vr) with hS
  have hS2 : S ^ 2 = mdl ^ 2 + 2 * htc * vr := Real.sq_sqrt hin
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSm : mdl ≤ S := Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hhtc hvr0.le])
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases lt_or_ge a 0 with h0 | h0
    · exact Eventually.of_forall fun n =>
        h0.trans_le (mul_nonneg (Nat.cast_nonneg n) (H.nonneg n))
    · obtain ⟨c, hc1, hc2⟩ := exists_between ha
      have hc : 0 < c := h0.trans_lt hc1
      rw [lt_div_iff₀ hvr0] at hc2
      have hcv : 0 < c * vr := mul_pos hc hvr0
      have h1 : (c * vr - mdl) ^ 2 < S ^ 2 := sq_lt_sq' (by linarith) (by linarith)
      have h2 : c ^ 2 * vr / 2 < c * mdl + htc := by
        rw [hS2] at h1
        have : vr * (c ^ 2 * vr / 2) < vr * (c * mdl + htc) := by nlinarith
        exact lt_of_mul_lt_mul_left this hvr0.le
      obtain ⟨L, hL⟩ := H.exists_cappedInv_le_of_height hmdl hheight htail hc h2
      have hlim : Tendsto (fun n : ℕ => (n : ℝ) * cappedInv c ((n : ℝ) + L)) atTop (𝓝 c) := by
        have := (tendsto_mul_cappedInv hc (-(L : ℝ))).comp tendsto_natCast_atTop_atTop
        simpa [Function.comp_def] using this
      filter_upwards [hlim.eventually (lt_mem_nhds hc1)] with n hn
      exact hn.trans_le (mul_le_mul_of_nonneg_left (hL n) (Nat.cast_nonneg n))
  · obtain ⟨c, hc1, hc2⟩ := exists_between ha
    have hc : 0 < c := lt_of_le_of_lt (by positivity) hc1
    rw [div_lt_iff₀ hvr0] at hc1
    have h1 : S ^ 2 < (c * vr - mdl) ^ 2 := pow_lt_pow_left₀ (by linarith) hS0 two_ne_zero
    have h2 : c * mdl + htc < c ^ 2 * vr / 2 := by
      rw [hS2] at h1
      have : vr * (c * mdl + htc) < vr * (c ^ 2 * vr / 2) := by nlinarith
      exact lt_of_mul_lt_mul_left this hvr0.le
    obtain ⟨A, hA⟩ := H.exists_le_cappedInv (H.tendsto_zero hvr) hmdl hheight htail hc h2
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) * cappedInv c ((n : ℝ) - A)) atTop (𝓝 c) :=
      (tendsto_mul_cappedInv hc (A : ℝ)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually (gt_mem_nhds hc2)] with n hn
    exact (mul_le_mul_of_nonneg_left (hA n) (Nat.cast_nonneg n)).trans_lt hn

/-- **The scaled survival**: in a delayed survival recursion `u` with a mean total delay `mdl`,
`vr ≠ 0`, and tails of the block heights and of the delays that are `o(n^{-2})`,
`n · u n → 2 · mdl / vr`. -/
theorem tendsto_mul (H : IsDelayedSurvival p h s vr u) (hvr : vr ≠ 0)
    {mdl : ℝ} (hmdl : HasSum (fun b => p b * (s b).sum) mdl)
    (hheight : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ∑' b, p b * if n ≤ h b then 1 else 0) atTop
      (𝓝 0))
    (htail : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ∑' b, p b * (s b).countP (n ≤ ·)) atTop
      (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop (𝓝 (2 * mdl / vr)) := by
  have hmdl0 : 0 ≤ mdl := hmdl.nonneg fun b => mul_nonneg (H.nonneg_prob b) (Nat.cast_nonneg _)
  have := H.tendsto_mul_of_height hvr hmdl hheight htail
  rwa [mul_zero, zero_mul, add_zero, Real.sqrt_sq hmdl0, ← two_mul] at this

/-- **The height tail against the survival**: in a delayed survival recursion `u`, a block of height
above `n` is paid for by the survival at `n` to second order,
`P(h > n) ≤ u n · E[number of delays; h > n] + vr / 2 · (u n)²`. -/
theorem tsum_height_le (H : IsDelayedSurvival p h s vr u) (n : ℕ) :
    ∑' b, p b * (if n < h b then 1 else 0) ≤
      u n * ∑' b, p b * (if n < h b then ((s b).card : ℝ) else 0) + vr / 2 * u n ^ 2 := by
  have hcardpos : ∀ k : ℕ, 0 ≤ (k : ℝ) * (k - 1) := fun k => by
    cases k with
    | zero => simp
    | succ k => push_cast; ring_nf; positivity
  have hs1 : Summable fun b => p b * (if n < h b then (1 : ℝ) else 0) :=
    Summable.of_nonneg_of_le
      (fun b => mul_nonneg (H.nonneg_prob b) (by split_ifs <;> norm_num))
      (fun b => mul_le_of_le_one_right (H.nonneg_prob b) (by split_ifs <;> norm_num))
      H.hasSum_prob.summable
  have hs2 : Summable fun b => p b * (if n < h b then ((s b).card : ℝ) else 0) :=
    Summable.of_nonneg_of_le
      (fun b => mul_nonneg (H.nonneg_prob b) (by split_ifs <;> positivity))
      (fun b => mul_le_mul_of_nonneg_left (by split_ifs; exacts [le_rfl, Nat.cast_nonneg _])
        (H.nonneg_prob b)) H.hasSum_card.summable
  have hs3 := H.summable_mul_one_sub (H.factor_mem n)
  have hs4 := H.hasSum_card.mul_right (u n)
  have hs5 := H.hasSum_factorial.mul_right (u n ^ 2 / 2)
  rw [one_mul] at hs4
  have key : ∑' b, p b * (if n < h b then (1 : ℝ) else 0) + u n ≤
      ((∑' b, p b * (if n < h b then ((s b).card : ℝ) else 0)) * u n + vr * (u n ^ 2 / 2)) +
        ∑' b, p b * (1 - if h b ≤ n then ((s b).map fun d => 1 - u (n - d)).prod else 0) := by
    refine hasSum_le (fun b => ?_) (hs1.hasSum.add hs4)
      (((hs2.hasSum.mul_right (u n)).add hs5).add hs3.hasSum)
    have hb := H.nonneg_prob b
    have hu := H.nonneg n
    by_cases hbn : h b ≤ n
    · rw [if_neg (not_lt.2 hbn), if_neg (not_lt.2 hbn), if_pos hbn]
      have := mul_le_mul_of_nonneg_left (le_one_sub_prod (s b) hu
        (f := fun d => u (n - d)) fun d _ => ⟨H.antitone (Nat.sub_le n d), H.le_one _⟩) hb
      nlinarith
    · rw [if_pos (not_le.1 hbn), if_pos (not_le.1 hbn), if_neg hbn]
      have := mul_nonneg hb (mul_nonneg (hcardpos (s b).card) (sq_nonneg (u n)))
      nlinarith
  rw [← H.recursion n] at key
  linarith

/-- **A heavy height tail lifts the survival above the order `n^{-1}`**: where the blocks of height
above `n` have at most `K` delays each in the mean, `vr ≠ 0` and `n² · P(h > n) → ∞`, in a delayed
survival recursion `u`, `n · u n → ∞`. -/
theorem tendsto_mul_atTop (H : IsDelayedSurvival p h s vr u) (hvr : vr ≠ 0) (K : ℝ)
    (hK : ∀ n, ∑' b, p b * (if n < h b then ((s b).card : ℝ) else 0) ≤
      K * ∑' b, p b * (if n < h b then 1 else 0))
    (hheight : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ∑' b, p b * if n < h b then 1 else 0) atTop
      atTop) :
    Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop atTop := by
  have hu := (H.tendsto_zero hvr).mul_const K
  rw [zero_mul] at hu
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) * u n) ^ 2 * vr) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hheight
    filter_upwards [hu.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
    set P := ∑' b, p b * (if n < h b then (1 : ℝ) else 0) with hP
    have hP0 : 0 ≤ P := tsum_nonneg fun b =>
      mul_nonneg (H.nonneg_prob b) (by split_ifs <;> norm_num)
    have h2 := H.tsum_height_le n
    have h3 := mul_le_mul_of_nonneg_left (hK n) (H.nonneg n)
    rw [← hP] at h2 h3
    have h4 : P ≤ vr * u n ^ 2 := by nlinarith
    calc (n : ℝ) ^ 2 * P ≤ (n : ℝ) ^ 2 * (vr * u n ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = _ := by ring
  have hvr0 : 0 < vr := by
    by_contra hneg
    obtain ⟨n, hn⟩ := (h1.eventually (eventually_gt_atTop 0)).exists
    nlinarith [sq_nonneg ((n : ℝ) * u n)]
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [h1.eventually (eventually_ge_atTop (a ^ 2 * vr))] with n hn
  exact le_of_abs_le (abs_le_of_sq_le_sq (le_of_mul_le_mul_right hn hvr0)
    (mul_nonneg (Nat.cast_nonneg n) (H.nonneg n)))

end IsDelayedSurvival

end DelayedSurvival

end
