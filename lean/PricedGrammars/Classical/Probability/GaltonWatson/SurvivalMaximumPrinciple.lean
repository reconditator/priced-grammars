/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.GaltonWatson.KilledBranchingWalk

/-!
# A maximum principle for survival probabilities of branching processes with types

A particle of type `a ∈ V` picks an offspring type `p` from a finite list with probability
`w a p > 0` and has `c a p i` children of type `child a i`. A function `x : V → [0, 1]` with
`x(a) ≤ Σ_p w_p (1 - Π_i (1 - x(child a i))^{c_p(i)})` on a set `A` of types, zero at the children
outside `A`, is compared with a positive function `W` on `A` with finite sublevel sets that is
superharmonic for the mean numbers of children in `A`. The quotient `x / W` attains its largest
value; there every inequality on the way is an equality, and the equality in
`1 - Π (1 - x)^c ≤ Σ c x` leaves one child that counts.

## Main results

* `Finset.sum_eq_zero_or_exists_of_one_sub_prod_eq_sum` — equality in
  `1 - Π_j (1 - y_j)^{k_j} ≤ Σ_j k_j y_j`, `0 ≤ y_j ≤ 1`: all terms vanish, or one term with
  `k_i = 1` is left.
* `GaltonWatson.eq_zero_or_exists_closed_of_superharmonic` — the maximum principle: `x` vanishes on
  `A`, or there is a nonempty subset of `A` on which `x` is constant and positive, such that every
  offspring type of a type in it has exactly one child where `x` does not vanish, and that child is
  in the subset.

## Modeling decisions

* Children are listed by labels `i` with a map `child` from a type and a label to a type, so that
  one statement serves a walk (labels are displacements) and its projection to finitely many types.
* The function `x` is any subsolution with values in `[0, 1]`; that it is a survival probability is
  not assumed.

## Scope

* The second alternative of `GaltonWatson.eq_zero_or_exists_closed_of_superharmonic` is not excluded
  here: it is what happens along a line that never branches and never ends (not proved here).

## Tags

branching process, survival probability, maximum principle, superharmonic function
-/

@[expose] public section

open Finset

/-- **Equality in the union bound**: for `0 ≤ y_j ≤ 1` and nonzero natural exponents `k_j`, if
`1 - Π_j (1 - y_j)^{k_j} = Σ_j k_j y_j` then every term `k_j y_j` is zero, or one index `i` has
`k_i = 1`, `y_i > 0`, and the other terms are zero. -/
theorem Finset.sum_eq_zero_or_exists_of_one_sub_prod_eq_sum {κ : Type*} (s : Finset κ)
    (y : κ → ℝ) (k : κ → ℕ) (hk : ∀ j ∈ s, k j ≠ 0) (hy : ∀ j ∈ s, 0 ≤ y j ∧ y j ≤ 1)
    (h : ∑ j ∈ s, (k j : ℝ) * y j ≤ 1 - ∏ j ∈ s, (1 - y j) ^ k j) :
    (∀ j ∈ s, y j = 0) ∨
      ∃ i ∈ s, k i = 1 ∧ 0 < y i ∧ ∀ j ∈ s, j ≠ i → y j = 0 := by
  classical
  by_cases h0 : ∀ j ∈ s, y j = 0
  · exact Or.inl h0
  push Not at h0
  obtain ⟨i, hi, hyi⟩ := h0
  have hyi0 : 0 < y i := lt_of_le_of_ne (hy i hi).1 (Ne.symm hyi)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hk i hi)
  -- one factor taken out, the others bounded below by the union bound
  have h1 := Finset.one_sub_sum_le_prod_one_sub_pow s y (Function.update k i m) hy
  have hup : ∀ j ∈ s.erase i, Function.update k i m j = k j := fun j hj =>
    Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  have h2 : ∀ g : κ → ℝ, ∑ j ∈ s, (k j : ℝ) * g j =
      g i + ∑ j ∈ s, ((Function.update k i m j : ℕ) : ℝ) * g j := fun g => by
    have e : ∑ j ∈ s.erase i, ((Function.update k i m j : ℕ) : ℝ) * g j =
        ∑ j ∈ s.erase i, (k j : ℝ) * g j :=
      Finset.sum_congr rfl fun j hj => by rw [hup j hj]
    rw [← Finset.add_sum_erase s _ hi, ← Finset.add_sum_erase s
      (fun j => ((Function.update k i m j : ℕ) : ℝ) * g j) hi, e, Function.update_self, hm]
    push_cast; ring
  have h3 : ∏ j ∈ s, (1 - y j) ^ k j =
      (1 - y i) * ∏ j ∈ s, (1 - y j) ^ Function.update k i m j := by
    have e : ∏ j ∈ s.erase i, (1 - y j) ^ Function.update k i m j =
        ∏ j ∈ s.erase i, (1 - y j) ^ k j :=
      Finset.prod_congr rfl fun j hj => by rw [hup j hj]
    rw [← Finset.mul_prod_erase s _ hi, ← Finset.mul_prod_erase s
      (fun j => (1 - y j) ^ Function.update k i m j) hi, e, Function.update_self, hm, pow_succ]
    ring
  have hfac : ∀ j ∈ s, 0 ≤ (1 - y j) ^ Function.update k i m j ∧
      (1 - y j) ^ Function.update k i m j ≤ 1 := fun j hj =>
    ⟨pow_nonneg (by linarith [(hy j hj).2]) _,
      pow_le_one₀ (by linarith [(hy j hj).2]) (by linarith [(hy j hj).1])⟩
  set P := ∏ j ∈ s, (1 - y j) ^ Function.update k i m j with hP
  have hP1 : P ≤ 1 := Finset.prod_le_one (fun j hj => (hfac j hj).1) fun j hj => (hfac j hj).2
  rw [h2, h3] at h
  have hS : 0 ≤ ∑ j ∈ s, ((Function.update k i m j : ℕ) : ℝ) * y j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg _) (hy j hj).1
  have hP2 : 1 ≤ P := by nlinarith
  have hS0 : ∑ j ∈ s, ((Function.update k i m j : ℕ) : ℝ) * y j = 0 := by nlinarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
    mul_nonneg (Nat.cast_nonneg _) (hy j hj).1] at hS0
  refine Or.inr ⟨i, hi, ?_, hyi0, fun j hj hji => ?_⟩
  · have := hS0 i hi
    rw [Function.update_self] at this
    have : (m : ℝ) = 0 := (mul_eq_zero.1 this).resolve_right hyi
    have : m = 0 := by exact_mod_cast this
    omega
  · have := hS0 j hj
    rw [Function.update_of_ne hji] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (hk j hj))

namespace GaltonWatson

variable {V ι : Type*} {P : V → Type*} [∀ a, Fintype (P a)]

open scoped Classical in
/-- **The maximum principle for survival probabilities**: `x : V → [0, 1]` with
`x(a) ≤ Σ_p w_p (1 - Π_i (1 - x(child a i))^{c_p(i)})` on `A`, zero at the children outside `A`;
`W > 0` on `A` with finite sublevel sets and `Σ_p w_p Σ_{child a i ∈ A} c_p(i) W(child a i) ≤ W(a)`
on `A`. Then `x` vanishes on `A`, or there are a nonempty `N ⊆ A` and `m > 0` with `x = m` on `N`
such that every offspring type of a type in `N` has one child in `N`, listed once, and `x = 0` at
its other children. Here the weights `w a p` are positive and sum to one at every type `a`. -/
theorem eq_zero_or_exists_closed_of_superharmonic {w : ∀ a, P a → ℝ} {c : ∀ a, P a → ι →₀ ℕ}
    {child : V → ι → V} {x W : V → ℝ} {A : Set V} (hw0 : ∀ a p, 0 < w a p)
    (hw1 : ∀ a, ∑ p, w a p = 1) (hx01 : ∀ a, 0 ≤ x a ∧ x a ≤ 1) (hW0 : ∀ a ∈ A, 0 < W a)
    (hfin : ∀ r : ℝ, {a | a ∈ A ∧ W a ≤ r}.Finite)
    (hout : ∀ a ∈ A, ∀ p, ∀ i, c a p i ≠ 0 → child a i ∉ A → x (child a i) = 0)
    (hx : ∀ a ∈ A, x a ≤
      ∑ p, w a p * (1 - ∏ i ∈ (c a p).support, (1 - x (child a i)) ^ c a p i))
    (hW : ∀ a ∈ A, ∑ p, w a p * ∑ i ∈ (c a p).support,
      (c a p i : ℝ) * (if child a i ∈ A then W (child a i) else 0) ≤ W a) :
    (∀ a ∈ A, x a = 0) ∨ ∃ N : Set V, N ⊆ A ∧ N.Nonempty ∧ ∃ m : ℝ, 0 < m ∧
      ∀ a ∈ N, x a = m ∧ ∀ p, ∃ i, c a p i = 1 ∧ child a i ∈ N ∧
        ∀ j, c a p j ≠ 0 → j ≠ i → x (child a j) = 0 := by
  by_cases h0 : ∀ a ∈ A, x a = 0
  · exact Or.inl h0
  right
  push Not at h0
  obtain ⟨a₀, ha₀, hxa₀⟩ := h0
  have hx₀ : 0 < x a₀ := lt_of_le_of_ne (hx01 a₀).1 (Ne.symm hxa₀)
  -- the largest quotient
  obtain ⟨b, ⟨hbA, -⟩, hbmax⟩ := Set.exists_max_image _ (fun a => x a / W a)
    (hfin (W a₀ / x a₀)) ⟨a₀, ha₀, (le_div_iff₀ hx₀).2
      (mul_le_of_le_one_right (hW0 a₀ ha₀).le (hx01 a₀).2)⟩
  set t := x b / W b with ht
  have ht₀ : x a₀ / W a₀ ≤ t := hbmax a₀ ⟨ha₀, (le_div_iff₀ hx₀).2
      (mul_le_of_le_one_right (hW0 a₀ ha₀).le (hx01 a₀).2)⟩
  have ht0 : 0 < t := (div_pos hx₀ (hW0 a₀ ha₀)).trans_le ht₀
  have hle : ∀ a ∈ A, x a ≤ t * W a := fun a ha => by
    rw [← div_le_iff₀ (hW0 a ha)]
    by_cases h : W a ≤ W a₀ / x a₀
    · exact hbmax a ⟨ha, h⟩
    · refine le_trans ?_ ht₀
      rw [div_le_div_iff₀ (hW0 a ha) (hW0 a₀ ha₀)]
      rw [not_le, div_lt_iff₀ hx₀] at h
      nlinarith [(hx01 a).1, (hx01 a).2, hW0 a₀ ha₀]
  -- equality on the way
  have heq : ∀ a ∈ A, x a = t * W a → ∀ p,
      (∑ i ∈ (c a p).support, (c a p i : ℝ) * x (child a i) ≤
        1 - ∏ i ∈ (c a p).support, (1 - x (child a i)) ^ c a p i) ∧
      ∀ i ∈ (c a p).support, child a i ∈ A → x (child a i) = t * W (child a i) := by
    intro a ha hxa
    have e1 : ∀ p, 1 - ∏ i ∈ (c a p).support, (1 - x (child a i)) ^ c a p i ≤
        ∑ i ∈ (c a p).support, (c a p i : ℝ) * x (child a i) := fun p => by
      have := Finset.one_sub_sum_le_prod_one_sub_pow (c a p).support (fun i => x (child a i))
        (c a p) fun i _ => hx01 _
      linarith
    have e2 : ∀ p, ∀ i ∈ (c a p).support, (c a p i : ℝ) * x (child a i) ≤
        (c a p i : ℝ) * (t * if child a i ∈ A then W (child a i) else 0) := fun p i hi => by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      split_ifs with h
      · exact hle _ h
      · rw [hout a ha p i (Finsupp.mem_support_iff.1 hi) h, mul_zero]
    have e3 : ∑ p, w a p * ∑ i ∈ (c a p).support,
        (c a p i : ℝ) * (t * if child a i ∈ A then W (child a i) else 0) ≤ x a := by
      rw [hxa]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hW a ha) ht0.le)
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring
    have e4 : ∀ p, w a p * (1 - ∏ i ∈ (c a p).support, (1 - x (child a i)) ^ c a p i) ≤
        w a p * ∑ i ∈ (c a p).support,
          (c a p i : ℝ) * (t * if child a i ∈ A then W (child a i) else 0) := fun p =>
      mul_le_mul_of_nonneg_left ((e1 p).trans (Finset.sum_le_sum (e2 p))) (hw0 a p).le
    have e5 := (Finset.sum_eq_sum_iff_of_le fun p _ => e4 p).1
      (le_antisymm (Finset.sum_le_sum fun p _ => e4 p) (e3.trans (hx a ha)))
    intro p
    have e6 := mul_left_cancel₀ (hw0 a p).ne' (e5 p (Finset.mem_univ p))
    refine ⟨(Finset.sum_le_sum (e2 p)).trans e6.ge, fun i hi hiA => ?_⟩
    have e7 := (Finset.sum_eq_sum_iff_of_le (e2 p)).1
      (le_antisymm (Finset.sum_le_sum (e2 p)) (e6.ge.trans (e1 p))) i hi
    have e8 := mul_left_cancel₀ (Nat.cast_ne_zero.2 (Finsupp.mem_support_iff.1 hi)) e7
    rwa [if_pos hiA] at e8
  -- the largest value of `x` where the quotient is largest
  have hbt : x b = t * W b := by rw [ht, div_mul_cancel₀ _ (hW0 b hbA).ne']
  have hBfin : {a | a ∈ A ∧ x a = t * W a}.Finite := (hfin (1 / t)).subset fun a ha =>
    ⟨ha.1, (le_div_iff₀ ht0).2 (by rw [mul_comm, ← ha.2]; exact (hx01 a).2)⟩
  obtain ⟨d, hd, hdmax⟩ := Set.exists_max_image _ x hBfin ⟨b, hbA, hbt⟩
  have hd0 : 0 < x d := by rw [hd.2]; exact mul_pos ht0 (hW0 d hd.1)
  refine ⟨{a | (a ∈ A ∧ x a = t * W a) ∧ x a = x d}, fun a ha => ha.1.1, ⟨d, hd, rfl⟩, x d, hd0,
    ?_⟩
  rintro a ⟨⟨haA, hat⟩, hxa⟩
  refine ⟨hxa, ?_⟩
  have h1 := heq a haA hat
  have h2 : ∀ p, (∀ i ∈ (c a p).support, x (child a i) = 0) ∨
      ∃ i ∈ (c a p).support, c a p i = 1 ∧ 0 < x (child a i) ∧
        ∀ j ∈ (c a p).support, j ≠ i → x (child a j) = 0 := fun p =>
    Finset.sum_eq_zero_or_exists_of_one_sub_prod_eq_sum _ _ _
      (fun i hi => Finsupp.mem_support_iff.1 hi) (fun i _ => hx01 _) (h1 p).1
  have hmem : ∀ p, ∀ i ∈ (c a p).support, 0 < x (child a i) →
      child a i ∈ A ∧ x (child a i) = t * W (child a i) := fun p i hi hxi => by
    have hiA : child a i ∈ A := by
      by_contra h
      exact hxi.ne' (hout a haA p i (Finsupp.mem_support_iff.1 hi) h)
    exact ⟨hiA, (h1 p).2 i hi hiA⟩
  have h3 : ∀ p, 1 - ∏ i ∈ (c a p).support, (1 - x (child a i)) ^ c a p i ≤ x d := fun p => by
    rcases h2 p with h | ⟨i, hi, hci, hxi, hj⟩
    · rw [Finset.prod_eq_one fun i hi => by rw [h i hi, sub_zero, one_pow], sub_self]
      exact hd0.le
    · rw [Finset.prod_eq_single_of_mem i hi fun j hj' hji => by
        rw [hj j hj' hji, sub_zero, one_pow], hci, pow_one, sub_sub_cancel]
      exact hdmax _ (hmem p i hi hxi)
  have h4 : ∑ p, w a p * (1 - ∏ i ∈ (c a p).support, (1 - x (child a i)) ^ c a p i) =
      ∑ p, w a p * x d :=
    le_antisymm (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h3 p) (hw0 a p).le)
      (by rw [← Finset.sum_mul, hw1, one_mul, ← hxa]; exact hx a haA)
  have h5 := (Finset.sum_eq_sum_iff_of_le fun p _ =>
    mul_le_mul_of_nonneg_left (h3 p) (hw0 a p).le).1 h4
  intro p
  have h6 := mul_left_cancel₀ (hw0 a p).ne' (h5 p (Finset.mem_univ p))
  rcases h2 p with h | ⟨i, hi, hci, hxi, hj⟩
  · rw [Finset.prod_eq_one fun i hi => by rw [h i hi, sub_zero, one_pow], sub_self] at h6
    exact absurd h6 hd0.ne
  · rw [Finset.prod_eq_single_of_mem i hi fun j hj' hji => by
      rw [hj j hj' hji, sub_zero, one_pow], hci, pow_one, sub_sub_cancel] at h6
    exact ⟨i, hci, ⟨hmem p i hi hxi, h6⟩, fun j hcj hji =>
      hj j (Finsupp.mem_support_iff.2 hcj) hji⟩

end GaltonWatson
