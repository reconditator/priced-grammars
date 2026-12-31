/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.OneCounterDriftSurvival
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Star.Real

/-!
# Upper bounds of the unfinished mass at a branching one-counter law

On a one-counter pattern with one rule per level an interior production of two or more references
lowers the probability that some reference is marked below the mean number of marks, by at least the
square of the smallest mark. This second-order term gives upper bounds `1/u(n)` of the unfinished
mass, from functions `u` that are nearly linear over the references of a level.

## Main results

* `KilledStripWalk.someChild_le_sub_sq` — two or more children: the probability of a marked child is
  at most the mean number of marks less the square of the smallest mark.
* `OneCounterPattern.unfinishedAbove_le_inv` — the bound `1/u(n)` of the unfinished mass.
* `OneCounterPattern.step_bounds` — the two numerical conditions of that bound, for functions `u` of
  a small scale at high levels.

## Modeling decisions

* The function `u` may fall to one or below at high levels; the bound says nothing there.
* One production of two or more references is used, with a lower bound of its probability.

## Scope

* One rule per level. No function `u` is constructed here.

## Tags

one-counter pattern, finishing, survival probability, branching, supersolution
-/

@[expose] public section

noncomputable section

open Filter Topology KilledStripWalk

/-- Factors `1 − x` with `0 ≤ m ≤ x ≤ 1`, two or more of them: the product is at least one minus the
sum of the `x` plus `m²`. -/
theorem Multiset.one_sub_sum_add_sq_le_prod {m : ℝ} (hm : 0 ≤ m) (M : Multiset ℝ)
    (h : ∀ x ∈ M, m ≤ x ∧ x ≤ 1) (h2 : 2 ≤ M.card) :
    1 - M.sum + m ^ 2 ≤ (M.map fun x => 1 - x).prod := by
  induction M using Multiset.induction_on with
  | empty => simp at h2
  | cons a M ih =>
    have ha := h a (Multiset.mem_cons_self a M)
    have hM : ∀ x ∈ M, m ≤ x ∧ x ≤ 1 := fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [Multiset.card_cons] at h2
    rcases (show 1 ≤ M.card by omega).eq_or_lt with h1 | h1
    · obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 h1.symm
      have hb := hM b (Multiset.mem_singleton_self b)
      simp only [Multiset.sum_singleton, Multiset.map_singleton, Multiset.prod_singleton]
      nlinarith [mul_le_mul ha.1 hb.1 hm (hm.trans ha.1)]
    · have h3 := ih hM h1
      have h4 : m ^ 2 ≤ M.sum := by
        have h5 : M.card • m ≤ M.sum := Multiset.card_nsmul_le_sum fun x hx => (hM x hx).1
        have h6 : (2 : ℝ) ≤ M.card := by exact_mod_cast h1
        rw [nsmul_eq_mul] at h5
        nlinarith [ha.1.trans ha.2]
      nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 ha.2),
        mul_nonneg (hm.trans ha.1) (sub_nonneg.2 h4)]

namespace KilledStripWalk

variable {Φ : Type*} {P : Φ → Type*} {c : ∀ φ, P φ → (ℤ × Φ) →₀ ℕ}

/-- **The second-order term of a branching type**: with two or more children, marks in `[0, 1]` and
at least `m ≥ 0` at the children, the probability of a marked child is at most the mean number of
marks less `m²`. -/
theorem someChild_le_sub_sq {x : ℤ × Φ → ℝ} (h1 : ∀ a, x a ≤ 1) (a : ℤ × Φ) (p : P a.2) {m : ℝ}
    (hm : 0 ≤ m) (h : ∀ y ∈ (c a.2 p).support, m ≤ x (a.1 + y.1, y.2))
    (h2 : 1 < (c a.2 p).degree) :
    someChild c x a p ≤
      (∑ y ∈ (c a.2 p).support, (c a.2 p y : ℝ) * x (a.1 + y.1, y.2)) - m ^ 2 := by
  classical
  let F : ℤ × Φ → ℝ := fun y => x (a.1 + y.1, y.2)
  have h3 := Multiset.one_sub_sum_add_sq_le_prod hm ((Finsupp.toMultiset (c a.2 p)).map F)
    (fun t ht => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ht
      exact ⟨h y (Finsupp.mem_toMultiset _ _ |>.1 hy), h1 _⟩)
    (by
      rw [Multiset.card_map, Finsupp.card_toMultiset]
      exact h2)
  rw [Multiset.map_map, Finset.prod_multiset_map_count, Finset.sum_multiset_map_count,
    Finsupp.toFinset_toMultiset] at h3
  simp only [Finsupp.count_toMultiset, nsmul_eq_mul, Function.comp_apply, F] at h3
  rw [someChild]
  linarith

/-- With marks in `[0, 1]`, at any children the probability of a marked child is at most the mean
number of marks. -/
theorem someChild_le_sum {x : ℤ × Φ → ℝ} (h0 : ∀ a, 0 ≤ x a) (h1 : ∀ a, x a ≤ 1) (a : ℤ × Φ)
    (p : P a.2) :
    someChild c x a p ≤ ∑ y ∈ (c a.2 p).support, (c a.2 p y : ℝ) * x (a.1 + y.1, y.2) := by
  rcases le_or_gt (c a.2 p).degree 1 with h | h
  · exact (someChild_eq_of_degree_le_one x a p h).le
  · simpa using someChild_le_sub_sq h1 a p le_rfl (fun y _ => h0 _) h

end KilledStripWalk

namespace PricedGrammars

universe u

namespace OneCounterPattern

open CountableSkeleton

variable {O : OneCounterPattern.{u} Unit} {Q : (oneCounter O).ProperLaw}

/-- **The bound `1/u` of the unfinished mass**: one rule per level, an interior production
`p₀` of two or more references, and a function `u` that is at most one from the level `L` on. At
every level `n ≥ N ≥ n_∂` with `u(n) > 1` let `u(n + j)` be within `e` of `u(n) + j u₁` at the
references, `|j| ≤ J`, with `J|u₁| + e ≤ u(n)/2`, and let
`(S₀ − 1) u(n) − S₁ u₁ + S₀ e + 2 S₀ (J|u₁| + e)²/u(n) < 4ρ/9`, `S₀` the mean number of references,
`S₁` the drift and `ρ` at most the probability of `p₀` at the level `n`. Then the unfinished
mass above `N` is at most `1/u(n)`. -/
theorem unfinishedAbove_le_inv {N : ℕ} (hN : O.nBd ≤ N) {p₀ : O.InteriorProduction ()}
    (hp₀ : 1 < (O.interiorMult () p₀).degree) {J : ℝ}
    (hJ : ∀ y ∈ O.interiorRefs (), |(y.1 : ℝ)| ≤ J) {u : ℤ → ℝ} {L : ℕ}
    (hL : ∀ n : ℕ, L ≤ n → u n ≤ 1)
    (h : ∀ n : ℕ, N ≤ n → 1 < u n → ∃ u₁ e ρ : ℝ, 0 ≤ e ∧ ρ ≤ O.levelProb Q n () p₀ ∧
      (∀ y ∈ O.interiorRefs (), |u (n + y.1) - (u n + y.1 * u₁)| ≤ e) ∧
      J * |u₁| + e ≤ u n / 2 ∧
      (O.refsOf (O.levelProb Q n) - 1) * u n - O.driftOf (O.levelProb Q n) * u₁ +
        O.refsOf (O.levelProb Q n) * e +
        2 * O.refsOf (O.levelProb Q n) * ((J * |u₁| + e) ^ 2 / u n) < 4 / 9 * ρ)
    (n : ℕ) (hn : 1 < u n) : O.unfinishedAbove Q N (n, ()) ≤ (u n)⁻¹ := by
  classical
  let g : ℤ × Unit → ℝ := fun a => if 1 < u a.1 then (u a.1)⁻¹ else 1
  have hg0 : ∀ a, 0 < g a := fun a => by
    simp only [g]
    split_ifs with ha
    · exact inv_pos.2 (zero_lt_one.trans ha)
    · exact one_pos
  have hg1 : ∀ a, g a ≤ 1 := fun a => by
    simp only [g]
    split_ifs with ha
    · exact inv_le_one_of_one_le₀ ha.le
    · exact le_rfl
  have hmain := unfinishedAbove_le_of_strict (Q := Q) hN hg0 hg1 (L := L)
    (fun n φ hnL => if_neg (not_lt.2 (hL n hnL))) ?_ n ()
  · rwa [show g ((n : ℤ), ()) = (u n)⁻¹ from if_pos hn] at hmain
  clear n hn
  intro n φ hNn _ hlt
  obtain ⟨⟩ := φ
  have hun : 1 < u n := by
    by_contra hcon
    rw [show g ((n : ℤ), ()) = 1 from if_neg hcon] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨u₁, e, ρ, he, hρ, hu, hhalf, hfin⟩ := h n hNn hun
  rw [show g ((n : ℤ), ()) = (u n)⁻¹ from if_pos hun]
  set U := u n with hU
  have hU0 : 0 < U := zero_lt_one.trans hun
  set K := J * |u₁| + e with hK
  have hmul : ∀ y ∈ O.interiorRefs (), |(y.1 : ℝ) * u₁| ≤ J * |u₁| := fun y hy => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hJ y hy) (abs_nonneg _)
  have hlo : ∀ y ∈ O.interiorRefs (), U / 2 ≤ u (n + y.1) ∧ u (n + y.1) ≤ 3 / 2 * U :=
    fun y hy => by
      have h1 := abs_le.1 (hu y hy)
      have h2 := abs_le.1 (hmul y hy)
      constructor <;> linarith
  -- the marks at the references, from above and from below
  have hup : ∀ y ∈ O.interiorRefs (), g (n + y.1, y.2) ≤
      U⁻¹ * (1 - y.1 * u₁ / U + e / U + 2 * (K / U) ^ 2) := fun y hy => by
    have h3 := hlo y hy
    have hpos : 0 < u (n + y.1) := (half_pos hU0).trans_le h3.1
    have h4 : g (n + y.1, y.2) ≤ (u (n + y.1))⁻¹ := by
      simp only [g]
      split_ifs with ha
      · exact le_rfl
      · exact (one_le_inv₀ hpos).2 (not_lt.1 ha)
    refine h4.trans ?_
    set t := (y.1 * u₁ - e) / U with ht
    have h1 := abs_le.1 (hu y hy)
    have h2 := abs_le.1 (hmul y hy)
    have ht1 : |t| ≤ K / U := by
      rw [ht, abs_div, abs_of_pos hU0]
      refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hU0.le <;> linarith
    have hKU : K / U ≤ 1 / 2 := by
      rw [div_le_iff₀ hU0]
      linarith
    have ht2 := abs_le.1 (ht1.trans hKU)
    have h5 : U * (1 + t) ≤ u (n + y.1) := by
      rw [ht, mul_add, mul_one, mul_div_cancel₀ _ hU0.ne']
      linarith
    have h6 : 0 < 1 + t := by linarith
    have h7 : (1 + t)⁻¹ ≤ 1 - t + 2 * t ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ h6]
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 + 2 * t by linarith)]
    have h8 : t ^ 2 ≤ (K / U) ^ 2 := sq_le_sq' (by linarith [abs_le.1 ht1]) (abs_le.1 ht1).2
    calc (u (n + y.1))⁻¹ ≤ (U * (1 + t))⁻¹ := inv_anti₀ (mul_pos hU0 h6) h5
      _ = U⁻¹ * (1 + t)⁻¹ := mul_inv _ _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (h7.trans ?_) (inv_pos.2 hU0).le
          have : t = y.1 * u₁ / U - e / U := by rw [ht]; ring
          linarith
  have hdown : ∀ y ∈ O.interiorRefs (), 2 / 3 * U⁻¹ ≤ g (n + y.1, y.2) := fun y hy => by
    have h3 := hlo y hy
    have hpos : 0 < u (n + y.1) := (half_pos hU0).trans_le h3.1
    simp only [g]
    split_ifs with ha
    · calc 2 / 3 * U⁻¹ = (3 / 2 * U)⁻¹ := by rw [mul_inv]; norm_num
        _ ≤ _ := inv_anti₀ hpos h3.2
    · have := inv_le_one_of_one_le₀ hun.le
      linarith
  -- the step
  have hT : ∑ p, O.levelProb Q n () p * someChild O.interiorMult g ((n : ℤ), ()) p ≤
      ∑ y ∈ O.interiorRefs (), O.refMean (O.levelProb Q n) () y * g (n + y.1, y.2) -
        O.levelProb Q n () p₀ * (2 / 3 * U⁻¹) ^ 2 := by
    rw [← sum_mul_sum_support_eq_refMean (O.levelProb Q n) () fun y => g (n + y.1, y.2),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
      ← Finset.add_sum_erase _ (fun p => O.levelProb Q n () p * ∑ y ∈ (O.interiorMult () p).support,
        (O.interiorMult () p y : ℝ) * g (n + y.1, y.2)) (Finset.mem_univ p₀)]
    have h9 : ∑ p ∈ Finset.univ.erase p₀, O.levelProb Q n () p *
        someChild O.interiorMult g ((n : ℤ), ()) p ≤ ∑ p ∈ Finset.univ.erase p₀,
          O.levelProb Q n () p * ∑ y ∈ (O.interiorMult () p).support,
            (O.interiorMult () p y : ℝ) * g (n + y.1, y.2) :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
        (someChild_le_sum (fun a => (hg0 a).le) hg1 ((n : ℤ), ()) p) (levelProb_nonneg _ _ _)
    have h10 := mul_le_mul_of_nonneg_left (someChild_le_sub_sq (c := O.interiorMult) hg1
      ((n : ℤ), ()) p₀ (m := 2 / 3 * U⁻¹) (by positivity) (fun y hy => hdown y
        (mem_interiorRefs.2 ⟨p₀, Finsupp.mem_support_iff.1 hy⟩)) hp₀)
      (levelProb_nonneg (Q := Q) n () p₀)
    rw [mul_sub] at h10
    simp only at h10 ⊢
    linarith
  have hS : ∑ y ∈ O.interiorRefs (), O.refMean (O.levelProb Q n) () y * g (n + y.1, y.2) ≤
      U⁻¹ * (O.refsOf (O.levelProb Q n) * (1 + e / U + 2 * (K / U) ^ 2) -
        O.driftOf (O.levelProb Q n) * u₁ / U) := by
    refine (Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hup y hy)
      (refMean_nonneg (levelProb_nonneg (Q := Q) n) () y)).trans (le_of_eq ?_)
    rw [refsOf_eq, driftOf_eq, Finset.sum_mul, Finset.sum_mul, Finset.sum_div,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine hT.trans_lt ((sub_le_sub_right hS _).trans_lt ?_)
  set S0 := O.refsOf (O.levelProb Q n)
  set S1 := O.driftOf (O.levelProb Q n)
  have h11 : U⁻¹ * (S0 * (1 + e / U + 2 * (K / U) ^ 2) - S1 * u₁ / U) -
      O.levelProb Q n () p₀ * (2 / 3 * U⁻¹) ^ 2 - U⁻¹ = U⁻¹ ^ 2 * (((S0 - 1) * U - S1 * u₁ +
        S0 * e + 2 * S0 * (K ^ 2 / U)) - 4 / 9 * O.levelProb Q n () p₀) := by
    field_simp
    ring
  have h12 : U⁻¹ ^ 2 * (((S0 - 1) * U - S1 * u₁ + S0 * e + 2 * S0 * (K ^ 2 / U)) -
      4 / 9 * O.levelProb Q n () p₀) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

/-- **The two conditions of the bound `1/u` at a small scale `κ` and high levels.** With `R ≥ 1` the
size of `u₁` and `e` in units of `κ` and `κ/n`, `κ n R ≤ 4 U` where `R ≥ 2`, and a first-order part
at most `κ (C − ητR)`, both conditions hold once `n ητ` and `1/κ` are large. Here `0 < κ ≤ 1`,
`e ≥ 0`, the value `U` of `u` is above one, the mean number of references `S0` is at most two, and
the bound `J` of the shifts and the constant `C` are nonnegative. -/
theorem step_bounds {n U u₁ e R C J ητ κ S0 I ρ : ℝ} (hJ : 0 ≤ J) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (hU : 1 < U) (hR : 1 ≤ R) (hu₁ : |u₁| ≤ κ * R) (he0 : 0 ≤ e)
    (he : e ≤ κ * (C * R / n)) (hRU : 2 ≤ R → κ * (n * R) ≤ 4 * U) (hS2 : S0 ≤ 2)
    (hI : I ≤ κ * (C - ητ * R)) (hn : 8 * (J + C) + 1 ≤ n)
    (hnτ : (2 * C + 16 * (J + C) ^ 2) / n ≤ ητ) (hκQ : 4 * κ * (J + C) ≤ 1)
    (hκρ : κ * (C + 16 * (J + C) ^ 2) < ρ) :
    J * |u₁| + e ≤ U / 2 ∧ I + S0 * e + 2 * S0 * ((J * |u₁| + e) ^ 2 / U) < ρ := by
  have hn0 : 0 < n := by linarith [add_nonneg hJ hC]
  have hn1 : 1 ≤ n := by linarith [add_nonneg hJ hC]
  have hU0 : 0 < U := zero_lt_one.trans hU
  set A := J + C with hA
  have hA0 : 0 ≤ A := add_nonneg hJ hC
  set K := J * |u₁| + e with hK
  have hK0 : 0 ≤ K := add_nonneg (mul_nonneg hJ (abs_nonneg _)) he0
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hKle : K ≤ κ * R * A := by
    have h1 : C * R / n ≤ C * R := div_le_self (mul_nonneg hC hR0.le) hn1
    have h2 := mul_le_mul_of_nonneg_left hu₁ hJ
    have h3 := mul_le_mul_of_nonneg_left h1 hκ.le
    rw [hK, hA]
    nlinarith
  have hsq : K ^ 2 / U ≤ 4 * κ * R * A ^ 2 / n + 4 * κ ^ 2 * A ^ 2 := by
    have h4 : K ^ 2 ≤ (κ * R * A) ^ 2 := pow_le_pow_left₀ hK0 hKle 2
    rcases le_or_gt 2 R with h2 | h2
    · have h5 := hRU h2
      have h6 : K ^ 2 / U ≤ 4 * κ * R * A ^ 2 / n := by
        rw [div_le_div_iff₀ hU0 hn0]
        calc K ^ 2 * n ≤ (κ * R * A) ^ 2 * n := by gcongr
          _ = κ * R * A ^ 2 * (κ * (n * R)) := by ring
          _ ≤ κ * R * A ^ 2 * (4 * U) := mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = _ := by ring
      exact h6.trans (le_add_of_nonneg_right (by positivity))
    · have h6 : K ^ 2 / U ≤ 4 * κ ^ 2 * A ^ 2 := by
        refine (div_le_self (sq_nonneg _) hU.le).trans (h4.trans ?_)
        have : R ^ 2 ≤ 4 := by nlinarith
        calc (κ * R * A) ^ 2 = R ^ 2 * (κ * A) ^ 2 := by ring
          _ ≤ 4 * (κ * A) ^ 2 := by gcongr
          _ = _ := by ring
      exact h6.trans (le_add_of_nonneg_left (by positivity))
  constructor
  · rcases le_or_gt 2 R with h2 | h2
    · have h5 := hRU h2
      have h7 : κ * R * (8 * A) ≤ κ * R * n := by gcongr; linarith
      nlinarith
    · have h7 : κ * R * A ≤ κ * 2 * A := by gcongr
      nlinarith
  · have h8 : S0 * e ≤ 2 * (κ * (C * R / n)) := mul_le_mul hS2 he he0 (by norm_num)
    have h9 : 2 * S0 * (K ^ 2 / U) ≤ 4 * (4 * κ * R * A ^ 2 / n + 4 * κ ^ 2 * A ^ 2) :=
      mul_le_mul (by linarith) hsq (by positivity) (by norm_num)
    have h10 : κ * R * ((2 * C + 16 * A ^ 2) / n) ≤ κ * R * ητ :=
      mul_le_mul_of_nonneg_left hnτ (by positivity)
    have h11 : κ ^ 2 * A ^ 2 ≤ κ * A ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith
    have h12 : κ * R * ((2 * C + 16 * A ^ 2) / n) =
        2 * (κ * (C * R / n)) + 4 * (4 * κ * R * A ^ 2 / n) := by ring
    nlinarith

end OneCounterPattern

end PricedGrammars

end
