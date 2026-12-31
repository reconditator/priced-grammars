/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import PricedGrammars.Classical.Probability.GaltonWatson.KilledStripWalk
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity.Finset -- shake: keep (tactic)
import PricedGrammars.Classical.Analysis.FinitePositiveLowerBound
import PricedGrammars.Classical.Analysis.SuperharmonicGeometricMean
import PricedGrammars.Classical.Convex.SubstochasticDriftAlternative
import PricedGrammars.Classical.Probability.GaltonWatson.KilledBranchingWalk

/-!
# The branching walk on a strip killed below zero: the criterion on a class of indices

For the branching walk of `KilledStripWalk` over a class `C` of indices that reach one another,
extinction forces the certificates from which it follows. If the walk dies over `C` and `C` has a
closed path of steps with positive total displacement, then the survival probabilities after `k`
generations, divided by their value at one position, converge along an ultrafilter to a positive
function, nondecreasing in the level and superharmonic for the children in `C`; its geometric means
give an exponential `z^n v(φ)` with `z ≥ 1`. If every offspring type over `C` has exactly one
child in `C`, extinction gives a function `n + f(φ)` that does not increase in mean, by the
alternative between such a function and an invariant distribution with positive drift.

## Main definitions

* `KilledStripWalk.HasUpCycle` — a closed path of steps at an index with positive total
  displacement.

## Main results

* `KilledStripWalk.exists_expMean_le_of_survivalLimit_eq_zero` — extinction over the class of an
  index with an up-cycle gives `z ≥ 1`, `v > 0` with
  `Σ_p w_p Σ_{ψ ∈ C} c_p(j, ψ) z^j v(ψ) ≤ v(φ)` on `C`.
* `KilledStripWalk.exists_levelMean_le_of_survivalLimit_eq_zero` — extinction over a class on which
  the walk is unary gives `f` with `Σ_p w_p Σ_{ψ ∈ C} c_p(j, ψ) (j + f(ψ)) ≤ f(φ)` on `C`.
* `KilledStripWalk.HasUpCycle.exists_survival_harnack` — over the class of an index with an
  up-cycle the probabilities of surviving `k` generations are positive at high levels and satisfy
  a Harnack inequality with constants free of `k`.
* `KilledStripWalk.exists_survivalLimit_pos_of_drift` — a positive drift on a closed part of a
  unary class gives a positive survival limit.
* `KilledStripWalk.forall_survivalLimit_eq_zero_iff_exists_expMean_le`,
  `KilledStripWalk.forall_survivalLimit_eq_zero_iff_exists_levelMean_le` — the two criteria on a
  class whose children outside the class die out.
* `KilledStripWalk.HasUpCycle.exists_harnack` — one constant compares the values at neighbouring
  positions over the class, uniformly over a family of functions.

## Modeling decisions

* The hypothesis on the children outside the class is about their survival limits, so that the
  criteria are applied class by class along the reach between indices.
* That no line survives with probability one is a hypothesis of the two criteria.

## Scope

* A class that has no up-cycle and is not unary is not treated.

## Tags

branching random walk, multitype, killed, strip, extinction criterion, superharmonic function
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

universe u

/-- A sum of natural numbers equal to one has one term equal to one and the others zero. -/
theorem Finset.exists_eq_one_of_sum_eq_one {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (h : ∑ i ∈ s, f i = 1) : ∃ i ∈ s, f i = 1 ∧ ∀ j ∈ s, j ≠ i → f j = 0 := by
  classical
  obtain ⟨i, hi, hfi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have h1 := Finset.add_sum_erase s f hi
  refine ⟨i, hi, by omega, fun j hj hji => ?_⟩
  exact Finset.sum_eq_zero_iff.1 (by omega : ∑ j ∈ s.erase i, f j = 0) j
    (Finset.mem_erase.2 ⟨hji, hj⟩)

namespace KilledStripWalk

variable {Φ : Type*} {P : Φ → Type*} [∀ φ, Fintype (P φ)]
  {w : ∀ φ, P φ → ℝ} {c : ∀ φ, P φ → (ℤ × Φ) →₀ ℕ}

variable (c) in
/-- An index **has an up-cycle** when some path of steps leads from it to itself with positive total
displacement. -/
def HasUpCycle (φ : Φ) : Prop := ∃ J : ℤ, 0 < J ∧ Relation.ReflTransGen (Step c) (0, φ) (J, φ)

omit [∀ φ, Fintype (P φ)] in
/-- With an up-cycle, the indices of the class are joined by paths of arbitrarily large
displacement. -/
theorem HasUpCycle.exists_path {φ₀ φ ψ : Φ} (h : HasUpCycle c φ₀) (hφ : φ ∈ indexClass c φ₀)
    (hψ : ψ ∈ indexClass c φ₀) (L : ℤ) :
    ∃ J, L ≤ J ∧ Relation.ReflTransGen (Step c) (0, φ) (J, ψ) := by
  obtain ⟨J, hJ, hcyc⟩ := h
  obtain ⟨J₁, h1⟩ := hφ.2
  obtain ⟨J₂, h2⟩ := hψ.1
  have hk : ∀ k : ℕ, Relation.ReflTransGen (Step c) (0, φ) (J₁ + k * J, φ₀) := fun k => by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      refine ih.trans ?_
      have h3 := reflTransGen_step_add hcyc (J₁ + k * J)
      simp only [zero_add] at h3
      rwa [show J + (J₁ + k * J) = J₁ + ((k + 1 : ℕ) : ℤ) * J by push_cast; ring] at h3
  have h5 := reflTransGen_step_add h2 (J₁ + (L - J₂ - J₁).toNat * J)
  simp only [zero_add] at h5
  refine ⟨J₂ + (J₁ + (L - J₂ - J₁).toNat * J), ?_, (hk _).trans h5⟩
  have h4 := Int.self_le_toNat (L - J₂ - J₁)
  nlinarith [Int.natCast_nonneg (L - J₂ - J₁).toNat]

omit [∀ φ, Fintype (P φ)] in
/-- **Comparison along paths, uniformly over a family of functions**: over the class of an index
with an up-cycle and every `κ > 0` there are `B > 0` and a level `D ≥ 0` such that every nonnegative
`g`, nondecreasing in the level, whose value at a level `≥ 0` is at least `κ` times its value at
each child in the class, has `g(n + 1, ψ) ≤ B g(n, φ)` at levels `n ≥ D`, for all `φ` and `ψ` of the
class. -/
theorem HasUpCycle.exists_harnack [Finite Φ] {φ₀ : Φ} (h : HasUpCycle c φ₀) {κ : ℝ} (hκ : 0 < κ) :
    ∃ B : ℝ, 0 < B ∧ ∃ D : ℤ, 0 ≤ D ∧ ∀ g : ℤ × Φ → ℝ, (∀ a, 0 ≤ g a) →
      (∀ n m : ℤ, n ≤ m → ∀ φ, g (n, φ) ≤ g (m, φ)) →
      (∀ n : ℤ, 0 ≤ n → ∀ φ ∈ indexClass c φ₀, ∀ (p : P φ) y, c φ p y ≠ 0 →
        y.2 ∈ indexClass c φ₀ → κ * g (n + y.1, y.2) ≤ g (n, φ)) →
      ∀ n, D ≤ n → ∀ φ ∈ indexClass c φ₀, ∀ ψ ∈ indexClass c φ₀,
        g (n + 1, ψ) ≤ B * g (n, φ) := by
  have : Fintype Φ := Fintype.ofFinite Φ
  set C := indexClass c φ₀ with hC
  have key : ∀ q : Φ × Φ, ∃ B : ℝ, 0 ≤ B ∧ ∃ D : ℤ, 0 ≤ D ∧ ∀ g : ℤ × Φ → ℝ, (∀ a, 0 ≤ g a) →
      (∀ n m : ℤ, n ≤ m → ∀ φ, g (n, φ) ≤ g (m, φ)) →
      (∀ n : ℤ, 0 ≤ n → ∀ φ ∈ C, ∀ (p : P φ) y, c φ p y ≠ 0 →
        y.2 ∈ C → κ * g (n + y.1, y.2) ≤ g (n, φ)) →
      ∀ n, D ≤ n → q.1 ∈ C → q.2 ∈ C → g (n + 1, q.2) ≤ B * g (n, q.1) := by
    rintro ⟨φ, ψ⟩
    by_cases hmem : φ ∈ C ∧ ψ ∈ C
    swap
    · exact ⟨0, le_rfl, 0, le_rfl, fun g _ _ _ n _ h1 h2 => absurd ⟨h1, h2⟩ hmem⟩
    obtain ⟨J, hJ, hpath⟩ := h.exists_path hmem.1 hmem.2 1
    obtain ⟨B, hB, D, hD, hg⟩ := indexClass_induction (M := fun J ξ => ∃ B : ℝ, 0 ≤ B ∧ ∃ D : ℤ,
      0 ≤ D ∧ ∀ g : ℤ × Φ → ℝ, (∀ n : ℤ, 0 ≤ n → ∀ φ ∈ C, ∀ (p : P φ) y, c φ p y ≠ 0 →
        y.2 ∈ C → κ * g (n + y.1, y.2) ≤ g (n, φ)) →
      ∀ n, D ≤ n → g (n + J, ξ) ≤ B * g (n, φ)) hmem.1
      ⟨1, zero_le_one, 0, le_rfl, fun g _ n _ => by simp⟩
      (fun J ξ hξ ⟨B, hB, D, hD, hg⟩ p y hy hyC => ⟨κ⁻¹ * B, by positivity, max D (-J),
        le_max_of_le_left hD, fun g hst n hn => by
          have h1 := hg g hst n ((le_max_left _ _).trans hn)
          have h2 := hst (n + J) (by have := (le_max_right D (-J)).trans hn; omega) ξ hξ p y hy hyC
          rw [mul_assoc, ← add_assoc]
          rw [← le_inv_mul_iff₀ hκ] at h2
          exact h2.trans (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hκ.le))⟩) hpath hmem.2
    exact ⟨B, hB, D, hD, fun g _ hmono hst n hn _ _ =>
      (hmono _ _ (by omega) _).trans (hg g hst n hn)⟩
  choose B hB D hD hg using key
  refine ⟨∑ q, B q + 1, by have := Finset.sum_nonneg fun q (_ : q ∈ univ) => hB q; linarith,
    ∑ q, D q, Finset.sum_nonneg fun q _ => hD q, fun g hg0 hmono hst n hn φ hφ ψ hψ => ?_⟩
  refine (hg (φ, ψ) g hg0 hmono hst n ((Finset.single_le_sum (fun q _ => hD q)
    (Finset.mem_univ (φ, ψ))).trans hn) hφ hψ).trans (mul_le_mul_of_nonneg_right ?_ (hg0 _))
  have := Finset.single_le_sum (fun q _ => hB q) (Finset.mem_univ (φ, ψ))
  linarith

omit [∀ φ, Fintype (P φ)] in
/-- **A lower bound of second order for a marked child**: the probability of a marked child is at
least `S (1 - S)`, `S` the sum of the marks over any subset of the children. Here every mark
probability `x` is in `[0, 1]`. -/
theorem mul_one_sub_le_someChild {x : ℤ × Φ → ℝ} (hx : ∀ a, 0 ≤ x a ∧ x a ≤ 1) (a : ℤ × Φ)
    (p : P a.2) (q : ℤ × Φ → Prop) [DecidablePred q] :
    (∑ y ∈ (c a.2 p).support with q y, (c a.2 p y : ℝ) * x (a.1 + y.1, y.2)) *
      (1 - ∑ y ∈ (c a.2 p).support with q y, (c a.2 p y : ℝ) * x (a.1 + y.1, y.2)) ≤
      someChild c x a p := by
  set S := ∑ y ∈ (c a.2 p).support with q y, (c a.2 p y : ℝ) * x (a.1 + y.1, y.2) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (hx _).1
  rcases le_or_gt S 1 with h1 | h1
  · have h2 := Finset.prod_one_sub_pow_le ((c a.2 p).support.filter q)
      (fun y => x (a.1 + y.1, y.2)) (c a.2 p) (fun y _ => hx _) h1
    rw [← hS] at h2
    have h3 : ∏ y ∈ (c a.2 p).support, (1 - x (a.1 + y.1, y.2)) ^ c a.2 p y ≤
        ∏ y ∈ (c a.2 p).support with q y, (1 - x (a.1 + y.1, y.2)) ^ c a.2 p y := by
      have hfac : ∀ y, 0 ≤ (1 - x (a.1 + y.1, y.2)) ^ c a.2 p y ∧
          (1 - x (a.1 + y.1, y.2)) ^ c a.2 p y ≤ 1 := fun y =>
        ⟨pow_nonneg (sub_nonneg.2 (hx _).2) _,
          pow_le_one₀ (sub_nonneg.2 (hx _).2) (sub_le_self _ (hx _).1)⟩
      rw [← Finset.prod_filter_mul_prod_filter_not _ q]
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun y _ => (hfac y).1)
        (Finset.prod_le_one (fun y _ => (hfac y).1) fun y _ => (hfac y).2)
    unfold someChild
    nlinarith
  · exact (mul_nonpos_of_nonneg_of_nonpos hS0 (by linarith)).trans (someChild_mem hx a p).1

/-- **Exponential moments under a positive drift**: for `B > 0` and `ε > 0` some `l > 0` has
`Σ_i q_i exp(-l δ_i) ≤ 1` for every probability vector `q` and every `δ` with values in `[-B, B]`
and mean at least `ε`. -/
theorem exists_sum_exp_neg_le_one {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ l : ℝ, 0 < l ∧ ∀ {ι : Type u} (s : Finset ι) (q δ : ι → ℝ), (∀ i ∈ s, 0 ≤ q i) →
      ∑ i ∈ s, q i = 1 → (∀ i ∈ s, |δ i| ≤ B) → ε ≤ ∑ i ∈ s, q i * δ i →
      ∑ i ∈ s, q i * Real.exp (-l * δ i) ≤ 1 := by
  refine ⟨min B⁻¹ (ε / B ^ 2), by positivity, fun {ι} s q δ hq hq1 hδ hd => ?_⟩
  set l := min B⁻¹ (ε / B ^ 2) with hl
  have hl0 : 0 < l := by positivity
  have hlB : l * B ≤ 1 := (mul_le_mul_of_nonneg_right (min_le_left _ _) hB.le).trans
    (inv_mul_cancel₀ hB.ne').le
  have hlB2 : l * B ^ 2 ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
    (div_mul_cancel₀ _ (by positivity)).le
  have h1 : ∀ i ∈ s, q i * Real.exp (-l * δ i) ≤
      q i * (1 + (l * B) ^ 2) - l * (q i * δ i) := fun i hi => by
    have h2 : |-l * δ i| ≤ l * B := by
      rw [abs_mul, abs_neg, abs_of_pos hl0]
      exact mul_le_mul_of_nonneg_left (hδ i hi) hl0.le
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (h2.trans hlB))).2
    have h4 : (-l * δ i) ^ 2 ≤ (l * B) ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    have h5 := mul_le_mul_of_nonneg_left (show Real.exp (-l * δ i) ≤
      1 + (l * B) ^ 2 - l * δ i by linarith) (hq i hi)
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hd hl0.le, mul_le_mul_of_nonneg_left hlB2 hl0.le]

section Law

variable (hw0 : ∀ φ p, 0 < w φ p) (hw1 : ∀ φ, ∑ p, w φ p = 1)

include hw0 hw1

/-- One child bounds the survival probability from below: `w_p s_k(a + y) ≤ s_{k+1}(a)`. Here the
probabilities `w` of the offspring types are positive and sum to one at every index, the level of
`a` is at least `0` and `y` is a child of `a` under the offspring type `p`. -/
theorem mul_survival_le (k : ℕ) {a : ℤ × Φ} (ha : 0 ≤ a.1) (p : P a.2) {y : ℤ × Φ}
    (hy : c a.2 p y ≠ 0) :
    w a.2 p * survival w c k (a.1 + y.1, y.2) ≤ survival w c (k + 1) a := by
  have hs := survival_mem (c := c) hw0 hw1 k
  simp only [survival, survivalStep, if_pos ha]
  exact (mul_le_mul_of_nonneg_left (le_someChild hs a p hy) (hw0 _ p).le).trans
    (Finset.single_le_sum (f := fun p => w a.2 p * someChild c (survival w c k) a p)
      (fun p _ => mul_nonneg (hw0 _ p).le (someChild_mem hs a p).1) (Finset.mem_univ p))

variable [Finite Φ] {φ₀ : Φ}

/-- **Positivity and a Harnack inequality for the survival probabilities**: over the class of an
index with an up-cycle there are `B > 0` and a level `D ≥ 0` such that at levels `n ≥ D` the
probability `s_k(n, φ)` of surviving `k` generations is positive and `s_k(n + 1, ψ) ≤ B s_k(n, φ)`,
for every `k` and all `φ`, `ψ` of the class. Here the probabilities `w` of the offspring types are
positive and sum to one at every index. -/
theorem HasUpCycle.exists_survival_harnack (hup : HasUpCycle c φ₀) :
    ∃ B : ℝ, 0 < B ∧ ∃ D : ℤ, 0 ≤ D ∧
      (∀ k n, D ≤ n → ∀ φ ∈ indexClass c φ₀, 0 < survival w c k (n, φ)) ∧
      ∀ k n, D ≤ n → ∀ φ ∈ indexClass c φ₀, ∀ ψ ∈ indexClass c φ₀,
        survival w c k (n + 1, ψ) ≤ B * survival w c k (n, φ) := by
  set C := indexClass c φ₀ with hC
  set s := survival w c with hsdef
  have hs01 := survival_mem (c := c) hw0 hw1
  -- a uniform lower bound for the weights
  obtain ⟨κ, hκ, hκw⟩ := Finite.exists_pos_lt_of_forall_pos
    (f := fun q : Σ φ, P φ => w q.1 q.2) fun q => hw0 q.1 q.2
  obtain ⟨J, hJ⟩ := exists_abs_displacement_le c
  obtain ⟨B, hB, D, hD, hH⟩ := hup.exists_harnack hκ
  have hH' : ∀ k n, D ≤ n → ∀ φ ∈ C, ∀ ψ ∈ C, s k (n + 1, ψ) ≤ B * s k (n, φ) := fun k =>
    hH (s k) (fun a => (hs01 k a).1) (fun n m hnm φ => survival_mono_level hw0 hw1 k hnm φ)
      fun n hn φ _ p y hy _ => (mul_le_mul_of_nonneg_right (hκw ⟨φ, p⟩).le (hs01 k _).1).trans
        ((mul_survival_le hw0 hw1 k (a := (n, φ)) hn p hy).trans
          (antitone_survival hw0 hw1 (Nat.le_succ k) _))
  refine ⟨B, hB, D, hD, ?_, hH'⟩
  intro k
  induction k with
  | zero => intro n hn φ _; simp [hsdef, survival, hD.trans hn]
  | succ k ih =>
    intro n hn φ hφ
    have hback : ∀ i : ℕ, 0 < s (k + 1) (n + i, φ) → 0 < s (k + 1) (n, φ) := fun i => by
      induction i with
      | zero => simp
      | succ i ihi =>
        intro h1
        refine ihi (pos_of_mul_pos_right (h1.trans_le ?_) hB.le)
        have := hH' (k + 1) (n + i) (by omega) φ hφ φ hφ
        rwa [show n + (i : ℤ) + 1 = n + ((i + 1 : ℕ) : ℤ) by push_cast; ring] at this
    refine hback J ?_
    obtain ⟨J', hJ', hpath⟩ := hup.exists_path hφ hφ 1
    rcases hpath.cases_head with heq | ⟨b, ⟨p, hp⟩, hb⟩
    · simp only [Prod.mk.injEq] at heq; omega
    · have hbC : b.2 ∈ C := by
        refine ⟨hφ.1.trans ⟨_, .single ⟨p, hp⟩⟩, IndexReach.trans ?_ hφ.2⟩
        have := reflTransGen_step_add hb (-b.1)
        simp only [add_neg_cancel] at this
        exact ⟨_, this⟩
      have hbJ := abs_le.1 (hJ _ p _ hp)
      refine lt_of_lt_of_le (mul_pos (hw0 φ p) (ih (n + J + (b.1 - 0)) ?_ b.2 hbC))
        (mul_survival_le hw0 hw1 k (a := (n + J, φ)) (by simp only; omega) p hp)
      have := hbJ.1
      simp only at this
      omega

omit [Finite Φ] in
/-- **The limits of normalised survival probabilities are superharmonic.** At a position `a` at a
level `≥ 0`, let the survival limit vanish at the children selected by `q`, and along a nontrivial
filter `U ≤ atTop` let `s_k(a + y)/β_k → h(y)` at these children and `s_k(a)/β_k → l`, with
`β_k ≥ 0`. Then `Σ_p w_p Σ_{y, q y} c_p(y) h(y) ≤ l`. Here `s_k` is the probability of surviving `k`
generations, `c_p(y)` is the number of children at `a + y` under the offspring type `p`, and the
probabilities `w` of the offspring types are positive and sum to one at every index. -/
theorem sum_mul_le_of_tendsto_survival_div {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop) {β : ℕ → ℝ}
    (hβ : ∀ k, 0 ≤ β k) {a : ℤ × Φ} (ha : 0 ≤ a.1) (q : ℤ × Φ → Prop) [DecidablePred q]
    {h : ℤ × Φ → ℝ} {l : ℝ}
    (h0 : ∀ p : P a.2, ∀ y, c a.2 p y ≠ 0 → q y → survivalLimit w c (a.1 + y.1, y.2) = 0)
    (hh : ∀ p : P a.2, ∀ y, c a.2 p y ≠ 0 → q y →
      Tendsto (fun k => survival w c k (a.1 + y.1, y.2) / β k) U (𝓝 (h y)))
    (hl : Tendsto (fun k => survival w c k a / β k) U (𝓝 l)) :
    ∑ p, w a.2 p * ∑ y ∈ (c a.2 p).support with q y, (c a.2 p y : ℝ) * h y ≤ l := by
  set s := survival w c with hsdef
  have hs01 := survival_mem (c := c) hw0 hw1
  have hne : ∀ (p : P a.2), ∀ y ∈ (c a.2 p).support.filter q, c a.2 p y ≠ 0 ∧ q y :=
    fun p y hy => ⟨Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hy).1, (Finset.mem_filter.1 hy).2⟩
  have hT : ∀ p : P a.2, Tendsto (fun k => ∑ y ∈ (c a.2 p).support with q y,
      (c a.2 p y : ℝ) * s k (a.1 + y.1, y.2)) U (𝓝 0) := fun p => by
    have h1 : Tendsto (fun k => ∑ y ∈ (c a.2 p).support with q y,
        (c a.2 p y : ℝ) * s k (a.1 + y.1, y.2)) U
        (𝓝 (∑ y ∈ (c a.2 p).support with q y, (c a.2 p y : ℝ) * 0)) :=
      tendsto_finsetSum _ fun y hy => by
        have h2 := (tendsto_survival (c := c) hw0 hw1 (a.1 + y.1, y.2)).mono_left hU
        rw [h0 p y (hne p y hy).1 (hne p y hy).2] at h2
        exact h2.const_mul _
    simpa using h1
  have hT' : ∀ p : P a.2, Tendsto (fun k => ∑ y ∈ (c a.2 p).support with q y,
      (c a.2 p y : ℝ) * (s k (a.1 + y.1, y.2) / β k)) U
      (𝓝 (∑ y ∈ (c a.2 p).support with q y, (c a.2 p y : ℝ) * h y)) := fun p =>
    tendsto_finsetSum _ fun y hy =>
      (hh p y (hne p y hy).1 (hne p y hy).2).const_mul _
  have hlim : Tendsto (fun k => ∑ p, w a.2 p * ((∑ y ∈ (c a.2 p).support with q y,
      (c a.2 p y : ℝ) * (s k (a.1 + y.1, y.2) / β k)) * (1 - ∑ y ∈ (c a.2 p).support with q y,
        (c a.2 p y : ℝ) * s k (a.1 + y.1, y.2)))) U
      (𝓝 (∑ p, w a.2 p * ((∑ y ∈ (c a.2 p).support with q y,
        (c a.2 p y : ℝ) * h y) * (1 - 0)))) :=
    tendsto_finsetSum _ fun p _ => ((hT' p).mul ((hT p).const_sub 1)).const_mul _
  simp only [sub_zero, mul_one] at hlim
  refine le_of_tendsto_of_tendsto' hlim hl fun k => ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (antitone_survival (c := c) hw0 hw1 (Nat.le_succ k) a) (hβ k))
  simp only [hsdef, survival, survivalStep, if_pos ha]
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (div_le_div_of_nonneg_right (mul_one_sub_le_someChild (hs01 k) a p q) (hβ k))) (hw0 _ p).le
  rw [← hsdef, mul_div_right_comm, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun y _ => (mul_div_assoc _ _ _).symm

/-- **Extinction gives an exponential**: over the class `C` of an index with an up-cycle, if the
survival limit is zero at every level over `C`, some `z ≥ 1` and `v > 0` have
`Σ_p w_p Σ_{ψ ∈ C} c_p(j, ψ) z^j v(ψ) ≤ v(φ)` on `C`. Here `c_p(j, ψ)` is the number of children
of displacement `j` and index `ψ` under the offspring type `p`, and the
probabilities `w` of the offspring types are positive and sum to one at every index. -/
theorem exists_expMean_le_of_survivalLimit_eq_zero (hup : HasUpCycle c φ₀)
    (h0 : ∀ n, ∀ φ ∈ indexClass c φ₀, survivalLimit w c (n, φ) = 0) :
    ∃ z : ℝ, 1 ≤ z ∧ ∃ v : Φ → ℝ, (∀ φ, 0 < v φ) ∧
      ∀ φ ∈ indexClass c φ₀, expMean w c (indexClass c φ₀) z v φ ≤ v φ := by
  classical
  have : Fintype Φ := Fintype.ofFinite Φ
  set C := indexClass c φ₀ with hC
  have hφ₀ : φ₀ ∈ C := mem_indexClass_self φ₀
  set s := survival w c with hsdef
  have hs01 := survival_mem (c := c) hw0 hw1
  obtain ⟨J, hJ⟩ := exists_abs_displacement_le c
  obtain ⟨B, hB, D, hD, hpos, hH'⟩ := hup.exists_survival_harnack hw0 hw1
  -- the normalised survival probabilities and their limits
  set r : ℕ → ℤ × Φ → ℝ := fun k a => s k a / s k (D, φ₀) with hr
  have hr0 : ∀ k a, 0 ≤ r k a := fun k a => div_nonneg (hs01 k a).1 (hs01 k _).1
  have hrub : ∀ (i : ℕ), ∀ ψ ∈ C, ∀ k, s k (D + i, ψ) ≤ B ^ (i + 1) * s k (D, φ₀) := by
    intro i
    induction i with
    | zero =>
      intro ψ hψ k
      have h1 := hH' k D le_rfl φ₀ hφ₀ ψ hψ
      simpa using (survival_mono_level hw0 hw1 k (by omega) ψ).trans h1
    | succ i ih =>
      intro ψ hψ k
      have h1 := hH' k (D + i) (by omega) ψ hψ ψ hψ
      rw [show D + (i : ℤ) + 1 = D + ((i + 1 : ℕ) : ℤ) by push_cast; ring] at h1
      refine h1.trans ((mul_le_mul_of_nonneg_left (ih ψ hψ k) hB.le).trans (le_of_eq ?_))
      ring
  have hrlb : ∀ n, D ≤ n → ∀ ψ ∈ C, ∀ k, B⁻¹ ≤ r k (n, ψ) := fun n hn ψ hψ k => by
    rw [hr, le_div_iff₀ (hpos k D le_rfl φ₀ hφ₀), inv_mul_le_iff₀ hB]
    exact (survival_mono_level hw0 hw1 k (by omega) φ₀).trans ((hH' k D le_rfl ψ hψ φ₀ hφ₀).trans
      (mul_le_mul_of_nonneg_left (survival_mono_level hw0 hw1 k hn ψ) hB.le))
  set U := hyperfilter ℕ with hU
  have hUtop : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hex : ∀ n : ℤ, ∀ ψ, ∃ l, D ≤ n → ψ ∈ C → Tendsto (fun k => r k (n, ψ)) U (𝓝 l) := by
    intro n ψ
    by_cases hc : D ≤ n ∧ ψ ∈ C
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
    obtain ⟨i, rfl⟩ := Int.le.dest hc.1
    obtain ⟨l, hl⟩ := Superharmonic.exists_tendsto_of_abs_le U (f := fun k => r k (D + i, ψ))
      (β := B ^ (i + 1)) fun k => by
        rw [abs_of_nonneg (hr0 k _)]
        exact (div_le_iff₀ (hpos k D le_rfl φ₀ hφ₀)).2 (hrub i ψ hc.2 k)
    exact ⟨l, fun _ _ => hl⟩
  choose h hh using hex
  -- superharmonicity of the limit
  have hsup : ∀ n, D + J ≤ n → ∀ φ ∈ C, ∑ p, w φ p * ∑ y ∈ (c φ p).support with y.2 ∈ C,
      (c φ p y : ℝ) * h (n + y.1) y.2 ≤ h n φ := by
    intro n hn φ hφ
    have hchild : ∀ (p : P φ) y, c φ p y ≠ 0 → D ≤ n + y.1 := fun p y hy => by
      have h1 := (abs_le.1 (hJ φ p y hy)).1
      omega
    exact sum_mul_le_of_tendsto_survival_div hw0 hw1 hUtop (β := fun k => s k (D, φ₀))
      (fun k => (hs01 k _).1) (a := (n, φ)) (by simp only; omega) (fun y => y.2 ∈ C)
      (h := fun y => h (n + y.1) y.2) (fun p y _ hyC => h0 _ _ hyC)
      (fun p y hy hyC => hh _ _ (hchild p y hy) hyC) (hh n φ (by omega) hφ)
  -- the exponential
  obtain ⟨z, hz, v, hv, hzv⟩ := Superharmonic.exists_exponential (Φ := C)
    (E := fun φ => Σ p : P φ, {y // y ∈ (c φ p).support.filter (·.2 ∈ C)})
    (a := fun φ e => w φ e.1 * c φ e.1 e.2) (fun φ e => mul_nonneg (hw0 _ _).le (Nat.cast_nonneg _))
    (j := fun φ e => e.2.1.1) (t := fun φ e => ⟨e.2.1.2, (Finset.mem_filter.1 e.2.2).2⟩)
    (h := fun n φ => h n φ) (D := D) (D' := D + J) (B := B) (by omega)
    (fun φ e => by
      have h1 := (abs_le.1 (hJ φ e.1 _ (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 e.2.2).1))).1
      omega)
    (fun n hn φ => (inv_pos.2 hB).trans_le
      (ge_of_tendsto' (hh n φ hn φ.2) (hrlb n hn φ φ.2)))
    (fun n hn φ => le_of_tendsto_of_tendsto' (hh n φ hn φ.2) (hh (n + 1) φ (by omega) φ.2)
      fun k => div_le_div_of_nonneg_right (survival_mono_level hw0 hw1 k (by omega) _)
        (hs01 k _).1)
    (fun n hn φ => le_of_tendsto_of_tendsto' (hh (n + 1) φ (by omega) φ.2)
      ((hh n φ hn φ.2).const_mul B) fun k => by
        rw [hr, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hH' k n hn φ φ.2 φ φ.2) (hs01 k _).1)
    (fun n hn φ ψ => le_of_tendsto_of_tendsto' (hh n ψ hn ψ.2) ((hh n φ hn φ.2).const_mul B)
      fun k => by
        rw [hr, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right ((survival_mono_level hw0 hw1 k (by omega) _).trans
          (hH' k n hn φ φ.2 ψ ψ.2)) (hs01 k _).1)
    (fun n hn φ => by
      refine le_trans (le_of_eq ?_) (hsup n hn φ φ.2)
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Eq.trans ?_ (Finset.sum_coe_sort ((c φ p).support.filter (·.2 ∈ C))
        fun y => w φ p * ((c φ p y : ℝ) * h (n + y.1) y.2))
      exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _)
  refine ⟨z, hz, fun φ => if hφ : φ ∈ C then v ⟨φ, hφ⟩ else 1, fun φ => ?_, fun φ hφ => ?_⟩
  · dsimp only
    split_ifs
    · exact hv _
    · exact one_pos
  · refine le_trans (le_of_eq ?_) ((hzv ⟨φ, hφ⟩).trans (by simp only [dif_pos hφ]; exact le_rfl))
    rw [Fintype.sum_sigma, expMean]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_coe_sort ((c φ p).support.filter (·.2 ∈ C)) fun y => w φ p *
      ((c φ p y : ℝ) * (z ^ y.1 * if hφ : y.2 ∈ C then v ⟨y.2, hφ⟩ else 1))).symm.trans ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [dif_pos (Finset.mem_filter.1 y.2).2, mul_assoc]

omit hw0 hw1 [Finite Φ] in
open scoped Classical in
/-- A sum over the pairs of an offspring type at `φ` and a child in `C`, taken with the weights
`w_p c_p(y)`, is the sum over the offspring types of the sums over their children in `C`. -/
private lemma sum_sigma_filter_mul (C : Set Φ) (φ : Φ) (G : ℤ × Φ → ℝ) :
    ∑ e ∈ Finset.univ.sigma (fun p => (c φ p).support.filter (·.2 ∈ C)),
        w φ e.1 * c φ e.1 e.2 * G e.2 =
      ∑ p, w φ p * ∑ y ∈ (c φ p).support with y.2 ∈ C, (c φ p y : ℝ) * G y := by
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _

omit hw0 hw1 [Finite Φ] in
open scoped Classical in
/-- At an index of a unary set `C`, the weights `w_p c_p(y)` of the children in `C` add to one. -/
private lemma sum_sigma_filter_eq_one {C : Set Φ} (hC : IsUnaryOn c C) {φ : Φ} (hφ : φ ∈ C)
    (hw1 : ∑ p, w φ p = 1) :
    ∑ e ∈ Finset.univ.sigma (fun p => (c φ p).support.filter (·.2 ∈ C)),
      w φ e.1 * c φ e.1 e.2 = 1 := by
  have h1 := sum_sigma_filter_mul (w := w) (c := c) C φ fun _ => 1
  simp only [mul_one] at h1
  rw [h1, ← hw1]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : ∑ y ∈ (c φ p).support with y.2 ∈ C, (c φ p y : ℝ) = 1 := by exact_mod_cast hC φ hφ p
  rw [this, mul_one]

/-- **A positive drift on a closed part of a unary class gives survival**: let `C` be unary and let
`S ⊆ C` hold every child in `C` of its indices. If some `f` and `ε > 0` have
`f(φ) + ε ≤ Σ_p w_p Σ_{ψ ∈ C} c_p(j, ψ) (j + f(ψ))` for `φ ∈ S`, then at every index of `S` the
survival limit is positive at some level. Here `c_p(j, ψ)` is the number of children of displacement
`j` and index `ψ` under the offspring type `p`, and the probabilities `w` of the offspring types are
positive and sum to one at every index. -/
theorem exists_survivalLimit_pos_of_drift {C S : Set Φ} (hC : IsUnaryOn c C) (hSC : S ⊆ C)
    (hS : ∀ φ ∈ S, ∀ (p : P φ) y, c φ p y ≠ 0 → y.2 ∈ C → y.2 ∈ S) {f : Φ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hdrift : ∀ φ ∈ S, f φ + ε ≤ levelMean w c C f φ) {φ₁ : Φ} (hφ₁ : φ₁ ∈ S) :
    ∃ n : ℤ, 0 < survivalLimit w c (n, φ₁) := by
  classical
  have : Fintype Φ := Fintype.ofFinite Φ
  set E : ∀ φ, Finset (Σ _ : P φ, ℤ × Φ) := fun φ =>
    Finset.univ.sigma fun p => (c φ p).support.filter (·.2 ∈ C) with hE
  set q : ∀ φ, (Σ _ : P φ, ℤ × Φ) → ℝ := fun φ e => w φ e.1 * c φ e.1 e.2 with hq
  have hEmem : ∀ {φ e}, e ∈ E φ → c φ e.1 e.2 ≠ 0 ∧ e.2.2 ∈ C := fun {φ e} he => by
    have := (Finset.mem_filter.1 (Finset.mem_sigma.1 he).2)
    exact ⟨Finsupp.mem_support_iff.1 this.1, this.2⟩
  have hq0 : ∀ φ e, 0 ≤ q φ e := fun φ e => mul_nonneg (hw0 _ _).le (Nat.cast_nonneg _)
  have hq1 : ∀ φ ∈ C, ∑ e ∈ E φ, q φ e = 1 := fun φ hφ => sum_sigma_filter_eq_one hC hφ (hw1 φ)
  set F : ℝ := ∑ φ, |f φ| with hF
  have hfF : ∀ φ, |f φ| ≤ F := fun φ =>
    Finset.single_le_sum (f := fun φ => |f φ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ φ)
  obtain ⟨J, hJ⟩ := exists_abs_displacement_le c
  obtain ⟨l, hl0, hl⟩ := exists_sum_exp_neg_le_one (B := J + 2 * F + 1) (by positivity) hε
  -- a bounded subsolution of the survival recursion
  set g : ℤ × Φ → ℝ := fun a =>
    if a.2 ∈ S then max (1 - Real.exp (-l * (a.1 + f a.2 - F))) 0 else 0 with hg
  have hg01 : ∀ a, 0 ≤ g a ∧ g a ≤ 1 := fun a => by
    simp only [hg]
    split_ifs
    · exact ⟨le_max_right _ _, max_le (sub_le_self _ (Real.exp_pos _).le) zero_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hgle : g ≤ survivalLimit w c := by
    refine le_survivalLimit hw0 hw1 (fun a => ?_) fun a => ?_
    · split_ifs with ha
      · exact (hg01 a).2
      · simp only [hg]
        split_ifs
        · refine max_le (sub_nonpos.2 (Real.one_le_exp ?_)) le_rfl
          have h1 : (a.1 : ℝ) < 0 := by exact_mod_cast not_le.1 ha
          have h2 := (abs_le.1 (hfF a.2)).2
          nlinarith
        · exact le_rfl
    · by_cases haS : a.2 ∈ S
      swap
      · simp only [hg, if_neg haS]
        exact (survivalStep_mem hw0 hw1 hg01 a).1
      by_cases ha : 0 ≤ a.1
      swap
      · have h1 : (a.1 : ℝ) < 0 := by exact_mod_cast not_le.1 ha
        have h2 := (abs_le.1 (hfF a.2)).2
        simp only [hg, if_pos haS]
        refine (max_le (sub_nonpos.2 (Real.one_le_exp ?_)) le_rfl).trans
          (survivalStep_mem hw0 hw1 hg01 a).1
        nlinarith
      obtain ⟨n, φ⟩ := a
      replace haS : φ ∈ S := haS
      have hval : g (n, φ) = max (1 - Real.exp (-l * (n + f φ - F))) 0 := if_pos haS
      rw [hval]
      refine max_le ?_ (survivalStep_mem hw0 hw1 hg01 _).1
      -- the children in `C` are in `S`
      have hchild : ∀ e ∈ E φ, e.2.2 ∈ S := fun e he =>
        hS φ haS e.1 e.2 (hEmem he).1 (hEmem he).2
      have hstep : ∑ e ∈ E φ, q φ e * g (n + e.2.1, e.2.2) ≤ survivalStep w c g (n, φ) := by
        rw [sum_sigma_filter_mul C φ fun y => g (n + y.1, y.2), survivalStep, if_pos ha]
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw0 _ p).le
        obtain ⟨y, hy, hy1, hy2⟩ := Finset.exists_eq_one_of_sum_eq_one (hC φ (hSC haS) p)
        rw [Finset.sum_eq_single_of_mem y hy fun y' hy' hne => by
          rw [hy2 y' hy' hne, Nat.cast_zero, zero_mul], hy1, Nat.cast_one, one_mul]
        exact le_someChild hg01 (n, φ) p (by rw [hy1]; exact one_ne_zero)
      refine le_trans ?_ hstep
      have hmean : ε ≤ ∑ e ∈ E φ, q φ e * (e.2.1 + f e.2.2 - f φ) := by
        have h1 := hdrift φ haS
        rw [levelMean, ← sum_sigma_filter_mul C φ fun y => y.1 + f y.2] at h1
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [hq1 φ (hSC haS), one_mul]
        linarith
      have hexp := hl (E φ) (q φ) (fun e => e.2.1 + f e.2.2 - f φ) (fun e _ => hq0 _ e)
        (hq1 φ (hSC haS)) (fun e he => by
          have h1 : |(e.2.1 : ℝ)| ≤ J := by exact_mod_cast hJ φ e.1 e.2 (hEmem he).1
          have h2 := abs_le.1 h1
          have h3 := abs_le.1 (hfF e.2.2)
          have h4 := abs_le.1 (hfF φ)
          exact abs_le.2 ⟨by linarith, by linarith⟩) hmean
      calc 1 - Real.exp (-l * (n + f φ - F)) ≤ 1 - Real.exp (-l * (n + f φ - F)) *
            ∑ e ∈ E φ, q φ e * Real.exp (-l * (e.2.1 + f e.2.2 - f φ)) :=
            sub_le_sub_left (mul_le_of_le_one_right (Real.exp_pos _).le hexp) _
        _ = ∑ e ∈ E φ, q φ e * (1 - Real.exp (-l * ((n + e.2.1 : ℤ) + f e.2.2 - F))) := by
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
            rw [hq1 φ (hSC haS), Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [mul_left_comm, ← Real.exp_add]
            congr 2
            push_cast
            ring
        _ ≤ _ := Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (by
            simp only [hg, if_pos (hchild e he)]
            exact le_max_left _ _) (hq0 _ e)
  -- the subsolution is positive at a high level
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * F)
  refine ⟨N, lt_of_lt_of_le ?_ (hgle (N, φ₁))⟩
  simp only [hg, if_pos hφ₁]
  refine lt_max_of_lt_left (sub_pos.2 (Real.exp_lt_one_iff.2 ?_))
  have h3 := (abs_le.1 (hfF φ₁)).1
  push_cast
  nlinarith

/-- **Extinction of a unary class gives a corrected displacement**: over a class `C` of indices on
which every offspring type has exactly one child in `C`, if the survival limit is zero at every
level over `C`, some `f` has `Σ_p w_p Σ_{ψ ∈ C} c_p(j, ψ) (j + f(ψ)) ≤ f(φ)` on `C`. Here
`c_p(j, ψ)` is the number of children of displacement `j` and index `ψ` under the offspring
type `p`, and the probabilities `w` of the offspring types are positive and sum to one at every
index. -/
theorem exists_levelMean_le_of_survivalLimit_eq_zero {C : Set Φ} (hC : IsUnaryOn c C)
    (h0 : ∀ n, ∀ φ ∈ C, survivalLimit w c (n, φ) = 0) :
    ∃ f : Φ → ℝ, ∀ φ ∈ C, levelMean w c C f φ ≤ f φ := by
  classical
  have : Fintype Φ := Fintype.ofFinite Φ
  -- the mean over the children in `C`, as a sum over pairs of an offspring type and a child
  set E : ∀ φ, Finset (Σ _ : P φ, ℤ × Φ) := fun φ =>
    Finset.univ.sigma fun p => (c φ p).support.filter (·.2 ∈ C) with hE
  set q : ∀ φ, (Σ _ : P φ, ℤ × Φ) → ℝ := fun φ e => w φ e.1 * c φ e.1 e.2 with hq
  have hEsum : ∀ φ (G : ℤ × Φ → ℝ), ∑ e ∈ E φ, q φ e * G e.2 =
      ∑ p, w φ p * ∑ y ∈ (c φ p).support with y.2 ∈ C, (c φ p y : ℝ) * G y :=
    sum_sigma_filter_mul C
  have hEmem : ∀ {φ e}, e ∈ E φ → c φ e.1 e.2 ≠ 0 ∧ e.2.2 ∈ C := fun {φ e} he => by
    have := (Finset.mem_filter.1 (Finset.mem_sigma.1 he).2)
    exact ⟨Finsupp.mem_support_iff.1 this.1, this.2⟩
  have hq0 : ∀ φ e, 0 ≤ q φ e := fun φ e => mul_nonneg (hw0 _ _).le (Nat.cast_nonneg _)
  have hq1 : ∀ φ ∈ C, ∑ e ∈ E φ, q φ e = 1 := fun φ hφ => sum_sigma_filter_eq_one hC hφ (hw1 φ)
  set A : C → C → ℝ := fun i j => ∑ e ∈ E i, if e.2.2 = j then q i e else 0 with hA
  set d : C → ℝ := fun i => ∑ e ∈ E i, q i e * e.2.1 with hd
  have hAsum : ∀ (i : C) (G : C → ℝ), ∑ j, A i j * G j =
      ∑ e ∈ E i, q i e * (if h : e.2.2 ∈ C then G ⟨e.2.2, h⟩ else 0) := fun i G => by
    simp only [hA, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    have h1 := (hEmem he).2
    rw [Fintype.sum_eq_single ⟨e.2.2, h1⟩ fun j hj => by
      rw [if_neg fun h => hj (Subtype.ext h.symm), zero_mul], if_pos rfl, dif_pos h1]
  have hlevel : ∀ (i : C) (G : C → ℝ),
      levelMean w c C (fun φ => if h : φ ∈ C then G ⟨φ, h⟩ else 0) i = d i + ∑ j, A i j * G j :=
    fun i G => by
      rw [levelMean, ← hEsum i fun y => y.1 + if h : y.2 ∈ C then G ⟨y.2, h⟩ else 0, hAsum, hd,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => mul_add _ _ _
  rcases DriftAlternative.exists_le_or_exists_invariant A d with ⟨f, hf⟩ | ⟨z, hz, hzA, hzD⟩
  · refine ⟨fun φ => if h : φ ∈ C then f ⟨φ, h⟩ else 0, fun φ hφ => ?_⟩
    have := hf ⟨φ, hφ⟩
    rw [← hlevel] at this
    simpa only [dif_pos hφ] using this
  exfalso
  have hz0 : z ≠ 0 := fun h => by simp [h] at hzD
  have hzs : 0 < ∑ i, z i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz0
    exact Finset.sum_pos' (fun i _ => hz i)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hz i) (Ne.symm hi)⟩
  set ε := (∑ i, z i * d i) / ∑ i, z i with hεdef
  have hε : 0 < ε := div_pos hzD hzs
  have hA0 : ∀ i j, 0 ≤ A i j := fun i j => Finset.sum_nonneg fun e _ => by
    split_ifs
    · exact hq0 _ _
    · exact le_rfl
  have hA1 : ∀ i, ∑ j, A i j = 1 := fun i => by
    have h1 := hAsum i fun _ => 1
    simp only [mul_one] at h1
    exact h1.trans ((Finset.sum_congr rfl fun e he => by
      rw [dif_pos (hEmem he).2, mul_one]).trans (hq1 i i.2))
  obtain ⟨C', ⟨φ₁, hφ₁⟩, hC'A, -, f, hf⟩ := DriftAlternative.exists_closed_subsolution
    (d := fun i => d i - ε) hA0 (fun i => (hA1 i).le) hz hz0 hzA (by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hεdef, mul_div_cancel₀ _ hzs.ne', sub_self])
  set f' : Φ → ℝ := fun φ => if h : φ ∈ C then f ⟨φ, h⟩ else 0 with hf'
  obtain ⟨n, hn⟩ := exists_survivalLimit_pos_of_drift hw0 hw1 hC (S := Subtype.val '' C')
    (by rintro _ ⟨i, -, rfl⟩; exact i.2)
    (by
      rintro _ ⟨i, hi, rfl⟩ p y hy hyC
      by_contra hne
      have h1 := hC'A i hi ⟨y.2, hyC⟩ fun h => hne ⟨_, h, rfl⟩
      have he : (⟨p, y⟩ : Σ _ : P i, ℤ × Φ) ∈ E i := Finset.mem_sigma.2
        ⟨Finset.mem_univ p, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hy, hyC⟩⟩
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => by
        split_ifs
        · exact hq0 _ _
        · exact le_rfl).1 h1 _ he
      rw [if_pos rfl] at h2
      exact (mul_pos (hw0 _ p) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hy))).ne' h2)
    (f := f') hε
    (by
      rintro _ ⟨i, hi, rfl⟩
      have h1 := hf i hi
      have h2 : f' i = f i := dif_pos i.2
      rw [h2, hf', hlevel]
      linarith)
    ⟨φ₁, hφ₁, rfl⟩
  exact hn.ne' (h0 _ _ φ₁.2)

/-- **The criterion on a class with an up-cycle that is not unary**: over the class `C` of an index
with an up-cycle, whose children outside `C` die out and where no line survives with probability
one, the survival limit is zero over `C` at every level iff some `z ≥ 1` and `v > 0` have
`Σ_p w_p Σ_{ψ ∈ C} c_p(j, ψ) z^j v(ψ) ≤ v(φ)` on `C`. Here `c_p(j, ψ)` is the number of children
of displacement `j` and index `ψ` under the offspring type `p`, and the probabilities `w` of the
offspring types are positive and sum to one at every index. -/
theorem forall_survivalLimit_eq_zero_iff_exists_expMean_le (hup : HasUpCycle c φ₀)
    (hC : ¬ IsUnaryOn c (indexClass c φ₀))
    (hlt : ∀ n, ∀ φ ∈ indexClass c φ₀, survivalLimit w c (n, φ) < 1)
    (hout : ∀ φ ∈ indexClass c φ₀, ∀ (p : P φ) y, c φ p y ≠ 0 → y.2 ∉ indexClass c φ₀ →
      ∀ n, survivalLimit w c (n, y.2) = 0) :
    (∀ n, ∀ φ ∈ indexClass c φ₀, survivalLimit w c (n, φ) = 0) ↔
      ∃ z : ℝ, 1 ≤ z ∧ ∃ v : Φ → ℝ, (∀ φ, 0 < v φ) ∧
        ∀ φ ∈ indexClass c φ₀, expMean w c (indexClass c φ₀) z v φ ≤ v φ := by
  refine ⟨exists_expMean_le_of_survivalLimit_eq_zero hw0 hw1 hup, ?_⟩
  rintro ⟨z, hz, v, hv, h⟩ n φ hφ
  rcases hz.eq_or_lt with rfl | hz1
  · exact survivalLimit_eq_zero_of_expMean_one_le hw0 hw1 hout hC hv h n hφ
  · exact survivalLimit_eq_zero_of_expMean_le hw0 hw1 hlt hout hz1 hv h n hφ

/-- **The criterion on a unary set of indices**: over a set `C` of indices on which every offspring
type has exactly one child in `C`, whose children outside `C` die out and where no line survives
with probability one, the survival limit is zero over `C` at every level iff some `f` has
`Σ_p w_p Σ_{ψ ∈ C} c_p(j, ψ) (j + f(ψ)) ≤ f(φ)` on `C`. Here `c_p(j, ψ)` is the number of
children of displacement `j` and index `ψ` under the offspring type `p`, and the
probabilities `w` of the offspring types are positive and sum to one at every index. -/
theorem forall_survivalLimit_eq_zero_iff_exists_levelMean_le {C : Set Φ} (hC : IsUnaryOn c C)
    (hlt : ∀ n, ∀ φ ∈ C, survivalLimit w c (n, φ) < 1)
    (hout : ∀ φ ∈ C, ∀ (p : P φ) y, c φ p y ≠ 0 → y.2 ∉ C → ∀ n, survivalLimit w c (n, y.2) = 0) :
    (∀ n, ∀ φ ∈ C, survivalLimit w c (n, φ) = 0) ↔
      ∃ f : Φ → ℝ, ∀ φ ∈ C, levelMean w c C f φ ≤ f φ :=
  ⟨exists_levelMean_le_of_survivalLimit_eq_zero hw0 hw1 hC, fun ⟨_, h⟩ n _ hφ =>
    survivalLimit_eq_zero_of_levelMean_le hw0 hw1 hlt hout hC h n hφ⟩

end Law

end KilledStripWalk
