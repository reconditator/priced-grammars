/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Field.Power -- shake: keep (tactic)
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Bound
import Mathlib.Topology.Metrizable.Uniformity
import PricedGrammars.Classical.Probability.GaltonWatson.SurvivalMaximumPrinciple

/-!
# The branching walk on a strip killed below zero: extinction

A particle sits at a level `n ∈ ℤ` and carries an index `φ` from a finite set `Φ`. It picks an
offspring type `p` from the finite list of its index with probability `w φ p` and has `c φ p (j, ψ)`
children at level `n + j` with index `ψ`; children sent below level zero are killed. The survival
probabilities up to generation `k` satisfy a recursion, `KilledStripWalk.survival`, and decrease to
`KilledStripWalk.survivalLimit`, the probability that the line of a particle never ends.

For a set `C` of indices whose children outside `C` have survival limit zero, this module proves
that the survival limit vanishes over `C` from a finite certificate: an exponential `z^n v(φ)`,
`z ≥ 1`, superharmonic for the children in `C`; or, when every offspring type over `C` has exactly
one child in `C`, a function `n + f(φ)` that does not increase in mean. At `z = 1` the set `C` is
the class of an index and the walk is not unary on `C`; at `z > 1`, and in the unary case, the
survival limit is also assumed below one over `C`.

## Main definitions

* `KilledStripWalk.survival`, `KilledStripWalk.survivalLimit` — the probabilities of surviving `k`
  generations, and their limit.
* `KilledStripWalk.expMean`, `KilledStripWalk.levelMean` — the mean of `z^j v(ψ)` and of `j + f(ψ)`
  over the children in `C`.
* `KilledStripWalk.Step`, `KilledStripWalk.IndexReach` — one child step on `ℤ × Φ`, and reach
  between indices along steps.
* `KilledStripWalk.indexClass` — the class of an index for reach.
* `KilledStripWalk.IsUnaryOn` — every offspring type over `C` has exactly one child in `C`.

## Main results

* `KilledStripWalk.survivalLimit_eq_step` — the survival limit solves the survival recursion.
* `KilledStripWalk.survival_eq_one_of_closed` — a line that can always go on inside a set of
  positions at levels `≥ 0` survives with probability one.
* `KilledStripWalk.survivalLimit_eq_zero_of_expMean_le` — a certificate `z > 1`, `v > 0`.
* `KilledStripWalk.survivalLimit_eq_zero_of_expMean_one_le` — a certificate `z = 1`, `v > 0`, for
  indices that reach one another, not unary.
* `KilledStripWalk.survivalLimit_eq_zero_of_levelMean_le` — a certificate `f`, unary.

## Modeling decisions

* Levels are integers and the survival probability below zero is zero, so that a child is at
  `(n + j, ψ)` with no truncation.
* The survival probabilities are the numbers defined by the recursion; no probability space is
  built.
* That the survival limit is below one over `C` is a hypothesis of
  `KilledStripWalk.survivalLimit_eq_zero_of_expMean_le` and of
  `KilledStripWalk.survivalLimit_eq_zero_of_levelMean_le`; the statement at `z = 1` does not take
  it.

## Scope

* Sufficient certificates only; that they are necessary is not proved in this module.
* The number of indices is finite in the statements that use a certificate.

## Tags

branching random walk, multitype, killed, strip, extinction, survival probability
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace KilledStripWalk

variable {Φ : Type*} {P : Φ → Type*} [∀ φ, Fintype (P φ)]
  (w : ∀ φ, P φ → ℝ) (c : ∀ φ, P φ → (ℤ × Φ) →₀ ℕ)

/-- The probability that some child of a particle at `a` with offspring type `p` is counted by the
independent marks of probability `x`: `1 - Π_y (1 - x(a + y))^{c_p(y)}`. -/
def someChild (x : ℤ × Φ → ℝ) (a : ℤ × Φ) (p : P a.2) : ℝ :=
  1 - ∏ y ∈ (c a.2 p).support, (1 - x (a.1 + y.1, y.2)) ^ c a.2 p y

/-- One step of the survival recursion: at levels `≥ 0` the mean of `KilledStripWalk.someChild`,
below zero `0`. -/
def survivalStep (x : ℤ × Φ → ℝ) (a : ℤ × Φ) : ℝ :=
  if 0 ≤ a.1 then ∑ p, w a.2 p * someChild c x a p else 0

/-- **The probability of surviving `k` generations** from the position `a`: `1` at levels `≥ 0` and
`0` below for `k = 0`, then the survival recursion. -/
def survival : ℕ → ℤ × Φ → ℝ
  | 0 => fun a => if 0 ≤ a.1 then 1 else 0
  | k + 1 => survivalStep w c (survival k)

/-- **The survival limit**: the infimum over `k` of the probabilities of surviving `k`
generations. -/
def survivalLimit (a : ℤ × Φ) : ℝ := ⨅ k, survival w c k a

open scoped Classical in
/-- **The mean of an exponential over the children in `C`**:
`Σ_p w_φ(p) Σ_{(j, ψ), ψ ∈ C} c_p(j, ψ) z^j v(ψ)`. -/
def expMean (C : Set Φ) (z : ℝ) (v : Φ → ℝ) (φ : Φ) : ℝ :=
  ∑ p, w φ p * ∑ y ∈ (c φ p).support with y.2 ∈ C, (c φ p y : ℝ) * (z ^ y.1 * v y.2)

open scoped Classical in
/-- **The mean of the corrected displacement over the children in `C`**:
`Σ_p w_φ(p) Σ_{(j, ψ), ψ ∈ C} c_p(j, ψ) (j + f(ψ))`. -/
def levelMean (C : Set Φ) (f : Φ → ℝ) (φ : Φ) : ℝ :=
  ∑ p, w φ p * ∑ y ∈ (c φ p).support with y.2 ∈ C, (c φ p y : ℝ) * (y.1 + f y.2)

/-- **One child step** on `ℤ × Φ`: some offspring type at the index of `a` has a child at the
displacement and index of `b`. -/
def Step (a b : ℤ × Φ) : Prop := ∃ p : P a.2, c a.2 p (b.1 - a.1, b.2) ≠ 0

/-- **Reach between indices** along child steps, at any total displacement. -/
def IndexReach (φ ψ : Φ) : Prop := ∃ J : ℤ, Relation.ReflTransGen (Step c) (0, φ) (J, ψ)

open scoped Classical in
/-- The walk is **unary on `C`** when every offspring type at an index of `C` has exactly one child,
counted with multiplicity, whose index is in `C`. -/
def IsUnaryOn (C : Set Φ) : Prop :=
  ∀ φ ∈ C, ∀ p : P φ, ∑ y ∈ (c φ p).support with y.2 ∈ C, c φ p y = 1

variable {w c}

omit [∀ φ, Fintype (P φ)] in
/-- One constant bounds the displacements of all the children. -/
theorem exists_abs_displacement_le [Finite Φ] [∀ φ, Finite (P φ)] (c : ∀ φ, P φ → (ℤ × Φ) →₀ ℕ) :
    ∃ J : ℕ, ∀ φ (p : P φ) y, c φ p y ≠ 0 → |y.1| ≤ J := by
  have : Fintype Φ := Fintype.ofFinite Φ
  have : ∀ φ, Fintype (P φ) := fun φ => Fintype.ofFinite _
  refine ⟨∑ φ, ∑ p, ∑ y ∈ (c φ p).support, y.1.natAbs, fun φ p y hy => ?_⟩
  rw [Int.abs_eq_natAbs]
  norm_cast
  calc y.1.natAbs ≤ ∑ y ∈ (c φ p).support, y.1.natAbs :=
        Finset.single_le_sum (f := fun y : ℤ × Φ => y.1.natAbs) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.2 hy)
    _ ≤ ∑ p, ∑ y ∈ (c φ p).support, y.1.natAbs :=
        Finset.single_le_sum (f := fun p => ∑ y ∈ (c φ p).support, y.1.natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
    _ ≤ _ := Finset.single_le_sum (f := fun φ => ∑ p, ∑ y ∈ (c φ p).support, y.1.natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ φ)

/-! ### Reach between indices -/

variable (c) in
/-- **The class of an index**: the indices it reaches and that reach it. -/
def indexClass (φ : Φ) : Set Φ := {ψ | IndexReach c φ ψ ∧ IndexReach c ψ φ}

omit [∀ φ, Fintype (P φ)] in
/-- Steps are invariant under a shift of the level. -/
theorem reflTransGen_step_add {a b : ℤ × Φ} (h : Relation.ReflTransGen (Step c) a b) (i : ℤ) :
    Relation.ReflTransGen (Step c) (a.1 + i, a.2) (b.1 + i, b.2) :=
  h.lift (fun a : ℤ × Φ => (a.1 + i, a.2)) fun a b ⟨p, hp⟩ => ⟨p, by simpa using hp⟩

omit [∀ φ, Fintype (P φ)] in
theorem IndexReach.refl (φ : Φ) : IndexReach c φ φ := ⟨0, .refl⟩

omit [∀ φ, Fintype (P φ)] in
theorem IndexReach.trans {φ ψ χ : Φ} (h : IndexReach c φ ψ) (h' : IndexReach c ψ χ) :
    IndexReach c φ χ := by
  obtain ⟨J, hJ⟩ := h
  obtain ⟨J', hJ'⟩ := h'
  exact ⟨J' + J, hJ.trans (by simpa using reflTransGen_step_add hJ' J)⟩

omit [∀ φ, Fintype (P φ)] in
theorem indexReach_of_apply_ne_zero {φ : Φ} {p : P φ} {y : ℤ × Φ} (hy : c φ p y ≠ 0) :
    IndexReach c φ y.2 := ⟨y.1, .single ⟨p, by simpa using hy⟩⟩

omit [∀ φ, Fintype (P φ)] in
theorem mem_indexClass_self (φ : Φ) : φ ∈ indexClass c φ := ⟨.refl φ, .refl φ⟩

omit [∀ φ, Fintype (P φ)] in
/-- **Induction along the steps inside a class**: a property of displacement and index that holds
at `(0, φ)` and passes from an index of the class to its children in the class holds at the end of
every path of steps from `(0, φ)` to an index of the class. -/
theorem indexClass_induction {φ₀ φ : Φ} (hφ : φ ∈ indexClass c φ₀) {M : ℤ → Φ → Prop} (h0 : M 0 φ)
    (hs : ∀ J, ∀ ψ ∈ indexClass c φ₀, M J ψ → ∀ (p : P ψ) y, c ψ p y ≠ 0 →
      y.2 ∈ indexClass c φ₀ → M (J + y.1) y.2)
    {b : ℤ × Φ} (hb : Relation.ReflTransGen (Step c) (0, φ) b) (hbC : b.2 ∈ indexClass c φ₀) :
    M b.1 b.2 := by
  induction hb with
  | refl => exact h0
  | @tail a b hab hstep ih =>
    obtain ⟨p, hp⟩ := hstep
    have ha : a.2 ∈ indexClass c φ₀ :=
      ⟨hφ.1.trans ⟨a.1, hab⟩, (indexReach_of_apply_ne_zero hp).trans hbC.2⟩
    have := hs a.1 a.2 ha (ih ha) p _ hp hbC
    simpa using this

/-! ### The survival recursion -/

omit [∀ φ, Fintype (P φ)] in
theorem someChild_mem {x : ℤ × Φ → ℝ} (hx : ∀ a, 0 ≤ x a ∧ x a ≤ 1) (a : ℤ × Φ) (p : P a.2) :
    0 ≤ someChild c x a p ∧ someChild c x a p ≤ 1 := by
  have h : ∀ y ∈ (c a.2 p).support, 0 ≤ (1 - x (a.1 + y.1, y.2)) ^ c a.2 p y ∧
      (1 - x (a.1 + y.1, y.2)) ^ c a.2 p y ≤ 1 := fun y _ =>
    ⟨pow_nonneg (sub_nonneg.2 (hx _).2) _,
      pow_le_one₀ (sub_nonneg.2 (hx _).2) (sub_le_self _ (hx _).1)⟩
  have h1 := Finset.prod_nonneg fun y hy => (h y hy).1
  have h2 := Finset.prod_le_one (fun y hy => (h y hy).1) fun y hy => (h y hy).2
  exact ⟨sub_nonneg.2 h2, sub_le_self _ h1⟩

omit [∀ φ, Fintype (P φ)] in
theorem someChild_mono {x x' : ℤ × Φ → ℝ} {a a' : ℤ × Φ} (h2 : a.2 = a'.2)
    (hx' : ∀ b, x' b ≤ 1) (h : ∀ y : ℤ × Φ, x (a.1 + y.1, y.2) ≤ x' (a'.1 + y.1, y.2)) (p : P a.2) :
    someChild c x a p ≤ someChild c x' a' (h2 ▸ p) := by
  obtain ⟨n, φ⟩ := a
  obtain ⟨n', φ'⟩ := a'
  obtain rfl : φ = φ' := h2
  exact sub_le_sub_left (Finset.prod_le_prod (fun y _ => pow_nonneg (sub_nonneg.2 (hx' _)) _)
    fun y _ => pow_le_pow_left₀ (sub_nonneg.2 (hx' _)) (sub_le_sub_left (h y) _) _) _

omit [∀ φ, Fintype (P φ)] in
/-- The probability of a marked child is at least the mark of any one child. Here every mark `x`
lies in `[0, 1]`. -/
theorem le_someChild {x : ℤ × Φ → ℝ} (hx : ∀ a, 0 ≤ x a ∧ x a ≤ 1) (a : ℤ × Φ) (p : P a.2)
    {y : ℤ × Φ} (hy : c a.2 p y ≠ 0) : x (a.1 + y.1, y.2) ≤ someChild c x a p := by
  have hfac : ∀ i ∈ (c a.2 p).support, 0 ≤ (1 - x (a.1 + i.1, i.2)) ^ c a.2 p i ∧
      (1 - x (a.1 + i.1, i.2)) ^ c a.2 p i ≤ 1 := fun i _ =>
    ⟨pow_nonneg (sub_nonneg.2 (hx _).2) _,
      pow_le_one₀ (sub_nonneg.2 (hx _).2) (sub_le_self _ (hx _).1)⟩
  have h1 : ∏ i ∈ (c a.2 p).support, (1 - x (a.1 + i.1, i.2)) ^ c a.2 p i ≤
      (1 - x (a.1 + y.1, y.2)) ^ c a.2 p y := by
    classical
    rw [← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.2 hy)]
    exact mul_le_of_le_one_right (hfac y (Finsupp.mem_support_iff.2 hy)).1
      (Finset.prod_le_one (fun i hi => (hfac i (Finset.mem_of_mem_erase hi)).1)
        fun i hi => (hfac i (Finset.mem_of_mem_erase hi)).2)
  have h2 : (1 - x (a.1 + y.1, y.2)) ^ c a.2 p y ≤ 1 - x (a.1 + y.1, y.2) :=
    pow_le_of_le_one (sub_nonneg.2 (hx _).2) (sub_le_self _ (hx _).1) hy
  have := h1.trans h2
  unfold someChild
  linarith

section Law

variable (hw0 : ∀ φ p, 0 < w φ p) (hw1 : ∀ φ, ∑ p, w φ p = 1)

include hw0 hw1

theorem survivalStep_mem {x : ℤ × Φ → ℝ} (hx : ∀ a, 0 ≤ x a ∧ x a ≤ 1) (a : ℤ × Φ) :
    0 ≤ survivalStep w c x a ∧ survivalStep w c x a ≤ 1 := by
  unfold survivalStep
  split_ifs
  · refine ⟨Finset.sum_nonneg fun p _ => mul_nonneg (hw0 _ p).le (someChild_mem hx a p).1, ?_⟩
    rw [← hw1 a.2]
    exact Finset.sum_le_sum fun p _ =>
      mul_le_of_le_one_right (hw0 _ p).le (someChild_mem hx a p).2
  · exact ⟨le_rfl, zero_le_one⟩

theorem survival_mem (k : ℕ) (a : ℤ × Φ) : 0 ≤ survival w c k a ∧ survival w c k a ≤ 1 := by
  induction k generalizing a with
  | zero => unfold survival; split_ifs <;> simp
  | succ k ih => exact survivalStep_mem hw0 hw1 ih a

omit hw1 in
theorem survivalStep_mono {x x' : ℤ × Φ → ℝ} (hx' : ∀ a, x' a ≤ 1) (h : x ≤ x') :
    survivalStep w c x ≤ survivalStep w c x' := fun a => by
  unfold survivalStep
  split_ifs
  · exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (someChild_mono rfl hx' (fun y => h _) p) (hw0 _ p).le
  · exact le_rfl

/-- The probability of surviving `k` generations decreases in `k`. Here the offspring probabilities
`w` are positive and sum to one at each index. -/
theorem antitone_survival : Antitone (survival w c) :=
  antitone_nat_of_succ_le fun k => by
    induction k with
    | zero =>
      intro a
      by_cases h : 0 ≤ a.1
      · exact (survival_mem hw0 hw1 1 a).2.trans (by simp [survival, h])
      · simp [survival, survivalStep, h]
    | succ k ih => exact survivalStep_mono hw0 (fun a => (survival_mem hw0 hw1 k a).2) ih

/-- The probability of surviving `k` generations is nondecreasing in the level. Here the offspring
probabilities `w` are positive and sum to one at each index. -/
theorem survival_mono_level (k : ℕ) {n m : ℤ} (h : n ≤ m) (φ : Φ) :
    survival w c k (n, φ) ≤ survival w c k (m, φ) := by
  induction k generalizing n m φ with
  | zero =>
    simp only [survival]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans h) h2
    · exact zero_le_one
    · exact le_rfl
  | succ k ih =>
    simp only [survival, survivalStep]
    split_ifs with h1 h2 h2
    · exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
        (someChild_mono (a := (n, φ)) (a' := (m, φ)) rfl
          (fun b => (survival_mem hw0 hw1 k b).2) (fun y => ih (by simpa using h) _) p) (hw0 _ p).le
    · exact absurd (h1.trans h) h2
    · exact Finset.sum_nonneg fun p _ => mul_nonneg (hw0 _ p).le
        (someChild_mem (survival_mem hw0 hw1 k) (m, φ) p).1
    · exact le_rfl

theorem survivalLimit_le (k : ℕ) (a : ℤ × Φ) : survivalLimit w c a ≤ survival w c k a :=
  ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact (survival_mem hw0 hw1 k a).1⟩ k

theorem survivalLimit_mem (a : ℤ × Φ) : 0 ≤ survivalLimit w c a ∧ survivalLimit w c a ≤ 1 :=
  ⟨le_ciInf fun k => (survival_mem hw0 hw1 k a).1,
    (survivalLimit_le hw0 hw1 0 a).trans (survival_mem hw0 hw1 0 a).2⟩

theorem tendsto_survival (a : ℤ × Φ) :
    Tendsto (fun k => survival w c k a) atTop (𝓝 (survivalLimit w c a)) :=
  tendsto_atTop_ciInf (fun _ _ h => antitone_survival hw0 hw1 h a)
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (survival_mem hw0 hw1 k a).1⟩

theorem survivalLimit_mono_level {n m : ℤ} (h : n ≤ m) (φ : Φ) :
    survivalLimit w c (n, φ) ≤ survivalLimit w c (m, φ) :=
  le_ciInf fun k => (survivalLimit_le hw0 hw1 k _).trans (survival_mono_level hw0 hw1 k h φ)

theorem survivalLimit_of_neg {a : ℤ × Φ} (ha : a.1 < 0) : survivalLimit w c a = 0 :=
  le_antisymm ((survivalLimit_le hw0 hw1 0 a).trans (by simp [survival, not_le.2 ha]))
    (survivalLimit_mem hw0 hw1 a).1

/-- **The survival limit solves the survival recursion.** Here the offspring probabilities `w` are
positive and sum to one at each index. -/
theorem survivalLimit_eq_step (a : ℤ × Φ) :
    survivalLimit w c a = survivalStep w c (survivalLimit w c) a := by
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (tendsto_survival hw0 hw1 a)) ?_
  change Tendsto (fun k => survivalStep w c (survival w c k) a) atTop _
  unfold survivalStep someChild
  split_ifs
  · exact tendsto_finsetSum _ fun p _ => ((tendsto_finsetProd _ fun y _ =>
      ((tendsto_survival hw0 hw1 _).const_sub 1).pow _).const_sub 1).const_mul _
  · exact tendsto_const_nhds

/-- A function at most one at levels `≥ 0`, at most zero below, and below its image under the
survival recursion lies below the survival limit. Here the offspring probabilities `w` are positive
and sum to one at each index. -/
theorem le_survivalLimit {g : ℤ × Φ → ℝ} (hg0 : ∀ a, g a ≤ if 0 ≤ a.1 then 1 else 0)
    (hg : g ≤ survivalStep w c g) : g ≤ survivalLimit w c := fun a => by
  have h : ∀ k, g ≤ survival w c k := fun k => by
    induction k with
    | zero => exact hg0
    | succ k ih =>
      exact hg.trans (survivalStep_mono hw0 (fun a => (survival_mem hw0 hw1 k a).2) ih)
  exact le_ciInf fun k => h k a

/-- **A set of positions no offspring type leaves entirely**: if at every position of `N`, all at
levels `≥ 0`, every offspring type has a child in `N`, the survival limit is one on `N`. Here the
offspring probabilities `w` are positive and sum to one at each index. -/
theorem survival_eq_one_of_closed {N : Set (ℤ × Φ)} (hN0 : ∀ a ∈ N, 0 ≤ a.1)
    (hN : ∀ a ∈ N, ∀ p : P a.2, ∃ y, c a.2 p y ≠ 0 ∧ (a.1 + y.1, y.2) ∈ N) {a : ℤ × Φ}
    (ha : a ∈ N) : survivalLimit w c a = 1 := by
  classical
  refine le_antisymm (survivalLimit_mem hw0 hw1 a).2 ?_
  have h := le_survivalLimit (c := c) hw0 hw1 (g := fun a => if a ∈ N then 1 else 0) (fun a => ?_)
    (fun a => ?_) a
  · simpa [ha] using h
  · by_cases h : a ∈ N
    · simp [h, hN0 a h]
    · simp only [h, if_false]; split_ifs <;> simp
  · have hx : ∀ a : ℤ × Φ, 0 ≤ (if a ∈ N then (1 : ℝ) else 0) ∧
        (if a ∈ N then (1 : ℝ) else 0) ≤ 1 := fun a => by split_ifs <;> simp
    by_cases h : a ∈ N
    · simp only [h, if_true, survivalStep, hN0 a h]
      refine (hw1 a.2).symm.le.trans
        (Finset.sum_le_sum fun p _ => le_mul_of_one_le_right (hw0 _ p).le ?_)
      obtain ⟨y, hy, hyN⟩ := hN a h p
      exact le_trans (if_pos hyN).ge (le_someChild hx a p hy)
    · simp only [h, if_false]
      exact (survivalStep_mem hw0 hw1 hx a).1

/-! ### Extinction from a certificate -/

open scoped Classical in
/-- **Extinction from a superharmonic function with finite sublevel sets**: `A` a set of positions
at levels `≥ 0`, the survival limit zero at the children outside `A` and below one on `A`; `W > 0`
on `A` with finite sublevel sets and mean over the children in `A` at most its value. Then the
survival limit is zero on `A`. Here the offspring probabilities `w` are positive and sum to one at
each index. -/
theorem survivalLimit_eq_zero_of_superharmonic {A : Set (ℤ × Φ)} {W : ℤ × Φ → ℝ}
    (hA : ∀ a ∈ A, 0 ≤ a.1) (hlt : ∀ a ∈ A, survivalLimit w c a < 1) (hW0 : ∀ a ∈ A, 0 < W a)
    (hfin : ∀ r : ℝ, {a | a ∈ A ∧ W a ≤ r}.Finite)
    (hout : ∀ a ∈ A, ∀ (p : P a.2) y, c a.2 p y ≠ 0 → (a.1 + y.1, y.2) ∉ A →
      survivalLimit w c (a.1 + y.1, y.2) = 0)
    (hW : ∀ a ∈ A, ∑ p, w a.2 p * ∑ y ∈ (c a.2 p).support, (c a.2 p y : ℝ) *
      (if (a.1 + y.1, y.2) ∈ A then W (a.1 + y.1, y.2) else 0) ≤ W a) :
    ∀ a ∈ A, survivalLimit w c a = 0 := by
  rcases GaltonWatson.eq_zero_or_exists_closed_of_superharmonic
      (P := fun a : ℤ × Φ => P a.2) (w := fun a p => w a.2 p) (c := fun a p => c a.2 p)
      (child := fun a y => (a.1 + y.1, y.2)) (x := survivalLimit w c) (W := W) (A := A)
      (fun a p => hw0 _ p) (fun a => hw1 _) (survivalLimit_mem hw0 hw1) hW0 hfin hout
      (fun a ha => by
        refine (survivalLimit_eq_step hw0 hw1 a).le.trans ?_
        simp [survivalStep, hA a ha, someChild]) hW with h | ⟨N, hNA, ⟨a, ha⟩, m, -, hN⟩
  · exact h
  · refine absurd (survival_eq_one_of_closed hw0 hw1 (fun a ha => hA a (hNA ha)) (fun a ha p => ?_)
      ha) (hlt a (hNA ha)).ne
    obtain ⟨i, hi, hiN, -⟩ := (hN a ha).2 p
    exact ⟨i, by rw [hi]; exact one_ne_zero, hiN⟩

variable [Finite Φ] {C : Set Φ} (hlt : ∀ n, ∀ φ ∈ C, survivalLimit w c (n, φ) < 1)
  (hout : ∀ φ ∈ C, ∀ (p : P φ) y, c φ p y ≠ 0 → y.2 ∉ C → ∀ n, survivalLimit w c (n, y.2) = 0)

include hlt hout

/-- **Extinction from an exponential**: over a set `C` of indices whose other children die out, if
`Σ_p w_p Σ_{ψ ∈ C} c_p(j, ψ) z^j v(ψ) ≤ v(φ)` on `C` for some `z > 1` and `v > 0`, the survival
limit is zero over `C` at every level. Here the offspring probabilities `w` are positive and sum to
one at each index, and the survival limit is below one over `C` at every level. -/
theorem survivalLimit_eq_zero_of_expMean_le {z : ℝ} (hz : 1 < z) {v : Φ → ℝ} (hv : ∀ φ, 0 < v φ)
    (h : ∀ φ ∈ C, expMean w c C z v φ ≤ v φ) (n : ℤ) {φ : Φ} (hφ : φ ∈ C) :
    survivalLimit w c (n, φ) = 0 := by
  classical
  have hz0 : 0 < z := zero_lt_one.trans hz
  rcases lt_or_ge n 0 with hn | hn
  · exact survivalLimit_of_neg hw0 hw1 hn
  refine survivalLimit_eq_zero_of_superharmonic hw0 hw1 (A := {a | 0 ≤ a.1 ∧ a.2 ∈ C})
    (W := fun a => z ^ a.1 * v a.2) (fun a ha => ha.1) (fun a ha => hlt a.1 a.2 ha.2)
    (fun a _ => mul_pos (zpow_pos hz0 _) (hv _)) (fun r => ?_) (fun a ha p y hy hya => ?_)
    (fun a ha => ?_) (n, φ) ⟨hn, hφ⟩
  · -- finite sublevel sets
    have : Nonempty Φ := ⟨φ⟩
    obtain ⟨φ₀, h0⟩ := Finite.exists_min v
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (r / v φ₀) hz
    refine ((Set.finite_Icc (0 : ℤ) N).prod (Set.finite_univ (α := Φ))).subset ?_
    rintro ⟨m, ψ⟩ ⟨⟨hm, -⟩, hle⟩
    refine ⟨⟨hm, ?_⟩, Set.mem_univ _⟩
    by_contra hmN
    have h1 : z ^ (N : ℤ) ≤ z ^ m := zpow_le_zpow_right₀ hz.le (not_le.1 hmN).le
    rw [zpow_natCast] at h1
    rw [div_lt_iff₀ (hv φ₀)] at hN
    have h2 : z ^ N * v φ₀ ≤ z ^ m * v ψ :=
      mul_le_mul h1 (h0 ψ) (hv φ₀).le (zpow_pos hz0 _).le
    exact absurd (hN.trans_le h2) (not_lt.2 hle)
  · by_cases hyC : y.2 ∈ C
    · exact survivalLimit_of_neg hw0 hw1 (not_le.1 fun h => hya ⟨h, hyC⟩)
    · exact hout a.2 ha.2 p y hy hyC _
  · have h1 := mul_le_mul_of_nonneg_left (h a.2 ha.2) (zpow_pos hz0 a.1).le
    refine le_trans ?_ h1
    rw [expMean, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    refine (mul_le_mul_of_nonneg_left ?_ (hw0 _ p).le).trans_eq (mul_left_comm _ _ _)
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hyC : y.2 ∈ C
    · rw [if_pos hyC]
      by_cases hl : 0 ≤ a.1 + y.1
      · rw [if_pos ⟨hl, hyC⟩, zpow_add₀ hz0.ne']
        exact le_of_eq (by ring)
      · rw [if_neg fun h => hl h.1, mul_zero]
        have := hv y.2
        positivity
    · rw [if_neg hyC, if_neg fun h => hyC h.2, mul_zero]

/-- **Extinction from a corrected displacement**: over a set `C` of indices whose other children die
out, if every offspring type over `C` has one child in `C` and
`Σ_p w_p Σ_{ψ ∈ C} c_p(j, ψ) (j + f(ψ)) ≤ f(φ)` on `C`, the survival limit is zero over `C` at every
level. Here the offspring probabilities `w` are positive and sum to one at each index, and the
survival limit is below one over `C` at every level. -/
theorem survivalLimit_eq_zero_of_levelMean_le (hC : IsUnaryOn c C) {f : Φ → ℝ}
    (h : ∀ φ ∈ C, levelMean w c C f φ ≤ f φ) (n : ℤ) {φ : Φ} (hφ : φ ∈ C) :
    survivalLimit w c (n, φ) = 0 := by
  classical
  rcases lt_or_ge n 0 with hn | hn
  · exact survivalLimit_of_neg hw0 hw1 hn
  have : Fintype Φ := Fintype.ofFinite Φ
  set B : ℝ := ∑ φ, |f φ| with hB
  have hfB : ∀ φ, |f φ| ≤ B := fun φ =>
    Finset.single_le_sum (f := fun φ => |f φ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ φ)
  obtain ⟨J, hJ⟩ := exists_abs_displacement_le c
  refine survivalLimit_eq_zero_of_superharmonic hw0 hw1 (A := {a | 0 ≤ a.1 ∧ a.2 ∈ C})
    (W := fun a => a.1 + f a.2 + B + J + 1) (fun a ha => ha.1) (fun a ha => hlt a.1 a.2 ha.2)
    (fun a ha => ?_) (fun r => ?_) (fun a ha p y hy hya => ?_)
    (fun a ha => ?_) (n, φ) ⟨hn, hφ⟩
  · have h1 : (0 : ℝ) ≤ a.1 := by exact_mod_cast ha.1
    have := (abs_le.1 (hfB a.2)).1
    have : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt r
    refine ((Set.finite_Icc (0 : ℤ) N).prod (Set.finite_univ (α := Φ))).subset ?_
    rintro ⟨m, ψ⟩ ⟨⟨hm, -⟩, hle⟩
    refine ⟨⟨hm, ?_⟩, Set.mem_univ _⟩
    have h1 := (abs_le.1 (hfB ψ)).1
    have h3 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    have h2 : (m : ℝ) ≤ N := by simp only at hle; linarith
    exact_mod_cast h2
  · by_cases hyC : y.2 ∈ C
    · exact survivalLimit_of_neg hw0 hw1 (not_le.1 fun h => hya ⟨h, hyC⟩)
    · exact hout a.2 ha.2 p y hy hyC _
  · have h1 : ∑ p, w a.2 p * ∑ y ∈ (c a.2 p).support with y.2 ∈ C,
        (c a.2 p y : ℝ) * (a.1 + y.1 + f y.2 + B + J + 1) =
        levelMean w c C f a.2 + (a.1 + B + J + 1) := by
      have h2 : ∀ p, ∑ y ∈ (c a.2 p).support with y.2 ∈ C,
          (c a.2 p y : ℝ) * (a.1 + y.1 + f y.2 + B + J + 1) =
          ∑ y ∈ (c a.2 p).support with y.2 ∈ C, (c a.2 p y : ℝ) * (y.1 + f y.2) +
            (a.1 + B + J + 1) := fun p => by
        have h3 : ∑ y ∈ (c a.2 p).support with y.2 ∈ C, (c a.2 p y : ℝ) = 1 := by
          exact_mod_cast hC a.2 ha.2 p
        rw [← one_mul ((a.1 : ℝ) + B + J + 1), ← h3, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      simp only [h2, mul_add _ _ ((a.1 : ℝ) + B + J + 1), Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hw1, one_mul, levelMean]
    refine le_trans ?_ (show levelMean w c C f a.2 + (a.1 + B + J + 1) ≤ _ by
      have := h a.2 ha.2
      linarith)
    rw [← h1]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.sum_filter]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) (hw0 _ p).le
    by_cases hyC : y.2 ∈ C
    · rw [if_pos hyC]
      by_cases hl : 0 ≤ a.1 + y.1
      · rw [if_pos ⟨hl, hyC⟩]
        push_cast
        exact le_rfl
      · rw [if_neg fun h => hl h.1, mul_zero]
        have h2 : (-(J : ℝ)) ≤ y.1 := by
          exact_mod_cast (abs_le.1 (hJ a.2 p y (Finsupp.mem_support_iff.1 hy))).1
        have h3 := (abs_le.1 (hfB y.2)).1
        have h4 : (0 : ℝ) ≤ a.1 := by exact_mod_cast ha.1
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    · rw [if_neg hyC, if_neg fun h => hyC h.2, mul_zero]

omit hlt hout in
/-- **Extinction at `z = 1`**: over the class `C` of an index, whose children outside `C` die out,
if `Σ_p w_p Σ_{ψ ∈ C} c_p(j, ψ) v(ψ) ≤ v(φ)` on `C` for some `v > 0`, and the walk is not unary on
`C`, the survival limit is zero over `C` at every level. Here the offspring probabilities `w` are
positive and sum to one at each index. -/
theorem survivalLimit_eq_zero_of_expMean_one_le {φ₀ : Φ}
    (hout : ∀ φ ∈ indexClass c φ₀, ∀ (p : P φ) y, c φ p y ≠ 0 → y.2 ∉ indexClass c φ₀ →
      ∀ n, survivalLimit w c (n, y.2) = 0)
    (hC : ¬ IsUnaryOn c (indexClass c φ₀)) {v : Φ → ℝ} (hv : ∀ φ, 0 < v φ)
    (h : ∀ φ ∈ indexClass c φ₀, expMean w c (indexClass c φ₀) 1 v φ ≤ v φ) (n : ℤ) {φ : Φ}
    (hφ : φ ∈ indexClass c φ₀) : survivalLimit w c (n, φ) = 0 := by
  classical
  set C := indexClass c φ₀ with hCdef
  set x := survivalLimit w c
  have hx := survivalLimit_mem (c := c) hw0 hw1
  -- the limit at high levels
  set X : Φ → ℝ := fun φ => ⨆ m : ℕ, x (m, φ) with hX
  have hbdd : ∀ φ, BddAbove (Set.range fun m : ℕ => x (m, φ)) := fun φ =>
    ⟨1, by rintro _ ⟨m, rfl⟩; exact (hx _).2⟩
  have hXlim : ∀ φ, Tendsto (fun m : ℕ => x (m, φ)) atTop (𝓝 (X φ)) := fun φ =>
    tendsto_atTop_ciSup (fun m m' hmm => survivalLimit_mono_level hw0 hw1
      (by exact_mod_cast hmm) φ) (hbdd φ)
  have hxX : ∀ (m : ℤ) φ, x (m, φ) ≤ X φ := fun m φ =>
    (survivalLimit_mono_level hw0 hw1 (Int.self_le_toNat m) φ).trans (le_ciSup (hbdd φ) m.toNat)
  have hX01 : ∀ φ, 0 ≤ X φ ∧ X φ ≤ 1 := fun φ =>
    ⟨(hx (0, φ)).1.trans (hxX 0 φ), ciSup_le fun m => (hx _).2⟩
  have hXshift : ∀ (j : ℤ) φ, Tendsto (fun m : ℕ => x (m + j, φ)) atTop (𝓝 (X φ)) := by
    intro j φ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((hXlim φ).comp (tendsto_sub_atTop_nat j.natAbs)) tendsto_const_nhds ?_
      (.of_forall fun m => hxX _ φ)
    filter_upwards [eventually_ge_atTop j.natAbs] with m hle
    refine survivalLimit_mono_level hw0 hw1 ?_ φ
    simp only
    omega
  have hXeq : ∀ φ, X φ = ∑ p, w φ p * (1 - ∏ y ∈ (c φ p).support, (1 - X y.2) ^ c φ p y) := by
    intro φ
    refine tendsto_nhds_unique (hXlim φ) ?_
    have h1 : Tendsto (fun m : ℕ => ∑ p, w φ p * (1 - ∏ y ∈ (c φ p).support,
        (1 - x (m + y.1, y.2)) ^ c φ p y)) atTop
        (𝓝 (∑ p, w φ p * (1 - ∏ y ∈ (c φ p).support, (1 - X y.2) ^ c φ p y))) :=
      tendsto_finsetSum _ fun p _ => ((tendsto_finsetProd _ fun y _ =>
        ((hXshift _ _).const_sub 1).pow _).const_sub 1).const_mul _
    refine h1.congr fun m => ?_
    have h2 := survivalLimit_eq_step (c := c) hw0 hw1 (m, φ)
    rw [survivalStep, if_pos (by simp)] at h2
    exact h2.symm
  have hXchild : ∀ φ (p : P φ) y, c φ p y ≠ 0 → 0 < X y.2 → 0 < X φ := fun φ p y hy hpos => by
    have h1 := le_someChild (c := c) (x := fun a => X a.2) (fun a => hX01 a.2) (0, φ) p hy
    have h2 : 0 < w φ p * (1 - ∏ y ∈ (c φ p).support, (1 - X y.2) ^ c φ p y) :=
      mul_pos (hw0 φ p) (hpos.trans_le h1)
    rw [hXeq φ]
    refine h2.trans_le (Finset.single_le_sum (f := fun p => w φ p *
      (1 - ∏ y ∈ (c φ p).support, (1 - X y.2) ^ c φ p y)) (fun p _ => ?_) (Finset.mem_univ p))
    exact mul_nonneg (hw0 φ p).le
      (someChild_mem (c := c) (x := fun a => X a.2) (fun a => hX01 a.2) (0, φ) p).1
  suffices h0 : ∀ φ ∈ C, X φ = 0 from
    le_antisymm ((hxX n φ).trans (h0 φ hφ).le) (hx _).1
  rcases GaltonWatson.eq_zero_or_exists_closed_of_superharmonic (c := c) (w := w)
      (child := fun _ y => y.2) (x := X) (W := v) (A := C) hw0 hw1 hX01 (fun φ _ => hv φ)
      (fun r => Set.toFinite _) (fun φ hφ p y hy hyC => by
        simp only [hX]
        rw [show (fun m : ℕ => x ((m : ℤ), y.2)) = fun _ => 0 from
          funext fun m => hout φ hφ p y hy hyC m]
        exact ciSup_const)
      (fun φ _ => (hXeq φ).le) (fun φ hφ => by
        refine le_trans (le_of_eq ?_) (h φ hφ)
        rw [expMean]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_filter]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp) with h1 | ⟨N, hNC, ⟨ψ, hψ⟩, m, hm, hN⟩
  · exact h1
  · exfalso
    -- the limit is positive over the class
    have hpos : ∀ χ ∈ C, 0 < X χ := fun χ hχ => by
      obtain ⟨J, hJ⟩ := hχ.2.trans (hNC hψ).1
      refine indexClass_induction (M := fun _ ξ => 0 < X ξ → 0 < X χ) hχ id
        (fun _ ξ _ ih p y hy _ hyp => ih (hXchild ξ p y hy hyp)) hJ (hNC hψ) ?_
      rw [(hN ψ hψ).1]
      exact hm
    have huniq : ∀ χ ∈ N, ∀ p : P χ, ∃ i, c χ p i = 1 ∧ i.2 ∈ N ∧
        ∀ y, c χ p y ≠ 0 → y.2 ∈ C → y = i := fun χ hχ p => by
      obtain ⟨i, h1, h2, h3⟩ := (hN χ hχ).2 p
      refine ⟨i, h1, h2, fun y hy hyC => ?_⟩
      by_contra hne
      exact (hpos _ hyC).ne' (h3 y hy hne)
    have hall : ∀ χ ∈ C, χ ∈ N := fun χ hχ => by
      obtain ⟨J, hJ⟩ := (hNC hψ).2.trans hχ.1
      refine indexClass_induction (M := fun _ ξ => ξ ∈ N) (hNC hψ) hψ
        (fun _ ξ _ ih p y hy hyC => ?_) hJ hχ
      obtain ⟨i, -, h2, h3⟩ := huniq ξ ih p
      rw [h3 y hy hyC]
      exact h2
    refine hC fun χ hχ p => ?_
    obtain ⟨i, h1, h2, h3⟩ := huniq χ (hall χ hχ) p
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_filter.2
      ⟨Finsupp.mem_support_iff.2 (by rw [h1]; exact one_ne_zero), hNC h2⟩) fun y hy hyi =>
        absurd (h3 y (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hy).1)
          (Finset.mem_filter.1 hy).2) hyi, h1]

end Law

end KilledStripWalk
