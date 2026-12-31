/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.OrderClosed

/-!
# Basic feasible solutions of a linear program

For real matrices `A : Matrix κ ι ℝ`, `C : Matrix μ ι ℝ` and vectors `b`, `c`, the polyhedron
`{x : ι → ℝ | x ≥ 0, A x = b, C x ≤ c}` in the nonnegative orthant of the finite-dimensional space
`ι → ℝ` has finitely many extreme points, and a linear objective `x ↦ w ⬝ᵥ x` bounded above on a
nonempty such polyhedron attains its supremum at one of them. An extreme point `x` has at most
`|κ| + a(x)` positive entries, `a(x)` the number of inequality rows active at `x`
(`(C x)_j = c_j`); in particular at most `|κ| + |μ|` (the basic feasible solutions of linear
programming).

## Main definitions

* `BasicFeasibleSolution.feasibleSet` — the polyhedron `{x ≥ 0 : A x = b, C x ≤ c}`.

## Main results

* `BasicFeasibleSolution.mem_extremePoints_iff` — `x` is an extreme point exactly when it is
  feasible and the only direction `d` with `A d = 0`, `d_i = 0` wherever `x_i = 0`, and
  `(C d)_j = 0` on the active rows, is `d = 0`.
* `BasicFeasibleSolution.card_pos_le_of_mem_extremePoints` — an extreme point has at most
  `|κ| + a(x)` positive entries.
* `BasicFeasibleSolution.finite_extremePoints` — the polyhedron has finitely many extreme points.
* `BasicFeasibleSolution.exists_mem_extremePoints_le` — under an objective bounded above on the
  polyhedron, every feasible point is dominated by an extreme point.
* `BasicFeasibleSolution.exists_mem_extremePoints_isMaxOn` — an objective bounded above on a
  nonempty polyhedron attains its supremum at an extreme point.
* `BasicFeasibleSolution.exists_isMaxOn_card_pos_le` — it attains it at a point with at most
  `|κ| + |μ|` positive entries.

## Modeling decisions

* Coordinates are indexed by a finite type `ι`, equality rows by `κ`, inequality rows by `μ`; the
  matrices act by `Matrix.mulVec` and the objective is `w ⬝ᵥ x` (`dotProduct`). Inequalities on
  vectors are pointwise. Extreme points are Mathlib's `Set.extremePoints ℝ`.
* Boundedness of the objective is `BddAbove` of its image of the polyhedron; attainment is
  `IsMaxOn`.
* The positive entries are counted as `(Finset.univ.filter fun i => 0 < x i).card`, the active
  rows as `(Finset.univ.filter fun j => (C *ᵥ x) j = c j).card`.

## Scope

Only real scalars and only polyhedra in the nonnegative orthant (with the sign constraints
`x ≥ 0` every nonempty such polyhedron has an extreme point: `exists_mem_extremePoints_le` at the
zero objective). Unbounded objectives, duality, degeneracy and any algorithm are not treated.

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Chapter 8.

## Tags

linear programming, basic feasible solution, extreme point, vertex, polyhedron
-/

@[expose] public section

open Matrix Filter Topology

namespace BasicFeasibleSolution

variable {ι κ μ : Type*} [Fintype ι]

/-- **The polyhedron** `{x : ι → ℝ | x ≥ 0, A x = b, C x ≤ c}` of a linear program with equality
rows `A x = b` and inequality rows `C x ≤ c` in the nonnegative orthant. -/
def feasibleSet (A : Matrix κ ι ℝ) (b : κ → ℝ) (C : Matrix μ ι ℝ) (c : μ → ℝ) : Set (ι → ℝ) :=
  {x | 0 ≤ x ∧ A *ᵥ x = b ∧ C *ᵥ x ≤ c}

variable {A : Matrix κ ι ℝ} {b : κ → ℝ} {C : Matrix μ ι ℝ} {c : μ → ℝ}

/-- **A feasible point can be moved both ways along a tangent direction.** If `A d = 0`, `d`
vanishes where `x` does and `C d` vanishes on the rows active at `x`, then `x ± ε d` is feasible
for some `ε > 0`. -/
theorem exists_pos_add_smul_mem [Finite μ] {x d : ι → ℝ} (hx : x ∈ feasibleSet A b C c)
    (hA : A *ᵥ d = 0) (hz : ∀ i, x i = 0 → d i = 0)
    (ha : ∀ j, (C *ᵥ x) j = c j → (C *ᵥ d) j = 0) :
    ∃ ε : ℝ, 0 < ε ∧ x + ε • d ∈ feasibleSet A b C c ∧ x - ε • d ∈ feasibleSet A b C c := by
  obtain ⟨hx0, hxA, hxC⟩ := hx
  have hev : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ feasibleSet A b C c := by
    have hlin : ∀ (u v : ℝ), Tendsto (fun t : ℝ => u + t * v) (𝓝 0) (𝓝 u) := fun u v =>
      Continuous.tendsto' (f := fun t : ℝ => u + t * v)
        (continuous_const.add (continuous_id.mul continuous_const)) 0 u (by simp)
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ x i + t * d i := by
      refine Filter.eventually_all.2 fun i => ?_
      rcases (hx0 i).eq_or_lt with h | h
      · exact Filter.Eventually.of_forall fun t => by simp [← h, hz i h.symm]
      · exact ((hlin _ _).eventually_const_lt h).mono fun t ht => ht.le
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, (C *ᵥ x) j + t * (C *ᵥ d) j ≤ c j := by
      refine Filter.eventually_all.2 fun j => ?_
      rcases (hxC j).eq_or_lt with h | h
      · exact Filter.Eventually.of_forall fun t => by simp [h, ha j h]
      · exact ((hlin _ _).eventually_lt_const h).mono fun t ht => ht.le
    filter_upwards [h1, h2] with t ht1 ht2
    refine ⟨fun i => by simpa using ht1 i, ?_, fun j => ?_⟩
    · rw [mulVec_add, mulVec_smul, hA, smul_zero, add_zero, hxA]
    · simpa [mulVec_add, mulVec_smul] using ht2 j
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, by positivity, hball ?_, ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  · have := hball (y := -(ε / 2)) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
      linarith)
    simpa [neg_smul, ← sub_eq_add_neg] using this

/-- **Extreme points are the points with no tangent direction.** A point `x` is an extreme point
of the polyhedron exactly when it is feasible and every `d` with `A d = 0`, vanishing where `x`
vanishes, and with `(C d)_j = 0` on every row active at `x`, is zero. -/
theorem mem_extremePoints_iff [Finite μ] {x : ι → ℝ} :
    x ∈ (feasibleSet A b C c).extremePoints ℝ ↔ x ∈ feasibleSet A b C c ∧
      ∀ d : ι → ℝ, A *ᵥ d = 0 → (∀ i, x i = 0 → d i = 0) →
        (∀ j, (C *ᵥ x) j = c j → (C *ᵥ d) j = 0) → d = 0 := by
  constructor
  · intro hx
    refine ⟨hx.1, fun d hA hz ha => ?_⟩
    obtain ⟨ε, hε, hp', hm'⟩ := exists_pos_add_smul_mem hx.1 hA hz ha
    have hseg : x ∈ openSegment ℝ (x - ε • d) (x + ε • d) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring⟩
    have := ((mem_extremePoints.1 hx).2 _ hm' _ hp' hseg).2
    have hd : ε • d = 0 := by simpa using this
    exact (smul_eq_zero.1 hd).resolve_left hε.ne'
  · rintro ⟨hx, hd⟩
    refine mem_extremePoints_iff_left.2 ⟨hx, fun x₁ h₁ x₂ h₂ hseg => ?_⟩
    obtain ⟨s, t, hs, ht, hst, hxa⟩ := hseg
    have key := hd (x₁ - x) ?_ ?_ ?_
    · exact sub_eq_zero.1 key
    · rw [mulVec_sub, h₁.2.1, hx.2.1, sub_self]
    · intro i hi
      have h := congrFun hxa i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      have h1 := h₁.1 i
      have h2 := h₂.1 i
      simp only [Pi.zero_apply] at h1 h2
      have : x₁ i = 0 := by nlinarith
      simp [this, hi]
    · intro j hj
      have h := congrFun (congrArg (C *ᵥ ·) hxa) j
      simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      have h1 := h₁.2.2 j
      have h2 := h₂.2.2 j
      have : (C *ᵥ x₁) j = c j := by
        by_contra hne
        have hlt := lt_of_le_of_ne h1 hne
        have hc : c j = s * c j + t * c j := by rw [← add_mul, hst, one_mul]
        nlinarith [mul_pos hs (sub_pos.2 hlt), mul_nonneg ht.le (sub_nonneg.2 h2)]
      rw [mulVec_sub, Pi.sub_apply, this, hj, sub_self]

/-- **An extreme point has at most `|κ| + a(x)` positive entries**, `|κ|` the number of equality
rows and `a(x)` the number of inequality rows active at `x`. -/
theorem card_pos_le_of_mem_extremePoints [Fintype κ] [Fintype μ] {x : ι → ℝ}
    (hx : x ∈ (feasibleSet A b C c).extremePoints ℝ) :
    (Finset.univ.filter fun i => 0 < x i).card ≤
      Fintype.card κ + (Finset.univ.filter fun j => (C *ᵥ x) j = c j).card := by
  classical
  obtain ⟨hxP, hd⟩ := mem_extremePoints_iff.1 hx
  let L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) × ({i // x i = 0} → ℝ) × ({j // (C *ᵥ x) j = c j} → ℝ) :=
    { toFun := fun d => (A *ᵥ d, fun i => d i.1, fun j => (C *ᵥ d) j.1)
      map_add' := fun d e => by ext <;> simp [mulVec_add]
      map_smul' := fun r d => by ext <;> simp [mulVec_smul] }
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d h
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at h
    obtain ⟨hA, hz, ha⟩ := h
    exact hd d hA (fun i hi => congrFun hz ⟨i, hi⟩) fun j hj => congrFun ha ⟨j, hj⟩
  have hrank := LinearMap.finrank_le_finrank_of_injective hL
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
    at hrank
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i => 0 < x i)
  have hzero : (Finset.univ.filter fun i => ¬ 0 < x i) = Finset.univ.filter fun i => x i = 0 :=
    Finset.filter_congr fun i _ => ⟨fun h => le_antisymm (not_lt.1 h) (hxP.1 i),
      fun h => by simp [h]⟩
  rw [hzero, Finset.card_univ] at hsplit
  omega

/-- **The polyhedron has finitely many extreme points**: an extreme point is determined by the
coordinates where it vanishes and the rows active at it. -/
theorem finite_extremePoints [Finite μ] : ((feasibleSet A b C c).extremePoints ℝ).Finite := by
  classical
  have := Fintype.ofFinite μ
  refine Set.Finite.of_finite_image (f := fun x : ι → ℝ =>
    ((Finset.univ.filter fun i => x i = 0), (Finset.univ.filter fun j => (C *ᵥ x) j = c j)))
    (Set.toFinite _) fun x hx y hy hxy => ?_
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨hz, ha⟩ := hxy
  have hyP := (mem_extremePoints_iff.1 hy).1
  refine sub_eq_zero.1 ((mem_extremePoints_iff.1 hx).2 (x - y) ?_ ?_ ?_)
  · rw [mulVec_sub, (mem_extremePoints_iff.1 hx).1.2.1, hyP.2.1, sub_self]
  · intro i hi
    have : i ∈ Finset.univ.filter fun i => y i = 0 := hz ▸ by simp [hi]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    simp [hi, this]
  · intro j hj
    have : j ∈ Finset.univ.filter fun j => (C *ᵥ y) j = c j := ha ▸ by simp [hj]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    rw [mulVec_sub, Pi.sub_apply, hj, this, sub_self]

/-- **Every feasible point is dominated by an extreme point.** If the objective `x ↦ w ⬝ᵥ x` is
bounded above on the polyhedron, every feasible `x` has an extreme point `y` with
`w ⬝ᵥ x ≤ w ⬝ᵥ y`: move along a tangent direction that does not decrease the objective until a
new constraint becomes tight. -/
theorem exists_mem_extremePoints_le [Finite μ] (w : ι → ℝ)
    (hbdd : BddAbove ((fun y => w ⬝ᵥ y) '' feasibleSet A b C c)) {x : ι → ℝ}
    (hx : x ∈ feasibleSet A b C c) :
    ∃ y ∈ (feasibleSet A b C c).extremePoints ℝ, w ⬝ᵥ x ≤ w ⬝ᵥ y := by
  classical
  have := Fintype.ofFinite μ
  obtain ⟨M, hM⟩ := hbdd
  -- the slacks of the sign constraints and of the inequality rows, and their linear parts
  let sl : (ι → ℝ) → ι ⊕ μ → ℝ := fun y => Sum.elim y (c - C *ᵥ y)
  let ln : (ι → ℝ) → ι ⊕ μ → ℝ := fun d => Sum.elim d (-(C *ᵥ d))
  have hsl : ∀ (y d : ι → ℝ) (t : ℝ) (k : ι ⊕ μ), sl (y + t • d) k = sl y k + t * ln d k := by
    intro y d t k
    cases k with
    | inl i => simp [sl, ln]
    | inr j => simp [sl, ln, mulVec_add, mulVec_smul]; ring
  have hmem : ∀ y, y ∈ feasibleSet A b C c ↔ A *ᵥ y = b ∧ ∀ k, 0 ≤ sl y k := by
    intro y
    simp only [feasibleSet, Set.mem_ofPred_eq, Sum.forall, sl, Sum.elim_inl, Sum.elim_inr,
      Pi.sub_apply, sub_nonneg, Pi.le_def, Pi.zero_apply]
    tauto
  have hext : ∀ y ∈ feasibleSet A b C c, (∀ d, A *ᵥ d = 0 → (∀ k, sl y k = 0 → ln d k = 0) →
      d = 0) → y ∈ (feasibleSet A b C c).extremePoints ℝ := by
    intro y hy hd
    refine mem_extremePoints_iff.2 ⟨hy, fun d hA hz ha => hd d hA fun k hk => ?_⟩
    cases k with
    | inl i => exact hz i hk
    | inr j =>
      simp only [sl, ln, Sum.elim_inr, Pi.sub_apply, Pi.neg_apply, neg_eq_zero,
        sub_eq_zero] at hk ⊢
      exact ha j hk.symm
  suffices H : ∀ n, ∀ x ∈ feasibleSet A b C c,
      (Finset.univ.filter fun k => sl x k ≠ 0).card = n →
      ∃ y ∈ (feasibleSet A b C c).extremePoints ℝ, w ⬝ᵥ x ≤ w ⬝ᵥ y from H _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn
  by_cases hb : ∀ d, A *ᵥ d = 0 → (∀ k, sl x k = 0 → ln d k = 0) → d = 0
  · exact ⟨x, hext x hx hb, le_rfl⟩
  simp only [not_forall] at hb
  obtain ⟨d₀, hA₀, hk₀, hne₀⟩ := hb
  have hxP := (hmem x).1 hx
  -- a tangent direction not decreasing the objective along which some constraint tightens
  have hdir : ∃ d : ι → ℝ, A *ᵥ d = 0 ∧ (∀ k, sl x k = 0 → ln d k = 0) ∧ 0 ≤ w ⬝ᵥ d ∧
      ∃ k, ln d k < 0 := by
    have hneg : ∀ d : ι → ℝ, ln (-d) = -ln d := fun d => by
      funext k; cases k <;> simp [ln, mulVec_neg]
    obtain ⟨d₁, hA₁, hk₁, hw₁, hne₁⟩ : ∃ d₁ : ι → ℝ, A *ᵥ d₁ = 0 ∧
        (∀ k, sl x k = 0 → ln d₁ k = 0) ∧ 0 ≤ w ⬝ᵥ d₁ ∧ d₁ ≠ 0 := by
      rcases le_total 0 (w ⬝ᵥ d₀) with h | h
      · exact ⟨d₀, hA₀, hk₀, h, hne₀⟩
      · refine ⟨-d₀, by rw [mulVec_neg, hA₀, neg_zero], fun k hk => ?_, by
          rw [dotProduct_neg]; linarith, neg_ne_zero.2 hne₀⟩
        rw [hneg, Pi.neg_apply, hk₀ k hk, neg_zero]
    by_cases hblk : ∃ k, ln d₁ k < 0
    · exact ⟨d₁, hA₁, hk₁, hw₁, hblk⟩
    simp only [not_exists, not_lt] at hblk
    -- the whole ray is feasible, so the objective cannot increase along it
    have hray : ∀ t : ℝ, 0 ≤ t → x + t • d₁ ∈ feasibleSet A b C c := fun t ht =>
      (hmem _).2 ⟨by rw [mulVec_add, mulVec_smul, hA₁, smul_zero, add_zero, hxP.1],
        fun k => by rw [hsl]; exact add_nonneg (hxP.2 k) (mul_nonneg ht (hblk k))⟩
    have hw0 : w ⬝ᵥ d₁ = 0 := by
      refine le_antisymm (not_lt.1 fun hpos => ?_) hw₁
      have hxM : w ⬝ᵥ x ≤ M := hM ⟨x, hx, rfl⟩
      have ht : 0 ≤ (M - w ⬝ᵥ x + 1) / (w ⬝ᵥ d₁) := div_nonneg (by linarith) hpos.le
      have h := hM ⟨_, hray _ ht, rfl⟩
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h
      rw [div_mul_cancel₀ _ hpos.ne'] at h
      linarith
    obtain ⟨k, hk⟩ : ∃ k, ln d₁ k ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hne₁ (funext fun i => hall (.inl i))
    refine ⟨-d₁, by rw [mulVec_neg, hA₁, neg_zero], fun k hk => ?_, by
      rw [dotProduct_neg, hw0, neg_zero], k, ?_⟩
    · rw [hneg, Pi.neg_apply, hk₁ k hk, neg_zero]
    · rw [hneg, Pi.neg_apply, neg_lt_zero]
      exact lt_of_le_of_ne (hblk k) (Ne.symm hk)
  obtain ⟨d, hA, hk, hw, k₀, hk₀⟩ := hdir
  -- the largest step keeping every constraint
  obtain ⟨k₁, hk₁B, hmin⟩ := (Finset.univ.filter fun k => ln d k < 0).exists_min_image
    (fun k => sl x k / -ln d k) ⟨k₀, by simp [hk₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁B hmin
  set t := sl x k₁ / -ln d k₁ with ht_def
  have hrate : 0 < -ln d k₁ := neg_pos.2 hk₁B
  have ht : 0 ≤ t := div_nonneg (hxP.2 k₁) hrate.le
  have hyP : x + t • d ∈ feasibleSet A b C c := by
    refine (hmem _).2 ⟨by rw [mulVec_add, mulVec_smul, hA, smul_zero, add_zero, hxP.1],
      fun k => ?_⟩
    rw [hsl]
    rcases le_or_gt 0 (ln d k) with h | h
    · exact add_nonneg (hxP.2 k) (mul_nonneg ht h)
    · have h' := (le_div_iff₀ (neg_pos.2 h)).1 (hmin k h)
      rw [mul_neg] at h'
      linarith
  have hlt : (Finset.univ.filter fun k => sl (x + t • d) k ≠ 0).card < n := by
    rw [← hn]
    refine Finset.card_lt_card ⟨fun k => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hy hx0
      exact hy (by rw [hsl, hx0, hk k hx0, mul_zero, add_zero])
    · have hx₁ : sl x k₁ ≠ 0 := fun h0 => hk₁B.ne (hk k₁ h0)
      have := hsub (by simpa using hx₁)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      apply this
      rw [hsl, ht_def, div_mul_eq_mul_div, mul_div_assoc, div_neg, div_self hk₁B.ne]
      ring
  obtain ⟨z, hz, hwz⟩ := ih _ hlt _ hyP rfl
  refine ⟨z, hz, le_trans ?_ hwz⟩
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith [mul_nonneg ht hw]

/-- **A bounded objective attains its supremum at an extreme point.** If the polyhedron is
nonempty and `x ↦ w ⬝ᵥ x` is bounded above on it, some extreme point maximises it. -/
theorem exists_mem_extremePoints_isMaxOn [Finite μ] (w : ι → ℝ)
    (hne : (feasibleSet A b C c).Nonempty)
    (hbdd : BddAbove ((fun y => w ⬝ᵥ y) '' feasibleSet A b C c)) :
    ∃ x ∈ (feasibleSet A b C c).extremePoints ℝ,
      IsMaxOn (fun y => w ⬝ᵥ y) (feasibleSet A b C c) x := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨y₀, hy₀, -⟩ := exists_mem_extremePoints_le w hbdd hx₀
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image _ (fun y => w ⬝ᵥ y) finite_extremePoints
    ⟨y₀, hy₀⟩
  refine ⟨x, hx, fun y hy => ?_⟩
  obtain ⟨z, hz, hyz⟩ := exists_mem_extremePoints_le w hbdd hy
  exact hyz.trans (hmax z hz)

/-- **The basic feasible solutions.** If the polyhedron is nonempty and `x ↦ w ⬝ᵥ x` is bounded
above on it, the supremum is attained at a point with at most `|κ| + |μ|` positive entries, the
number of equality rows plus the number of inequality rows. -/
theorem exists_isMaxOn_card_pos_le [Fintype κ] [Fintype μ] (w : ι → ℝ)
    (hne : (feasibleSet A b C c).Nonempty)
    (hbdd : BddAbove ((fun y => w ⬝ᵥ y) '' feasibleSet A b C c)) :
    ∃ x ∈ feasibleSet A b C c, IsMaxOn (fun y => w ⬝ᵥ y) (feasibleSet A b C c) x ∧
      (Finset.univ.filter fun i => 0 < x i).card ≤ Fintype.card κ + Fintype.card μ := by
  obtain ⟨x, hx, hmax⟩ := exists_mem_extremePoints_isMaxOn w hne hbdd
  refine ⟨x, hx.1, hmax, (card_pos_le_of_mem_extremePoints hx).trans ?_⟩
  exact Nat.add_le_add_left (Finset.card_le_univ _) _

end BasicFeasibleSolution
