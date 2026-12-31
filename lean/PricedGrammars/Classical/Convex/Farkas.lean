/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Farkas' lemma over an ordered field

Over a linearly ordered field, a linear functional that is nonnegative wherever finitely many
linear functionals are all nonnegative is a nonnegative combination of them. The proof is pure
linear algebra (Bartl's argument): induction on the number of constraints, eliminating one
constraint along a point where the functional is negative. No topology, no closedness of cones and
no finite dimension is used.

Read through a bilinear pairing, the same statement says that a finitely generated pointed cone
is its own double dual up to the kernel of the pairing.

## Main results

* `LinearMap.exists_nonneg_eq_sum_of_forall_nonneg_fin` — Farkas' lemma for constraints indexed by
  `Fin m`;
* `LinearMap.exists_nonneg_eq_sum_of_forall_nonneg` — Farkas' lemma for constraints indexed by any
  finite type;
* `PointedCone.FG.dual_flip_dual_eq_sup_ker` — for any pairing `p`, the double dual of a finitely
  generated cone `C` is `C ⊔ ker p`;
* `PointedCone.FG.dual_flip_dual` — for a pairing injective in its first argument, a finitely
  generated cone equals its double dual;
* `PointedCone.mem_hull_range_iff_forall_nonneg` — under the same injectivity, membership in the
  cone hull of a finite family is tested by the functionals nonnegative on the family;
* `Finset.exists_pos_sum_eq_and_sum_mul_eq_zero` — a real vector with a strictly positive and a
  strictly
  negative entry is annihilated by a strictly positive vector of any prescribed positive total;
* `Finset.exists_pos_sum_div_eq_card_div_iff` — for positive `w` and `e > 0` on a finite index type
  of
  size `n`, a strictly positive `m` with `Σ m = n` and `Σ m/w = n/e` exists iff some `w` is below
  `e` and some above, or every `w` equals `e`.

## Modeling decisions

* Scalars form a linearly ordered field `𝕜` (`Field`, `LinearOrder`, `IsStrictOrderedRing`);
  modules are arbitrary, of any dimension.
* Functionals are linear maps `E →ₗ[𝕜] 𝕜`; the conclusion of Farkas' lemma is stated pointwise,
  `f x = Σ_i z_i·b_i x` for every `x`, with `z ≥ 0`. Equality constraints are expressed as two
  opposite inequality constraints.
* The cone forms use Mathlib's algebraic dual `PointedCone.dual` of a bilinear pairing
  `p : M →ₗ[𝕜] N →ₗ[𝕜] 𝕜`; the kernel of `p` enters as a pointed cone through
  `PointedCone.ofSubmodule`.

## Scope

The two statements on positive annihilators are over `ℝ` with an explicit construction; they do
not go through Farkas' lemma. Only the homogeneous form is stated (no inhomogeneous right-hand
sides, no strict inequalities, no matrix alternative). Only finitely generated cones are treated;
the Minkowski–Weyl theorem (finitely generated equals dually finitely generated in finite
dimension) is not proved here.

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, §7.3.
* D. Bartl, *Farkas' Lemma, other theorems of the alternative, and linear programming in
  infinite-dimensional spaces: a purely linear-algebraic approach*, Linear Multilinear Algebra
  55 (2007), 327–353.

## Tags

Farkas lemma, theorem of the alternative, linear inequalities, duality, polyhedral cone
-/

@[expose] public section

namespace LinearMap

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- **Farkas' lemma, finitely many constraints** (`Fin m`-indexed form): a linear functional that is
nonnegative wherever the functionals `b i` are is a nonnegative combination of them. -/
theorem exists_nonneg_eq_sum_of_forall_nonneg_fin {m : ℕ} (b : Fin m → E →ₗ[𝕜] 𝕜)
    (f : E →ₗ[𝕜] 𝕜) (h : ∀ x, (∀ i, 0 ≤ b i x) → 0 ≤ f x) :
    ∃ z : Fin m → 𝕜, (∀ i, 0 ≤ z i) ∧ ∀ x, f x = ∑ i, z i * b i x := by
  induction m generalizing f with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, fun x => ?_⟩
    have h1 := h x fun i => i.elim0
    have h2 := h (-x) fun i => i.elim0
    rw [map_neg] at h2
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    linarith
  | succ m ih =>
    by_cases H : ∀ x, (∀ i : Fin m, 0 ≤ b i.succ x) → 0 ≤ f x
    · obtain ⟨z, hz, hf⟩ := ih (fun i => b i.succ) f H
      refine ⟨Fin.cons 0 z, fun i => Fin.cases le_rfl (fun j => hz j) i, fun x => ?_⟩
      rw [Fin.sum_univ_succ, hf x]
      simp
    push Not at H
    obtain ⟨x₀, hx₀, hf₀⟩ := H
    have hc : b 0 x₀ < 0 := by
      by_contra hc
      push Not at hc
      refine (not_le.2 hf₀) (h x₀ fun i => Fin.cases hc (fun j => hx₀ j) i)
    set c := b 0 x₀ with hcdef
    set g : Fin m → E →ₗ[𝕜] 𝕜 := fun i => b i.succ - (b i.succ x₀ / c) • b 0 with hg
    set k : E →ₗ[𝕜] 𝕜 := f - (f x₀ / c) • b 0 with hk
    have H' : ∀ x, (∀ i, 0 ≤ g i x) → 0 ≤ k x := by
      intro x hx
      set x' := x - (b 0 x / c) • x₀ with hx'
      have hb0 : b 0 x' = 0 := by
        rw [hx', map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hc.ne, sub_self]
      have hbs : ∀ i : Fin m, b i.succ x' = g i x := fun i => by
        rw [hx', hg, map_sub, map_smul, smul_eq_mul, sub_apply, smul_apply, smul_eq_mul]
        ring
      have hfx : f x' = k x := by
        rw [hx', hk, map_sub, map_smul, smul_eq_mul, sub_apply, smul_apply, smul_eq_mul]
        ring
      rw [← hfx]
      exact h x' fun i => Fin.cases (le_of_eq hb0.symm) (fun j => (hbs j).symm ▸ hx j) i
    obtain ⟨w, hw, hkw⟩ := ih g k H'
    have hz0 : 0 ≤ (f x₀ - ∑ i, w i * b i.succ x₀) / c := by
      have hs : 0 ≤ ∑ i, w i * b i.succ x₀ :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hx₀ i)
      exact (div_pos_of_neg_of_neg (by linarith) hc).le
    refine ⟨Fin.cons ((f x₀ - ∑ i, w i * b i.succ x₀) / c) w,
      fun i => Fin.cases (by simpa using hz0) (fun j => by simpa using hw j) i, fun x => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have e := hkw x
    simp only [hk, hg, sub_apply, smul_apply, smul_eq_mul] at e
    have e2 : ∑ i, w i * (b i.succ x - b i.succ x₀ / c * b 0 x) =
        ∑ i, w i * b i.succ x - (∑ i, w i * b i.succ x₀) / c * b 0 x := by
      rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e2] at e
    have : f x = f x₀ / c * b 0 x + (∑ i, w i * b i.succ x -
        (∑ i, w i * b i.succ x₀) / c * b 0 x) := by linarith
    rw [this, sub_div]
    ring

/-- **Farkas' lemma, finitely many constraints.** Over a linearly ordered field, a linear functional
`f` that is nonnegative at every point where the finitely many functionals `b i` are all
nonnegative is a nonnegative combination of them: `f = Σ_i z_i·b_i` with `z ≥ 0`. -/
theorem exists_nonneg_eq_sum_of_forall_nonneg {ι : Type*} [Fintype ι] (b : ι → E →ₗ[𝕜] 𝕜)
    (f : E →ₗ[𝕜] 𝕜) (h : ∀ x, (∀ i, 0 ≤ b i x) → 0 ≤ f x) :
    ∃ z : ι → 𝕜, (∀ i, 0 ≤ z i) ∧ ∀ x, f x = ∑ i, z i * b i x := by
  set e := Fintype.equivFin ι
  obtain ⟨z, hz, hf⟩ := exists_nonneg_eq_sum_of_forall_nonneg_fin (fun j => b (e.symm j)) f
    fun x hx => h x fun i => by simpa using hx (e i)
  refine ⟨fun i => z (e i), fun i => hz (e i), fun x => ?_⟩
  rw [hf x, ← Equiv.sum_comp e]
  simp

end LinearMap

namespace PointedCone

open Function

variable {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N] {p : M →ₗ[𝕜] N →ₗ[𝕜] 𝕜}

/-- **Farkas' lemma, cone form.** For any bilinear pairing `p`, the double dual of a finitely
generated pointed cone `C` is `C` enlarged by the kernel of `p`. -/
theorem FG.dual_flip_dual_eq_sup_ker {C : PointedCone 𝕜 M} (hC : C.FG) :
    dual p.flip (dual p C) = C ⊔ ofSubmodule (LinearMap.ker p) := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => subset_dual_dual hx) fun x hx => ?_)
  · obtain ⟨s, rfl⟩ := hC
    obtain ⟨z, hz, hzx⟩ := LinearMap.exists_nonneg_eq_sum_of_forall_nonneg
      (fun i : s => p i) (p x) fun y hy => hx (by
        have hy' : y ∈ dual p (s : Set M) := (mem_dual (p := p)).2 fun w hw => by
          obtain ⟨i, rfl⟩ : ∃ i : s, (i : M) = w := ⟨⟨w, hw⟩, rfl⟩
          exact hy i
        rwa [← dual_hull] at hy')
    have hmem : ∑ i : s, z i • (i : M) ∈ hull 𝕜 (s : Set M) :=
      Submodule.sum_mem _ fun i _ => by
        have := Submodule.smul_mem (hull 𝕜 (s : Set M)) (⟨z i, hz i⟩ : {c : 𝕜 // 0 ≤ c})
          (subset_hull i.2)
        simpa using this
    have hker : x - ∑ i : s, z i • (i : M) ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker]
      ext y
      simp [hzx y, map_sum]
    exact Submodule.mem_sup.2 ⟨_, hmem, _, hker, add_sub_cancel _ _⟩
  · intro y _
    simp [LinearMap.mem_ker.1 hx]

/-- **Farkas' lemma, cone form, nondegenerate pairing.** For a pairing injective in its first
argument, a finitely generated pointed cone is its own double dual. -/
theorem FG.dual_flip_dual (hp : Injective p) {C : PointedCone 𝕜 M} (hC : C.FG) :
    dual p.flip (dual p C) = C := by
  rw [FG.dual_flip_dual_eq_sup_ker hC, LinearMap.ker_eq_bot.2 hp]
  simp

/-- **Farkas' lemma, membership form.** For a pairing injective in its first argument, `x` lies in
the cone hull of a finite family `b` exactly when every `y` pairing nonnegatively with each `b i`
pairs nonnegatively with `x`. -/
theorem mem_hull_range_iff_forall_nonneg (hp : Injective p) {ι : Type*} [Finite ι] (b : ι → M)
    (x : M) : x ∈ hull 𝕜 (Set.range b) ↔ ∀ y, (∀ i, 0 ≤ p (b i) y) → 0 ≤ p x y := by
  have h := FG.dual_flip_dual (C := hull 𝕜 (Set.range b)) hp
    (Submodule.fg_span (Set.finite_range b))
  rw [← h, dual_hull]
  simp

end PointedCone

namespace Finset

/-! ### Positive annihilators of a real vector -/

/-- A real vector with a strictly positive and a strictly negative entry is annihilated by a
strictly positive vector of any prescribed positive total. -/
theorem exists_pos_sum_eq_and_sum_mul_eq_zero {ι : Type*} [Fintype ι] (c : ι → ℝ) {i j : ι}
    (hi : 0 < c i) (hj : c j < 0) {N : ℝ} (hN : 0 < N) :
    ∃ m : ι → ℝ, (∀ k, 0 < m k) ∧ ∑ k, m k = N ∧ ∑ k, m k * c k = 0 := by
  classical
  -- an unnormalised positive annihilator
  obtain ⟨u, hu, hsum⟩ : ∃ u : ι → ℝ, (∀ k, 0 < u k) ∧ ∑ k, u k * c k = 0 := by
    set C := ∑ k, c k with hC
    rcases le_or_gt 0 C with h0 | h0
    · refine ⟨fun k => 1 + if k = j then C / (-c j) else 0, fun k => ?_, ?_⟩
      · have : 0 ≤ C / (-c j) := div_nonneg h0 (by linarith)
        dsimp only; split_ifs <;> linarith
      · simp only [add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, ← hC]
        have := hj.ne
        field_simp
        ring
    · refine ⟨fun k => 1 + if k = i then -C / c i else 0, fun k => ?_, ?_⟩
      · have : 0 ≤ -C / c i := div_nonneg (by linarith) hi.le
        dsimp only; split_ifs <;> linarith
      · simp only [add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, ← hC]
        have := hi.ne'
        field_simp
        ring
  have hU : 0 < ∑ k, u k := Finset.sum_pos (fun k _ => hu k) ⟨i, Finset.mem_univ _⟩
  refine ⟨fun k => N / (∑ l, u l) * u k, fun k => mul_pos (div_pos hN hU) (hu k), ?_, ?_⟩
  · rw [← Finset.mul_sum]; field_simp
  · simp only [mul_assoc, ← Finset.mul_sum, hsum, mul_zero]

/-- **The harmonic-mean range of a positive vector.** For positive `w` and `e > 0` on a finite
index type of size `n`, a strictly positive `m` with `Σ m = n` and `Σ m/w = n/e` exists exactly
when some `w` lies below `e` and some above, or every `w` equals `e`. -/
theorem exists_pos_sum_div_eq_card_div_iff {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) {e : ℝ} (he : 0 < e) :
    (∃ m : ι → ℝ, (∀ i, 0 < m i) ∧ ∑ i, m i = Fintype.card ι ∧
        ∑ i, m i / w i = (Fintype.card ι : ℝ) / e) ↔
      ((∃ i, w i < e) ∧ ∃ i, e < w i) ∨ ∀ i, w i = e := by
  have hc : ∀ i, (0 < 1 / w i - 1 / e ↔ w i < e) ∧ (1 / w i - 1 / e < 0 ↔ e < w i) := by
    intro i
    constructor
    · rw [sub_pos, one_div_lt_one_div he (hw i)]
    · rw [sub_neg, one_div_lt_one_div (hw i) he]
  constructor
  · rintro ⟨m, hm, hsum, hdiv⟩
    by_cases hall : ∀ i, w i = e
    · exact Or.inr hall
    left
    push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hzero : ∑ i, m i * (1 / w i - 1 / e) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
      simp only [mul_one_div] at hdiv ⊢
      rw [hdiv]; ring
    have hkne : m k * (1 / w k - 1 / e) ≠ 0 := by
      refine mul_ne_zero (hm k).ne' ?_
      intro h
      apply hk
      have := sub_eq_zero.mp h
      rw [one_div, one_div, inv_inj] at this
      exact this
    constructor
    · by_contra hno
      push Not at hno
      have hle : ∀ i ∈ Finset.univ, m i * (1 / w i - 1 / e) ≤ 0 := fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (hm i).le
          (not_lt.mp fun h => (not_lt.mpr (hno i)) ((hc i).1.mp h))
      exact hkne ((Finset.sum_eq_zero_iff_of_nonpos hle).mp hzero k (Finset.mem_univ _))
    · by_contra hno
      push Not at hno
      have hle : ∀ i ∈ Finset.univ, 0 ≤ m i * (1 / w i - 1 / e) := fun i _ =>
        mul_nonneg (hm i).le (not_lt.mp fun h => (not_lt.mpr (hno i)) ((hc i).2.mp h))
      exact hkne ((Finset.sum_eq_zero_iff_of_nonneg hle).mp hzero k (Finset.mem_univ _))
  · rintro (⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | hall)
    · have hN : (0 : ℝ) < Fintype.card ι := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
      obtain ⟨m, hm, hsum, hzero⟩ := exists_pos_sum_eq_and_sum_mul_eq_zero
        (fun k => 1 / w k - 1 / e) ((hc i).1.mpr hi) ((hc j).2.mpr hj) hN
      refine ⟨m, hm, hsum, ?_⟩
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum] at hzero
      simp only [mul_one_div] at hzero ⊢
      linarith
    · refine ⟨fun _ => 1, fun _ => one_pos, by simp, ?_⟩
      simp [hall, div_eq_mul_inv]

end Finset
