/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import PricedGrammars.Classical.Analysis.CriticalStripSubharmonic

/-!
# Subharmonic functions on a critical strip, from the invariant weights

The corrections used on a window of a critical strip solve linear systems with the stochastic matrix
of the indices. On an irreducible set of indices with an invariant positive weight `π` such a system
is solvable when its right-hand side has `π`-mean zero. Hence two `π`-means are enough for a
subharmonic function of finite support: the mean step has `π`-mean zero, and the first-order term
has positive `π`-mean.

## Main results

* `Subharmonic.exists_forall_sum_mul_sub_eq` — the linear system on an irreducible set of indices.
* `Subharmonic.exists_finset_lt_sum_strip_of_invariant` — the function from the two means.

## Modeling decisions

* The matrix entry from `φ` to `ψ` is the sum of the weights of the references of `φ` at index `ψ`.
* The steps are not all of the form `s(φ) − s(ψ)`: otherwise the strip is a finite set in disguise.

## Scope

* Finitely many indices. The invariant weight is a hypothesis.

## Tags

subharmonic function, strip, critical, stochastic matrix, invariant weight, Fredholm alternative
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Subharmonic

/-- **The linear system of a stochastic matrix**: finitely many indices, `P` stochastic, every index
reaches every other along nonzero entries, `π > 0` with `π P = π`. If `Σ π f = 0`, some `x` has
`P x − x = f`. -/
theorem exists_mulVec_sub_eq {ι : Type*} [Fintype ι] {P : ι → ι → ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (h1 : ∀ i, ∑ j, P i j = 1)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j => P i j ≠ 0) i j) {π : ι → ℝ}
    (hπ0 : ∀ i, 0 < π i) (hπ : ∀ j, ∑ i, π i * P i j = π j) {f : ι → ℝ}
    (hf : ∑ i, π i * f i = 0) : ∃ x : ι → ℝ, ∀ i, ∑ j, P i j * x j - x i = f i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun i => (hι.false i).elim⟩
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i => ∑ j, P i j * x j - x i
      map_add' := fun x y => by
        funext i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring }
  let l : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, π i * x i
      map_add' := fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  -- the kernel is the constants
  have hker : LinearMap.ker L ≤ Submodule.span ℝ {fun _ => (1 : ℝ)} := fun x hx => by
    have hx1 : ∀ i, ∑ j, P i j * x j = x i := fun i =>
      sub_eq_zero.1 (congrFun (LinearMap.mem_ker.1 hx) i)
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max x
    have hprop : ∀ j, x j = x i₀ := fun j => by
      induction hirr i₀ j with
      | refl => rfl
      | @tail i j _ hij ih =>
        have h2 : ∑ k, P i k * (x i₀ - x k) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          rw [← Finset.sum_mul, h1, one_mul, hx1, ih, sub_self]
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
          mul_nonneg (hP i k) (sub_nonneg.2 (hi₀ k))).1 h2 j (Finset.mem_univ j)
        linarith [(mul_eq_zero.1 h3).resolve_left hij]
    refine Submodule.mem_span_singleton.2 ⟨x i₀, ?_⟩
    funext j
    simp [hprop j]
  have hrange : LinearMap.range L ≤ LinearMap.ker l := by
    rintro _ ⟨x, rfl⟩
    refine LinearMap.mem_ker.2 ?_
    change ∑ i, π i * (∑ j, P i j * x j - x i) = 0
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hπ j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hl : LinearMap.range l = ⊤ := by
    refine LinearMap.range_eq_top.2 (LinearMap.surjective ?_)
    intro h
    have h2 : l (fun _ => 1) = 0 := by rw [h]; rfl
    have h3 : 0 < ∑ i, π i * 1 := Finset.sum_pos (fun i _ => by simpa using hπ0 i)
      Finset.univ_nonempty
    exact h3.ne' h2
  have hdim : Module.finrank ℝ (LinearMap.ker l) ≤ Module.finrank ℝ (LinearMap.range L) := by
    have e1 := LinearMap.finrank_range_add_finrank_ker L
    have e2 := LinearMap.finrank_range_add_finrank_ker l
    rw [hl, finrank_top, Module.finrank_self] at e2
    have hne : (fun _ : ι => (1 : ℝ)) ≠ 0 := fun h =>
      one_ne_zero (congrFun h (Classical.arbitrary ι))
    have e3 := (Submodule.finrank_mono hker).trans (finrank_span_singleton (K := ℝ) hne).le
    omega
  have heq := Submodule.eq_of_le_of_finrank_le hrange hdim
  have hfk : f ∈ LinearMap.range L := by
    rw [heq]
    exact LinearMap.mem_ker.2 hf
  obtain ⟨x, hx⟩ := hfk
  exact ⟨x, fun i => congrFun hx i⟩

variable {Φ : Type*} {J : Φ → Finset (ℤ × Φ)} {α d : Φ → ℤ × Φ → ℝ}

/-- **The linear system of the references on a set of indices**: `C` a finite set of indices, all
references of an index of `C` in `C`, weights `α ≥ 0` on the references with `Σ α = 1` at each index
of `C`, every index of `C` reaches every other along references with `α ≠ 0`, and `π > 0` invariant.
If `Σ_{φ ∈ C} π f = 0`, some `x` has `Σ_y α(φ, y) (x(ψ) − x(φ)) = f(φ)` on `C`, the reference `y`
being `(j, ψ)`. -/
theorem exists_forall_sum_mul_sub_eq [DecidableEq Φ] {C : Finset Φ}
    (hJ : ∀ φ ∈ C, ∀ y ∈ J φ, y.2 ∈ C)
    (hα : ∀ φ y, 0 ≤ α φ y) (h1 : ∀ φ ∈ C, ∑ y ∈ J φ, α φ y = 1)
    (hirr : ∀ φ ∈ C, ∀ ψ ∈ C,
      Relation.ReflTransGen (fun φ ψ => φ ∈ C ∧ ∃ y ∈ J φ, y.2 = ψ ∧ α φ y ≠ 0) φ ψ)
    {π : Φ → ℝ} (hπ0 : ∀ φ ∈ C, 0 < π φ)
    (hπ : ∀ ψ ∈ C, ∑ φ ∈ C, π φ * ∑ y ∈ J φ with y.2 = ψ, α φ y = π ψ) {f : Φ → ℝ}
    (hf : ∑ φ ∈ C, π φ * f φ = 0) :
    ∃ x : Φ → ℝ, ∀ φ ∈ C, ∑ y ∈ J φ, α φ y * (x y.2 - x φ) = f φ := by
  let P : C → C → ℝ := fun φ ψ => ∑ y ∈ J φ with y.2 = (ψ : Φ), α φ y
  -- a sum over the references as a sum over the indices
  have hsum : ∀ (φ : C) (g : Φ → ℝ), ∑ ψ : C, P φ ψ * g ψ = ∑ y ∈ J φ, α φ y * g y.2 :=
    fun φ g => by
      rw [Finset.sum_coe_sort C fun ψ => (∑ y ∈ J φ with y.2 = ψ, α φ y) * g ψ,
        ← Finset.sum_fiberwise_of_maps_to (hJ φ φ.2)]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]
  have hstep : ∀ φ ψ : Φ, ∀ hφ : φ ∈ C, Relation.ReflTransGen
      (fun φ ψ => φ ∈ C ∧ ∃ y ∈ J φ, y.2 = ψ ∧ α φ y ≠ 0) φ ψ →
      ∃ hψ : ψ ∈ C, Relation.ReflTransGen (fun i j => P i j ≠ 0) ⟨φ, hφ⟩ ⟨ψ, hψ⟩ :=
    fun φ ψ hφ h => by
      induction h with
      | refl => exact ⟨hφ, .refl⟩
      | @tail χ ψ _ hχ ih =>
        obtain ⟨hχC, y, hy, rfl, hy0⟩ := hχ
        obtain ⟨_, ih⟩ := ih
        refine ⟨hJ χ hχC y hy, .tail ih ?_⟩
        have hy1 : 0 < α χ y := lt_of_le_of_ne (hα _ _) (Ne.symm hy0)
        have h2 : 0 < ∑ y' ∈ J χ with y'.2 = y.2, α χ y' :=
          Finset.sum_pos' (fun _ _ => hα _ _) ⟨y, Finset.mem_filter.2 ⟨hy, rfl⟩, hy1⟩
        exact h2.ne'
  obtain ⟨x, hx⟩ := exists_mulVec_sub_eq (P := P) (π := fun φ => π φ) (f := fun φ => f φ)
    (fun _ _ => Finset.sum_nonneg fun _ _ => hα _ _)
    (fun φ => by
      have := hsum φ fun _ => 1
      simp only [mul_one] at this
      rw [this, h1 φ φ.2])
    (fun φ ψ => (hstep φ ψ φ.2 (hirr φ φ.2 ψ ψ.2)).2) (fun φ => hπ0 φ φ.2)
    (fun ψ => by
      rw [Finset.sum_coe_sort C fun φ => π φ * ∑ y ∈ J φ with y.2 = (ψ : Φ), α φ y]
      exact hπ ψ ψ.2)
    (by rw [Finset.sum_coe_sort C fun φ => π φ * f φ]; exact hf)
  let x' : Φ → ℝ := fun φ => if h : φ ∈ C then x ⟨φ, h⟩ else 0
  have hx' : ∀ φ : C, x' φ = x φ := fun φ => dif_pos φ.2
  refine ⟨x', fun φ hφ => ?_⟩
  have h2 := hsum ⟨φ, hφ⟩ x'
  simp only [hx'] at h2
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← h2, ← Finset.sum_mul, h1 φ hφ, one_mul, ← hx ⟨φ, hφ⟩, ← hx' ⟨φ, hφ⟩]

/-- **A finitely supported function that the mean step of a critical strip increases, from two
means.** Finitely many indices; `C` a nonempty set of them, all references `J(φ)` of an index of `C`
in `C`; weights `a_n(φ, y) ≥ 0` with `n(a_n − α) → d`; `α ≥ 0` with `Σ α = 1` at each index of `C`;
`C` irreducible along `α`; `π > 0` invariant on `C`. If the mean step has `π`-mean zero, the steps
where `α ≠ 0` are not all of the form `s(φ) − s(ψ)`, and `Σ_{φ ∈ C} π(φ) Σ_y d(φ, y) > 0`, then at
or above every level there is a function `h ≥ 0`, positive exactly on a nonempty finite set, with
`h(n, φ) < Σ_y a_n(φ, y) h(n + y)` at each point of the set. -/
theorem exists_finset_lt_sum_strip_of_invariant [Finite Φ] [DecidableEq Φ] {C : Finset Φ}
    (hC : C.Nonempty)
    {a : ℕ → Φ → ℤ × Φ → ℝ} (hJ : ∀ φ ∈ C, ∀ y ∈ J φ, y.2 ∈ C) (ha : ∀ n φ y, 0 ≤ a n φ y)
    (hα : ∀ φ y, 0 ≤ α φ y)
    (hlim : ∀ φ ∈ C, ∀ y ∈ J φ, Tendsto (fun n : ℕ => (n : ℝ) * (a n φ y - α φ y)) atTop
      (𝓝 (d φ y)))
    (h1 : ∀ φ ∈ C, ∑ y ∈ J φ, α φ y = 1)
    (hirr : ∀ φ ∈ C, ∀ ψ ∈ C,
      Relation.ReflTransGen (fun φ ψ => φ ∈ C ∧ ∃ y ∈ J φ, y.2 = ψ ∧ α φ y ≠ 0) φ ψ)
    {π : Φ → ℝ} (hπ0 : ∀ φ ∈ C, 0 < π φ)
    (hπ : ∀ ψ ∈ C, ∑ φ ∈ C, π φ * ∑ y ∈ J φ with y.2 = ψ, α φ y = π ψ)
    (hcrit : ∑ φ ∈ C, π φ * ∑ y ∈ J φ, α φ y * y.1 = 0)
    (hX : ∀ s : Φ → ℝ, ∃ φ ∈ C, ∃ y ∈ J φ, α φ y ≠ 0 ∧ (y.1 : ℝ) + s y.2 - s φ ≠ 0)
    (hd : 0 < ∑ φ ∈ C, π φ * ∑ y ∈ J φ, d φ y) (n₁ : ℕ) :
    ∃ (F : Finset (ℕ × Φ)) (h : ℤ × Φ → ℝ), F.Nonempty ∧ (∀ x, 0 ≤ h x) ∧
      (∀ R ∈ F, n₁ ≤ R.1 ∧ R.2 ∈ C ∧ 0 < h (R.1, R.2)) ∧
      (∀ R : ℕ × Φ, R ∉ F → h (R.1, R.2) = 0) ∧
      ∀ R ∈ F, h (R.1, R.2) < ∑ y ∈ J R.2, a R.1 R.2 y * h (R.1 + y.1, y.2) := by
  have hsolve := fun (f : Φ → ℝ) (hf : ∑ φ ∈ C, π φ * f φ = 0) =>
    exists_forall_sum_mul_sub_eq hJ hα h1 hirr hπ0 hπ hf
  have hπs : 0 < ∑ φ ∈ C, π φ := Finset.sum_pos hπ0 hC
  -- the first shift
  obtain ⟨s, hs⟩ := hsolve (fun φ => -∑ y ∈ J φ, α φ y * y.1) (by
    simp only [mul_neg, Finset.sum_neg_distrib, hcrit, neg_zero])
  have hs' : ∀ φ ∈ C, ∑ y ∈ J φ, α φ y * (y.1 + s y.2 - s φ) = 0 := fun φ hφ => by
    have h2 := hs φ hφ
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun _ _ => by ring
  -- the correction
  set δ := (∑ φ ∈ C, π φ * ∑ y ∈ J φ, d φ y) / ∑ φ ∈ C, π φ with hδ
  have hδ0 : 0 < δ := div_pos hd hπs
  obtain ⟨w, hw⟩ := hsolve (fun φ => δ - ∑ y ∈ J φ, d φ y) (by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hδ, mul_div_cancel₀ _ hπs.ne', sub_self])
  -- the tilt
  set σ := ∑ φ ∈ C, π φ * ∑ y ∈ J φ, α φ y * (y.1 + s y.2 - s φ) ^ 2 with hσ
  have hσ0 : 0 < σ := by
    obtain ⟨φ, hφ, y, hy, hα0, hy0⟩ := hX s
    have hin : ∀ φ, ∀ y ∈ J φ, 0 ≤ α φ y * ((y.1 : ℝ) + s y.2 - s φ) ^ 2 := fun φ y _ =>
      mul_nonneg (hα _ _) (sq_nonneg _)
    refine Finset.sum_pos' (fun φ hφ => mul_nonneg (hπ0 φ hφ).le (Finset.sum_nonneg (hin φ)))
      ⟨φ, hφ, mul_pos (hπ0 φ hφ) (Finset.sum_pos' (hin φ) ⟨y, hy, ?_⟩)⟩
    exact mul_pos (lt_of_le_of_ne (hα _ _) (Ne.symm hα0)) (by positivity)
  let E : Φ → ℝ := fun φ => ∑ y ∈ J φ, (d φ y + α φ y * (w y.2 - w φ)) * (y.1 + s y.2 - s φ)
  set t := -(∑ φ ∈ C, π φ * E φ) / σ with ht
  -- the second shift
  obtain ⟨s', hs''⟩ := hsolve
    (fun φ => -(E φ + t * ∑ y ∈ J φ, α φ y * (y.1 + s y.2 - s φ) ^ 2)) (by
      have h2 : ∑ φ ∈ C, π φ * -(E φ + t * ∑ y ∈ J φ, α φ y * (y.1 + s y.2 - s φ) ^ 2) =
          -(∑ φ ∈ C, π φ * E φ + t * σ) := by
        rw [hσ, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h2, ht, div_mul_cancel₀ _ hσ0.ne', add_neg_cancel, neg_zero])
  refine exists_finset_lt_sum_strip (s := s) (s' := s') (w := w) (t := t) hC hJ ha hlim h1 hs'
    (fun φ hφ => ?_) (fun φ hφ => ?_) n₁
  · rw [Finset.sum_add_distrib, hw φ hφ, add_sub_cancel]
    exact hδ0
  · rw [Finset.sum_add_distrib, hs'' φ hφ, add_neg_eq_zero, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

end Subharmonic

end
