/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Order.FixedPoints
import PricedGrammars.Classical.Order.CountableProductFixedPoint
import PricedGrammars.Classical.Order.FixedPointSemiconj

/-!
# Certificates for the least fixed point on a product of complete lattices

Let `F` be a monotone map of a product `∀ i, β i` of complete lattices and `F*` its least fixed
point. Three kinds of certificate bound a coordinate `F*(i)`:
* an **upper** bound `F*(i) ≤ a` is certified by one vector `y` with `F(y) ≤ y` and `y(i) ≤ a`
  (Park), and `y = F*` is one, so the certificates are complete;
* a **strict lower** bound `a < F*(i)`, on complete linear orders and under ω-continuity, is
  certified by one iterate: `a < F^n(⊥)(i)` for some `n`;
* a **non-strict lower** bound `a ≤ F*(i)` is certified by a graded sequence `g_0 = ⊥`,
  `g_{k+1} ≤ F(g_k)` with `a ≤ sup_k g_k(i)`; these certificates are sound always and complete
  under ω-continuity. A single subsolution `x ≤ F(x)` is not a certificate (the identity map has
  every point as a subsolution and least fixed point `⊥`).

## Main results

* `OrderHom.lfp_apply_le_iff_exists` — `F*(i) ≤ a` iff some `y` has `F(y) ≤ y` and `y(i) ≤ a`;
  no hypothesis.
* `OrderHom.lt_lfp_apply_iff_exists_iterate` — on complete linear orders, under coordinatewise
  ω-continuity, `a < F*(i)` iff `a < F^n(⊥)(i)` for some `n`.
* `OrderHom.le_lfp_apply_of_graded` — every graded sequence lies below `F*`; no hypothesis.
* `OrderHom.le_lfp_apply_iff_exists_graded` — under coordinatewise ω-continuity, `a ≤ F*(i)` iff
  some graded sequence has `a ≤ sup_k g_k(i)`.
* `OrderHom.lfp_apply_sigma_mk` — a monotone map of `[0, ∞]^{Σ j, V j}` that acts copy by copy
  has, in each copy, the least fixed point of the copy's map; no hypothesis. It is the
  semiconjugacy case `OrderHom.lfp_eq_comp_of_semiconj` along the inclusion of one copy.
* `ENNReal.lfp_add_mul_sq_eq_min` — for nonnegative `a`, `b` with `a + b = 1`, `a > 0`, the least
  fixed point of `s ↦ b + a·s²` on `[0, ∞]` (the extinction probability of binary branching) is
  `min(1, b/a)`.

## Modeling decisions

* **The quadratic map** is given as an order homomorphism of `[0, ∞]` with its formula as a
  hypothesis, so that a branching generating function reduced to one coordinate can use it
  directly.

* **Coordinatewise ω-continuity** is the hypothesis of
  `OrderHom.lfp_apply_eq_iSup_iterate`: every coordinate of `F` commutes with suprema of increasing
  sequences.

## Scope

The last two results are least fixed points computed outright, not certified: one on a disjoint
union of coordinates, one of a quadratic map of `[0, ∞]` given with its formula.

Whether a certificate reads finitely many coordinates (a coordinate-local map each of whose
coordinates reads finitely many others) is a property of the map, not stated here.

## Tags

least fixed point, Park induction, Kleene iteration, certificate, graded sequence, disjoint
union, binary branching, extinction probability
-/

@[expose] public section

open scoped ENNReal NNReal

namespace OrderHom

variable {ι : Type*} {β : ι → Type*}

section CompleteLattice

variable [∀ i, CompleteLattice (β i)]

/-- **Upper bounds have complete Park certificates**: `F*(i) ≤ a` iff some vector `y` with
`F(y) ≤ y` has `y(i) ≤ a`. Here `F` is a monotone map on a product of complete lattices and `F*` its
least fixed point. -/
theorem lfp_apply_le_iff_exists (F : (∀ i, β i) →o (∀ i, β i)) (i : ι) (a : β i) :
    F.lfp i ≤ a ↔ ∃ y, F y ≤ y ∧ y i ≤ a :=
  ⟨fun h => ⟨F.lfp, (F.map_lfp).le, h⟩, fun ⟨_, hy, hya⟩ => (F.lfp_le hy i).trans hya⟩

/-- **Graded certificates are sound**: if `g 0 = ⊥` and `g (k + 1) ≤ F (g k)` for every `k`, then
every `g k` lies below the least fixed point, and so does their supremum at every coordinate. Here
`F` is a monotone map on a product of complete lattices. -/
theorem le_lfp_apply_of_graded (F : (∀ i, β i) →o (∀ i, β i)) {g : ℕ → ∀ i, β i}
    (h0 : g 0 = ⊥) (hstep : ∀ k, g (k + 1) ≤ F (g k)) (i : ι) : ⨆ k, g k i ≤ F.lfp i := by
  have hle : ∀ k, g k ≤ F.lfp := fun k => by
    induction k with
    | zero => exact h0 ▸ bot_le
    | succ k ih => exact (hstep k).trans ((F.monotone ih).trans_eq F.map_lfp)
  exact iSup_le fun k => hle k i

/-- **Graded certificates are complete**: under coordinatewise ω-continuity, `a ≤ F*(i)` iff some
sequence with `g 0 = ⊥` and `g (k + 1) ≤ F (g k)` has `a ≤ ⨆ k, g k i`. Here `F` is a monotone map
on a product of complete lattices and `F*` its least fixed point. -/
theorem le_lfp_apply_iff_exists_graded (F : (∀ i, β i) →o (∀ i, β i))
    (hF : ∀ i, ∀ x : ℕ → ∀ i, β i, Monotone x → F (⨆ n, x n) i = ⨆ n, F (x n) i) (i : ι)
    (a : β i) :
    a ≤ F.lfp i ↔
      ∃ g : ℕ → ∀ i, β i, g 0 = ⊥ ∧ (∀ k, g (k + 1) ≤ F (g k)) ∧ a ≤ ⨆ k, g k i := by
  refine ⟨fun h => ⟨fun k => F^[k] ⊥, rfl, fun k => ?_, ?_⟩,
    fun ⟨_, h0, hstep, ha⟩ => ha.trans (F.le_lfp_apply_of_graded h0 hstep i)⟩
  · exact (Function.iterate_succ_apply' F k ⊥).le
  · rwa [← F.lfp_apply_eq_iSup_iterate hF i]

end CompleteLattice

/-- **Strict lower bounds have finite certificates**: on complete linear orders, under
coordinatewise ω-continuity, `a < F*(i)` iff `a < F^n(⊥)(i)` for some `n`. Here `F` is a monotone
map on the product and `F*` its least fixed point. -/
theorem lt_lfp_apply_iff_exists_iterate [∀ i, CompleteLinearOrder (β i)]
    (F : (∀ i, β i) →o (∀ i, β i))
    (hF : ∀ i, ∀ x : ℕ → ∀ i, β i, Monotone x → F (⨆ n, x n) i = ⨆ n, F (x n) i) (i : ι)
    (a : β i) : a < F.lfp i ↔ ∃ n, a < F^[n] ⊥ i := by
  rw [F.lfp_apply_eq_iSup_iterate hF i, lt_iSup_iff]

/-! ### Coordinatewise maps on a disjoint union -/

/-- **A monotone map that acts copy by copy has its least fixed point copy by copy**: if
`F x ⟨j, R⟩ = F_j (fun S => x ⟨j, S⟩) R` for every vector `x`, then `lfp F ⟨j, R⟩ = lfp F_j R`. Here
`F` and every `F_j` are monotone maps on vectors with values in `[0, ∞]`. -/
theorem lfp_apply_sigma_mk {ι : Type*} {V : ι → Type*}
    (F : ((Σ j, V j) → ℝ≥0∞) →o ((Σ j, V j) → ℝ≥0∞)) (Fj : ∀ j, (V j → ℝ≥0∞) →o (V j → ℝ≥0∞))
    (hF : ∀ x j R, F x ⟨j, R⟩ = Fj j (fun S => x ⟨j, S⟩) R) (j : ι) (R : V j) :
    OrderHom.lfp F ⟨j, R⟩ = OrderHom.lfp (Fj j) R :=
  (congrFun (OrderHom.lfp_eq_comp_of_semiconj (Sigma.mk j) (f := Fj j) (g := F)
    fun s => funext fun S => (hF s j S).symm) R).symm

end OrderHom

/-! ### A least fixed point on `[0, ∞]` -/

namespace ENNReal

/-- **The extinction probability of binary branching**: for nonnegative `a`, `b` with `a + b = 1`
and `a > 0`, the least fixed point on `[0, ∞]` of a monotone map equal to `s ↦ b + a·s²` is
`min(1, b/a)`. -/
theorem lfp_add_mul_sq_eq_min {a b : ℝ≥0} (hab : a + b = 1) (ha : 0 < a) (f : ℝ≥0∞ →o ℝ≥0∞)
    (hf : ∀ s, f s = b + a * s ^ 2) : OrderHom.lfp f = ((min 1 (b / a) : ℝ≥0) : ℝ≥0∞) := by
  have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ha.ne'
  have hone : f 1 = 1 := by
    rw [hf, one_pow, mul_one, ← ENNReal.coe_add, add_comm, hab, ENNReal.coe_one]
  have hba : f ((b / a : ℝ≥0) : ℝ≥0∞) = ((b / a : ℝ≥0) : ℝ≥0∞) := by
    rw [hf]
    norm_cast
    field_simp
    rw [hab, mul_one]
  have hle1 : OrderHom.lfp f ≤ 1 := OrderHom.lfp_le_fixed f hone
  have hle2 : OrderHom.lfp f ≤ ((b / a : ℝ≥0) : ℝ≥0∞) := OrderHom.lfp_le_fixed f hba
  have hlt : OrderHom.lfp f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  refine le_antisymm ?_ ?_
  · rw [ENNReal.coe_min, ENNReal.coe_one]
    exact le_min hle1 hle2
  · set r := (OrderHom.lfp f).toNNReal with hr
    have hrr : OrderHom.lfp f = (r : ℝ≥0∞) := (ENNReal.coe_toNNReal hlt).symm
    have hfix := OrderHom.map_lfp f
    rw [hf, hrr] at hfix
    norm_cast at hfix
    rw [hrr] at hle1 hle2 ⊢
    norm_cast at hle1 hle2 ⊢
    have hfixR : (b : ℝ) + a * (r : ℝ) ^ 2 = r := by exact_mod_cast hfix
    have habR : (a : ℝ) + b = 1 := by exact_mod_cast hab
    have h1R : (r : ℝ) ≤ 1 := by exact_mod_cast hle1
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hprod : ((1 : ℝ) - r) * (b - a * r) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h | h
    · exact min_le_left _ _ |>.trans (by
        rw [← NNReal.coe_le_coe, NNReal.coe_one]; linarith)
    · refine min_le_right _ _ |>.trans ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_div, div_le_iff₀ haR]
      linarith

end ENNReal
