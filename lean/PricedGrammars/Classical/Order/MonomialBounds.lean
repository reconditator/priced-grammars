/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Monomial bounds for branching height products

A *height product* `Π_S y_S^{c_S}` is the monomial that one offspring vector `c` of a multitype
branching process contributes to its generating function. This module proves elementary real
inequalities on such products — lower bounds of first and second order, an upper bound with a
quadratic remainder, tangent-plane bounds between two points, the bound by the chord to the all-ones
point, and the Weierstrass product inequality — together with the counting lemma that extracts two
occurrences from a multiplicity vector. In `[0, ∞]`, terms `x_i ≤ 1` with `1 ≤ x_i + v_i` give
`1 ≤ Π x_i + Σ v_i`, with multiplicities as well. A product of two reals with a nonnegative first
factor is positive exactly when both factors are.

## Main definitions

* `twoSlot` — the two-slot exponent `δ_{S₁} + δ_{S₂}`.

## Main results

* **First order, from below** (`one_add_sum_mul_le_prod_pow`):
  `1 + Σ_S c_S·z_S ≤ Π_S (1 + z_S)^{c_S}` for `z ≥ 0`; the finset form is
  `one_add_sum_le_prod`.
* **Second order, from below** (`add_mul_le_prod_pow`): for `z ≥ 0`, the same with
  `z_{S₁}·z_{S₂}` added on the left, whenever `twoSlot S₁ S₂ ≤ c` — two occurrences,
  distinct or repeated. This is the "first discarded expansion term" that distinguishes a
  branching offspring vector (at least two children) from a linear one.
* **First order, from above, with a quadratic remainder**
  (`prod_one_add_smul_le`): `Π_i (1 + t·x_i) ≤ 1 + t·Σx + t²·(Σx)·Π(1+x)`
  for `t ∈ [0,1]`, `x ≥ 0`, and its height-product form `prod_pow_one_add_smul_le`.
* **Tangent planes between two points** (`Finset.prod_pow_add_sum_le`): for `0 ≤ a ≤ b` (on the
  indices with a nonzero exponent), a product of powers lies above its tangent plane at the lower
  point, `Π a_i^{c_i} + Σ_i c_i·a_i^{c_i−1}·Π_{k ≠ i} a_k^{c_k}·(b_i − a_i) ≤ Π b_i^{c_i}`;
  `Finset.prod_pow_sub_prod_pow_le_sum` — for `0 ≤ a ≤ b`, the bound at the upper point,
  `Π b_i^{c_i} − Π a_i^{c_i} ≤ Σ_i c_i·b_i^{c_i−1}·Π_{k ≠ i} b_k^{c_k}·(b_i − a_i)`;
  `Finset.prod_pow_add_sum_lt` — the first bound strictly, over a finite type, for `0 < a < b` at
  every index and total degree `Σ c ≥ 2`. `Finset.pow_mul_prod_erase_eq_prod_update` writes the
  partial derivative `y_i^{c_i − 1}·Π_{k ≠ i} y_k^{c_k}` as a product of powers.
* **The chord to the all-ones point** (`Finset.prod_pow_segment_one_le`): over a finite type, for
  `0 ≤ a ≤ 1` and `t ∈ [0, 1]`, `Π ((1 − t)·a_i + t)^{c_i} ≤ (1 − t)·Π a_i^{c_i} + t`;
  `Finset.prod_pow_segment_one_lt` — strictly, for `a < 1` at every index, `t ∈ (0, 1)` and total
  degree `Σ c ≥ 2`.
* `Finset.prod_sub_prod_le_sum_sub` — a Lipschitz bound in the unit interval: for
  `0 ≤ g_i ≤ f_i ≤ 1` on a finset, `Π f_i − Π g_i ≤ Σ (f_i − g_i)`; and
  `Finset.prod_pow_sub_prod_pow_le`, its height-product form over a finite type: for
  `0 ≤ b ≤ a ≤ 1` and exponents `c`, `Π a_S^{c_S} − Π b_S^{c_S} ≤ Σ c_S·(a_S − b_S)`.
* `one_sub_sum_le_prod` — the Weierstrass bound `1 − Σ(1 − b_i) ≤ Π b_i` for `b` in `[0,1]`.
* `prod_one_sub_le` — the matching upper bound with a quadratic remainder:
  `Π (1 − a_i) ≤ 1 − Σ a_i + (Σ a_i)²/2` for `a` in `[0,1]`; with `one_sub_sum_le_prod` it
  brackets `Π (1 − a_i)` from both sides.
* `exists_twoSlot_le` — from `2 ≤ Σ_{i ∈ T} c i`, indices `S₁, S₂ ∈ T` with
  `twoSlot S₁ S₂ ≤ c`, which lets a branching hypothesis be stated in counting form.
* `Finset.prod_pow_div_eq_iff_prod_zpow_eq_one` — for positive `a`, `b`, two ratios of
  products of powers agree iff `Π (b/a)^{c − c'} = 1`.
* `ENNReal.one_le_prod_add_sum`, `ENNReal.one_le_prod_pow_add_sum` — in `[0, ∞]`, from
  `x_i ≤ 1` and `1 ≤ x_i + v_i`: `1 ≤ Π x_i + Σ v_i`, and with multiplicities
  `1 ≤ Π x_S^{m_S} + Σ m_S·v_S`.
* `Real.mul_pos_iff_of_nonneg` — for `x ≥ 0`, `0 < x·y` exactly when `0 < x` and `0 < y`.
* `ENNReal.eq_top_of_eq_mul_add` — in `[0, ∞]`, a solution of `Y = a·Y + c` with `a ≥ 1` and
  `c ≠ 0` is `⊤`.
* `Finsupp.one_add_tsum_mul_le_prod_pow` — Bernoulli's inequality for a finitely supported
  exponent vector in `[0, ∞]`: `1 + Σ_i b_i·d_i ≤ Π_i (1 + d_i)^{b_i}`, every `b` and `d`;
  `Finsupp.one_add_tsum_mul_lt_prod_pow` — the strict form: `2 ≤ b.degree`, `d > 0` on the
  support, `d` finite.

## Modeling decisions

* All statements but the `[0, ∞]` ones are about real numbers indexed by a finite type (or a
  `Finset`), with
  natural-number exponents `c : ι → ℕ` standing for an offspring vector (the number of children of
  each type).
* Height products are reindexed over the *occurrence* type `Σ i, Fin (c i)`
  (`prod_sigma_eq_prod_pow`, `sum_sigma_eq_sum_nsmul`), which turns each exponent statement
  into a plain product over a `Finset` and lets one lemma serve both the distinct and the
  repeated case.

## Scope

* Each inequality carries its sign hypotheses (`z ≥ 0`, `x ≥ 0`, `t ∈ [0,1]`, `b ∈ [0,1]`,
  positivity of `a`, `b`, `0 ≤ a ≤ b`, `0 ≤ g ≤ f ≤ 1`) and is not claimed without them; the strict
  tangent-plane bound `Finset.prod_pow_add_sum_lt` needs `0 < a < b` at every index and total degree
  at least two, the strict chord bound `Finset.prod_pow_segment_one_lt` `0 ≤ a < 1` at every index
  and the same degree.
* The upper bound `prod_one_add_smul_le` is one-sided, and is not claimed sharp; its explicit
  remainder is `t²·(Σx)·Π(1+x)`. Only `Π (1 − a_i)` is bracketed from both sides
  (`one_sub_sum_le_prod`, `prod_one_sub_le`), with the remainder `(Σ a_i)²/2`, not claimed sharp; no
  sharp expansion is given.
* `Real.mul_pos_iff_of_nonneg` is a single real-arithmetic equivalence; only the first factor
  needs to be known nonnegative.
* `ENNReal.eq_top_of_eq_mul_add` needs both `1 ≤ a` and `c ≠ 0`; it says only that a finite
  solution cannot exist, not that a solution exists.
* For Bernoulli's inequality on `ι →₀ ℕ` the cases of equality are not characterised.
* No generating function or probability law appears here: the module states the inequalities,
  not their use.

## References

* D. S. Mitrinović, *Analytic Inequalities*, Springer, 1970.

## Tags

monomial bound, height product, Weierstrass inequality, branching, generating function,
positivity of a product, Bernoulli inequality

-/

@[expose] public section
section

open scoped BigOperators

namespace Finset

/-! ### Products of `1 + a` -/

/-- **Weierstrass, lower.** `1 + Σ a ≤ Π (1 + a)` for a nonnegative family. -/
theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) : 1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
      have hax : 0 ≤ a x := ha x (Finset.mem_cons_self x s)
      have ih' := ih fun i hi => ha i (Finset.mem_cons_of_mem hi)
      have hsum : 0 ≤ ∑ i ∈ s, a i :=
        Finset.sum_nonneg fun i hi => ha i (Finset.mem_cons_of_mem hi)
      rw [Finset.sum_cons, Finset.prod_cons]
      nlinarith

/-- **Weierstrass, lower.** `1 − Σ (1 − b) ≤ Π b` for a family in `[0,1]`. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) {b : ι → ℝ}
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    1 - ∑ i ∈ s, (1 - b i) ≤ ∏ i ∈ s, b i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
      have hbx0 : 0 ≤ b x := hb0 x (Finset.mem_cons_self x s)
      have hbx1 : b x ≤ 1 := hb1 x (Finset.mem_cons_self x s)
      have ih' := ih (fun i hi => hb0 i (Finset.mem_cons_of_mem hi))
        (fun i hi => hb1 i (Finset.mem_cons_of_mem hi))
      have hsum : 0 ≤ ∑ i ∈ s, (1 - b i) :=
        Finset.sum_nonneg fun i hi => by linarith [hb1 i (Finset.mem_cons_of_mem hi)]
      rw [Finset.sum_cons, Finset.prod_cons]
      nlinarith

/-- **Quadratic remainder.** For a nonnegative family and `t ∈ [0,1]`,
`Π (1 + t·x) ≤ 1 + t·Σx + t²·(Σx)·Π(1 + x)`. -/
theorem prod_one_add_smul_le {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∏ i ∈ s, (1 + t * x i)
      ≤ 1 + t * (∑ i ∈ s, x i) + t ^ 2 * ((∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons y s hy ih =>
      have hxy : 0 ≤ x y := hx y (Finset.mem_cons_self y s)
      have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_cons_of_mem hi)
      have ih' := ih hxs
      have hS : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hxs
      have hQ : 1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := one_add_sum_le_prod s hxs
      have hQ0 : (0 : ℝ) ≤ ∏ i ∈ s, (1 + x i) :=
        Finset.prod_nonneg fun i hi => by linarith [hxs i hi]
      have hPt0 : (0 : ℝ) ≤ ∏ i ∈ s, (1 + t * x i) :=
        Finset.prod_nonneg fun i hi => by nlinarith [hxs i hi]
      have hSQ : (∑ i ∈ s, x i) ≤ ∏ i ∈ s, (1 + x i) := by linarith
      have hfac : (0 : ℝ) ≤ 1 + t * x y := by nlinarith
      rw [Finset.sum_cons, Finset.prod_cons, Finset.prod_cons]
      refine (mul_le_mul_of_nonneg_left ih' hfac).trans ?_
      have h1 : (0 : ℝ) ≤ t ^ 2 * (x y * ((∏ i ∈ s, (1 + x i)) - ∑ i ∈ s, x i)) := by
        have := sub_nonneg.mpr hSQ
        positivity
      have h2 : (0 : ℝ) ≤ t ^ 2 * (x y * (x y * ∏ i ∈ s, (1 + x i))) := by positivity
      have h3 : (0 : ℝ)
          ≤ (1 - t) * (t ^ 2 * (x y * ((∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i)))) := by
        have h1t : (0 : ℝ) ≤ 1 - t := by linarith
        positivity
      nlinarith [h1, h2, h3]

/-! ### Height products: `Π_S (1 + z_S) ^ (c_S)` -/

variable {ι : Type*} [Fintype ι]

/-- The height product as a product over the *occurrence* type `Σ i, Fin (c i)`. -/
theorem prod_sigma_eq_prod_pow (c : ι → ℕ) (f : ι → ℝ) :
    (∏ e : Σ i : ι, Fin (c i), f e.1) = ∏ i, (f i) ^ (c i) := by
  classical
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => by simp

/-- A sum over the occurrence type is the multiplicity-weighted sum over the index type. -/
theorem sum_sigma_eq_sum_nsmul (c : ι → ℕ) (f : ι → ℝ) :
    (∑ e : Σ i : ι, Fin (c i), f e.1) = ∑ i, (c i : ℝ) * f i := by
  classical
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- **First order, from below**, in the height-product form, for `z ≥ 0`. -/
theorem one_add_sum_mul_le_prod_pow {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) (c : ι → ℕ) :
    1 + ∑ i, (c i : ℝ) * z i ≤ ∏ i, (1 + z i) ^ (c i) := by
  classical
  have h := one_add_sum_le_prod (Finset.univ : Finset (Σ i : ι, Fin (c i)))
    (a := fun e => z e.1) (fun e _ => hz e.1)
  rwa [prod_sigma_eq_prod_pow c (fun i => 1 + z i), sum_sigma_eq_sum_nsmul c z] at h

/-- **Quadratic remainder**, in the height-product form, for `v ≥ 0` and `t ∈ [0,1]`. -/
theorem prod_pow_one_add_smul_le {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (c : ι → ℕ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∏ i, (1 + t * v i) ^ (c i)
      ≤ 1 + t * (∑ i, (c i : ℝ) * v i)
        + t ^ 2 * ((∑ i, (c i : ℝ) * v i) * ∏ i, (1 + v i) ^ (c i)) := by
  classical
  have h := prod_one_add_smul_le (Finset.univ : Finset (Σ i : ι, Fin (c i)))
    (x := fun e => v e.1) (fun e _ => hv e.1) ht0 ht1
  rwa [prod_sigma_eq_prod_pow c (fun i => 1 + t * v i),
    prod_sigma_eq_prod_pow c (fun i => 1 + v i), sum_sigma_eq_sum_nsmul c v] at h

/-! ### The two-occurrence refinement -/

variable [DecidableEq ι]

/-- The two-slot exponent: one occurrence at `S₁` and one at `S₂`
(so `2` at `S₁` when `S₁ = S₂`). -/
def twoSlot (S₁ S₂ : ι) : ι → ℕ := fun i =>
  (if i = S₁ then 1 else 0) + (if i = S₂ then 1 else 0)

/-- A height product with a single-slot exponent at `S` is the value at `S`. -/
theorem prod_pow_indicator {f : ι → ℝ} (S : ι) :
    (∏ i, (f i) ^ (if i = S then 1 else 0)) = f S := by
  classical
  have h : ∀ i : ι, (f i) ^ (if i = S then 1 else 0) = if i = S then f i else 1 := by
    intro i; split_ifs <;> simp
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_ite_eq' Finset.univ S f]
  simp

/-- A multiplicity-weighted sum with a single-slot exponent at `S` is the value at `S`. -/
theorem sum_indicator {f : ι → ℝ} (S : ι) :
    (∑ i, ((if i = S then 1 else 0 : ℕ) : ℝ) * f i) = f S := by
  classical
  have h : ∀ i : ι, ((if i = S then 1 else 0 : ℕ) : ℝ) * f i = if i = S then f i else 0 := by
    intro i; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_eq' Finset.univ S f]
  simp

/-- A height product with the two-slot exponent is the product `f S₁ * f S₂`. -/
theorem prod_pow_twoSlot {f : ι → ℝ} (S₁ S₂ : ι) :
    (∏ i, (f i) ^ (twoSlot S₁ S₂ i)) = f S₁ * f S₂ := by
  classical
  simp only [twoSlot, pow_add]
  rw [Finset.prod_mul_distrib, prod_pow_indicator, prod_pow_indicator]

/-- A multiplicity-weighted sum with the two-slot exponent is `f S₁ + f S₂`. -/
theorem sum_twoSlot {f : ι → ℝ} (S₁ S₂ : ι) :
    (∑ i, (twoSlot S₁ S₂ i : ℝ) * f i) = f S₁ + f S₂ := by
  classical
  simp only [twoSlot, Nat.cast_add, add_mul]
  rw [Finset.sum_add_distrib, sum_indicator, sum_indicator]

omit [DecidableEq ι] in
/-- **Splitting a height product along a sub-exponent.** -/
theorem prod_pow_split {f : ι → ℝ} (c e : ι → ℕ) (hec : ∀ i, e i ≤ c i) :
    (∏ i, (f i) ^ (c i)) = (∏ i, (f i) ^ (e i)) * ∏ i, (f i) ^ (c i - e i) := by
  classical
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← pow_add, Nat.add_sub_cancel' (hec i)]

/-- **The branching monomial bound.** If the multiplicity vector `c` carries an occurrence at `S₁`
and one at `S₂` (`S₁ = S₂` allowed, and then two at `S₁`), then the height product is at least its
first-order expansion plus the product term `z_{S₁}·z_{S₂}` — the "first discarded expansion term".
Here `z` is nonnegative.
-/
theorem add_mul_le_prod_pow {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) (c : ι → ℕ)
    (S₁ S₂ : ι) (hec : ∀ i, twoSlot S₁ S₂ i ≤ c i) :
    1 + (∑ i, (c i : ℝ) * z i) + z S₁ * z S₂ ≤ ∏ i, (1 + z i) ^ (c i) := by
  classical
  set d : ι → ℕ := fun i => c i - twoSlot S₁ S₂ i with hd
  have hsplit := prod_pow_split (f := fun i => 1 + z i) c (twoSlot S₁ S₂) hec
  have htwo : (∏ i, (1 + z i) ^ (twoSlot S₁ S₂ i)) = (1 + z S₁) * (1 + z S₂) :=
    prod_pow_twoSlot (f := fun i => 1 + z i) S₁ S₂
  have hrest : 1 + ∑ i, (d i : ℝ) * z i ≤ ∏ i, (1 + z i) ^ (d i) :=
    one_add_sum_mul_le_prod_pow hz d
  have hcast : ∑ i, (d i : ℝ) * z i
      = (∑ i, (c i : ℝ) * z i) - (z S₁ + z S₂) := by
    have : ∀ i, (d i : ℝ) = (c i : ℝ) - (twoSlot S₁ S₂ i : ℝ) := by
      intro i; rw [hd]; exact_mod_cast Nat.cast_sub (hec i)
    calc ∑ i, (d i : ℝ) * z i
        = ∑ i, ((c i : ℝ) * z i - (twoSlot S₁ S₂ i : ℝ) * z i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [this i]; ring
      _ = (∑ i, (c i : ℝ) * z i) - ∑ i, (twoSlot S₁ S₂ i : ℝ) * z i :=
          Finset.sum_sub_distrib _ _
      _ = (∑ i, (c i : ℝ) * z i) - (z S₁ + z S₂) := by
          rw [sum_twoSlot (f := z) S₁ S₂]
  have hD : 0 ≤ (∑ i, (c i : ℝ) * z i) - (z S₁ + z S₂) := by
    rw [← hcast]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hz i)
  rw [hsplit, htwo]
  rw [hcast] at hrest
  nlinarith [hz S₁, hz S₂, mul_nonneg (hz S₁) (hz S₂), hD,
    mul_nonneg (add_nonneg (hz S₁) (hz S₂)) hD,
    mul_nonneg (mul_nonneg (hz S₁) (hz S₂)) hD]

omit [Fintype ι] in
/-- **Two occurrences give a two-slot exponent.** From `2 ≤ Σ_{i ∈ T} c i` one
extracts `S₁, S₂ ∈ T` — equal when a single index carries both — with
`twoSlot S₁ S₂ ≤ c`. -/
theorem exists_twoSlot_le (c : ι → ℕ) (T : Finset ι) (h2 : 2 ≤ ∑ i ∈ T, c i) :
    ∃ S₁ ∈ T, ∃ S₂ ∈ T, ∀ i, twoSlot S₁ S₂ i ≤ c i := by
  classical
  by_cases hbig : ∃ S ∈ T, 2 ≤ c S
  · obtain ⟨S, hS, hcS⟩ := hbig
    refine ⟨S, hS, S, hS, fun i => ?_⟩
    rw [twoSlot]
    by_cases hi : i = S
    · subst hi; simpa using hcS
    · simp [hi]
  · have hle1 : ∀ S ∈ T, c S ≤ 1 := by
      intro S hS
      by_contra hc
      exact hbig ⟨S, hS, by omega⟩
    have hne : (∑ i ∈ T, c i) ≠ 0 := by omega
    obtain ⟨S₁, hS₁, hcS₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hone : c S₁ = 1 := le_antisymm (hle1 S₁ hS₁) (Nat.one_le_iff_ne_zero.mpr hcS₁)
    have hsplit : ∑ i ∈ T, c i = c S₁ + ∑ i ∈ T.erase S₁, c i :=
      (Finset.add_sum_erase T c hS₁).symm
    have hrest : (∑ i ∈ T.erase S₁, c i) ≠ 0 := by omega
    obtain ⟨S₂, hS₂, hcS₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrest
    have hne12 : S₂ ≠ S₁ := Finset.ne_of_mem_erase hS₂
    refine ⟨S₁, hS₁, S₂, Finset.mem_of_mem_erase hS₂, fun i => ?_⟩
    rw [twoSlot]
    by_cases hi1 : i = S₁
    · subst hi1
      rw [if_pos rfl, if_neg (Ne.symm hne12)]
      omega
    · by_cases hi2 : i = S₂
      · subst hi2
        rw [if_neg hi1, if_pos rfl]
        omega
      · simp [hi1, hi2]

/-- **Comparing two ratios of products of powers.** For positive `a, b` and exponents `c, c'`:
`∏ a^c / ∏ a^{c'} = ∏ b^c / ∏ b^{c'}` iff `∏ (b/a)^{c − c'} = 1`. -/
theorem prod_pow_div_eq_iff_prod_zpow_eq_one {V : Type*} [Fintype V] {a b : V → ℝ}
    (ha : ∀ (S : V), (0 : ℝ) < a S) (hb : ∀ (S : V), (0 : ℝ) < b S) (c c' : V → ℕ) : (∏ S, a S ^ c
    S) / ∏ S, a S ^ c' S = (∏ S, b S ^ c S) / ∏ S, b S ^ c' S ↔ ∏ S, (b S / a S) ^ ((↑(c S) : ℤ) -
    (↑(c' S) : ℤ)) = (1 : ℝ) := by
  have hq : ∏ S, (b S / a S) ^ ((c S : ℤ) - (c' S : ℤ)) =
      ((∏ S, b S ^ c S) / (∏ S, b S ^ c' S)) / ((∏ S, a S ^ c S) / (∏ S, a S ^ c' S)) := by
    have hterm : ∀ S, (b S / a S) ^ ((c S : ℤ) - (c' S : ℤ)) =
        (b S ^ c S / b S ^ c' S) / (a S ^ c S / a S ^ c' S) := by
      intro S
      have ha0 := (ha S).ne'
      have hb0 := (hb S).ne'
      rw [zpow_sub₀ (div_ne_zero hb0 ha0), zpow_natCast, zpow_natCast, div_pow, div_pow]
      field_simp
    simp_rw [hterm, Finset.prod_div_distrib]
  have hA : (∏ S, a S ^ c S) / (∏ S, a S ^ c' S) ≠ 0 :=
    div_ne_zero (Finset.prod_ne_zero_iff.mpr fun S _ => pow_ne_zero _ (ha S).ne')
      (Finset.prod_ne_zero_iff.mpr fun S _ => pow_ne_zero _ (ha S).ne')
  rw [hq, div_eq_one_iff_eq hA, eq_comm]

open Matrix in
open scoped ENNReal Matrix in
/-- **The union bound with multiplicities.** For values `q ∈ [0, 1]`,
`1 − Σ_S c(S)·(1 − q_S) ≤ Π_S q_S^{c(S)}`. -/
theorem one_sub_sum_mul_le_prod_pow {V : Type*} [Fintype V] {q : V → ℝ}
    (hq0 : ∀ (S : V), (0 : ℝ) ≤ q S) (hq1 : ∀ (S : V), q S ≤ (1 : ℝ)) (c : V → ℕ) : (1 : ℝ) - ∑ S,
    (↑(c S) : ℝ) * ((1 : ℝ) - q S) ≤ ∏ S, q S ^ c S := by
  classical
  have h := one_sub_sum_le_prod (Finset.univ : Finset (Σ S : V, Fin (c S)))
    (b := fun e => q e.1) (fun e _ => hq0 e.1) (fun e _ => hq1 e.1)
  rwa [prod_sigma_eq_prod_pow c q, sum_sigma_eq_sum_nsmul c (fun S => 1 - q S)] at h

open Matrix in
open scoped ENNReal Matrix in
/-- **The union bound with two occurrences kept.** For values `q ∈ [0, 1]` and an exponent `c`
holding one occurrence at `S₁` and one at `S₂`, the product of the two terms `1 − q_S`
survives:
`1 − Σ_S c(S)·(1 − q_S) + (1 − q_{S₁})·(1 − q_{S₂}) ≤ Π_S q_S^{c(S)}`. -/
theorem one_sub_sum_mul_add_le_prod_pow {V : Type*} [Fintype V] [DecidableEq V]
    {q : V → ℝ} (hq0 : ∀ (S : V), (0 : ℝ) ≤ q S) (hq1 : ∀ (S : V), q S ≤ (1 : ℝ)) (c : V → ℕ)
    (S₁ S₂ : V) (hec : ∀ (i : V), Finset.twoSlot S₁ S₂ i ≤ c i) : (1
    : ℝ) - ∑ S, (↑(c S) : ℝ) * ((1 : ℝ) - q S) + ((1 : ℝ) - q S₁) * ((1 : ℝ) - q S₂) ≤ ∏ S, q S ^ c
    S := by
  rw [prod_pow_split c (twoSlot S₁ S₂) hec, prod_pow_twoSlot]
  have hrest := one_sub_sum_mul_le_prod_pow hq0 hq1 (fun i => c i - twoSlot S₁ S₂ i)
  have hsum : ∑ S, (c S : ℝ) * (1 - q S)
      = (1 - q S₁) + (1 - q S₂) + ∑ S, ((c S - twoSlot S₁ S₂ S : ℕ) : ℝ) * (1 - q S) := by
    rw [← sum_twoSlot (f := fun S => 1 - q S) S₁ S₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Nat.cast_sub (hec S)]
    ring
  have hX : 0 ≤ ∑ S, ((c S - twoSlot S₁ S₂ S : ℕ) : ℝ) * (1 - q S) :=
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hq1 S))
  rw [hsum]
  set X := ∑ S, ((c S - twoSlot S₁ S₂ S : ℕ) : ℝ) * (1 - q S)
  set Y := ∏ S, (q S) ^ (c S - twoSlot S₁ S₂ S)
  have hqq0 : 0 ≤ q S₁ * q S₂ := mul_nonneg (hq0 S₁) (hq0 S₂)
  have hqq1 : q S₁ * q S₂ ≤ 1 := mul_le_one₀ (hq1 S₁) (hq0 S₂) (hq1 S₂)
  have h1 : q S₁ * q S₂ * (1 - X) ≤ q S₁ * q S₂ * Y := mul_le_mul_of_nonneg_left hrest hqq0
  have h2 : 0 ≤ (1 - q S₁ * q S₂) * X := mul_nonneg (sub_nonneg.mpr hqq1) hX
  nlinarith

open Matrix in
open scoped ENNReal in
/-- The product of powers is monotone on the coordinates whose exponent is nonzero. -/
theorem prod_pow_le_prod_pow {ι : Type*} (s : Finset ι) (c : ι → ℕ) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, c i ≠ (0 : ℕ) → (0 : ℝ) ≤ a i) (hab : ∀ i ∈ s, c i ≠ (0 : ℕ) → a i ≤ b i) : (0 :
    ℝ) ≤ ∏ i ∈ s, a i ^ c i ∧ ∏ i ∈ s, a i ^ c i ≤ ∏ i ∈ s, b i ^ c i := by
  have hnn : ∀ i ∈ s, 0 ≤ a i ^ c i := fun i hi => by
    by_cases hc : c i = 0
    · rw [hc, pow_zero]; exact zero_le_one
    · exact pow_nonneg (ha i hi hc) _
  refine ⟨Finset.prod_nonneg hnn, Finset.prod_le_prod hnn fun i hi => ?_⟩
  by_cases hc : c i = 0
  · rw [hc, pow_zero, pow_zero]
  · exact pow_le_pow_left₀ (ha i hi hc) (hab i hi hc) _

open Matrix in
open scoped ENNReal in
/-- **The tangent line of a power lies below it** on `[0, ∞)`: for `0 ≤ a ≤ b`,
`a^c + c·a^{c−1}·(b − a) ≤ b^c`. -/
theorem pow_add_mul_sub_le_pow {a b : ℝ} (ha : (0 : ℝ) ≤ a) (hab : a ≤ b) (c : ℕ) : a ^ c
    + (↑c : ℝ) * a ^ (c - (1 : ℕ)) * (b - a) ≤ b ^ c := by
  rcases c with _ | c
  · simp
  · simp only [Nat.add_sub_cancel]
    induction c with
    | zero => simp
    | succ c ih =>
        have hb : 0 ≤ b := ha.trans hab
        have hba : 0 ≤ b - a := sub_nonneg.2 hab
        have hac : a ^ (c + 1) ≤ b * a ^ c := by
          rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right hab (pow_nonneg ha c)
        have h1 : b * (a ^ (c + 1) + ((c + 1 : ℕ) : ℝ) * a ^ c * (b - a)) ≤ b * b ^ (c + 1) :=
          mul_le_mul_of_nonneg_left ih hb
        have h2 : ((c + 1 : ℕ) : ℝ) * (b - a) * a ^ (c + 1) ≤
            ((c + 1 : ℕ) : ℝ) * (b - a) * (b * a ^ c) :=
          mul_le_mul_of_nonneg_left hac (mul_nonneg (Nat.cast_nonneg _) hba)
        have e1 : b ^ (c + 1 + 1) = b * b ^ (c + 1) := by ring
        have e2 : a ^ (c + 1 + 1) = a * a ^ (c + 1) := by ring
        rw [e1, e2]
        push_cast at h1 h2 ⊢
        nlinarith [h1, h2, mul_nonneg hba (pow_nonneg ha (c + 1))]

/-! ### Products of powers along a nonnegative direction -/

/-- **A product of powers lies above its tangent plane along a nonnegative direction**: for
`0 ≤ a ≤ b` (read where the exponent is nonzero),
`Π a_i^{c_i} + Σ_i c_i·a_i^{c_i−1}·Π_{k ≠ i} a_k^{c_k}·(b_i − a_i) ≤ Π b_i^{c_i}`. -/
theorem prod_pow_add_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℕ)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, c i ≠ 0 → 0 ≤ a i) (hab : ∀ i ∈ s, c i ≠ 0 → a i ≤ b i) :
    ∏ i ∈ s, a i ^ c i + ∑ i ∈ s, (c i : ℝ) * (a i ^ (c i - 1) *
      ∏ k ∈ s.erase i, a k ^ c k) * (b i - a i) ≤ ∏ i ∈ s, b i ^ c i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      have ha' : ∀ i ∈ s, c i ≠ 0 → 0 ≤ a i := fun i hi ↦ ha i (mem_insert_of_mem hi)
      have hab' : ∀ i ∈ s, c i ≠ 0 → a i ≤ b i := fun i hi ↦ hab i (mem_insert_of_mem hi)
      obtain ⟨hA0, hAB⟩ := prod_pow_le_prod_pow s c ha' hab'
      have IH := ih ha' hab'
      set A := ∏ i ∈ s, a i ^ c i
      set B := ∏ i ∈ s, b i ^ c i
      set D := ∑ i ∈ s, (c i : ℝ) * (a i ^ (c i - 1) * ∏ k ∈ s.erase i, a k ^ c k) * (b i - a i)
      have hsplit : ∑ i ∈ s, (c i : ℝ) * (a i ^ (c i - 1) *
          ∏ k ∈ (insert j s).erase i, a k ^ c k) * (b i - a i) = a j ^ c j * D := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi ↦ ?_
        have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
        rw [erase_insert_of_ne hji, prod_insert fun h ↦ hj (mem_of_mem_erase h)]
        ring
      rw [prod_insert hj, prod_insert hj, sum_insert hj, erase_insert hj, hsplit]
      by_cases hcj : c j = 0
      · simp only [hcj, pow_zero, Nat.cast_zero, zero_mul, one_mul, zero_add]
        exact IH
      have haj := ha j (mem_insert_self j s) hcj
      have habj := hab j (mem_insert_self j s) hcj
      have h1 := pow_add_mul_sub_le_pow haj habj (c j)
      have hg : 0 ≤ (c j : ℝ) * a j ^ (c j - 1) * (b j - a j) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg haj _)) (sub_nonneg.2 habj)
      have e : a j ^ c j * A + ((c j : ℝ) * (a j ^ (c j - 1) * A) * (b j - a j) + a j ^ c j * D)
          = a j ^ c j * (A + D) + (c j : ℝ) * a j ^ (c j - 1) * (b j - a j) * A := by ring
      rw [e]
      calc a j ^ c j * (A + D) + (c j : ℝ) * a j ^ (c j - 1) * (b j - a j) * A
          ≤ a j ^ c j * B + (c j : ℝ) * a j ^ (c j - 1) * (b j - a j) * B :=
            add_le_add (mul_le_mul_of_nonneg_left IH (pow_nonneg haj _))
              (mul_le_mul_of_nonneg_left hAB hg)
        _ = (a j ^ c j + (c j : ℝ) * a j ^ (c j - 1) * (b j - a j)) * B := by ring
        _ ≤ b j ^ c j * B := mul_le_mul_of_nonneg_right h1 (hA0.trans hAB)

/-- **A product of powers lies above its tangent plane at the upper point**: for `0 ≤ a ≤ b`,
`Π b_i^{c_i} − Π a_i^{c_i} ≤ Σ_i c_i·b_i^{c_i−1}·Π_{k ≠ i} b_k^{c_k}·(b_i − a_i)`. -/
theorem prod_pow_sub_prod_pow_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℕ)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) :
    ∏ i ∈ s, b i ^ c i - ∏ i ∈ s, a i ^ c i ≤ ∑ i ∈ s, (c i : ℝ) * (b i ^ (c i - 1) *
      ∏ k ∈ s.erase i, b k ^ c k) * (b i - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      have ha' : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (mem_insert_of_mem hi)
      have hab' : ∀ i ∈ s, a i ≤ b i := fun i hi ↦ hab i (mem_insert_of_mem hi)
      obtain ⟨hA0, hAB⟩ := prod_pow_le_prod_pow s c (fun i hi _ ↦ ha' i hi)
        (fun i hi _ ↦ hab' i hi)
      have IH := ih ha' hab'
      set A := ∏ i ∈ s, a i ^ c i
      set B := ∏ i ∈ s, b i ^ c i
      set D := ∑ i ∈ s, (c i : ℝ) * (b i ^ (c i - 1) * ∏ k ∈ s.erase i, b k ^ c k) * (b i - a i)
      have hsplit : ∑ i ∈ s, (c i : ℝ) * (b i ^ (c i - 1) *
          ∏ k ∈ (insert j s).erase i, b k ^ c k) * (b i - a i) = b j ^ c j * D := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi ↦ ?_
        have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
        rw [erase_insert_of_ne hji, prod_insert fun h ↦ hj (mem_of_mem_erase h)]
        ring
      rw [prod_insert hj, prod_insert hj, sum_insert hj, erase_insert hj, hsplit]
      have haj := ha j (mem_insert_self j s)
      have habj := hab j (mem_insert_self j s)
      have hbj : 0 ≤ b j := haj.trans habj
      have h1 : b j ^ c j - a j ^ c j ≤ (c j : ℝ) * b j ^ (c j - 1) * (b j - a j) := by
        have h := pow_add_mul_le_add_pow (a := b j) (b := a j - b j) hbj (by linarith) (c j)
        rw [add_sub_cancel] at h
        linarith
      have hg : 0 ≤ (c j : ℝ) * b j ^ (c j - 1) * (b j - a j) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbj _)) (sub_nonneg.2 habj)
      calc b j ^ c j * B - a j ^ c j * A
          = b j ^ c j * (B - A) + (b j ^ c j - a j ^ c j) * A := by ring
        _ ≤ b j ^ c j * D + (c j : ℝ) * b j ^ (c j - 1) * (b j - a j) * B :=
            add_le_add (mul_le_mul_of_nonneg_left IH (pow_nonneg hbj _))
              (mul_le_mul h1 hAB hA0 hg)
        _ = (c j : ℝ) * (b j ^ (c j - 1) * B) * (b j - a j) + b j ^ c j * D := by ring

/-- For `0 ≤ gᵢ ≤ fᵢ ≤ 1`, `∏ fᵢ − ∏ gᵢ ≤ ∑ (fᵢ − gᵢ)`. -/
theorem prod_sub_prod_le_sum_sub {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i) (hgf : ∀ i ∈ s, g i ≤ f i) (hf : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i - ∏ i ∈ s, g i ≤ ∑ i ∈ s, (f i - g i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at hg hgf hf
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons]
    have hG0 : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg hg.2
    have hG1 : ∏ i ∈ s, g i ≤ 1 :=
      Finset.prod_le_one hg.2 fun i hi ↦ (hgf.2 i hi).trans (hf.2 i hi)
    have hGF : ∏ i ∈ s, g i ≤ ∏ i ∈ s, f i := Finset.prod_le_prod hg.2 hgf.2
    have h := ih hg.2 hgf.2 hf.2
    have e : f x * ∏ i ∈ s, f i - g x * ∏ i ∈ s, g i =
        f x * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f x - g x) * ∏ i ∈ s, g i := by ring
    rw [e]
    have h1 : f x * (∏ i ∈ s, f i - ∏ i ∈ s, g i) ≤ ∏ i ∈ s, f i - ∏ i ∈ s, g i :=
      mul_le_of_le_one_left (sub_nonneg.2 hGF) hf.1
    have h2 : (f x - g x) * ∏ i ∈ s, g i ≤ f x - g x :=
      mul_le_of_le_one_right (sub_nonneg.2 hgf.1) hG1
    linarith

/-- For `0 ≤ b ≤ a ≤ 1` and exponents `c`, `∏ a_S ^ c_S − ∏ b_S ^ c_S ≤ ∑ c_S (a_S − b_S)`. -/
theorem prod_pow_sub_prod_pow_le {V : Type*} [Fintype V] {a b : V → ℝ}
    (hb : ∀ S, 0 ≤ b S) (hba : ∀ S, b S ≤ a S) (ha : ∀ S, a S ≤ 1) (c : V → ℕ) :
    ∏ S, a S ^ c S - ∏ S, b S ^ c S ≤ ∑ S, (c S : ℝ) * (a S - b S) := by
  rw [← prod_sigma_eq_prod_pow c a, ← prod_sigma_eq_prod_pow c b,
    ← sum_sigma_eq_sum_nsmul c fun S ↦ a S - b S]
  exact Finset.prod_sub_prod_le_sum_sub _ (fun e _ ↦ hb e.1) (fun e _ ↦ hba e.1)
    fun e _ ↦ ha e.1

/-- The partial derivative of a monomial as a monomial: `y_i^{c_i − 1}·Π_{k ≠ i} y_k^{c_k}` is
the product of the powers `y_k` with the exponent `c` lowered by one at `i`. -/
theorem pow_mul_prod_erase_eq_prod_update {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℕ)
    (y : ι → ℝ) (i : ι) :
    y i ^ (c i - 1) * ∏ k ∈ univ.erase i, y k ^ c k =
      ∏ k, y k ^ Function.update c i (c i - 1) k := by
  rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (ne_of_mem_erase hk)]

/-- **Strict convexity of a monomial of degree at least two**: for `0 < a < b` and `Σ c ≥ 2`,
`Π a_i^{c_i} + Σ_i c_i·a_i^{c_i−1}·Π_{k ≠ i} a_k^{c_k}·(b_i − a_i) < Π b_i^{c_i}`. -/
theorem prod_pow_add_sum_lt {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℕ)
    {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) (hc : 2 ≤ ∑ i, c i) :
    ∏ i, a i ^ c i + ∑ i, (c i : ℝ) * (a i ^ (c i - 1) *
      ∏ k ∈ univ.erase i, a k ^ c k) * (b i - a i) < ∏ i, b i ^ c i := by
  set m : ι → ℝ := fun i ↦ (a i + b i) / 2
  set g : (ι → ℝ) → ι → ℝ := fun y i ↦ (c i : ℝ) * (y i ^ (c i - 1) *
    ∏ k ∈ univ.erase i, y k ^ c k)
  have ham : ∀ i, a i < m i := fun i ↦ by simp only [m]; linarith [hab i]
  have hmb : ∀ i, m i < b i := fun i ↦ by simp only [m]; linarith [hab i]
  have h1 := prod_pow_add_sum_le univ c (a := a) (b := m) (fun i _ _ ↦ (ha i).le)
    (fun i _ _ ↦ (ham i).le)
  have h2 := prod_pow_add_sum_le univ c (a := m) (b := b)
    (fun i _ _ ↦ (ha i).le.trans (ham i).le) (fun i _ _ ↦ (hmb i).le)
  have e1 : ∑ i, g a i * (m i - a i) = (∑ i, g a i * (b i - a i)) / 2 := by
    rw [sum_div]; exact sum_congr rfl fun i _ ↦ by simp only [m]; ring
  have e2 : ∑ i, g m i * (b i - m i) = (∑ i, g m i * (b i - a i)) / 2 := by
    rw [sum_div]; exact sum_congr rfl fun i _ ↦ by simp only [m]; ring
  have hgle : ∀ i, g a i ≤ g m i := fun i ↦
    mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (ha i).le (ham i).le _)
      (prod_le_prod (fun k _ ↦ pow_nonneg (ha k).le _)
        fun k _ ↦ pow_le_pow_left₀ (ha k).le (ham k).le _)
      (prod_nonneg fun k _ ↦ pow_nonneg (ha k).le _)
      (pow_nonneg ((ha i).le.trans (ham i).le) _)) (Nat.cast_nonneg _)
  -- a type `i₀` present in `c`, and a type `j` present after one occurrence of `i₀` is removed
  obtain ⟨i₀, -, hi₀⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := c) (by omega)
  obtain ⟨j, -, hj⟩ : ∃ j ∈ univ, Function.update c i₀ (c i₀ - 1) j ≠ 0 := by
    refine exists_ne_zero_of_sum_ne_zero ?_
    have h := add_sum_erase univ c (mem_univ i₀)
    rw [sum_update_of_mem (mem_univ i₀), ← sdiff_singleton_eq_erase] at *
    omega
  have hlt : g a i₀ < g m i₀ := by
    simp only [g]
    rw [pow_mul_prod_erase_eq_prod_update, pow_mul_prod_erase_eq_prod_update]
    refine mul_lt_mul_of_pos_left (prod_lt_prod (fun k _ ↦ pow_pos (ha k) _)
      (fun k _ ↦ pow_le_pow_left₀ (ha k).le (ham k).le _)
      ⟨j, mem_univ j, pow_lt_pow_left₀ (ham j) (ha j).le hj⟩) ?_
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero hi₀)
  have hS : ∑ i, g a i * (b i - a i) < ∑ i, g m i * (b i - a i) :=
    sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hgle i) (sub_nonneg.2 (hab i).le))
      ⟨i₀, mem_univ _, mul_lt_mul_of_pos_right hlt (sub_pos.2 (hab i₀))⟩
  change ∏ i, a i ^ c i + ∑ i, g a i * (m i - a i) ≤ ∏ i, m i ^ c i at h1
  change ∏ i, m i ^ c i + ∑ i, g m i * (b i - m i) ≤ ∏ i, b i ^ c i at h2
  change ∏ i, a i ^ c i + ∑ i, g a i * (b i - a i) < ∏ i, b i ^ c i
  rw [e1] at h1
  rw [e2] at h2
  linarith

/-- **A monomial lies below its chord to the all-ones point**: for `0 ≤ a ≤ 1` and `t ∈ [0, 1]`,
`Π ((1 − t)·a_i + t)^{c_i} ≤ (1 − t)·Π a_i^{c_i} + t`. -/
theorem prod_pow_segment_one_le {ι : Type*} [Fintype ι] (c : ι → ℕ) {a : ι → ℝ} {t : ℝ}
    (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∏ i, ((1 - t) * a i + t) ^ c i ≤ (1 - t) * ∏ i, a i ^ c i + t := by
  classical
  set y : ι → ℝ := fun i ↦ (1 - t) * a i + t with hy
  have hya : ∀ i, y i - a i = t * (1 - a i) := fun i ↦ by simp only [hy]; ring
  have h1y : ∀ i, 1 - y i = (1 - t) * (1 - a i) := fun i ↦ by simp only [hy]; ring
  have hay : ∀ i, a i ≤ y i := fun i ↦
    sub_nonneg.1 (hya i ▸ mul_nonneg ht0 (sub_nonneg.2 (ha1 i)))
  have hy1 : ∀ i, y i ≤ 1 := fun i ↦
    sub_nonneg.1 (h1y i ▸ mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 (ha1 i)))
  set g : ι → ℝ := fun i ↦ (c i : ℝ) * (y i ^ (c i - 1) * ∏ k ∈ univ.erase i, y k ^ c k) with hg
  have h1 := prod_pow_add_sum_le univ c (a := y) (b := 1)
    (fun i _ _ ↦ (ha i).trans (hay i)) fun i _ _ ↦ hy1 i
  have h2 := prod_pow_sub_prod_pow_le_sum univ c (a := a) (b := y) (fun i _ ↦ ha i)
    fun i _ ↦ hay i
  have e1 : ∑ i, g i * ((1 : ι → ℝ) i - y i) = (1 - t) * ∑ i, g i * (1 - a i) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [Pi.one_apply, h1y]; ring
  have e2 : ∑ i, g i * (y i - a i) = t * ∑ i, g i * (1 - a i) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [hya]; ring
  rw [show ∑ i, _ = _ from e1] at h1
  rw [show ∑ i, _ = _ from e2] at h2
  simp only [Pi.one_apply, one_pow, prod_const_one] at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 ht0,
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 ht1)]

/-- **The chord to the all-ones point, strictly**: for `0 ≤ a < 1`, `t ∈ (0, 1)` and `Σ c ≥ 2`,
`Π ((1 − t)·a_i + t)^{c_i} < (1 − t)·Π a_i^{c_i} + t`. -/
theorem prod_pow_segment_one_lt {ι : Type*} [Fintype ι] (c : ι → ℕ) {a : ι → ℝ} {t : ℝ}
    (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i < 1) (ht0 : 0 < t) (ht1 : t < 1) (hc : 2 ≤ ∑ i, c i) :
    ∏ i, ((1 - t) * a i + t) ^ c i < (1 - t) * ∏ i, a i ^ c i + t := by
  classical
  set y : ι → ℝ := fun i ↦ (1 - t) * a i + t with hy
  have hya : ∀ i, y i - a i = t * (1 - a i) := fun i ↦ by simp only [hy]; ring
  have h1y : ∀ i, 1 - y i = (1 - t) * (1 - a i) := fun i ↦ by simp only [hy]; ring
  have hay : ∀ i, a i < y i := fun i ↦
    sub_pos.1 (hya i ▸ mul_pos ht0 (sub_pos.2 (ha1 i)))
  have hy1 : ∀ i, y i < 1 := fun i ↦
    sub_pos.1 (h1y i ▸ mul_pos (sub_pos.2 ht1) (sub_pos.2 (ha1 i)))
  set g : ι → ℝ := fun i ↦ (c i : ℝ) * (y i ^ (c i - 1) * ∏ k ∈ univ.erase i, y k ^ c k) with hg
  have h1 := prod_pow_add_sum_lt c (a := y) (b := 1)
    (fun i ↦ (ha i).trans_lt (hay i)) (fun i ↦ hy1 i) hc
  have h2 := prod_pow_sub_prod_pow_le_sum univ c (a := a) (b := y) (fun i _ ↦ ha i)
    fun i _ ↦ (hay i).le
  have e1 : ∑ i, g i * ((1 : ι → ℝ) i - y i) = (1 - t) * ∑ i, g i * (1 - a i) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [Pi.one_apply, h1y]; ring
  have e2 : ∑ i, g i * (y i - a i) = t * ∑ i, g i * (1 - a i) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [hya]; ring
  rw [show ∑ i, _ = _ from e1] at h1
  rw [show ∑ i, _ = _ from e2] at h2
  simp only [Pi.one_apply, one_pow, prod_const_one] at h1
  nlinarith [mul_lt_mul_of_pos_left h1 ht0,
    mul_le_mul_of_nonneg_left h2 (sub_pos.2 ht1).le]

open Matrix in
open scoped Topology ENNReal NNReal in
/-- **Weierstrass, upper, with a quadratic remainder.** For a family in `[0,1]`,
`Π (1 − aᵢ) ≤ 1 − Σ aᵢ + (Σ aᵢ)²/2`, by induction from the lower bound `one_sub_sum_le_prod`. -/
theorem prod_one_sub_le {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, (0 : ℝ) ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ (1 : ℝ)) : ∏ i ∈ s, ((1 : ℝ) - a i) ≤ (1 :
    ℝ) - ∑ i ∈ s, a i + (∑ i ∈ s, a i) ^ (2 : ℕ) / (2 : ℝ) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
      have ha0x : 0 ≤ a x := ha0 x (Finset.mem_cons_self x s)
      have ha1x : a x ≤ 1 := ha1 x (Finset.mem_cons_self x s)
      have ha0s : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_cons_of_mem hi)
      have ha1s : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_cons_of_mem hi)
      have ih' := ih ha0s ha1s
      have hT : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha0s
      have hlow : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
        have h := one_sub_sum_le_prod s (b := fun i => 1 - a i)
          (fun i hi => by linarith [ha1s i hi]) (fun i hi => by linarith [ha0s i hi])
        simpa using h
      rw [Finset.sum_cons, Finset.prod_cons]
      nlinarith [mul_nonneg ha0x (sub_nonneg.mpr hlow), sq_nonneg (a x)]

open Matrix in
open scoped Topology ENNReal NNReal in
/-- **The second-order upper bound**, in the height-product form, for `v ≥ 0`, `t ≥ 0` and
`t·v_i ≤ 1`. -/
theorem prod_pow_one_sub_le {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : ∀ (i : ι), (0 : ℝ) ≤ v i) (c : ι → ℕ) {t : ℝ} (ht0 : (0 : ℝ) ≤ t)
    (ht1 : ∀ (i : ι), t * v i ≤ (1 : ℝ)) : ∏ i, ((1 : ℝ) - t * v i) ^ c i ≤ (1 : ℝ) - t * ∑ i, (↑(c
    i) : ℝ) * v i + (t * ∑ i, (↑(c i) : ℝ) * v i) ^ (2 : ℕ) / (2 : ℝ) := by
  classical
  have h := prod_one_sub_le (Finset.univ : Finset (Σ i : ι, Fin (c i)))
    (a := fun e => t * v e.1) (fun e _ => mul_nonneg ht0 (hv e.1)) (fun e _ => ht1 e.1)
  rw [prod_sigma_eq_prod_pow c (fun i => 1 - t * v i),
    sum_sigma_eq_sum_nsmul c (fun i => t * v i)] at h
  have hsum : (∑ i, (c i : ℝ) * (t * v i)) = t * ∑ i, (c i : ℝ) * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rwa [hsum] at h

end Finset

namespace ENNReal

open scoped Matrix Topology in
/-- **Union bound**, in the additive form that avoids `ℝ≥0∞`'s truncated subtraction. Classically
`1 - ∏ xᵢ ≤ ∑ (1 - xᵢ)`. Here `xᵢ ≤ 1` and `1 ≤ xᵢ + vᵢ`, and the conclusion is `1 ≤ ∏ xᵢ + ∑ vᵢ`.
-/
theorem one_le_prod_add_sum {ι : Type*} (s : Finset ι) (x v : ι → ENNReal)
    (hx : ∀ (i : ι), x i ≤ (1 : ENNReal)) (h : ∀ (i : ι), (1 : ENNReal) ≤ x i + v i) : (1 : ENNReal)
    ≤ ∏ i ∈ s, x i + ∑ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have key : x a ≤ x a * (∏ i ∈ s, x i) + ∑ i ∈ s, v i := by
      calc x a = x a * 1 := by rw [mul_one]
        _ ≤ x a * ((∏ i ∈ s, x i) + ∑ i ∈ s, v i) := by gcongr
        _ = x a * (∏ i ∈ s, x i) + x a * ∑ i ∈ s, v i := by rw [mul_add]
        _ ≤ x a * (∏ i ∈ s, x i) + ∑ i ∈ s, v i :=
              add_le_add le_rfl (mul_le_of_le_one_left' (hx a))
    calc 1 ≤ x a + v a := h a
      _ ≤ (x a * (∏ i ∈ s, x i) + ∑ i ∈ s, v i) + v a := add_le_add key le_rfl
      _ = x a * (∏ i ∈ s, x i) + (v a + ∑ i ∈ s, v i) := by ring

open scoped Matrix Topology in
/-- The union bound with multiplicities: each index `S` occurs `m S` times. Here `x S ≤ 1` and
`1 ≤ x S + v S`. -/
theorem one_le_prod_pow_add_sum {V : Type*} [Fintype V] (x v : V → ENNReal) (m : V → ℕ)
    (hx : ∀ (S : V), x S ≤ (1 : ENNReal)) (h : ∀ (S : V), (1 : ENNReal) ≤ x S + v S) : (1 : ENNReal)
    ≤ ∏ S, x S ^ m S + ∑ S, (↑(m S) : ENNReal) * v S := by
  classical
  have base := one_le_prod_add_sum (Finset.univ : Finset (Σ S : V, Fin (m S)))
      (fun c => x c.1) (fun c => v c.1) (fun c => hx c.1) (fun c => h c.1)
  rw [Fintype.prod_sigma, Fintype.sum_sigma] at base
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at base
  exact base

end ENNReal

end

/-! ### Positivity of a product with a nonnegative factor -/

section

namespace Real

open Matrix in
/-- A product of two reals, the first nonnegative, is positive exactly when both
factors are — the two-directional form of `mul_pos`. Only the *first* factor needs
to be known nonnegative. -/
theorem mul_pos_iff_of_nonneg {x y : ℝ} (hx : (0 : ℝ) ≤ x) : (0 : ℝ) < x * y ↔ (0 : ℝ) < x ∧ (0 : ℝ)
    < y := by
  rw [mul_pos_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h
    · exact absurd h (not_lt.mpr hx)
  · exact Or.inl

end Real

/-- A value of `[0, ∞]` solving `Y = a Y + c` with `a ≥ 1` and `c ≠ 0` is infinite. -/
theorem ENNReal.eq_top_of_eq_mul_add {Y a c : ENNReal} (h : Y = a * Y + c) (ha : (1 : ENNReal) ≤ a)
    (hc : c ≠ (0 : ENNReal)) : Y = ⊤ := by
  by_contra hY
  have h1 : Y + c ≤ Y + 0 := by
    calc Y + c ≤ a * Y + c := add_le_add_left (le_mul_of_one_le_left bot_le ha) c
      _ = Y + 0 := by rw [add_zero, ← h]
  exact hc (le_antisymm ((ENNReal.add_le_add_iff_left hY).1 h1) bot_le)

section

open scoped ENNReal

namespace Finsupp

/-- **Bernoulli's inequality for a product of powers** in `[0, ∞]`:
`1 + Σ_i b_i·d_i ≤ Π_i (1 + d_i)^{b_i}`. -/
theorem one_add_tsum_mul_le_prod_pow {ι : Type*} (b : ι →₀ ℕ) (d : ι → ℝ≥0∞) :
    1 + ∑' i, (b i : ℝ≥0∞) * d i ≤ b.prod fun i k => (1 + d i) ^ k := by
  classical
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp only [Finsupp.add_apply, Nat.cast_add, add_mul, ENNReal.tsum_add]
    set A := ∑' i, (f i : ℝ≥0∞) * d i
    set B := ∑' i, (g i : ℝ≥0∞) * d i
    calc 1 + (A + B) = (1 + B) + A := by ring
      _ ≤ (1 + B) + (A + A * B) := by gcongr; exact le_self_add
      _ = (1 + A) * (1 + B) := by ring
      _ ≤ _ := mul_le_mul' hf hg
  | single a m =>
    rw [Finsupp.prod_single_index (by simp), tsum_eq_single a fun i hi => by
      simp [Ne.symm hi], Finsupp.single_eq_same]
    induction m with
    | zero => simp
    | succ m ih =>
      calc 1 + ((m + 1 : ℕ) : ℝ≥0∞) * d a = (1 + m * d a) + d a := by push_cast; ring
        _ ≤ (1 + m * d a) + (1 + m * d a) * d a := by
            gcongr; exact le_mul_of_one_le_left zero_le le_self_add
        _ = (1 + m * d a) * (1 + d a) := by ring
        _ ≤ (1 + d a) ^ m * (1 + d a) := by gcongr
        _ = (1 + d a) ^ (m + 1) := (pow_succ _ _).symm

/-- **The strict Bernoulli inequality**: at degree at least two, with `d` positive on the support
and finite, `1 + Σ_i b_i·d_i < Π_i (1 + d_i)^{b_i}`. -/
theorem one_add_tsum_mul_lt_prod_pow {ι : Type*} {b : ι →₀ ℕ} {d : ι → ℝ≥0∞}
    (hb : 2 ≤ b.degree) (hd : ∀ i ∈ b.support, 0 < d i) (hfin : ∀ i, d i ≠ ⊤) :
    1 + ∑' i, (b i : ℝ≥0∞) * d i < b.prod fun i k => (1 + d i) ^ k := by
  classical
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hb0
  have hle : Finsupp.single i 1 ≤ b := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  set b' := b - Finsupp.single i 1
  have hsplit : Finsupp.single i 1 + b' = b := add_tsub_cancel_of_le hle
  have hdeg : (Finsupp.single i 1 + b').degree = 1 + b'.degree := by
    rw [map_add, Finsupp.degree_single]
  have hb'0 : b' ≠ 0 := by
    rintro h
    rw [hsplit, h, map_zero] at hdeg
    omega
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2 hb'0
  have hjb : j ∈ b.support := by
    rw [Finsupp.mem_support_iff] at hj ⊢
    have : b' j ≤ b j := tsub_le_self
    omega
  have hBtop : ∑' k, (b' k : ℝ≥0∞) * d k ≠ ⊤ := by
    rw [tsum_eq_sum (s := b'.support) fun k hk => by simp [Finsupp.notMem_support_iff.1 hk]]
    exact ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hfin k)
  set B := ∑' k, (b' k : ℝ≥0∞) * d k
  have hBpos : 0 < B := by
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum j)
    exact ENNReal.mul_pos (by exact_mod_cast Finsupp.mem_support_iff.1 hj) (hd j hjb).ne'
  have hsum : ∑' k, (b k : ℝ≥0∞) * d k = d i + B := by
    conv_lhs => rw [← hsplit]
    simp only [Finsupp.add_apply, Nat.cast_add, add_mul, ENNReal.tsum_add]
    rw [tsum_eq_single i fun k hk => by simp [Ne.symm hk]]
    simp only [Finsupp.single_eq_same, Nat.cast_one, one_mul]
    rfl
  have hprod : (b.prod fun k n => (1 + d k) ^ n) =
      (1 + d i) * b'.prod fun k n => (1 + d k) ^ n := by
    conv_lhs => rw [← hsplit]
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), pow_one]
  rw [hsum, hprod]
  calc 1 + (d i + B) < (1 + (d i + B)) + d i * B :=
        ENNReal.lt_add_right (by simp [hfin i, hBtop]) (ENNReal.mul_pos (hd i hi).ne' hBpos.ne').ne'
    _ = (1 + d i) * (1 + B) := by ring
    _ ≤ _ := by gcongr; exact one_add_tsum_mul_le_prod_pow b' d

end Finsupp

end

end
