/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Interlaced partial fractions, and the Möbius transform of a real-rooted polynomial

A rational polynomial that is over `ℝ` a product of distinct linear factors, with one positive root
`z` and finitely many negative roots, is, after division by a product of linear factors with
rational poles placed just above each negative root, a sum of simple fractions with positive
rational coefficients. Evaluated at `z` this gives `1 / z = c + ∑ i, w i / (z + β i)` with `c`,
`β i`, `w i` positive rationals. A Möbius map `u ↦ (u − p) / (q − u)` with rationals `p < q` around
a positive root, and no other root in `[p, q]`, sends every other real root to a negative number.

## Main results

The normalised forms, with the poles close above the negative roots and `∑ i, w i < 1`:

* `Polynomial.exists_rat_interlace_close` — rationals interlacing finitely many negative reals,
  each within a prescribed `ε` above its root.
* `Polynomial.exists_rat_inv_eq_add_sum_div_add_sum_lt_one` — the partial-fraction equation
  `1 / z = c + ∑ i, w i / (z + β i)` at positive rationals with `∑ i, w i < 1`.
* `Polynomial.exists_rat_inv_eq_add_sum_div_add_sum_lt_one_of_minpoly` — the same at a positive
  algebraic `y` every other conjugate of which is a negative real.
* `Polynomial.exists_rat_mobius_inv_eq_add_sum_div_add_sum_lt_one_of_minpoly` — its Möbius form
  for a positive algebraic number all of whose conjugates are real.

The same without the normalisation:

* `Polynomial.exists_rat_interlace` — rationals `b i` just above finitely many distinct negative
  reals `t i`, with `b i − t j` and `b i − b j` of the same sign for `i ≠ j`.
* `Polynomial.exists_rat_inv_eq_add_sum_div_add` — if `P ∈ ℚ[X]` is, over `ℝ`, a nonzero
  rational multiple of `(X − z) · ∏ i (X − t i)` with `z > 0` and the `t i` distinct and
  negative, then `1 / z = c + ∑ i, w i / (z + β i)` with positive rationals `c`, `β i`, `w i`.
* `Polynomial.exists_finset_map_minpoly_eq_mul_prod` — if every complex root of the minimal
  polynomial over `ℚ` of a real algebraic `y` is real, then over `ℝ` that polynomial is
  `(X − y) · ∏_{t ∈ N} (X − t)` for a finite set `N` of real roots not containing `y`.
* `Polynomial.exists_map_eq_C_mul_prod_div_sub` — the Möbius transform: a rational polynomial
  equal over `ℝ` to `∏_{u ∈ S} (X − u)` has, for rationals `p, q` with `q ∉ S`, a rational
  companion equal over `ℝ` to `P(q) · ∏_{u ∈ S} (X − (u − p) / (q − u))`.
* `Polynomial.exists_rat_inv_eq_add_sum_div_add_of_minpoly` — a positive algebraic `y` whose
  conjugates other than itself are negative reals has `1 / y = c + ∑ i, w i / (y + β i)` with
  positive rationals `c`, `β i`, `w i`.

Two identities for the nodal weights `W k` at distinct nodes `v k`, with `p` monic of degree the
number of nodes:

* `Lagrange.sum_nodalWeight_mul_inv_sub_mul_eval_eq_neg_one` — `∑ k, W k (z - v k)⁻¹ p (v k) = -1`
  at a root `z` of `p` that is no node.
* `Lagrange.sum_nodalWeight_mul_eval_eq` — `∑ k, W k p (v k) = p.nextCoeff + ∑ k, v k`.

## Modeling decisions

* The conjugates of a real algebraic `y` are the complex roots of `minpoly ℚ y`; "every conjugate
  is real" is `∀ z : ℂ, aeval z (minpoly ℚ y) = 0 → z.im = 0`.
* The partial-fraction identity is obtained from Lagrange interpolation at the nodes `0` and
  `b i` (Mathlib's `Lagrange.eq_interpolate` and `Lagrange.eval_interpolate_not_at_node`); the
  positivity of the coefficients comes from the interlacing of the poles with the roots.
* The rational data are produced with the number of poles equal to the number of other roots;
  the sums are indexed by `Fin k`.

## Scope

* No bound on the size of the rational data is given here.
* Repeated roots are not treated here: the polynomials are products of distinct linear factors.
* Numbers with a non-real conjugate are not treated here.

## Tags

partial fractions, interlacing, real-rooted polynomial, totally real, minimal polynomial,
Möbius transformation
-/

@[expose] public section

noncomputable section

namespace Lagrange

open Polynomial Finset

variable {F ι : Type*} [Field F] [DecidableEq ι] {s : Finset ι} {v : ι → F} {p : F[X]}

omit [DecidableEq ι] in
/-- A monic polynomial whose degree is the number of nodes differs from the nodal polynomial by a
polynomial of degree below that number. -/
private theorem degree_sub_nodal_lt (hp : p.Monic) (hdeg : p.natDegree = s.card) (v : ι → F) :
    (p - nodal s v).degree < s.card := by
  have hpd : p.degree = s.card := by rw [degree_eq_natDegree hp.ne_zero, hdeg]
  have hNd : (nodal s v).degree = s.card := degree_nodal
  calc (p - nodal s v).degree < p.degree := degree_sub_lt_left (hpd.trans hNd.symm) hp.ne_zero
        (by rw [hp.leadingCoeff, nodal_monic.leadingCoeff])
    _ = _ := hpd

/-- For a monic `p` of degree the number of nodes, distinct nodes `v k` and a root `z` of `p` that
is no node, `∑ k, W k (z - v k)⁻¹ p (v k) = -1`, with `W k` the nodal weights. -/
theorem sum_nodalWeight_mul_inv_sub_mul_eval_eq_neg_one (hp : p.Monic)
    (hdeg : p.natDegree = s.card) (hv : Set.InjOn v s) {z : F} (hz : p.eval z = 0)
    (hzv : ∀ k ∈ s, z ≠ v k) :
    ∑ k ∈ s, nodalWeight s v k * (z - v k)⁻¹ * p.eval (v k) = -1 := by
  have hev := congrArg (eval z) (eq_interpolate (s := s) (v := v) hv
    (degree_sub_nodal_lt hp hdeg v))
  rw [eval_interpolate_not_at_node _ hzv] at hev
  have hNz : (nodal s v).eval z ≠ 0 := eval_nodal_not_at_node hzv
  have e2 : ∑ k ∈ s, nodalWeight s v k * (z - v k)⁻¹ * (p - nodal s v).eval (v k) =
      ∑ k ∈ s, nodalWeight s v k * (z - v k)⁻¹ * p.eval (v k) := sum_congr rfl fun k hk => by
    rw [eval_sub, eval_nodal_at_node hk, sub_zero]
  rw [e2, eval_sub, hz, zero_sub] at hev
  refine mul_left_cancel₀ hNz ?_
  linear_combination -hev

/-- For a monic `p` of degree the number of distinct nodes `v k`, the sum `∑ k, W k p (v k)`, with
`W k` the nodal weights, is `p.nextCoeff + ∑ k, v k`. -/
theorem sum_nodalWeight_mul_eval_eq (hp : p.Monic) (hdeg : p.natDegree = s.card)
    (hv : Set.InjOn v s) :
    ∑ k ∈ s, nodalWeight s v k * p.eval (v k) = p.nextCoeff + ∑ k ∈ s, v k := by
  rcases Nat.eq_zero_or_pos s.card with h0 | h0
  · have hs : s = ∅ := card_eq_zero.1 h0
    rw [hs, card_empty] at hdeg
    simp [hs, nextCoeff, hdeg]
  have h1 := coeff_eq_sum (s := s) (v := v) hv (degree_sub_nodal_lt hp hdeg v)
  have hp1 : p.coeff (s.card - 1) = p.nextCoeff := by
    rw [nextCoeff_of_natDegree_pos (by omega), hdeg]
  have hN1 : (nodal s v).coeff (s.card - 1) = -∑ k ∈ s, v k := by
    have hNn : 0 < (nodal s v).natDegree := by rw [natDegree_nodal]; exact h0
    have h := nextCoeff_of_natDegree_pos hNn
    rw [natDegree_nodal] at h
    rw [← h, nodal, Monic.nextCoeff_prod _ _ fun i _ => monic_X_sub_C _]
    simp [nextCoeff_X_sub_C, sum_neg_distrib]
  rw [coeff_sub, hp1, hN1, sub_neg_eq_add] at h1
  rw [h1]
  refine sum_congr rfl fun k hk => ?_
  rw [eval_sub, eval_nodal_at_node hk, sub_zero, nodalWeight, prod_inv_distrib, inv_mul_eq_div]

end Lagrange

namespace Polynomial

open Finset

/-- **Rational points interlacing a finite set of negative reals, within `ε`.** As in
`Polynomial.exists_rat_interlace`, with in addition `b i < t i + ε`. Here `0 < ε`. -/
theorem exists_rat_interlace_close {ι : Type*} [Finite ι] {t : ι → ℝ}
    (ht : Function.Injective t) (hneg : ∀ i, t i < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ι → ℚ, (∀ i, t i < b i) ∧ (∀ i, (b i : ℝ) < 0) ∧ (∀ i, (b i : ℝ) < t i + ε) ∧
      ∀ i j, i ≠ j → 0 < ((b i : ℝ) - t j) * (b i - b j) := by
  classical
  obtain ⟨δ, hδ, hδt, hδd⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ i, δ ≤ -t i) ∧
      ∀ i j, i ≠ j → δ ≤ |t i - t j| := by
    let f : ι ⊕ (ι × ι) → ℝ :=
      Sum.elim (fun i ↦ -t i) (fun q ↦ if q.1 = q.2 then 1 else |t q.1 - t q.2|)
    have hf : ∀ a, 0 < f a := by
      rintro (i | ⟨i, j⟩)
      · simp only [f, Sum.elim_inl]
        linarith [hneg i]
      · simp only [f, Sum.elim_inr]
        split_ifs with h
        · exact one_pos
        · exact abs_pos.2 (sub_ne_zero.2 (ht.ne h))
    rcases isEmpty_or_nonempty (ι ⊕ (ι × ι)) with he | hne
    · exact ⟨1, one_pos, fun i ↦ (he.false (Sum.inl i)).elim,
        fun i _ _ ↦ (he.false (Sum.inl i)).elim⟩
    · obtain ⟨a₀, ha₀⟩ := Finite.exists_min f
      refine ⟨f a₀, hf a₀, fun i ↦ ha₀ (Sum.inl i), fun i j hij ↦ ?_⟩
      have := ha₀ (Sum.inr (i, j))
      simpa [f, hij] using this
  choose b hb using fun i ↦
    exists_rat_btwn (show t i < t i + min δ ε from by linarith [lt_min hδ hε])
  have hbδ : ∀ i, (b i : ℝ) < t i + δ := fun i ↦ (hb i).2.trans_le (by linarith [min_le_left δ ε])
  refine ⟨b, fun i ↦ (hb i).1, fun i ↦ by linarith [hbδ i, hδt i],
    fun i ↦ (hb i).2.trans_le (by linarith [min_le_right δ ε]), fun i j hij ↦ ?_⟩
  have hd := hδd i j hij
  rcases lt_or_gt_of_ne (ht.ne hij) with h | h
  · rw [abs_of_neg (by linarith)] at hd
    have h1 := hbδ i
    have h2 := (hb j).1
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · rw [abs_of_pos (by linarith)] at hd
    have h1 := (hb i).1
    have h2 := hbδ j
    exact mul_pos (by linarith) (by linarith)

/-- **Rational points interlacing a finite set of negative reals.** For finitely many distinct
negative reals `t i` there are rationals `b i` with `t i < b i < 0` such that, for `i ≠ j`, the
numbers `b i - t j` and `b i - b j` have the same sign: `b i` lies just above `t i`, below every
`t j` above `t i`. -/
theorem exists_rat_interlace {ι : Type*} [Finite ι] {t : ι → ℝ} (ht : Function.Injective t)
    (hneg : ∀ i, t i < 0) :
    ∃ b : ι → ℚ, (∀ i, t i < b i) ∧ (∀ i, (b i : ℝ) < 0) ∧
      ∀ i j, i ≠ j → 0 < ((b i : ℝ) - t j) * (b i - b j) := by
  obtain ⟨b, h1, h2, -, h3⟩ := exists_rat_interlace_close ht hneg one_pos
  exact ⟨b, h1, h2, h3⟩

/-- The value at a rational point of a rational polynomial, read in `ℝ`. -/
lemma ratCast_eval_eq_eval_map (P : ℚ[X]) (q : ℚ) :
    ((P.eval q : ℚ) : ℝ) = (P.map (algebraMap ℚ ℝ)).eval (q : ℝ) := by
  rw [eval_map_algebraMap, show (q : ℝ) = algebraMap ℚ ℝ q from rfl, aeval_algebraMap_apply,
    aeval_def, Algebra.algebraMap_self]
  rfl

/-- Let the nodes `v` have `v none = 0` and `v (some i)` negative and above `t i`, and for `i ≠ j`
let `v (some i) - t j` and `v (some i) - v (some j)` have the same strict sign. Then the nodal
weight at `some i` times the value there of `(X - z) · ∏ j (X - t j)`, with `z ≥ 0`, is
positive. -/
private theorem nodalWeight_mul_eval_pos_of_interlace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ℝ} (hz : 0 ≤ z) {t : ι → ℝ} {v : Option ι → ℝ} (hv0 : v none = 0)
    (hb0 : ∀ i, v (some i) < 0) (hbt : ∀ i, t i < v (some i))
    (hbb : ∀ i j, i ≠ j → 0 < (v (some i) - t j) * (v (some i) - v (some j))) (i : ι) :
    0 < Lagrange.nodalWeight (univ : Finset (Option ι)) v (some i) *
      ((X - C z) * ∏ j, (X - C (t j))).eval (v (some i)) := by
  have hpe : ∀ x : ℝ, ((X - C z) * ∏ i, (X - C (t i))).eval x = (x - z) * ∏ i, (x - t i) :=
    fun x ↦ by simp [eval_prod]
  set b : ι → ℝ := fun i ↦ v (some i) with hb
  have hv_some : ∀ i, v (some i) = b i := fun i ↦ rfl
  let g : Option ι → ℝ := fun k ↦ if k = some i then 1 else b i - v k
  have hg : ∏ k ∈ univ.erase (some i), (b i - v k) = ∏ k, g k := by
    rw [← mul_prod_erase univ g (mem_univ (some i))]
    simp only [g, if_pos rfl, one_mul]
    exact prod_congr rfl fun k hk ↦ (if_neg (ne_of_mem_erase hk)).symm
  have hg' : ∏ k, g k = b i * ∏ j, (if j = i then 1 else b i - b j) := by
    rw [Fintype.prod_option]
    simp [g, hv0, hv_some]
  have hWi : Lagrange.nodalWeight (univ : Finset (Option ι)) v (some i) = (∏ k, g k)⁻¹ := by
    rw [Lagrange.nodalWeight, prod_inv_distrib, ← hg]
  rw [hv_some, hWi, hg', hpe, ← div_eq_inv_mul, mul_div_mul_comm, ← prod_div_distrib]
  refine mul_pos (div_pos_iff.2 (Or.inr ⟨?_, hb0 i⟩)) (prod_pos fun j _ ↦ ?_)
  · have : b i < 0 := hb0 i
    linarith
  split_ifs with hji
  · subst hji
    rw [div_one]
    exact sub_pos.2 (hbt j)
  · exact div_pos_iff.2 (mul_pos_iff.1 (hbb i j (Ne.symm hji)))

/-- **Normalised interlaced partial fractions.** Let `P ∈ ℚ[X]` be, over `ℝ`, a nonzero rational
multiple of `(X − z) · ∏ i (X − t i)` with `z > 0` and the `t i` distinct negative reals. Then there
are positive rationals `c`, `β i`, `w i` with `1 / z = c + ∑ i, w i / (z + β i)` and `∑ i, w i < 1`.
-/
theorem exists_rat_inv_eq_add_sum_div_add_sum_lt_one {ι : Type*} [Fintype ι] {P : ℚ[X]} {L : ℚ}
    (hL : L ≠ 0) {z : ℝ} (hz : 0 < z) {t : ι → ℝ} (ht : Function.Injective t)
    (hneg : ∀ i, t i < 0)
    (hP : P.map (algebraMap ℚ ℝ) = C (L : ℝ) * ((X - C z) * ∏ i, (X - C (t i)))) :
    ∃ (c : ℚ) (β w : ι → ℚ), 0 < c ∧ (∀ i, 0 < β i) ∧ (∀ i, 0 < w i) ∧ ∑ i, w i < 1 ∧
      z⁻¹ = c + ∑ i, (w i : ℝ) / (z + β i) := by
  classical
  obtain ⟨b, hbt, hb0, hbc, hbb⟩ := exists_rat_interlace_close ht hneg
    (show 0 < z / (Fintype.card ι + 1) by positivity)
  set p : ℝ[X] := (X - C z) * ∏ i, (X - C (t i)) with hp
  have hpe : ∀ x : ℝ, p.eval x = (x - z) * ∏ i, (x - t i) := fun x ↦ by
    simp [hp, eval_prod]
  have hPe : ∀ q : ℚ, ((P.eval q : ℚ) : ℝ) = L * p.eval (q : ℝ) := fun q ↦ by
    rw [ratCast_eval_eq_eval_map, hP, eval_mul, eval_C]
  -- the nodes: `0` and the points `b i`
  let vq : Option ι → ℚ := fun k ↦ k.elim 0 b
  let v : Option ι → ℝ := fun k ↦ (vq k : ℝ)
  have hv_none : v none = 0 := by simp [v, vq]
  have hv_some : ∀ i, v (some i) = b i := fun i ↦ rfl
  have hv_inj : Function.Injective v := by
    rintro (_ | i) (_ | j) h
    · rfl
    · rw [hv_none, hv_some] at h
      exact absurd h.symm (hb0 j).ne
    · rw [hv_none, hv_some] at h
      exact absurd h (hb0 i).ne
    · rw [hv_some, hv_some] at h
      by_contra hij
      have := hbb i j fun e ↦ hij (congrArg some e)
      rw [h, sub_self, mul_zero] at this
      exact lt_irrefl _ this
  have hpm : p.Monic :=
    (monic_X_sub_C z).mul (monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _)
  have hpdeg : p.natDegree = Fintype.card ι + 1 := by
    rw [hp, (monic_X_sub_C z).natDegree_mul (monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _),
      natDegree_X_sub_C, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _]
    simp [add_comm]
  have hpcard : p.natDegree = (univ : Finset (Option ι)).card := by
    rw [hpdeg, card_univ, Fintype.card_option]
  have hzne : ∀ k ∈ (univ : Finset (Option ι)), z ≠ v k := by
    rintro (_ | i) _
    · rw [hv_none]
      exact hz.ne'
    · rw [hv_some]
      exact ne_of_gt ((hb0 i).trans hz)
  set W := Lagrange.nodalWeight (univ : Finset (Option ι)) v with hW
  have hS : ∑ k, W k * (z - v k)⁻¹ * p.eval (v k) = -1 :=
    Lagrange.sum_nodalWeight_mul_inv_sub_mul_eval_eq_neg_one hpm hpcard hv_inj.injOn
      (by rw [hpe, sub_self, zero_mul]) hzne
  rw [Fintype.sum_option, hv_none] at hS
  simp only [hv_some, sub_zero] at hS
  -- the signs
  have hWnone : 0 < W none := by
    rw [hW, Lagrange.nodalWeight]
    refine prod_pos fun k hk ↦ ?_
    obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 (ne_of_mem_erase hk)
    rw [hv_none, hv_some]
    exact inv_pos.2 (by linarith [hb0 j])
  have hp0 : p.eval 0 < 0 := by
    rw [hpe]
    exact mul_neg_of_neg_of_pos (by linarith) (prod_pos fun i _ ↦ by linarith [hneg i])
  have ha : ∀ i, 0 < W (some i) * p.eval (b i : ℝ) := fun i ↦
    nodalWeight_mul_eval_pos_of_interlace hz.le hv_none hb0 hbt hbb i
  -- the rational data
  set A : ℝ := -(W none * p.eval 0) with hA
  set a : ι → ℝ := fun i ↦ W (some i) * p.eval (b i : ℝ) with ha_def
  have hApos : 0 < A := by rw [hA]; nlinarith
  have key : A * z⁻¹ = 1 + ∑ i, a i / (z - b i) := by
    have : ∑ i, W (some i) * (z - b i)⁻¹ * p.eval (b i : ℝ) = ∑ i, a i / (z - b i) :=
      sum_congr rfl fun i _ ↦ by simp only [a]; ring
    rw [this] at hS
    rw [hA]
    linear_combination -hS
  -- the coefficient of `X ^ (card ι)`: the sum of the residues
  have hcoef : ∑ i, a i = A + (∑ i, (b i : ℝ) - z - ∑ i, t i) := by
    have hp1 : p.nextCoeff = -(z + ∑ i, t i) := by
      rw [hp, Monic.nextCoeff_mul (monic_X_sub_C z)
        (monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _),
        Monic.nextCoeff_prod _ _ fun i _ ↦ monic_X_sub_C _]
      simp [nextCoeff_X_sub_C, sum_neg_distrib]
      ring
    have h1 : ∑ k, W k * p.eval (v k) = p.nextCoeff + ∑ k, v k :=
      Lagrange.sum_nodalWeight_mul_eval_eq hpm hpcard hv_inj.injOn
    rw [Fintype.sum_option, Fintype.sum_option, hv_none, hp1] at h1
    simp only [hv_some, ha_def, hA] at h1 ⊢
    linarith
  have hsumlt : ∑ i, a i < A := by
    rw [hcoef]
    have hle : ∑ i, ((b i : ℝ) - t i) ≤ ∑ _i : ι, z / (Fintype.card ι + 1) :=
      sum_le_sum fun i _ ↦ by linarith [hbc i]
    have hc : (0 : ℝ) < Fintype.card ι + 1 := by positivity
    have hlt : (Fintype.card ι : ℝ) * (z / (Fintype.card ι + 1)) < z := by
      rw [← mul_div_assoc, div_lt_iff₀ hc]
      nlinarith
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hle
    linarith
  let Wq := Lagrange.nodalWeight (univ : Finset (Option ι)) vq
  have hWq : ∀ k, (Wq k : ℝ) = W k := fun k ↦ by
    simp [Wq, hW, Lagrange.nodalWeight, v]
  set Aq : ℚ := -(Wq none * P.eval 0) / L with hAq
  set aq : ι → ℚ := fun i ↦ Wq (some i) * P.eval (b i) / L with haq
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  have hAqR : (Aq : ℝ) = A := by
    rw [hAq]
    push_cast
    rw [hWq, hPe, Rat.cast_zero, hA]
    field_simp
  have haqR : ∀ i, (aq i : ℝ) = a i := fun i ↦ by
    simp only [haq, ha_def]
    push_cast
    rw [hWq, hPe]
    field_simp
  have hAqpos : 0 < Aq := by exact_mod_cast hAqR ▸ hApos
  refine ⟨Aq⁻¹, fun i ↦ -b i, fun i ↦ aq i / Aq, inv_pos.2 hAqpos,
    fun i ↦ by exact_mod_cast neg_pos.2 (hb0 i), fun i ↦ ?_, ?_, ?_⟩
  · have : (0 : ℝ) < aq i / Aq := by rw [haqR, hAqR]; exact div_pos (ha i) hApos
    exact_mod_cast this
  · have : (∑ i, (aq i / Aq : ℚ) : ℝ) < 1 := by
      push_cast
      simp only [haqR, hAqR]
      rw [← sum_div, div_lt_one hApos]
      exact hsumlt
    exact_mod_cast this
  · push_cast
    simp only [haqR, hAqR]
    calc z⁻¹ = A⁻¹ * (A * z⁻¹) := by field_simp
      _ = _ := by
        rw [key, mul_add, mul_one, mul_sum]
        refine congrArg _ (sum_congr rfl fun i _ ↦ ?_)
        rw [← sub_eq_add_neg]
        ring

/-- **Interlaced partial fractions.** Let `P ∈ ℚ[X]` be, over `ℝ`, a nonzero rational multiple of
`(X − z) · ∏ i (X − t i)` with `z > 0` and the `t i` distinct negative reals. Then there are
positive rationals `c`, `β i`, `w i` with `1 / z = c + ∑ i, w i / (z + β i)`. The poles `−β i`
sit just above the roots `t i`. -/
theorem exists_rat_inv_eq_add_sum_div_add {ι : Type*} [Fintype ι] {P : ℚ[X]} {L : ℚ}
    (hL : L ≠ 0) {z : ℝ} (hz : 0 < z) {t : ι → ℝ} (ht : Function.Injective t)
    (hneg : ∀ i, t i < 0)
    (hP : P.map (algebraMap ℚ ℝ) = C (L : ℝ) * ((X - C z) * ∏ i, (X - C (t i)))) :
    ∃ (c : ℚ) (β w : ι → ℚ), 0 < c ∧ (∀ i, 0 < β i) ∧ (∀ i, 0 < w i) ∧
      z⁻¹ = c + ∑ i, (w i : ℝ) / (z + β i) := by
  obtain ⟨c, β, w, hc, hβ, hw, -, he⟩ :=
    exists_rat_inv_eq_add_sum_div_add_sum_lt_one hL hz ht hneg hP
  exact ⟨c, β, w, hc, hβ, hw, he⟩

/-- **A totally real minimal polynomial is a product of distinct real linear factors.** If every
complex root of the minimal polynomial over `ℚ` of a real algebraic `y` is real, then over `ℝ`
it is `(X - y) · ∏_{t ∈ N} (X - t)` for a finite set `N` of real roots not containing `y`. -/
theorem exists_finset_map_minpoly_eq_mul_prod {y : ℝ} (hint : IsIntegral ℚ y)
    (hreal : ∀ z : ℂ, aeval z (minpoly ℚ y) = 0 → z.im = 0) :
    ∃ N : Finset ℝ, y ∉ N ∧ (∀ t ∈ N, aeval t (minpoly ℚ y) = 0) ∧
      (minpoly ℚ y).map (algebraMap ℚ ℝ) = (X - C y) * ∏ t ∈ N, (X - C t) := by
  classical
  set P := minpoly ℚ y with hPdef
  set Pm := P.map (algebraMap ℚ ℝ) with hPm
  have hmon : Pm.Monic := (minpoly.monic hint).map _
  have hroot : ∀ t : ℝ, t ∈ Pm.roots ↔ aeval t P = 0 := fun t ↦ by
    rw [mem_roots hmon.ne_zero, IsRoot, hPm, eval_map_algebraMap]
  have hsplit : Pm.Splits := by
    refine Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) fun a ha ↦ ?_
    have hne : Pm.map (algebraMap ℝ ℂ) ≠ 0 := (hmon.map _).ne_zero
    rw [mem_roots hne, IsRoot, hPm, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      eval_map_algebraMap] at ha
    exact ⟨a.re, Complex.ext (by simp) (by simp [hreal a ha])⟩
  have hsep : Pm.roots.Nodup := nodup_roots (minpoly.irreducible hint).separable.map
  have hy : y ∈ Pm.roots := (hroot y).2 (minpoly.aeval ℚ y)
  refine ⟨Pm.roots.toFinset.erase y, notMem_erase y _, fun t ht ↦
    (hroot t).1 (Multiset.mem_toFinset.1 (mem_of_mem_erase ht)), ?_⟩
  calc Pm = (Pm.roots.map (fun a ↦ X - C a)).prod := hsplit.eq_prod_roots_of_monic hmon
    _ = ∏ t ∈ Pm.roots.toFinset, (X - C t) := by
      rw [prod_eq_multiset_prod, Multiset.toFinset_val, hsep.dedup]
    _ = _ := (mul_prod_erase _ (fun t ↦ X - C t) (Multiset.mem_toFinset.2 hy)).symm

/-- **The Möbius transform of a split rational polynomial.** If a rational polynomial `P` is
`∏_{u ∈ S} (X - u)` over `ℝ` and the rationals `p, q` have `q ∉ S`, there is a rational
polynomial whose roots are the images `(u - p) / (q - u)`: over `ℝ` it is
`P(q) · ∏_{u ∈ S} (X - (u - p) / (q - u))`. -/
theorem exists_map_eq_C_mul_prod_div_sub {P : ℚ[X]} {S : Finset ℝ}
    (hP : P.map (algebraMap ℚ ℝ) = ∏ u ∈ S, (X - C u)) {p q : ℚ} (hq : ∀ u ∈ S, (q : ℝ) ≠ u) :
    ∃ Q : ℚ[X], Q.map (algebraMap ℚ ℝ) =
      C ((P.eval q : ℚ) : ℝ) * ∏ u ∈ S, (X - C ((u - p) / (q - u))) := by
  classical
  set d := S.card with hd
  have hPdeg : P.natDegree = d := by
    rw [← natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective P, hP,
      natDegree_prod_of_monic _ _ fun u _ ↦ monic_X_sub_C u]
    simp [hd]
  refine ⟨∑ k ∈ range (d + 1), C (P.coeff k) * (C q * X + C p) ^ k * (X + 1) ^ (d - k), ?_⟩
  refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (-1 : ℝ)).infinite_compl.mono ?_)
  intro x hx
  rw [Set.mem_compl_singleton_iff] at hx
  have hx1 : x + 1 ≠ 0 := fun h ↦ hx (by linarith)
  set w := ((q : ℝ) * x + p) / (x + 1) with hw
  have hPw : (P.map (algebraMap ℚ ℝ)).eval w = ∑ k ∈ range (d + 1), (P.coeff k : ℝ) * w ^ k := by
    have hlt : (P.map (algebraMap ℚ ℝ)).natDegree < d + 1 := by
      rw [natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective, hPdeg]
      omega
    rw [eval_eq_sum_range' hlt]
    simp [coeff_map]
  have hPq : ((P.eval q : ℚ) : ℝ) = ∏ u ∈ S, ((q : ℝ) - u) := by
    rw [ratCast_eval_eq_eval_map, hP, eval_prod]
    simp
  simp only [Set.mem_ofPred_eq, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    map_C, Polynomial.map_add, map_X, Polynomial.map_one, eval_finsetSum, eval_mul, eval_pow,
    eval_C, eval_add, eval_X, eval_one, eval_prod, eval_sub, hPq]
  have hsum : ∑ k ∈ range (d + 1), (algebraMap ℚ ℝ (P.coeff k)) * ((algebraMap ℚ ℝ q) * x +
      algebraMap ℚ ℝ p) ^ k * (x + 1) ^ (d - k) = (x + 1) ^ d * ∑ k ∈ range (d + 1),
        (P.coeff k : ℝ) * w ^ k := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hpow : (x + 1) ^ d = (x + 1) ^ k * (x + 1) ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkd]
    rw [hpow, hw, div_pow]
    field_simp
    simp only [eq_ratCast]
    ring
  rw [hsum, ← hPw, hP, eval_prod, ← prod_mul_distrib, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun u hu ↦ ?_
  have hqu : (q : ℝ) - u ≠ 0 := sub_ne_zero.2 (hq u hu)
  simp only [eval_sub, eval_X, eval_C, hw]
  field_simp
  ring

/-- **Normalised partial fractions at `y` itself.** If `y > 0` is algebraic over `ℚ` and every
complex root of its minimal polynomial other than `y` is a negative real, there are positive
rationals `c`, `β i`, `w i` with `∑ i, w i < 1` and `1 / y = c + ∑ i, w i / (y + β i)`. -/
theorem exists_rat_inv_eq_add_sum_div_add_sum_lt_one_of_minpoly {y : ℝ} (hy : 0 < y)
    (hint : IsIntegral ℚ y)
    (hconj : ∀ z : ℂ, aeval z (minpoly ℚ y) = 0 → z.im = 0 ∧ (z.re < 0 ∨ z = y)) :
    ∃ (k : ℕ) (c : ℚ) (β w : Fin k → ℚ), 0 < c ∧ (∀ i, 0 < β i) ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i < 1 ∧ y⁻¹ = c + ∑ i, (w i : ℝ) / (y + β i) := by
  classical
  obtain ⟨N, hyN, hNroot, hP⟩ :=
    exists_finset_map_minpoly_eq_mul_prod hint fun z hz ↦ (hconj z hz).1
  have hneg : ∀ t : N, (t : ℝ) < 0 := fun t ↦ by
    have h0 : aeval ((t : ℝ) : ℂ) (minpoly ℚ y) = 0 := by
      rw [show ((t : ℝ) : ℂ) = algebraMap ℝ ℂ t from rfl, aeval_algebraMap_apply,
        hNroot t t.2, map_zero]
    rcases (hconj _ h0).2 with h | h
    · simpa using h
    · exact absurd (Complex.ofReal_injective h ▸ t.2) hyN
  obtain ⟨c, β, w, hc, hβ, hw, hws, he⟩ :=
    exists_rat_inv_eq_add_sum_div_add_sum_lt_one (L := 1) one_ne_zero hy
    Subtype.val_injective hneg
    (by rw [hP, Rat.cast_one, C_1, one_mul, prod_coe_sort N fun t ↦ X - C t])
  let e := Fintype.equivFin N
  refine ⟨Fintype.card N, c, β ∘ e.symm, w ∘ e.symm, hc, fun i ↦ hβ _, fun i ↦ hw _, ?_, ?_⟩
  · simpa [Function.comp_def, e.symm.sum_comp w] using hws
  · rw [he]
    exact congrArg _ (e.symm.sum_comp fun i ↦ (w i : ℝ) / (y + β i)).symm

/-- **A positive algebraic number whose other conjugates are negative reals solves an interlaced
partial-fraction equation.** If `y > 0` is algebraic over `ℚ` and every complex root of its
minimal polynomial other than `y` is a negative real, there are positive rationals `c`, `β i`,
`w i` with `1 / y = c + ∑ i, w i / (y + β i)`. -/
theorem exists_rat_inv_eq_add_sum_div_add_of_minpoly {y : ℝ} (hy : 0 < y)
    (hint : IsIntegral ℚ y)
    (hconj : ∀ z : ℂ, aeval z (minpoly ℚ y) = 0 → z.im = 0 ∧ (z.re < 0 ∨ z = y)) :
    ∃ (k : ℕ) (c : ℚ) (β w : Fin k → ℚ), 0 < c ∧ (∀ i, 0 < β i) ∧ (∀ i, 0 < w i) ∧
      y⁻¹ = c + ∑ i, (w i : ℝ) / (y + β i) := by
  obtain ⟨k, c, β, w, hc, hβ, hw, -, he⟩ :=
    exists_rat_inv_eq_add_sum_div_add_sum_lt_one_of_minpoly hy hint hconj
  exact ⟨k, c, β, w, hc, hβ, hw, he⟩

/-- **A positive totally real algebraic number is a Möbius image of a positive number with
normalised partial fractions.** If `y > 0` is algebraic over `ℚ` and every complex root of its
minimal polynomial is real, there are rationals `0 < p < q` and a real `z > 0` with
`y = (q z + p) / (z + 1)` and positive rationals `c`, `β i`, `w i` with
`1 / z = c + ∑ i, w i / (z + β i)` and `∑ i, w i < 1`. -/
theorem exists_rat_mobius_inv_eq_add_sum_div_add_sum_lt_one_of_minpoly {y : ℝ} (hy : 0 < y)
    (hint : IsIntegral ℚ y) (hreal : ∀ z : ℂ, aeval z (minpoly ℚ y) = 0 → z.im = 0) :
    ∃ (p q : ℚ) (z : ℝ), 0 < p ∧ p < q ∧ 0 < z ∧ y = (q * z + p) / (z + 1) ∧
      ∃ (k : ℕ) (c : ℚ) (β w : Fin k → ℚ), 0 < c ∧ (∀ i, 0 < β i) ∧ (∀ i, 0 < w i) ∧
        ∑ i, w i < 1 ∧ z⁻¹ = c + ∑ i, (w i : ℝ) / (z + β i) := by
  classical
  obtain ⟨N, hyN, -, hP⟩ := exists_finset_map_minpoly_eq_mul_prod hint hreal
  -- a gap around `y` free of the other roots
  obtain ⟨δ, hδ, hδy, hδN⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ y ∧ ∀ t ∈ N, δ ≤ |t - y| := by
    let f : Option N → ℝ := fun o ↦ o.elim y fun t ↦ |(t : ℝ) - y|
    have hf : ∀ o, 0 < f o := by
      rintro (_ | t)
      · exact hy
      · exact abs_pos.2 (sub_ne_zero.2 fun h ↦ hyN (h ▸ t.2))
    obtain ⟨o₀, ho₀⟩ := Finite.exists_min f
    exact ⟨f o₀, hf o₀, ho₀ none, fun t ht ↦ ho₀ (some ⟨t, ht⟩)⟩
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show y - δ < y by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y < y + δ by linarith)
  have hout : ∀ t ∈ N, (t : ℝ) < p ∨ (q : ℝ) < t := fun t ht ↦ by
    have := hδN t ht
    rcases le_or_gt t y with h | h
    · rw [abs_of_nonpos (by linarith)] at this
      left
      linarith
    · rw [abs_of_pos (by linarith)] at this
      right
      linarith
  set M : ℝ → ℝ := fun u ↦ (u - p) / (q - u) with hM
  have hqy : (q : ℝ) - y ≠ 0 := by linarith
  have hqS : ∀ u ∈ insert y N, (q : ℝ) ≠ u := fun u hu ↦ by
    rcases mem_insert.1 hu with rfl | hu
    · exact ne_of_gt hq1
    · rcases hout u hu with h | h
      · linarith
      · exact ne_of_lt h
  have hPS : (minpoly ℚ y).map (algebraMap ℚ ℝ) = ∏ u ∈ insert y N, (X - C u) := by
    rw [prod_insert hyN, hP]
  obtain ⟨Q, hQ⟩ := exists_map_eq_C_mul_prod_div_sub hPS hqS
  set L : ℚ := (minpoly ℚ y).eval q with hL
  have hL0 : L ≠ 0 := by
    have : (L : ℝ) ≠ 0 := by
      rw [hL, ratCast_eval_eq_eval_map, hPS, eval_prod]
      exact prod_ne_zero_iff.2 fun u hu ↦ by simpa [sub_eq_zero] using hqS u hu
    exact_mod_cast this
  have hneg : ∀ t : N, M t < 0 := fun t ↦ by
    rcases hout t t.2 with h | h
    · exact div_neg_of_neg_of_pos (by linarith) (by linarith [hp2, hq1])
    · exact div_neg_of_pos_of_neg (by linarith [hp2, hq1]) (by linarith)
  have hinj : Function.Injective fun t : N ↦ M t := fun a b hab ↦ by
    have ha : (q : ℝ) - a ≠ 0 := sub_ne_zero.2 (hqS a (mem_insert_of_mem a.2))
    have hb : (q : ℝ) - b ≠ 0 := sub_ne_zero.2 (hqS b (mem_insert_of_mem b.2))
    have hpq : (q : ℝ) - p ≠ 0 := by linarith
    simp only [hM] at hab
    rw [div_eq_div_iff ha hb] at hab
    exact Subtype.ext (by
      have : ((a : ℝ) - b) * (q - p) = 0 := by linear_combination hab
      simpa [sub_eq_zero, hpq] using this)
  have hz : 0 < M y := div_pos (by linarith) (by linarith)
  obtain ⟨c, β, w, hc, hβ, hw, hws, he⟩ :=
    exists_rat_inv_eq_add_sum_div_add_sum_lt_one hL0 hz hinj hneg (by
    rw [hQ, prod_insert hyN, prod_coe_sort N fun u ↦ X - C (M u)])
  let e := Fintype.equivFin N
  have hp0 : (0 : ℝ) < p := by linarith
  refine ⟨p, q, M y, by exact_mod_cast hp0, by exact_mod_cast hp2.trans hq1, hz, ?_,
    Fintype.card N, c, β ∘ e.symm, w ∘ e.symm, hc, fun i ↦ hβ _, fun i ↦ hw _, ?_, ?_⟩
  · simp only [hM]
    field_simp
    ring
  · simpa [Function.comp_def, e.symm.sum_comp w] using hws
  · rw [he]
    exact congrArg _ (e.symm.sum_comp fun i ↦ (w i : ℝ) / (M y + β i)).symm

end Polynomial
