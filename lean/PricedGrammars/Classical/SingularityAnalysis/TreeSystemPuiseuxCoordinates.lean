/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemCircle
import Mathlib.Analysis.Analytic.Constructions
import PricedGrammars.Classical.NonnegMatrix.OfRealEigenvector
import PricedGrammars.Classical.NonnegMatrix.Peripheral

/-!
# Puiseux coordinates at the characteristic point of a positive polynomial system

Let `𝔉` be a monotone polynomial system (nonnegative coefficients) on a finite set `V` of
types, and let `(ρ, τ)` be a characteristic point. In the coordinates `z = ρ (1 − u²)`,
`w = τ + u h` the system `w = z 𝔉(w)`, singular at `(ρ, τ)`, is rewritten by the second-order
Taylor expansion of `𝔉` along a line, whose remainder is analytic jointly in `(u, h)`. This
module builds that expansion, the closed form and sign of `𝔉″`, and the injectivity of the
bordered map of an irreducible matrix.

## Main definitions

* `MonotonePolySystem.linePoly` — `u ↦ 𝔉_R(τ + u y)` as a polynomial in `u` whose
  coefficients are functions of the direction `y ∈ ℂ^V`.
* `MonotonePolySystem.taylorRemainder` — the second-order Taylor remainder `Q_R(u, y)`:
  `𝔉_R(τ + u y) = 𝔉_R(τ) + u 𝔉_R′(τ) y + u² Q_R(u, y)`.
* `MonotonePolySystem.hessian` — `𝔉_R″(y)[w, w]` in closed form at a strictly positive `y`.

## Main results

* `MonotonePolySystem.evalComplex_add_mul_eq`, `MonotonePolySystem.analyticAt_taylorRemainder`,
  `MonotonePolySystem.taylorRemainder_zero_smul` — the second-order Taylor expansion along a
  line through a point with no zero coordinate, as an identity; the remainder is analytic
  jointly in `(u, y)`; at `u = 0` along `b v` (real `v`) it is `b² 𝔉_R″(τ)[v, v] / 2`.
* `MonotonePolySystem.smul_evalComplex_sub_eq_puiseux` — the equation in Puiseux coordinates:
  `ρ (1 − u²) 𝔉(τ + u k) − (τ + u k) = u (u R(u, k) − (k − A k))`, an identity.
* `MonotonePolySystem.hessian_nonneg`, `MonotonePolySystem.hessian_pos` — `𝔉_R″(y)[w, w] ≥ 0`
  for `y, w > 0`, strictly at a coordinate with a monomial of degree at least two.
* `Matrix.eq_zero_of_sub_mulVec_add_smul_eq_zero` — for an irreducible nonnegative `A` with
  strictly positive `ℓ A = ℓ`, `A v = v`, the bordered map `w ↦ w − A w + (ℓ·w) v` is injective
  on `ℂⁿ`.
* Supporting: `Polynomial.coeff_prod_one_add_C_mul_X_pow` (coefficients `0`, `1`, `2` of
  `∏ (1 + x_i X) ^ a_i`), `Finset.sum_natCast_mul_sq_le_sq_sum`,
  `Finset.sum_natCast_mul_sq_lt_sq_sum`.

## Modeling decisions

* The `u²`-division is an identity, not a quotient: `taylorRemainder` is the evaluation of
  `(linePoly τ R).divX.divX`, a polynomial in `u` with coefficients in the ring of functions of
  `y`; its coefficients are analytic in `y` because the polynomial is built from constants and
  coordinate functions (`Polynomial.lifts` to the subring of entire functions).
* The real data `A`, `ℓ`, `v`, `τ` enter through `Complex.ofReal`.

## Scope

* No existence or uniqueness of a branch is proved here.
* Irreducibility of the matrix and strictly positive `ℓ`, `v` are hypotheses of the injectivity
  of the bordered map; the reducible case is not treated.

## References

* M. Drmota, *Systems of functional equations*, Random Structures Algorithms 10 (1997).
* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009, §VII.6.

## Tags

polynomial system, Puiseux expansion, square-root singularity, Perron–Frobenius
-/
@[expose] public section

open scoped Topology

open Matrix

namespace Polynomial

variable {K : Type*} [CommRing K]

/-- Coefficients `0`, `1`, `2` of a product: if two polynomials have constant coefficient `1`,
linear coefficients `a₁`, `b₁`, and twice their second coefficients equal to `a₁² − a₂`, `b₁² − b₂`,
then the product has constant coefficient `1`, linear coefficient `a₁ + b₁`, and twice its second
coefficient is `(a₁ + b₁)² − (a₂ + b₂)`. -/
theorem coeff_mul_of_coeff_zero_eq_one {p q : K[X]} {a₁ a₂ b₁ b₂ : K}
    (hp : p.coeff 0 = 1 ∧ p.coeff 1 = a₁ ∧ 2 * p.coeff 2 = a₁ ^ 2 - a₂)
    (hq : q.coeff 0 = 1 ∧ q.coeff 1 = b₁ ∧ 2 * q.coeff 2 = b₁ ^ 2 - b₂) :
    (p * q).coeff 0 = 1 ∧ (p * q).coeff 1 = a₁ + b₁ ∧
      2 * (p * q).coeff 2 = (a₁ + b₁) ^ 2 - (a₂ + b₂) := by
  obtain ⟨hp0, hp1, hp2⟩ := hp
  obtain ⟨hq0, hq1, hq2⟩ := hq
  simp only [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.sum_singleton, Finset.map_cons, Finset.map_singleton]
  simp only [zero_add, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk,
    Prod.map_apply, Nat.succ_eq_add_one, Function.Embedding.refl_apply, Nat.reduceAdd, hp0, hp1,
    hq0, hq1, one_mul, mul_one]
  exact ⟨trivial, by ring, by linear_combination hp2 + hq2⟩

/-- Coefficients `0`, `1`, `2` of a power of a linear factor `1 + x X`. -/
theorem coeff_one_add_C_mul_X_pow (x : K) (a : ℕ) :
    ((1 + C x * X) ^ a).coeff 0 = 1 ∧ ((1 + C x * X) ^ a).coeff 1 = a * x ∧
      2 * ((1 + C x * X) ^ a).coeff 2 = (a * x) ^ 2 - a * x ^ 2 := by
  induction a with
  | zero => simp [coeff_one]
  | succ n ih =>
    have h1 : (1 + C x * X).coeff 0 = 1 ∧ (1 + C x * X).coeff 1 = x ∧
        2 * (1 + C x * X).coeff 2 = x ^ 2 - x ^ 2 := by
      simp [coeff_one]
    have := coeff_mul_of_coeff_zero_eq_one ih h1
    rw [pow_succ]
    push_cast
    exact ⟨this.1, by rw [this.2.1]; ring, by rw [this.2.2]; ring⟩

/-- Coefficients `0`, `1`, `2` of a finite product `∏ (1 + x_i X) ^ a_i`: `1`, `Σ a_i x_i`, and
twice the second is `(Σ a_i x_i)² − Σ a_i x_i²`. -/
theorem coeff_prod_one_add_C_mul_X_pow {ι : Type*} (s : Finset ι) (x : ι → K) (a : ι → ℕ) :
    (∏ i ∈ s, (1 + C (x i) * X) ^ a i).coeff 0 = 1 ∧
      (∏ i ∈ s, (1 + C (x i) * X) ^ a i).coeff 1 = ∑ i ∈ s, a i * x i ∧
      2 * (∏ i ∈ s, (1 + C (x i) * X) ^ a i).coeff 2 =
        (∑ i ∈ s, a i * x i) ^ 2 - ∑ i ∈ s, a i * x i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    exact coeff_mul_of_coeff_zero_eq_one (coeff_one_add_C_mul_X_pow _ _) ih

/-- A product of powers of linear factors `t_i + y_i X` with `t_i ≠ 0`, normalised. -/
theorem prod_C_add_X_mul_C_pow {L : Type*} [Field L] {ι : Type*} (s : Finset ι) {t : ι → L}
    (ht : ∀ i ∈ s, t i ≠ 0) (y : ι → L) (a : ι → ℕ) :
    ∏ i ∈ s, (C (t i) + X * C (y i)) ^ a i =
      C (∏ i ∈ s, t i ^ a i) * ∏ i ∈ s, (1 + C (y i / t i) * X) ^ a i := by
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [map_pow, ← mul_pow, mul_add, mul_one, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ (ht i hi),
    mul_comm X]

end Polynomial

namespace Finset

/-- For `x ≥ 0` and natural weights `e`: `Σ e_i x_i² ≤ (Σ e_i x_i)²`. -/
theorem sum_natCast_mul_sq_le_sq_sum {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (e : ι → ℕ) :
    ∑ i ∈ s, (e i : ℝ) * x i ^ 2 ≤ (∑ i ∈ s, (e i : ℝ) * x i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq, ← mul_assoc]
  rcases Nat.eq_zero_or_pos (e i) with h | h
  · simp [h]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (hx i hi))
  calc x i ≤ (e i : ℝ) * x i := le_mul_of_one_le_left (hx i hi) (by exact_mod_cast h)
    _ ≤ ∑ j ∈ s, (e j : ℝ) * x j := Finset.single_le_sum
        (f := fun j => (e j : ℝ) * x j) (fun j hj => mul_nonneg (Nat.cast_nonneg _) (hx j hj)) hi

/-- For `x > 0` and natural weights `e` of total at least `2`:
`Σ e_i x_i² < (Σ e_i x_i)²`. -/
theorem sum_natCast_mul_sq_lt_sq_sum {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (e : ι → ℕ) (he : 2 ≤ ∑ i ∈ s, e i) :
    ∑ i ∈ s, (e i : ℝ) * x i ^ 2 < (∑ i ∈ s, (e i : ℝ) * x i) ^ 2 := by
  classical
  have hx0 : ∀ i ∈ s, 0 ≤ x i := fun i hi => (hx i hi).le
  have hnn : ∀ j ∈ s, 0 ≤ (e j : ℝ) * x j := fun j hj => mul_nonneg (Nat.cast_nonneg _) (hx0 j hj)
  obtain ⟨i, hi, hei⟩ : ∃ i ∈ s, e i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero hcon] at he
    omega
  have hlt : x i < ∑ j ∈ s, (e j : ℝ) * x j := by
    rw [← Finset.add_sum_erase s _ hi]
    have hrest : 0 ≤ ∑ j ∈ s.erase i, (e j : ℝ) * x j :=
      Finset.sum_nonneg fun j hj => hnn j (Finset.mem_of_mem_erase hj)
    rcases Nat.lt_or_ge (e i) 2 with h2 | h2
    · have he1 : e i = 1 := by omega
      have hsum : 1 ≤ ∑ j ∈ s.erase i, e j := by
        have := Finset.add_sum_erase s e hi
        omega
      obtain ⟨j, hj, hej⟩ : ∃ j ∈ s.erase i, e j ≠ 0 := by
        by_contra hcon
        push Not at hcon
        rw [Finset.sum_eq_zero hcon] at hsum
        omega
      have hj' : (e j : ℝ) * x j ≤ ∑ j ∈ s.erase i, (e j : ℝ) * x j :=
        Finset.single_le_sum (f := fun j => (e j : ℝ) * x j)
          (fun j hj => hnn j (Finset.mem_of_mem_erase hj)) hj
      have hpos : 0 < (e j : ℝ) * x j :=
        mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hej) (hx j (Finset.mem_of_mem_erase hj))
      rw [he1, Nat.cast_one, one_mul]
      linarith
    · have : (2 : ℝ) ≤ e i := by exact_mod_cast h2
      nlinarith [hx i hi]
  rw [sq, Finset.sum_mul]
  refine Finset.sum_lt_sum (fun j hj => ?_) ⟨i, hi, ?_⟩
  · rw [sq, ← mul_assoc]
    rcases Nat.eq_zero_or_pos (e j) with h | h
    · simp [h]
    refine mul_le_mul_of_nonneg_left ?_ (hnn j hj)
    calc x j ≤ (e j : ℝ) * x j := le_mul_of_one_le_left (hx0 j hj) (by exact_mod_cast h)
      _ ≤ ∑ j ∈ s, (e j : ℝ) * x j := Finset.single_le_sum (f := fun j => (e j : ℝ) * x j) hnn hj
  · rw [sq, ← mul_assoc]
    exact mul_lt_mul_of_pos_left hlt
      (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hei) (hx i hi))

end Finset

namespace MonotonePolySystem

open Polynomial

variable {V : Type*} [Fintype V] (F : MonotonePolySystem V)

/-- The coordinate `𝔉_R` restricted to the line through a real point `τ` in a complex direction
`y`: the polynomial `u ↦ 𝔉_R(τ + u y)` in `u`, whose coefficients are functions of `y`. -/
noncomputable def linePoly (τ : V → ℝ) (R : V) : ((V → ℂ) → ℂ)[X] :=
  ∑ k, C (fun _ => (F.coeff R k : ℂ)) *
    ∏ S, (C (fun _ => (τ S : ℂ)) + X * C (fun y => y S)) ^ F.exponent R k S

/-- The second-order Taylor remainder of `𝔉_R` at a real point `τ` along `u y`: the value at
`(u, y)` of the polynomial `Q` with `𝔉_R(τ + u y) = 𝔉_R(τ) + u 𝔉_R′(τ) y + u² Q(u, y)`. -/
noncomputable def taylorRemainder (τ : V → ℝ) (u : ℂ) (y : V → ℂ) (R : V) : ℂ :=
  ((F.linePoly τ R).divX.divX).eval₂ (Pi.evalRingHom (fun _ : V → ℂ => ℂ) y) u

/-- Evaluating the line polynomial at `(u, y)` gives `𝔉_R(τ + u y)`. -/
theorem eval₂_linePoly (τ : V → ℝ) (u : ℂ) (y : V → ℂ) (R : V) :
    (F.linePoly τ R).eval₂ (Pi.evalRingHom (fun _ : V → ℂ => ℂ) y) u =
      F.evalComplex (fun S => (τ S : ℂ) + u * y S) R := by
  simp [linePoly, evalComplex, eval₂_finsetSum, eval₂_finsetProd, eval₂_pow, mul_comm u]

/-- The line polynomial at a fixed direction `y`, as a complex polynomial in `u`. -/
theorem map_linePoly (τ : V → ℝ) (y : V → ℂ) (R : V) :
    (F.linePoly τ R).map (Pi.evalRingHom (fun _ : V → ℂ => ℂ) y) =
      ∑ k, C (F.coeff R k : ℂ) * ∏ S, (C (τ S : ℂ) + X * C (y S)) ^ F.exponent R k S := by
  simp [linePoly, Polynomial.map_sum, Polynomial.map_prod]

variable {F}

/-- A coefficient of the line polynomial, read at `y`, is that of the complex polynomial at `y`. -/
theorem coeff_linePoly_apply (τ : V → ℝ) (y : V → ℂ) (R : V) (n : ℕ) :
    (F.linePoly τ R).coeff n y =
      ((F.linePoly τ R).map (Pi.evalRingHom (fun _ : V → ℂ => ℂ) y)).coeff n := by
  rw [coeff_map]
  rfl

variable [DecidableEq V]

/-- The coefficients `0`, `1`, `2` of the line polynomial at a direction `y`, for a point `τ` with
no zero coordinate: `𝔉_R(τ)`, `𝔉_R′(τ) y`, and half of `𝔉_R″(τ)[y, y]` written through `y_S / τ_S`.
-/
theorem coeff_linePoly {τ : V → ℝ} (hτ : ∀ S, τ S ≠ 0) (y : V → ℂ) (R : V) :
    (F.linePoly τ R).coeff 0 y = F.evalReal τ R ∧
      (F.linePoly τ R).coeff 1 y = ∑ S, (F.jacobian τ R S : ℂ) * y S ∧
      2 * (F.linePoly τ R).coeff 2 y = ∑ k, (F.coeff R k : ℂ) *
        (∏ S, (τ S : ℂ) ^ F.exponent R k S) * ((∑ S, (F.exponent R k S : ℂ) * (y S / τ S)) ^ 2 -
          ∑ S, (F.exponent R k S : ℂ) * (y S / τ S) ^ 2) := by
  have hτc : ∀ S ∈ Finset.univ, (τ S : ℂ) ≠ 0 := fun S _ => by exact_mod_cast hτ S
  simp only [coeff_linePoly_apply, map_linePoly, prod_C_add_X_mul_C_pow _ hτc, finsetSum_coeff,
    coeff_C_mul]
  have hk := fun k => coeff_prod_one_add_C_mul_X_pow Finset.univ (fun S => y S / (τ S : ℂ))
    (F.exponent R k)
  refine ⟨?_, ?_, ?_⟩
  · simp only [(hk _).1, mul_one, evalReal]
    push_cast
    rfl
  · simp only [(hk _).2.1, jacobian_apply]
    push_cast
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rcases Nat.eq_zero_or_pos (F.exponent R k S) with h | h
    · simp [h]
    obtain ⟨n, hn⟩ : ∃ n, F.exponent R k S = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ S), hn, Nat.add_sub_cancel]
    have := hτc S (Finset.mem_univ S)
    field_simp
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← (hk k).2.2]
    ring

/-- **The second-order Taylor expansion along a line**: for `τ` with no zero coordinate,
`𝔉_R(τ + u y) = 𝔉_R(τ) + u (𝔉_R′(τ) y + u Q(u, y))`, with `Q` the Taylor remainder. -/
theorem evalComplex_add_mul_eq {τ : V → ℝ} (hτ : ∀ S, τ S ≠ 0) (u : ℂ) (y : V → ℂ) (R : V) :
    F.evalComplex (fun S => (τ S : ℂ) + u * y S) R = F.evalReal τ R +
      u * (∑ S, (F.jacobian τ R S : ℂ) * y S + u * F.taylorRemainder τ u y R) := by
  obtain ⟨h0, h1, -⟩ := coeff_linePoly hτ y R (F := F)
  rw [← eval₂_linePoly]
  conv_lhs => rw [← divX_mul_X_add (F.linePoly τ R), ← divX_mul_X_add (F.linePoly τ R).divX]
  simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, coeff_divX, zero_add, Pi.evalRingHom_apply,
    taylorRemainder, h0, h1]
  ring

omit [DecidableEq V] in
/-- At `u = 0`, for a point `τ` with no zero coordinate, the Taylor remainder is half the second
derivative along `y`. -/
theorem two_mul_taylorRemainder_zero {τ : V → ℝ} (hτ : ∀ S, τ S ≠ 0) (y : V → ℂ) (R : V) :
    2 * F.taylorRemainder τ 0 y R = ∑ k, (F.coeff R k : ℂ) *
        (∏ S, (τ S : ℂ) ^ F.exponent R k S) * ((∑ S, (F.exponent R k S : ℂ) * (y S / τ S)) ^ 2 -
          ∑ S, (F.exponent R k S : ℂ) * (y S / τ S) ^ 2) := by
  classical
  rw [← (coeff_linePoly hτ y R (F := F)).2.2, taylorRemainder, eval₂_at_zero, coeff_divX,
    coeff_divX]
  rfl

omit [DecidableEq V] in
variable (F) in
/-- The Taylor remainder is analytic jointly in `(u, y)`. -/
theorem analyticAt_taylorRemainder (τ : V → ℝ) (R : V) (p : ℂ × (V → ℂ)) :
    AnalyticAt ℂ (fun q : ℂ × (V → ℂ) => F.taylorRemainder τ q.1 q.2 R) p := by
  let A : Subring ((V → ℂ) → ℂ) :=
    { carrier := {f | ∀ y, AnalyticAt ℂ f y}
      mul_mem' := fun ha hb y => (ha y).mul (hb y)
      one_mem' := fun _ => analyticAt_const
      add_mem' := fun ha hb y => (ha y).add (hb y)
      zero_mem' := fun _ => analyticAt_const
      neg_mem' := fun ha y => (ha y).neg }
  have hC : ∀ c : ℂ, C (fun _ : V → ℂ => c) ∈ lifts A.subtype := fun c =>
    C_mem_lifts A.subtype ⟨fun _ => c, fun _ => analyticAt_const⟩
  have hlift : F.linePoly τ R ∈ lifts A.subtype := by
    refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _ (hC _)
      (Subsemiring.prod_mem _ fun S _ => Subsemiring.pow_mem _
        (Subsemiring.add_mem _ (hC _) (Subsemiring.mul_mem _ (X_mem_lifts _) ?_)) _)
    exact C_mem_lifts A.subtype ⟨fun y => y S, fun y =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : V => ℂ) S).analyticAt y⟩
  have hc : ∀ n y, AnalyticAt ℂ ((F.linePoly τ R).coeff n) y := fun n y => by
    obtain ⟨f, hf⟩ := (lifts_iff_coeff_lifts _).1 hlift n
    rw [← hf]
    exact f.2 y
  simp only [taylorRemainder, eval₂_eq_sum_range, coeff_divX, Pi.evalRingHom_apply]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    ((hc _ p.2).comp analyticAt_snd).mul (analyticAt_fst.pow i)

variable (F) in
/-- The second derivative `𝔉″_R(y)[w, w]`, in closed form at a strictly positive point `y`. JUNK
VALUE: at a point with a zero coordinate the formula need not be the second derivative. -/
noncomputable def hessian (y w : V → ℝ) (R : V) : ℝ :=
  ∑ k, F.coeff R k * (∏ S, y S ^ F.exponent R k S) *
    ((∑ S, F.exponent R k S * w S / y S) ^ 2 - ∑ S, F.exponent R k S * w S ^ 2 / y S ^ 2)

omit [DecidableEq V] in
/-- Along a direction `b v` (`b` complex, `v` real) at `u = 0`, for a point `τ` with no zero
coordinate, the Taylor remainder is `b² 𝔉″_R(τ)[v, v] / 2`. -/
theorem taylorRemainder_zero_smul {τ : V → ℝ} (hτ : ∀ S, τ S ≠ 0) (b : ℂ) (v : V → ℝ)
    (R : V) : F.taylorRemainder τ 0 (b • fun S => (v S : ℂ)) R = b ^ 2 * F.hessian τ v R / 2 := by
  have h := two_mul_taylorRemainder_zero (F := F) hτ (b • fun S => (v S : ℂ)) R
  have hH : (F.hessian τ v R : ℂ) = ∑ k, (F.coeff R k : ℂ) *
      (∏ S, (τ S : ℂ) ^ F.exponent R k S) * ((∑ S, (F.exponent R k S : ℂ) * (v S / τ S)) ^ 2 -
        ∑ S, (F.exponent R k S : ℂ) * (v S / τ S) ^ 2) := by
    simp only [hessian]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_div_assoc, div_pow]
  have h1 : ∀ k : F.Monomial R, ∑ S, (F.exponent R k S : ℂ) * ((b • fun S => (v S : ℂ)) S / τ S) =
      b * ∑ S, (F.exponent R k S : ℂ) * (v S / τ S) := fun k => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : ∀ k : F.Monomial R,
      ∑ S, (F.exponent R k S : ℂ) * ((b • fun S => (v S : ℂ)) S / τ S) ^ 2 =
        b ^ 2 * ∑ S, (F.exponent R k S : ℂ) * (v S / τ S) ^ 2 := fun k => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [h1, h2] at h
  rw [hH, Finset.mul_sum]
  have h3 : ∀ k : F.Monomial R, (F.coeff R k : ℂ) * (∏ S, (τ S : ℂ) ^ F.exponent R k S) *
      ((b * ∑ S, (F.exponent R k S : ℂ) * (v S / τ S)) ^ 2 -
        b ^ 2 * ∑ S, (F.exponent R k S : ℂ) * (v S / τ S) ^ 2) =
      b ^ 2 * ((F.coeff R k : ℂ) * (∏ S, (τ S : ℂ) ^ F.exponent R k S) *
        ((∑ S, (F.exponent R k S : ℂ) * (v S / τ S)) ^ 2 -
          ∑ S, (F.exponent R k S : ℂ) * (v S / τ S) ^ 2)) := fun k => by ring
  simp only [h3] at h
  linear_combination h / 2

omit [DecidableEq V] in
/-- The term of a monomial in `MonotonePolySystem.hessian`, rewritten through `w_S / y_S`. -/
theorem hessian_eq_sum (y w : V → ℝ) (R : V) :
    F.hessian y w R = ∑ k, F.coeff R k * (∏ S, y S ^ F.exponent R k S) *
      ((∑ S, (F.exponent R k S : ℝ) * (w S / y S)) ^ 2 -
        ∑ S, (F.exponent R k S : ℝ) * (w S / y S) ^ 2) := by
  simp only [hessian, mul_div_assoc, div_pow]

omit [DecidableEq V] in
/-- At a strictly positive point, in a strictly positive direction, `𝔉_R″(y)[w, w] ≥ 0`. -/
theorem hessian_nonneg {y w : V → ℝ} (hy : ∀ S, 0 < y S) (hw : ∀ S, 0 < w S) (R : V) :
    0 ≤ F.hessian y w R := by
  rw [hessian_eq_sum]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (F.coeff_nonneg R k)
    (Finset.prod_nonneg fun S _ => pow_nonneg (hy S).le _)) (sub_nonneg.2
      (Finset.sum_natCast_mul_sq_le_sq_sum _ (fun S _ => (div_pos (hw S) (hy S)).le) _))

omit [DecidableEq V] in
/-- The strict form of `MonotonePolySystem.hessian_nonneg`, for `y` and `w` strictly positive, at a
coordinate with a monomial of positive coefficient and degree at least two. -/
theorem hessian_pos {y w : V → ℝ} (hy : ∀ S, 0 < y S) (hw : ∀ S, 0 < w S) {R : V}
    {k : F.Monomial R} (hk : 0 < F.coeff R k) (hdeg : 2 ≤ ∑ S, F.exponent R k S) :
    0 < F.hessian y w R := by
  rw [hessian_eq_sum]
  refine Finset.sum_pos' (fun k _ => mul_nonneg (mul_nonneg (F.coeff_nonneg R k)
    (Finset.prod_nonneg fun S _ => pow_nonneg (hy S).le _)) (sub_nonneg.2
      (Finset.sum_natCast_mul_sq_le_sq_sum _ (fun S _ => (div_pos (hw S) (hy S)).le) _)))
    ⟨k, Finset.mem_univ k, mul_pos (mul_pos hk (Finset.prod_pos fun S _ => pow_pos (hy S) _))
      (sub_pos.2 (Finset.sum_natCast_mul_sq_lt_sq_sum _ (fun S _ => div_pos (hw S) (hy S)) _
        hdeg))⟩

/-- **The equation `w = ρ (1 − u²) 𝔉(w)` in Puiseux coordinates** `w = τ + u k`, at a real point
with `ρ 𝔉(τ) = τ` and no zero coordinate: with `A = ρ 𝔉′(τ)` and the Taylor remainder `Q`,
`ρ (1 − u²) 𝔉(τ + u k) − (τ + u k) = u (u R(u, k) − (k − A k))`, where
`R(u, k) = −τ − u A k + ρ (1 − u²) Q(u, k)`. -/
theorem smul_evalComplex_sub_eq_puiseux {ρ : ℝ} {τ : V → ℝ} (hτ : ∀ S, τ S ≠ 0)
    (hfix : ∀ R, ρ * F.evalReal τ R = τ R) (u : ℂ) (k : V → ℂ) :
    ((ρ : ℂ) * (1 - u ^ 2)) • F.evalComplex ((fun S => (τ S : ℂ)) + u • k) -
        ((fun S => (τ S : ℂ)) + u • k) =
      u • (u • (-(fun S => (τ S : ℂ)) - u • ((ρ • F.jacobian τ).map Complex.ofReal *ᵥ k) +
          ((ρ : ℂ) * (1 - u ^ 2)) • fun R => F.taylorRemainder τ u k R) -
        (k - (ρ • F.jacobian τ).map Complex.ofReal *ᵥ k)) := by
  funext R
  have h : F.evalComplex ((fun S => (τ S : ℂ)) + u • k) R = F.evalReal τ R +
      u * (∑ S, (F.jacobian τ R S : ℂ) * k S + u * F.taylorRemainder τ u k R) :=
    F.evalComplex_add_mul_eq hτ u k R
  have hf : (ρ : ℂ) * F.evalReal τ R = τ R := by exact_mod_cast hfix R
  have hA : ((ρ • F.jacobian τ).map Complex.ofReal *ᵥ k) R =
      ρ * ∑ S, (F.jacobian τ R S : ℂ) * k S := by
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, hA, h]
  linear_combination (1 - u ^ 2) * hf

end MonotonePolySystem

namespace Matrix

variable {n : Type*} [Fintype n]

/-- **The bordered Perron operator is injective.** For an irreducible nonnegative `A` with
strictly positive `ℓ A = ℓ` and `A v = v`, the map `w ↦ w − A w + (ℓ·w) v` on `ℂⁿ` has trivial
kernel: `1` is a geometrically simple eigenvalue and `ℓ·v ≠ 0`. -/
theorem eq_zero_of_sub_mulVec_add_smul_eq_zero {A : Matrix n n ℝ} (hirr : A.IsIrreducible)
    {ℓ v : n → ℝ} (hℓ : ∀ S, 0 < ℓ S) (hv : ∀ S, 0 < v S) (hℓA : ℓ ᵥ* A = ℓ)
    (hAv : A *ᵥ v = v) {w : n → ℂ}
    (hw : w - A.map Complex.ofReal *ᵥ w + ((fun S => (ℓ S : ℂ)) ⬝ᵥ w) • (fun S => (v S : ℂ)) = 0) :
    w = 0 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact funext fun i => (IsEmpty.false i).elim
  set ℓc : n → ℂ := fun S => (ℓ S : ℂ) with hℓc
  set vc : n → ℂ := fun S => (v S : ℂ) with hvc
  have hℓAc : ℓc ᵥ* A.map Complex.ofReal = ℓc := Matrix.ofReal_vecMul_map_eq_self hℓA
  have hAvc : A.map Complex.ofReal *ᵥ vc = vc := Matrix.map_mulVec_ofReal_eq_self hAv
  have hℓv : ℓc ⬝ᵥ vc ≠ 0 := by
    have : ℓc ⬝ᵥ vc = ((ℓ ⬝ᵥ v : ℝ) : ℂ) := by simp [hℓc, hvc, dotProduct]
    rw [this, Complex.ofReal_ne_zero]
    exact (Finset.sum_pos (fun S _ => mul_pos (hℓ S) (hv S)) Finset.univ_nonempty).ne'
  have h1 : (ℓc ⬝ᵥ w) * (ℓc ⬝ᵥ vc) = 0 := by
    have := congrArg (fun x => ℓc ⬝ᵥ x) hw
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_mulVec, hℓAc,
      dotProduct_zero, smul_eq_mul, sub_self, zero_add] at this
    exact this
  have hℓw : ℓc ⬝ᵥ w = 0 := (mul_eq_zero.1 h1).resolve_right hℓv
  have hAw : A.map Complex.ofReal *ᵥ w = (1 : ℂ) • w := by
    rw [hℓw, zero_smul, add_zero, sub_eq_zero] at hw
    rw [one_smul, ← hw]
  obtain ⟨i₀⟩ := id hn
  have hvc0 : vc ≠ 0 := fun h => by
    have := congrFun h i₀
    simp only [hvc, Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact (hv i₀).ne' this
  obtain ⟨t, ht⟩ := peripheral_eigenspace_line hirr hℓ one_pos
    (fun j => by rw [hℓA, one_mul]) (μ := 1) (by simp) hvc0 (by rw [hAvc, one_smul]) hAw
  have hwt : w = t • vc := funext fun i => by rw [ht i]; rfl
  rw [hwt, dotProduct_smul, smul_eq_mul] at hℓw
  rw [hwt, (mul_eq_zero.1 hℓw).resolve_right hℓv, zero_smul]

end Matrix

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

end MonotonePolySystem
