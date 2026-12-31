/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.Basic
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.PolynomialSystem.ClosedVariableSets
import PricedGrammars.Classical.PolynomialSystem.SecondOrderRemainder
import PricedGrammars.Classical.PolynomialSystem.UnionBound

/-!
# Convexity of a polynomial system along ordered segments

A polynomial system with nonnegative coefficients is convex along segments with ordered
endpoints. For a probabilistic system this gives the concavity of the complement map
`Φ(y) = 1 - 𝔉(1 - y)` along rays, for one step and for `n` steps. A sequence that lies above its
step of `Φ` up to a small defect can then be carried from one end of a segment of sub-solutions
to the other.

## Main results

* `MonotonePolySystem.evalReal_le_convexCombo` — `𝔉` is convex along ordered segments.
* `MonotonePolySystem.mul_one_sub_evalReal_le` — `θ Φ(y) ≤ Φ(θ y)` for `θ ∈ [0, 1]` on the unit
  cube.
* `MonotonePolySystem.exists_mul_le_one_sub_evalReal` — a nonzero entry `(R, T)` of the mean matrix
  passes a fixed fraction of the complement at `T` on to `R`.
* `MonotonePolySystem.eventually_testSegment_end_le` — climbing a segment of sub-solutions.

## Modeling decisions

* The segment of sub-solutions is an abstract family `Sf θ σ` with its gain, its monotonicity in `σ`
  and the bound on its increase in `θ` as hypotheses; `Matrix.testSegment` is the segment between
  two test vectors.

## Scope

* Finite systems and nonnegative arguments.
* The statements on `Φ` ask for a probabilistic system, except the climbing statement, whose
  inequalities are all hypotheses.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Real

/-- Convexity along an ordered segment, closed under products: if `X ≤ θ A + (1 - θ) B` and
`x ≤ θ a + (1 - θ) b` with `θ ∈ [0, 1]`, `0 ≤ A ≤ B`, `0 ≤ x` and `a ≤ b`, then
`X x ≤ θ A a + (1 - θ) B b`. -/
theorem mul_le_convexCombo_mul {θ X A B x a b : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hA : 0 ≤ A)
    (hAB : A ≤ B)
    (hx0 : 0 ≤ x) (hab : a ≤ b) (hX : X ≤ θ * A + (1 - θ) * B)
    (hx : x ≤ θ * a + (1 - θ) * b) : X * x ≤ θ * (A * a) + (1 - θ) * (B * b) := by
  have h0 : 0 ≤ θ * A + (1 - θ) * B :=
    add_nonneg (mul_nonneg hθ0 hA) (mul_nonneg (sub_nonneg.2 hθ1) (hA.trans hAB))
  have h1 : X * x ≤ (θ * A + (1 - θ) * B) * (θ * a + (1 - θ) * b) := mul_le_mul hX hx hx0 h0
  have key : (θ * A + (1 - θ) * B) * (θ * a + (1 - θ) * b) =
      θ * (A * a) + (1 - θ) * (B * b) - θ * (1 - θ) * ((B - A) * (b - a)) := by ring
  have h2 : 0 ≤ θ * (1 - θ) * ((B - A) * (b - a)) :=
    mul_nonneg (mul_nonneg hθ0 (sub_nonneg.2 hθ1))
      (mul_nonneg (sub_nonneg.2 hAB) (sub_nonneg.2 hab))
  linarith

/-- Convexity along an ordered segment is kept by powers: if `0 ≤ x ≤ θ a + (1 - θ) b` with `0 ≤ a
≤ b` and `θ ∈ [0, 1]`, then `x ^ e ≤ θ a ^ e + (1 - θ) b ^ e`. -/
theorem pow_le_convexCombo_pow {θ x a b : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hx0 : 0 ≤ x) (ha : 0 ≤ a)
    (hab : a ≤ b) (hx : x ≤ θ * a + (1 - θ) * b) (e : ℕ) :
    x ^ e ≤ θ * a ^ e + (1 - θ) * b ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, pow_zero]; linarith
  | succ e ih =>
    rw [pow_succ, pow_succ, pow_succ]
    exact mul_le_convexCombo_mul hθ0 hθ1 (pow_nonneg ha e) (pow_le_pow_left₀ ha hab e) hx0 hab ih hx

end Real

namespace Finset

/-- Convexity along an ordered segment is kept by monomials: if `0 ≤ x i ≤ θ a i + (1 - θ) b i`
with `0 ≤ a i ≤ b i` and `θ ∈ [0, 1]`, then the monomial at `x` is at most the same combination of
its values at `a` and `b`. -/
theorem prod_pow_le_convexCombo {ι : Type*} (s : Finset ι) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {x a b : ι → ℝ} (e : ι → ℕ) (hx0 : ∀ i, 0 ≤ x i) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) (hx : ∀ i, x i ≤ θ * a i + (1 - θ) * b i) :
    ∏ i ∈ s, x i ^ e i ≤ θ * ∏ i ∈ s, a i ^ e i + (1 - θ) * ∏ i ∈ s, b i ^ e i := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro j s hj ih
  rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj,
    mul_comm (x j ^ e j), mul_comm (a j ^ e j), mul_comm (b j ^ e j)]
  exact Real.mul_le_convexCombo_mul hθ0 hθ1 (Finset.prod_nonneg fun i _ => pow_nonneg (ha i) _)
    (Finset.prod_le_prod (fun i _ => pow_nonneg (ha i) _)
      fun i _ => pow_le_pow_left₀ (ha i) (hab i) _)
    (pow_nonneg (hx0 j) _) (pow_le_pow_left₀ (ha j) (hab j) _) ih
    (Real.pow_le_convexCombo_pow hθ0 hθ1 (hx0 j) (ha j) (hab j) (hx j) _)

end Finset

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V}

/-- **`𝔉` is convex along ordered segments**: for `θ ∈ [0, 1]`, `0 ≤ a ≤ b` and `0 ≤ x ≤ θ a + (1 -
θ) b`, `𝔉(x) ≤ θ 𝔉(a) + (1 - θ) 𝔉(b)`. -/
theorem evalReal_le_convexCombo {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {x a b : V → ℝ}
    (hx0 : ∀ S, 0 ≤ x S) (ha : ∀ S, 0 ≤ a S) (hab : ∀ S, a S ≤ b S)
    (hx : ∀ S, x S ≤ θ * a S + (1 - θ) * b S) (R : V) :
    F.evalReal x R ≤ θ * F.evalReal a R + (1 - θ) * F.evalReal b R := by
  have e : ∀ w : V → ℝ, F.evalReal w R = ∑ k, F.coeff R k * ∏ S, w S ^ F.exponent R k S :=
    fun _ => rfl
  rw [e x, e a, e b, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  refine (mul_le_mul_of_nonneg_left
    (Finset.prod_pow_le_convexCombo Finset.univ hθ0 hθ1 (F.exponent R k) hx0 ha hab hx)
      (F.coeff_nonneg R k)).trans
    (le_of_eq ?_)
  ring

/-- **The complement map `Φ(y) = 1 - 𝔉(1 - y)` of a probabilistic system is concave along rays**:
`θ Φ(y) ≤ Φ(θ y)` for `θ ∈ [0, 1]` and `y` in the unit cube. -/
theorem mul_one_sub_evalReal_le (hF : F.IsProbabilistic) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S) (hy1 : ∀ S, y S ≤ 1) (R : V) :
    θ * (1 - F.evalReal (fun S => 1 - y S) R) ≤ 1 - F.evalReal (fun S => 1 - θ * y S) R := by
  have h :=
    evalReal_le_convexCombo (F := F) hθ0 hθ1 (x := fun S => 1 - θ * y S) (a := fun S => 1 - y S)
    (b := fun _ => 1) (fun S => by nlinarith [hy0 S, hy1 S]) (fun S => sub_nonneg.2 (hy1 S))
    (fun S => by linarith [hy0 S]) (fun S => le_of_eq (by ring)) R
  have h1 : F.evalReal (fun _ => (1 : ℝ)) R = 1 := congrFun hF R
  rw [h1] at h
  linarith

/-- The chord inequality for `n` steps of a probabilistic system: `𝔉^n(1 - θ (1 - s)) ≤ 1 - θ (1 -
𝔉^n(s))` for `θ ∈ [0, 1]` and `s` in the unit cube. -/
theorem iterate_segment_le (hF : F.IsProbabilistic) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {s : V → ℝ} (hs0 : ∀ S, 0 ≤ s S) (hs1 : ∀ S, s S ≤ 1) (n : ℕ) (R : V) :
    F.evalReal^[n] (fun S => 1 - θ * (1 - s S)) R ≤ 1 - θ * (1 - F.evalReal^[n] s R) := by
  induction n generalizing R with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨h0, h1⟩ := iterate_mem_Icc hF hs0 hs1 n
    obtain ⟨g0, -⟩ := iterate_mem_Icc hF (x := fun S => 1 - θ * (1 - s S))
      (fun S => by nlinarith [hs0 S, hs1 S]) (fun S => by nlinarith [hs0 S, hs1 S]) n
    simp only [Function.iterate_succ_apply']
    have hm := F.evalReal_le_evalReal (y := F.evalReal^[n] (fun S => 1 - θ * (1 - s S)))
      (y' := fun S => 1 - θ * (1 - F.evalReal^[n] s S)) g0 (fun S => ih S) R
    have hc := mul_one_sub_evalReal_le hF hθ0 hθ1 (y := fun S => 1 - F.evalReal^[n] s S)
      (fun S => sub_nonneg.2 (h1 S)) (fun S => sub_le_self _ (h0 S)) R
    have e : (fun S => 1 - (1 - F.evalReal^[n] s S)) = F.evalReal^[n] s :=
      funext fun S => sub_sub_cancel _ _
    rw [e] at hc
    linarith

/-- **A nonzero mean entry passes on a fixed fraction of the complement**: in a probabilistic
system, when the entry `(R, T)` of the mean matrix is nonzero there is `c > 0` with `c y_T ≤ Φ(y)_R`
on the unit cube, where `Φ(y) = 1 - 𝔉(1 - y)`. -/
theorem exists_mul_le_one_sub_evalReal (hF : F.IsProbabilistic) {R T : V}
    (h : F.meanMatrix R T ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : V → ℝ, (∀ S, 0 ≤ y S) → (∀ S, y S ≤ 1) →
      c * y T ≤ 1 - F.evalReal (fun S => 1 - y S) R := by
  classical
  obtain ⟨k₀, hk₀, he⟩ := (F.meanMatrix_pos_iff R T).1
    (lt_of_le_of_ne (F.meanMatrix_nonneg R T) (Ne.symm h))
  refine ⟨F.coeff R k₀, hk₀, fun y hy0 hy1 => ?_⟩
  have h1 := IsProbabilistic.sum_coeff_eq_one hF R
  have e : F.evalReal (fun S => 1 - y S) R =
      ∑ k, F.coeff R k * ∏ S, (1 - y S) ^ F.exponent R k S := rfl
  have hp : ∀ (k : F.Monomial R) (s : Finset V), ∏ S ∈ s, (1 - y S) ^ F.exponent R k S ≤ 1 :=
    fun k s => Finset.prod_le_one (fun S _ => pow_nonneg (sub_nonneg.2 (hy1 S)) _)
      fun S _ => pow_le_one₀ (sub_nonneg.2 (hy1 S)) (sub_le_self _ (hy0 S))
  have hp0 : ∏ S, (1 - y S) ^ F.exponent R k₀ S ≤ 1 - y T := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ T)]
    calc (1 - y T) ^ F.exponent R k₀ T *
          ∏ S ∈ Finset.univ.erase T, (1 - y S) ^ F.exponent R k₀ S
        ≤ (1 - y T) ^ F.exponent R k₀ T * 1 :=
          mul_le_mul_of_nonneg_left (hp k₀ _) (pow_nonneg (sub_nonneg.2 (hy1 T)) _)
      _ ≤ 1 - y T := by
          rw [mul_one]
          exact pow_le_of_le_one (sub_nonneg.2 (hy1 T)) (sub_le_self _ (hy0 T)) he.ne'
  have h2 : ∑ k, F.coeff R k * ∏ S, (1 - y S) ^ F.exponent R k S ≤
      ∑ k, (F.coeff R k - if k = k₀ then F.coeff R k₀ * y T else 0) := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = k₀
    · subst hk
      rw [if_pos rfl]
      nlinarith [mul_le_mul_of_nonneg_left hp0 hk₀.le]
    · rw [if_neg hk, sub_zero]
      exact mul_le_of_le_one_right (F.coeff_nonneg R k) (hp k _)
  rw [Finset.sum_sub_distrib, h1, Finset.sum_ite_eq' Finset.univ k₀, if_pos (Finset.mem_univ _)]
    at h2
  rw [e]
  linarith

/-- **Climbing a segment of sub-solutions.** Suppose `(1 - r n) Φ(x n) ≤ x (n + 1)` on `D` with
`r n = o(s n)`, and `Sf θ σ`, `θ ∈ [0, 1]`, are sub-solutions on `D` with a gain `γ σ²`, at most
`G σ` after one step, nondecreasing in `σ`, with an increase in `θ` at a rate at most `Λ σ`, and
eventually below `x n` at `σ = s n` at the variables outside `D` to which a nonzero entry of the
mean matrix leads from `D`; `s` is positive, nonincreasing, tends to zero and `∑ s n` diverges. If
`x n` lies above `Sf 0 (s n)` on `D` from some `n` on, it lies above `Sf 1 (s n)` from some `n` on.
Here `Φ(y) = 1 - 𝔉(1 - y)`, `x n S ≤ 1`, `0 ≤ r n ≤ 1`, `γ > 0`, `Λ ≥ 0`, `G ≥ 0`, and the gain and
the two bounds are asked for `σ` in `(0, σ₀)` with `σ₀ > 0`.
-/
theorem eventually_testSegment_end_le {D : Set V} {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n)
    (hsa : Antitone s)
    (hsl : Tendsto s atTop (𝓝 0))
    (hdiv : Tendsto (fun n => ∑ i ∈ Finset.range n, s i) atTop atTop)
    {x : ℕ → V → ℝ} (hx1 : ∀ n S, x n S ≤ 1)
    {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n ≤ 1)
    (hrs : Tendsto (fun n => r n / s n) atTop (𝓝 0))
    (hxs : ∀ n, ∀ R ∈ D, (1 - r n) * (1 - F.evalReal (fun S => 1 - x n S) R) ≤ x (n + 1) R)
    {Sf : ℝ → ℝ → V → ℝ} {σ₀ γ Λ G : ℝ} (hσ₀ : 0 < σ₀) (hγ : 0 < γ) (hΛ : 0 ≤ Λ) (hG : 0 ≤ G)
    (hgain : ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ R ∈ D,
      Sf θ σ R + γ * σ ^ 2 ≤ 1 - F.evalReal (fun S => 1 - Sf θ σ S) R)
    (hΦ : ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ R ∈ D,
      1 - F.evalReal (fun S => 1 - Sf θ σ S) R ≤ G * σ)
    (hmono : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ S, Sf θ a S ≤ Sf θ b S)
    (hlip : ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀, ∀ θ θ' : ℝ, 0 ≤ θ → θ ≤ θ' → θ' ≤ 1 → ∀ R ∈ D,
      Sf θ' σ R ≤ Sf θ σ R + (θ' - θ) * σ * Λ)
    (hdom : ∀ᶠ n in atTop, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ R ∈ D, ∀ S, S ∉ D →
      F.meanMatrix R S ≠ 0 → Sf θ (s n) S ≤ x n S)
    (hstart : ∀ᶠ n in atTop, ∀ R ∈ D, Sf 0 (s n) R ≤ x n R) :
    ∀ᶠ n in atTop, ∀ R ∈ D, Sf 1 (s n) R ≤ x n R := by
  obtain ⟨κ, hκ0, hκΛ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * Λ ≤ γ / 2 := by
    refine ⟨γ / (2 * (Λ + 1)), by positivity, ?_⟩
    have h1 : γ / (2 * (Λ + 1)) * Λ ≤ γ / (2 * (Λ + 1)) * (Λ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : γ / (2 * (Λ + 1)) * (Λ + 1) = γ / 2 := by field_simp
    linarith
  have hrG : ∀ᶠ n in atTop, r n * G ≤ γ / 2 * s n := by
    have hpos' : (0 : ℝ) < γ / (2 * (G + 1)) := by positivity
    filter_upwards [hrs.eventually (gt_mem_nhds hpos')] with n hn
    have h1 : r n < γ / (2 * (G + 1)) * s n := (div_lt_iff₀ (hs0 n)).1 hn
    have h2 : r n * G ≤ r n * (G + 1) := mul_le_mul_of_nonneg_left (by linarith) (hr0 n)
    have h3 : r n * (G + 1) ≤ γ / (2 * (G + 1)) * s n * (G + 1) :=
      mul_le_mul_of_nonneg_right h1.le (by linarith)
    have h4 : γ / (2 * (G + 1)) * s n * (G + 1) = γ / 2 * s n := by field_simp
    linarith
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1
    (hdom.and (hstart.and ((hsl.eventually (gt_mem_nhds hσ₀)).and hrG)))
  obtain ⟨θ, hθ0, hθs⟩ : ∃ θ : ℕ → ℝ, θ 0 = 0 ∧
      ∀ i, θ (i + 1) = min 1 (θ i + κ * s (n₁ + i)) :=
    ⟨fun i => Nat.rec 0 (fun i a => min 1 (a + κ * s (n₁ + i))) i, rfl, fun i => rfl⟩
  have hθnn : ∀ i, 0 ≤ θ i := fun i => by
    induction i with
    | zero => rw [hθ0]
    | succ i ih =>
      rw [hθs]
      exact le_min zero_le_one (add_nonneg ih (mul_nonneg hκ0.le (hs0 _).le))
  have hθle : ∀ i, θ i ≤ 1 := fun i => by
    cases i with
    | zero => rw [hθ0]; exact zero_le_one
    | succ i => rw [hθs]; exact min_le_left _ _
  have hinv : ∀ i, ∀ R ∈ D, Sf (θ i) (s (n₁ + i)) R ≤ x (n₁ + i) R := by
    intro i
    induction i with
    | zero =>
      intro R hR
      rw [hθ0]
      exact (hn₁ n₁ le_rfl).2.1 R hR
    | succ i ih =>
      intro R hR
      obtain ⟨n, hn⟩ : ∃ n, n = n₁ + i := ⟨_, rfl⟩
      rw [show n₁ + (i + 1) = n + 1 by omega]
      rw [← hn] at ih
      obtain ⟨hdom_n, -, hs_n, hrG_n⟩ := hn₁ n (by omega)
      have hσm : s n ∈ Set.Ioo 0 σ₀ := ⟨hs0 n, hs_n⟩
      have hmono' : F.evalReal (fun S => 1 - x n S) R ≤
          F.evalReal (fun S => 1 - Sf (θ i) (s n) S) R :=
        evalReal_le_of_le_of_meanMatrix_ne_zero (fun S => sub_nonneg.2 (hx1 n S)) fun S hM0 => by
          show 1 - x n S ≤ 1 - Sf (θ i) (s n) S
          have : Sf (θ i) (s n) S ≤ x n S := by
            by_cases hS : S ∈ D
            · exact ih S hS
            · exact hdom_n (θ i) (hθnn i) (hθle i) R hR S hS hM0
          linarith
      have hg := hgain (s n) hσm (θ i) (hθnn i) (hθle i) R hR
      have hΦ' := hΦ (s n) hσm (θ i) (hθnn i) (hθle i) R hR
      have hx := hxs n R hR
      have hθmono : θ i ≤ θ (i + 1) := by
        rw [hθs]
        exact le_min (hθle i) (le_add_of_nonneg_right (mul_nonneg hκ0.le (hs0 _).le))
      have hθstep : θ (i + 1) - θ i ≤ κ * s n := by
        rw [hθs, ← hn]
        linarith [min_le_right (1 : ℝ) (θ i + κ * s n)]
      have hl := hlip (s n) hσm (θ i) (θ (i + 1)) (hθnn i) hθmono (hθle (i + 1)) R hR
      have hm := hmono (θ (i + 1)) (hθnn (i + 1)) (hθle (i + 1)) (s (n + 1)) (s n)
        (hs0 (n + 1)).le (hsa (Nat.le_succ n)) R
      have h1 : (1 - r n) * (1 - F.evalReal (fun S => 1 - Sf (θ i) (s n) S) R) ≤
          (1 - r n) * (1 - F.evalReal (fun S => 1 - x n S) R) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 (hr1 n))
      have h2 : r n * (1 - F.evalReal (fun S => 1 - Sf (θ i) (s n) S) R) ≤ r n * (G * s n) :=
        mul_le_mul_of_nonneg_left hΦ' (hr0 n)
      have h3 : r n * G * s n ≤ γ / 2 * s n * s n :=
        mul_le_mul_of_nonneg_right hrG_n (hs0 n).le
      have h4 : (θ (i + 1) - θ i) * s n * Λ ≤ κ * s n * s n * Λ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθstep (hs0 n).le) hΛ
      have h5 : κ * Λ * (s n * s n) ≤ γ / 2 * (s n * s n) :=
        mul_le_mul_of_nonneg_right hκΛ (mul_nonneg (hs0 n).le (hs0 n).le)
      linarith
  obtain ⟨i₂, hi₂⟩ : ∃ i, θ i = 1 := by
    by_contra hcon
    have hlt' : ∀ i, θ i < 1 := fun i => lt_of_le_of_ne (hθle i) fun h => hcon ⟨i, h⟩
    have hadd : ∀ i, θ (i + 1) = θ i + κ * s (n₁ + i) := fun i => by
      have h1 := hlt' (i + 1)
      rw [hθs] at h1 ⊢
      rcases le_total 1 (θ i + κ * s (n₁ + i)) with h2 | h2
      · rw [min_eq_left h2] at h1; exact absurd h1 (lt_irrefl _)
      · exact min_eq_right h2
    have hsum : ∀ i, θ i = κ * ∑ j ∈ Finset.range i, s (n₁ + j) := fun i => by
      induction i with
      | zero => simp [hθ0]
      | succ i ih => rw [hadd, ih, Finset.sum_range_succ]; ring
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hdiv.eventually (eventually_gt_atTop (∑ j ∈ Finset.range n₁, s j + 1 / κ)))
    have h1 := hN (n₁ + N) (by omega)
    rw [Finset.sum_range_add] at h1
    have h2 := hlt' N
    rw [hsum] at h2
    have h3 : 1 / κ < ∑ j ∈ Finset.range N, s (n₁ + j) := by linarith
    rw [div_lt_iff₀ hκ0] at h3
    linarith [mul_comm κ (∑ j ∈ Finset.range N, s (n₁ + j))]
  have hone : ∀ i, i₂ ≤ i → θ i = 1 := fun i hi => by
    induction i, hi using Nat.le_induction with
    | base => exact hi₂
    | succ i _ ih =>
      rw [hθs, ih]
      exact min_eq_left (le_add_of_nonneg_right (mul_nonneg hκ0.le (hs0 _).le))
  refine eventually_atTop.2 ⟨n₁ + i₂, fun n hn R hR => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, n = n₁ + i := ⟨n - n₁, by omega⟩
  have h := hinv i R hR
  rwa [hone i (by omega)] at h

end MonotonePolySystem

namespace Matrix

variable {V : Type*} [Fintype V]

/-- The test vector `S ↦ σ l v S + σ² (w S + τ S)`. -/
def testVector (l : ℝ) (v w τ : V → ℝ) (σ : ℝ) (S : V) : ℝ := σ * (l * v S) + σ ^ 2 * (w S + τ S)

omit [Fintype V] in
/-- One minus the test vector, written as `1 - (σ • (l • v) + σ² • (w + τ))`. -/
theorem one_sub_testVector_eq (l : ℝ) (v w τ : V → ℝ) (σ : ℝ) :
    (fun S => 1 - testVector l v w τ σ S) = 1 - (σ • (l • v) + σ ^ 2 • (w + τ)) := rfl

/-- The point at `θ` of the segment from `η` times the test vector with `l = 0` and correction `w₀`
to the test vector with `l` and correction `w₁`. -/
def testSegment (η l : ℝ) (v w₁ w₀ τ : V → ℝ) (θ σ : ℝ) (S : V) : ℝ :=
  θ * testVector l v w₁ τ σ S + (1 - θ) * (η * testVector 0 v w₀ τ σ S)

end Matrix
