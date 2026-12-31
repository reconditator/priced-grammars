/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Primitive
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.GDelta.MetrizableSpace
import PricedGrammars.Classical.NonnegKernel.ScaledRadius
import PricedGrammars.Classical.NonnegMatrix.AffineSolutionGap
import PricedGrammars.Classical.NonnegMatrix.Perron

/-!
# Asymptotics of powers of nonnegative matrices

Tools on the powers of a nonnegative matrix: the Poisson equation of an irreducible critical block,
sub-exponential growth at radius at most one, sequences following a matrix recursion with a Perron
direction, vectors whose powers are small, and the limit of `M ^ k / ρ ^ k` when one primitive
class leads.

## Main results

* `IsIrreducible.exists_sub_mulVec_eq`: the Poisson equation of an irreducible critical block.
* `exists_pow_mulVec_le_mul_pow`: at radius at most one the powers grow slower than any
  exponential.
* `tendsto_apply_div_of_pow_tendsto_vecMulVec`: the direction of a sequence following a matrix
  recursion.
* `tendsto_pow_mulVec_dotProduct_div_zero`: a vector with small powers has pairings that vanish at
  the scale `ρ ^ n`.
* `tendsto_pow_div_of_leading_class`: one leading primitive class gives the power limit.

## Modeling decisions

* The deterministic statements take the sequence and its scale as hypotheses.

## Scope

* No random process is involved.

## Tags

Perron–Frobenius, powers of a matrix, Poisson equation
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Matrix

open scoped Classical in
/-- **The Poisson equation of an irreducible critical block**: with positive fixed vectors `u`,
`v` on the two sides, `w - A w = g` has a nonnegative solution when `u ⬝ g = 0`. -/
theorem IsIrreducible.exists_sub_mulVec_eq {n : Type*} [Fintype n] [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsIrreducible) {u v g : n → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hum : u ᵥ* A = u) (hvm : A *ᵥ v = v) (hg : u ⬝ᵥ g = 0) :
    ∃ w : n → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ i, w i - (A *ᵥ w) i = g i := by
  have huv : 0 < u ⬝ᵥ v := Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty
  set T : (n → ℝ) →ₗ[ℝ] (n → ℝ) := (1 - A + vecMulVec v u).mulVecLin with hT
  have hTx : ∀ x, T x = x - A *ᵥ x + (u ⬝ᵥ x) • v := fun x => by
    rw [hT, Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    congr 1
    funext i
    simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hdot : ∀ x, u ⬝ᵥ T x = (u ⬝ᵥ x) * (u ⬝ᵥ v) := fun x => by
    rw [hTx, dotProduct_add, dotProduct_sub, Matrix.dotProduct_mulVec, hum, sub_self, zero_add,
      dotProduct_smul, smul_eq_mul]
  have hz : ∀ x, u ⬝ᵥ T x = 0 → u ⬝ᵥ x = 0 := fun x h => by
    rw [hdot] at h
    exact (mul_eq_zero.1 h).resolve_right huv.ne'
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 := hz x (by rw [hx, dotProduct_zero])
    have h1 := hTx x
    rw [hx, h0, zero_smul, add_zero] at h1
    have h2 : A *ᵥ x = x := (sub_eq_zero.1 h1.symm).symm
    obtain ⟨t, ht⟩ := hA.eq_smul (r := 1) hv (fun i => by rw [hvm, one_mul])
      (fun i => by rw [h2, one_mul])
    have h3 : x = t • v := funext ht
    rw [h3, dotProduct_smul, smul_eq_mul] at h0
    rw [h3, (mul_eq_zero.1 h0).resolve_right huv.ne', zero_smul]
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 hinj g
  have hx0 := hz x (by rw [hx, hg])
  have hxg := hTx x
  rw [hx, hx0, zero_smul, add_zero] at hxg
  set c := ∑ i, |x i| / v i
  refine ⟨x + c • v, fun i => ?_, fun i => ?_⟩
  · have h1 : |x i| / v i ≤ c := Finset.single_le_sum (f := fun i => |x i| / v i)
      (fun i _ => div_nonneg (abs_nonneg _) (hv i).le) (Finset.mem_univ i)
    rw [div_le_iff₀ (hv i)] at h1
    have := neg_abs_le (x i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hvm, hxg]
    simp

section

variable {V : Type*} [Fintype V]

/-- **The powers of a nonnegative matrix of radius at most one grow slower than any exponential.**
-/
theorem exists_pow_mulVec_le_mul_pow [DecidableEq V] {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hrad : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : V → ℝ) (c : ℝ), 0 ≤ c → (∀ S, x S ≤ c) →
      ∀ R, ((M ^ n) *ᵥ x) R ≤ C * c * ρ ^ n := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨v, hv, hMv⟩ := (Matrix.realRadius_lt_iff_exists_pos_mulVec_lt hM hρ0).1
    (((Matrix.realRadius_le_one_iff M).2 hrad).trans_lt hρ)
  have hpow : ∀ (n : ℕ) (R : V), ((M ^ n) *ᵥ v) R ≤ ρ ^ n * v R := by
    intro n
    induction n with
    | zero => intro R; simp
    | succ n ih =>
      intro R
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      calc (M *ᵥ ((M ^ n) *ᵥ v)) R = ∑ S, M R S * ((M ^ n) *ᵥ v) S := rfl
        _ ≤ ∑ S, M R S * (ρ ^ n * v S) :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (ih S) (hM R S)
        _ = ρ ^ n * (M *ᵥ v) R := by
          rw [show (M *ᵥ v) R = ∑ S, M R S * v S from rfl, Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring
        _ ≤ ρ ^ n * (ρ * v R) := mul_le_mul_of_nonneg_left (hMv R).le (pow_nonneg hρ0.le n)
        _ = ρ ^ (n + 1) * v R := by ring
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∑ S, (v S)⁻¹ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ∑ S, v S := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact Finset.sum_nonneg fun S _ => (inv_pos.2 (hv S)).le
  have hb0 : 0 ≤ b := by rw [hb]; exact Finset.sum_nonneg fun S _ => (hv S).le
  have ha1 : ∀ S, 1 ≤ a * v S := fun S => by
    have h1 : (v S)⁻¹ ≤ a := by
      rw [ha]
      exact Finset.single_le_sum (f := fun S => (v S)⁻¹) (fun S _ => (inv_pos.2 (hv S)).le)
        (Finset.mem_univ S)
    calc (1 : ℝ) = (v S)⁻¹ * v S := (inv_mul_cancel₀ (hv S).ne').symm
      _ ≤ a * v S := mul_le_mul_of_nonneg_right h1 (hv S).le
  have hb1 : ∀ S, v S ≤ b := fun S => by
    rw [hb]
    exact Finset.single_le_sum (f := v) (fun S _ => (hv S).le) (Finset.mem_univ S)
  refine ⟨a * b, mul_nonneg ha0 hb0, fun n x c hc hx R => ?_⟩
  have hnn : ∀ S, 0 ≤ (M ^ n) R S := fun S => Matrix.pow_apply_nonneg hM n R S
  calc ((M ^ n) *ᵥ x) R = ∑ S, (M ^ n) R S * x S := rfl
    _ ≤ ∑ S, (M ^ n) R S * (c * a * v S) := Finset.sum_le_sum fun S _ =>
        mul_le_mul_of_nonneg_left ((hx S).trans (by nlinarith [ha1 S])) (hnn S)
    _ = c * a * ((M ^ n) *ᵥ v) R := by
        rw [show ((M ^ n) *ᵥ v) R = ∑ S, (M ^ n) R S * v S from rfl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
    _ ≤ c * a * (ρ ^ n * b) := mul_le_mul_of_nonneg_left
        ((hpow n R).trans (mul_le_mul_of_nonneg_left (hb1 R) (pow_nonneg hρ0.le n)))
        (mul_nonneg hc ha0)
    _ = a * b * c * ρ ^ n := by ring

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A bounded solution of `d (n + 1) = N d n + ε n` with `ε → 0` tends to zero when the powers
of `N` do. -/
theorem tendsto_apply_zero_of_pow_tendsto_zero {N : Matrix V V ℝ}
    (hN : ∀ i j, Tendsto (fun k => (N ^ k) i j) atTop (𝓝 0)) {d ε : ℕ → V → ℝ}
    (hrec : ∀ n, d (n + 1) = N *ᵥ d n + ε n) (hε : ∀ i, Tendsto (fun n => ε n i) atTop (𝓝 0))
    {B : ℝ} (hB : ∀ n i, |d n i| ≤ B) (i : V) : Tendsto (fun n => d n i) atTop (𝓝 0) := by
  have hT : ∀ k i, Tendsto (fun n => d (n + k) i - (N ^ k *ᵥ d n) i) atTop (𝓝 0) := by
    intro k
    induction k with
    | zero =>
      intro i
      simp only [add_zero, pow_zero, Matrix.one_mulVec, sub_self]
      exact tendsto_const_nhds
    | succ k ih =>
      intro i
      have e : ∀ n, d (n + (k + 1)) i - (N ^ (k + 1) *ᵥ d n) i =
          ∑ j, N i j * (d (n + k) j - (N ^ k *ᵥ d n) j) + ε (n + k) i := fun n => by
        have h1 : d (n + (k + 1)) i = (N *ᵥ d (n + k)) i + ε (n + k) i := by
          rw [← add_assoc, hrec]; rfl
        have h2 : (N ^ (k + 1) *ᵥ d n) i = (N *ᵥ (N ^ k *ᵥ d n)) i := by
          rw [Matrix.mulVec_mulVec, ← pow_succ']
        rw [h1, h2]
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
        ring
      simp only [e]
      have h3 : Tendsto (fun n => ∑ j, N i j * (d (n + k) j - (N ^ k *ᵥ d n) j)) atTop
          (𝓝 (∑ j : V, N i j * 0)) :=
        tendsto_finsetSum _ fun j _ => (ih j).const_mul (N i j)
      have h4 := h3.add ((hε i).comp (tendsto_add_atTop_nat k))
      simp only [mul_zero, Finset.sum_const_zero, add_zero] at h4
      exact h4
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Fintype.card V : ℝ) * (|B| + 1) + 1 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcc : (Fintype.card V : ℝ) * (|B| + 1) ≤ c := by rw [hc]; linarith
  have hev : ∀ᶠ k in atTop, ∀ a b, |(N ^ k) a b| < η / (2 * c) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    have := Metric.tendsto_nhds.1 (hN a b) (η / (2 * c)) (by positivity)
    simpa [Real.dist_eq] using this
  obtain ⟨k, hk⟩ := hev.exists
  have h1 := Metric.tendsto_nhds.1 (hT k i) (η / 2) (by positivity)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 h1
  refine ⟨n₁ + k, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + k := ⟨m - k, by omega⟩
  have hn : n₁ ≤ n := by omega
  have h2 := hn₁ n hn
  rw [Real.dist_eq, sub_zero] at h2 ⊢
  have h3 : |(N ^ k *ᵥ d n) i| ≤ η / 2 := by
    calc |(N ^ k *ᵥ d n) i| = |∑ j, (N ^ k) i j * d n j| := rfl
      _ ≤ ∑ j, |(N ^ k) i j * d n j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : V, η / (2 * c) * (|B| + 1) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hk i j).le ((hB n j).trans ((le_abs_self B).trans (by linarith)))
            (abs_nonneg _) (by positivity)
      _ = (Fintype.card V : ℝ) * (|B| + 1) * (η / (2 * c)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ c * (η / (2 * c)) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = η / 2 := by field_simp
  calc |d (n + k) i| = |(d (n + k) i - (N ^ k *ᵥ d n) i) + (N ^ k *ᵥ d n) i| := by
        rw [sub_add_cancel]
    _ ≤ |d (n + k) i - (N ^ k *ᵥ d n) i| + |(N ^ k *ᵥ d n) i| := abs_add_le _ _
    _ < η := by linarith

/-- **The direction under a matrix recursion.** `u`, `v` are fixed by `P`, `u ⬝ v = 1` and
`P ^ k → v uᵀ`. If `x (n + 1) = P x n + φ n`, with `x` bounded at a positive scale `s` whose ratios
`s n / s (n + 1)` tend to one, `φ` negligible there and `(u ⬝ x n) / s n → ℓ`, then
`x n / s n → ℓ v`. -/
theorem tendsto_apply_div_of_pow_tendsto_vecMulVec {P : Matrix V V ℝ} {u v : V → ℝ}
    (hPv : P *ᵥ v = v) (huP : u ᵥ* P = u)
    (huv : u ⬝ᵥ v = 1) (hpow : ∀ a b, Tendsto (fun k => (P ^ k) a b) atTop (𝓝 (v a * u b)))
    {x φ : ℕ → V → ℝ} {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hrec : ∀ n, x (n + 1) = P *ᵥ x n + φ n)
    (hsr : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 1))
    (hφ : ∀ c, Tendsto (fun n => φ n c / s (n + 1)) atTop (𝓝 0)) {B : ℝ}
    (hB : ∀ n c, |x n c| ≤ B * s n) {ℓ : ℝ}
    (ha : Tendsto (fun n => u ⬝ᵥ x n / s n) atTop (𝓝 ℓ)) (c : V) :
    Tendsto (fun n => x n c / s n) atTop (𝓝 (ℓ * v c)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix V V ℝ, Q = Matrix.vecMulVec v u := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N : Matrix V V ℝ, N = P - Q := ⟨_, rfl⟩
  have hPQ : P * Q = Q := by rw [hQ, Matrix.mul_vecMulVec, hPv]
  have hQP : Q * P = Q := by rw [hQ, Matrix.vecMulVec_mul, huP]
  have hQQ : Q * Q = Q := by rw [hQ, Matrix.vecMulVec_mul_vecMulVec, huv, one_smul]
  have hPkQ : ∀ k, P ^ k * Q = Q := fun k => by
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih => rw [pow_succ, mul_assoc, hPQ, ih]
  have hNk : ∀ k, N ^ (k + 1) = P ^ (k + 1) - Q := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one, pow_one, hNd]
    | succ k ih =>
      rw [pow_succ, ih, hNd, sub_mul, mul_sub, mul_sub, ← pow_succ, hPkQ, hQP, hQQ, sub_self,
        sub_zero]
  have hN : ∀ i j, Tendsto (fun k => (N ^ k) i j) atTop (𝓝 0) := fun i j => by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h1 := ((hpow i j).comp (tendsto_add_atTop_nat 1)).sub_const (v i * u j)
    rw [sub_self] at h1
    refine h1.congr fun k => ?_
    rw [hNk k, Matrix.sub_apply, hQ, Matrix.vecMulVec_apply]
    rfl
  have hB0 : 0 ≤ B := (mul_nonneg_iff_of_pos_right (hs 0)).1 ((abs_nonneg _).trans (hB 0 c))
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, ∀ n, A n = u ⬝ᵥ x n / s n := ⟨_, fun _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → V → ℝ, ∀ n b, d n b = x n b / s n - A n * v b :=
    ⟨_, fun _ _ => rfl⟩
  have hud : ∀ n, u ⬝ᵥ d n = 0 := fun n => by
    have e : u ⬝ᵥ d n = ∑ b, (u b * x n b / s n - A n * (u b * v b)) :=
      Finset.sum_congr rfl fun b _ => by rw [hd]; ring
    rw [e, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have h1 : ∑ b, u b * v b = 1 := huv
    rw [h1, mul_one, hA]
    exact sub_self _
  have hNd' : ∀ n b, (N *ᵥ d n) b = (P *ᵥ x n) b / s n - A n * v b := fun n b => by
    have h1 : (Q *ᵥ d n) b = 0 := by
      have e : (Q *ᵥ d n) b = v b * (u ⬝ᵥ d n) := by
        rw [hQ]
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc]
      rw [e, hud, mul_zero]
    have h2 : (P *ᵥ d n) b = (P *ᵥ x n) b / s n - A n * (P *ᵥ v) b := by
      have e : (P *ᵥ d n) b = ∑ j, (P b j * x n j / s n - A n * (P b j * v j)) :=
        Finset.sum_congr rfl fun j _ => by rw [hd]; ring
      rw [e, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      rfl
    rw [hNd, Matrix.sub_mulVec, Pi.sub_apply, h1, h2, hPv, sub_zero]
  have hAsucc : ∀ n, A (n + 1) = s n / s (n + 1) * A n + u ⬝ᵥ φ n / s (n + 1) := fun n => by
    rw [hA, hA, hrec, dotProduct_add, Matrix.dotProduct_mulVec, huP]
    have h1 := (hs n).ne'
    have h2 := (hs (n + 1)).ne'
    field_simp
  obtain ⟨ε, hεd⟩ : ∃ ε : ℕ → V → ℝ, ∀ n, ε n = d (n + 1) - N *ᵥ d n := ⟨_, fun _ => rfl⟩
  have hεe : ∀ n b, ε n b = (s n / s (n + 1) - 1) * (N *ᵥ d n) b +
      (φ n b / s (n + 1) - u ⬝ᵥ φ n / s (n + 1) * v b) := fun n b => by
    rw [hεd, Pi.sub_apply, hNd', hd, hAsucc, hrec, Pi.add_apply]
    have h1 := (hs n).ne'
    have h2 := (hs (n + 1)).ne'
    field_simp
    ring
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = ∑ j, |u j| := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by rw [hU]; exact Finset.sum_nonneg fun j _ => abs_nonneg _
  have hAb : ∀ n, |A n| ≤ U * B := fun n => by
    rw [hA, abs_div, abs_of_pos (hs n), div_le_iff₀ (hs n), hU, Finset.sum_mul, Finset.sum_mul]
    change |∑ j, u j * x n j| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB n j) (abs_nonneg _)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = B + U * B * ∑ b, |v b| := ⟨_, rfl⟩
  have hdb : ∀ n b, |d n b| ≤ D := fun n b => by
    rw [hd, hD]
    have h1 : |x n b / s n| ≤ B := by
      rw [abs_div, abs_of_pos (hs n), div_le_iff₀ (hs n)]; exact hB n b
    have h2 : |A n * v b| ≤ U * B * ∑ b, |v b| := by
      rw [abs_mul]
      exact mul_le_mul (hAb n) (Finset.single_le_sum (f := fun b => |v b|)
        (fun b _ => abs_nonneg _) (Finset.mem_univ b)) (abs_nonneg _) (mul_nonneg hU0 hB0)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∑ b, ∑ j, |N b j| * D := ⟨_, rfl⟩
  have hNdb : ∀ n b, |(N *ᵥ d n) b| ≤ E := fun n b => by
    rw [hE]
    refine le_trans ?_ (Finset.single_le_sum (f := fun b => ∑ j, |N b j| * D)
      (fun b _ => Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _)
        ((abs_nonneg _).trans (hdb 0 j))) (Finset.mem_univ b))
    change |∑ j, N b j * d n j| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hdb n j) (abs_nonneg _)
  have hε : ∀ b, Tendsto (fun n => ε n b) atTop (𝓝 0) := fun b => by
    have h1 : Tendsto (fun n => (s n / s (n + 1) - 1) * (N *ᵥ d n) b) atTop (𝓝 0) := by
      have h2 := ((hsr.sub_const 1).abs).mul_const E
      rw [sub_self, abs_zero, zero_mul] at h2
      refine squeeze_zero_norm (fun n => ?_) h2
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hNdb n b) (abs_nonneg _)
    have h3 : Tendsto (fun n => u ⬝ᵥ φ n / s (n + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => ∑ j, u j * (φ n j / s (n + 1))) atTop
          (𝓝 (∑ j : V, u j * 0)) :=
        tendsto_finsetSum _ fun j _ => (hφ j).const_mul (u j)
      simp only [mul_zero, Finset.sum_const_zero] at h0
      refine h0.congr fun n => ?_
      simp only [dotProduct, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h4 := h1.add ((hφ b).sub (h3.mul_const (v b)))
    simp only [zero_mul, sub_zero, add_zero] at h4
    exact h4.congr fun n => (hεe n b).symm
  have hd0 := tendsto_apply_zero_of_pow_tendsto_zero hN (fun n => by rw [hεd]; abel) hε hdb c
  have h5 := hd0.add (ha.mul_const (v c))
  rw [zero_add] at h5
  refine h5.congr fun n => ?_
  rw [hd, ← hA]
  ring

end

section

variable {n : Type*} [Fintype n] [DecidableEq n] {W : Type*} [Fintype W] [DecidableEq W]

/-- When the increments `Z (n + 1) - Z n M` vanish at the scale `ρ ^ n`, the pairing of `Z (n + k)`
with `x` and that of `Z n` with `M ^ k x` have a difference that vanishes at the scale
`ρ ^ (n + k)`. Here `0 < ρ`. -/
theorem tendsto_pow_sub_mulVec_sub {Z : ℕ → W → ℝ} {M : Matrix W W ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hδ : ∀ S, Tendsto (fun n => (Z (n + 1) S - (Z n ᵥ* M) S) / ρ ^ (n + 1)) atTop (𝓝 0)) (k : ℕ) :
    ∀ x : W → ℝ, Tendsto (fun n => Z (n + k) ⬝ᵥ x / ρ ^ (n + k) -
      Z n ⬝ᵥ (M ^ k *ᵥ x) / ρ ^ (n + k)) atTop (𝓝 0) := by
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    have h1 : Tendsto (fun n => ∑ S, (Z (n + k + 1) S - (Z (n + k) ᵥ* M) S) / ρ ^ (n + k + 1) * x S)
        atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset W) fun S _ =>
        (((hδ S).comp (tendsto_add_atTop_nat k)).mul_const (x S))
      simpa using this
    have h2 := (ih (M *ᵥ x)).mul_const ρ⁻¹
    rw [zero_mul] at h2
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun n => ?_
    have e1 : ∑ S, (Z (n + k + 1) S - (Z (n + k) ᵥ* M) S) / ρ ^ (n + k + 1) * x S =
        (Z (n + k + 1) ⬝ᵥ x - Z (n + k) ⬝ᵥ (M *ᵥ x)) / ρ ^ (n + k + 1) := by
      rw [Matrix.dotProduct_mulVec, ← sub_dotProduct, dotProduct, Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => by rw [Pi.sub_apply]; ring
    rw [e1, Matrix.mulVec_mulVec, ← pow_succ, ← add_assoc n k 1, pow_succ ρ (n + k)]
    field_simp
    ring

/-- **A vector with small powers pairs to zero in the limit**: let `0 < ρ`, and let `Z_n` be
nonnegative vectors with `(Z_{n+1} − Z_n M) / ρ ^ (n + 1) → 0` and `⟨Z_n, v⟩ / ρ ^ n` convergent.
Then `⟨Z_n, x⟩ / ρ ^ n → 0` for every `x` such that, for each `ε > 0`, some `k` has
`|M ^ k x| ≤ ε ρ ^ k v` entry by entry. -/
theorem tendsto_pow_mulVec_dotProduct_div_zero {Z : ℕ → W → ℝ} {M : Matrix W W ℝ} {ρ w : ℝ}
    {v x : W → ℝ}
    (hρ : 0 < ρ) (hZ : ∀ n S, 0 ≤ Z n S)
    (hδ : ∀ S, Tendsto (fun n => (Z (n + 1) S - (Z n ᵥ* M) S) / ρ ^ (n + 1)) atTop (𝓝 0))
    (hw : Tendsto (fun n => Z n ⬝ᵥ v / ρ ^ n) atTop (𝓝 w))
    (hx : ∀ ε > 0, ∃ k, ∀ R, |(M ^ k *ᵥ x) R| ≤ ε * ρ ^ k * v R) :
    Tendsto (fun n => Z n ⬝ᵥ x / ρ ^ n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / (|w| + 3) with hη
  have hd : 0 < |w| + 3 := by positivity
  have hη0 : 0 < η := div_pos hε hd
  obtain ⟨k, hk⟩ := hx η hη0
  have h1 := (tendsto_pow_sub_mulVec_sub hρ hδ k x).eventually (Metric.ball_mem_nhds 0 hη0)
  have h2 := hw.eventually (gt_mem_nhds (show w < |w| + 1 by linarith [le_abs_self w]))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨N + k, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + k := ⟨m - k, by omega⟩
  obtain ⟨g1, g2⟩ := hN n (by omega)
  rw [Real.dist_0_eq_abs] at g1
  rw [Real.dist_0_eq_abs]
  have g3 : |Z n ⬝ᵥ (M ^ k *ᵥ x) / ρ ^ (n + k)| ≤ η * (Z n ⬝ᵥ v / ρ ^ n) := by
    rw [abs_div, abs_of_pos (pow_pos hρ (n + k)), div_le_iff₀ (pow_pos hρ _)]
    have : η * (Z n ⬝ᵥ v / ρ ^ n) * ρ ^ (n + k) = ∑ R, Z n R * (η * ρ ^ k * v R) := by
      rw [pow_add]
      have := (pow_pos hρ n).ne'
      field_simp
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun R _ => by ring
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun R _ => ?_)
    rw [abs_mul, abs_of_nonneg (hZ n R)]
    exact mul_le_mul_of_nonneg_left (hk R) (hZ n R)
  have g4 : η * (Z n ⬝ᵥ v / ρ ^ n) ≤ η * (|w| + 1) := mul_le_mul_of_nonneg_left g2.le hη0.le
  have g5 : η * (|w| + 3) = ε := by rw [hη]; exact div_mul_cancel₀ _ hd.ne'
  have g6 := abs_sub_abs_le_abs_sub (Z (n + k) ⬝ᵥ x / ρ ^ (n + k))
    (Z n ⬝ᵥ (M ^ k *ᵥ x) / ρ ^ (n + k))
  nlinarith

end

section

variable {W : Type*} [Fintype W] [DecidableEq W] {M : Matrix W W ℝ} {v : W → ℝ} {ρ : ℝ}

/-- The test vector `e_S - u S v` has small powers when `M ^ k / ρ ^ k → v uᵀ`, `M v = ρ v`, `v > 0`
and `0 < ρ`. -/
theorem exists_abs_pow_mulVec_le_of_tendsto_pow (hvm : M *ᵥ v = ρ • v) (hv : ∀ R, 0 < v R)
    (hρ0 : 0 < ρ) {u : W → ℝ}
    (hpow : ∀ R S, Tendsto (fun k => (M ^ k) R S / ρ ^ k) atTop (𝓝 (v R * u S))) (S : W) :
    ∀ ε > 0, ∃ k, ∀ R, |(M ^ k *ᵥ (Pi.single S 1 - u S • v)) R| ≤ ε * ρ ^ k * v R := by
  have hvk : ∀ k : ℕ, M ^ k *ᵥ v = ρ ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hvm, Matrix.mulVec_smul, ih, smul_smul,
        pow_succ, mul_comm]
  intro ε hε
  have h : ∀ R, ∀ᶠ k in atTop, |(M ^ k *ᵥ (Pi.single S 1 - u S • v)) R| ≤ ε * ρ ^ k * v R := by
    intro R
    have := (hpow R S).sub_const (v R * u S)
    rw [sub_self] at this
    filter_upwards [this.eventually (Metric.ball_mem_nhds 0 (mul_pos hε (hv R)))] with k hk
    rw [Real.dist_0_eq_abs] at hk
    have hp := pow_pos hρ0 k
    have e : (M ^ k *ᵥ (Pi.single S 1 - u S • v)) R =
        ((M ^ k) R S / ρ ^ k - v R * u S) * ρ ^ k := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hvk]
      simp only [Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply,
        smul_eq_mul]
      field_simp
    rw [e, abs_mul, abs_of_pos hp]
    nlinarith
  obtain ⟨k, hk⟩ := (eventually_all.2 h).exists
  exact ⟨k, hk⟩

end

section

open scoped Matrix.Norms.Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An eigenvector of a primitive matrix at an eigenvalue of modulus at least `ρ`, where `ρ` has
a positive eigenvector, has the eigenvalue `ρ` and is a multiple of that vector. -/
theorem IsPrimitive.eigenvector_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ}
    (hprim : B.IsPrimitive) {w : ι → ℝ} {ρ : ℝ} (hw : ∀ i, 0 < w i)
    (hB : ∀ i, (B *ᵥ w) i = ρ * w i) {x : ι → ℂ} {μ : ℂ} (hx : B.map Complex.ofReal *ᵥ x = μ • x)
    (hge : ρ ≤ ‖μ‖) (hx0 : x ≠ 0) : μ = (ρ : ℂ) ∧ ∃ τ : ℂ, ∀ s, x s = τ * w s := by
  obtain ⟨l, z, r, hl, hz, hr, hlB, hzB, hlz, -⟩ := Matrix.exists_perron_pair hprim.isIrreducible
  have hrρ : r = ρ := by
    have e : l ⬝ᵥ (B *ᵥ w) = r * (l ⬝ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, show l ᵥ* B = r • l from funext hlB, smul_dotProduct]; rfl
    rw [show B *ᵥ w = ρ • w from funext hB, dotProduct_smul, smul_eq_mul] at e
    have hpos : 0 < l ⬝ᵥ w := Finset.sum_pos (fun s _ => mul_pos (hl s) (hw s))
      Finset.univ_nonempty
    exact (mul_right_cancel₀ hpos.ne' e).symm
  subst hrρ
  have hμρ : μ = (r : ℂ) := by
    by_contra hne
    exact absurd (hprim.norm_lt_of_mem_spectrum_of_ne hl hz hr hlB hzB
      (Matrix.mem_spectrum_of_eigenvector hx0 hx) hne) (not_lt.2 hge)
  refine ⟨hμρ, ?_⟩
  subst hμρ
  have e : ∀ a, ∑ s, (B a s : ℂ) * x s = r * x a := fun a => congrFun hx a
  obtain ⟨t₁, h₁⟩ := hprim.isIrreducible.eq_smul (w := fun s => (x s).re) hw hB fun a => by
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (e a)
  obtain ⟨t₂, h₂⟩ := hprim.isIrreducible.eq_smul (w := fun s => (x s).im) hw hB fun a => by
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.im (e a)
  exact ⟨⟨t₁, t₂⟩, fun s => Complex.ext (by simpa using h₁ s) (by simpa using h₂ s)⟩

/-- An eigenvector of `offPerron M v u` at a nonzero eigenvalue is killed by `u` and is an
eigenvector of `M` at the same eigenvalue. Here `u` and `v` are a left and a right eigenvector of
`M` at `ρ` with `u ⬝ v = 1`. -/
theorem sum_mul_eq_zero_and_mulVec_eq_smul_of_offPerron {M : Matrix V V ℝ} {u v : V → ℝ} {ρ : ℝ}
    (hum : u ᵥ* M = ρ • u)
    (hvm : M *ᵥ v = ρ • v) (huv : u ⬝ᵥ v = 1) {x : V → ℂ} {μ : ℂ} (hμ0 : μ ≠ 0)
    (hx : (Matrix.offPerron M v u).map Complex.ofReal *ᵥ x = μ • x) :
    (∑ j, (u j : ℂ) * x j = 0) ∧ M.map Complex.ofReal *ᵥ x = μ • x := by
  have hN : ∀ i j, Matrix.offPerron M v u i j = M i j - ρ * (v i * u j) := fun i j => by
    rw [Matrix.offPerron, mul_sub, mul_one, Matrix.mul_vecMulVec_of_mulVec_eq hvm]
    simp [Matrix.vecMulVec_apply]
  have hx' : ∀ i, ∑ j, (M i j : ℂ) * x j - ρ * v i * ∑ j, (u j : ℂ) * x j = μ * x i := fun i => by
    have e : ∑ j, ((Matrix.offPerron M v u i j : ℝ) : ℂ) * x j = μ * x i := congrFun hx i
    rw [← e, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hN]; push_cast; ring
  have hu' : ∀ j, ∑ i, (u i : ℂ) * M i j = ρ * u j := fun j => by
    exact_mod_cast congrArg Complex.ofReal (congrFun hum j)
  have hv' : ∑ i, (u i : ℂ) * v i = 1 := by exact_mod_cast congrArg Complex.ofReal huv
  have h0 : ∑ j, (u j : ℂ) * x j = 0 := by
    set σ := ∑ j, (u j : ℂ) * x j
    have e : ∑ i, (u i : ℂ) * (μ * x i) = 0 := by
      calc ∑ i, (u i : ℂ) * (μ * x i)
          = ∑ i, ((∑ j, (u i : ℂ) * M i j * x j) - (u i : ℂ) * v i * (ρ * σ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hx' i, mul_sub, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun j _ => by ring
            · ring
        _ = ∑ j, (∑ i, (u i : ℂ) * M i j) * x j - (∑ i, (u i : ℂ) * v i) * (ρ * σ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_mul]
            simp only [Finset.sum_mul]
        _ = 0 := by
            rw [hv', one_mul, sub_eq_zero, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [hu' j]; ring
    have e2 : μ * σ = 0 := by
      rw [← e, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    exact (mul_eq_zero.1 e2).resolve_left hμ0
  refine ⟨h0, funext fun i => ?_⟩
  have e := hx' i
  rw [h0, mul_zero, sub_zero] at e
  exact e

/-- **One leading primitive class gives the power limit.** `C` has a primitive block, no walk leaves
`C` and returns, the block off `C` has radius below `ρ`, and `u`, `v` are a left and a right
eigenvector at `ρ` with `u ⬝ v = 1`, `v` positive on `C` and zero at the indices outside `C` reached
from it. Then `M ^ k / ρ ^ k` tends to `v uᵀ`. Here `M` has nonnegative entries and `0 < ρ`. -/
theorem tendsto_pow_div_of_leading_class {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {C : Set V}
    [Nonempty C] [Fintype C] {u v : V → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hprim : (M.submatrix (Subtype.val : C → V) Subtype.val).IsPrimitive)
    (hcl : ∀ c ∈ C, ∀ i ∉ C, M.Reachable c i → ∀ c' ∈ C, ¬ M.Reachable i c')
    (hoff : (M.blockOn Cᶜ).realRadius < ρ) (hvC : ∀ i ∈ C, 0 < v i)
        (hdn : ∀ c ∈ C, ∀ i ∉ C, M.Reachable c i → v i = 0)
    (hum : u ᵥ* M = ρ • u) (hvm : M *ᵥ v = ρ • v) (huv : u ⬝ᵥ v = 1) (i j : V) :
    Tendsto (fun k : ℕ => (M ^ k) i j / ρ ^ k) atTop (𝓝 (v i * u j)) := by
  classical
  refine Matrix.tendsto_pow_apply_div_pow hρ hvm hum huv ?_ i j
  have Z : ∀ p : V → ℝ, (∀ i, 0 ≤ p i) → (∀ i ∈ C, p i = 0) →
      (∀ i ∉ C, ρ * p i ≤ (M *ᵥ p) i) → p = 0 := fun p hp hpC hle => by
    by_contra hne
    refine absurd (Matrix.le_realRadius_of_smul_le_mulVec_of_nonneg (M := M.blockOn Cᶜ)
      (fun i j => by simp only [Matrix.blockOn, Matrix.of_apply]; split_ifs <;> [exact hM i j; rfl])
      hp hne hρ.le fun i => ?_) (not_le.2 hoff)
    by_cases hi : i ∈ C
    · rw [hpC i hi, mul_zero]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (by
        simp only [Matrix.blockOn, Matrix.of_apply]; split_ifs <;> [exact hM i j; rfl]) (hp j)
    · refine (hle i hi).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
      by_cases hj : j ∈ C
      · simp [hpC j hj]
      · simp [Matrix.blockOn, hi, hj]
  have : Nonempty V := ⟨(Classical.arbitrary C : C).1⟩
  rw [ENNReal.ofReal_eq_coe_nnreal hρ.le]
  refine spectrum.spectralRadius_lt_of_forall_lt _ fun μ hμ => ?_
  rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_mk]
  by_contra hlt
  have hge : ρ ≤ ‖μ‖ := not_lt.1 hlt
  have hμ0 : μ ≠ 0 := fun h => by rw [h, norm_zero] at hge; linarith
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_eigenvector_of_mem_spectrum hμ
  obtain ⟨hux, hMx⟩ := sum_mul_eq_zero_and_mulVec_eq_smul_of_offPerron hum hvm huv hμ0 hx
  have hflow := Matrix.le_mulVec_norm hM hMx
  -- below the class the eigenvector vanishes
  have hdown : ∀ c ∈ C, ∀ i ∉ C, M.Reachable c i → x i = 0 := by
    set D : Set V := {i | i ∉ C ∧ ∃ c ∈ C, M.Reachable c i}
    have h := Z (fun i => if i ∈ D then ‖x i‖ else 0) (fun i => by positivity)
      (fun i hi => if_neg fun h => h.1 hi) (fun i hi => by
        by_cases hiD : i ∈ D
        · rw [if_pos hiD]
          refine (mul_le_mul_of_nonneg_right hge (norm_nonneg _)).trans ((hflow i).trans_eq
            (Finset.sum_congr rfl fun j _ => ?_))
          by_cases hj : j ∈ D
          · simp [hj]
          · obtain ⟨-, c, hc, k, hk, hki⟩ := hiD
            have h0 : M i j = 0 := by
              by_contra hne
              have hpos := lt_of_le_of_ne (hM i j) (Ne.symm hne)
              by_cases hjC : j ∈ C
              · exact hcl c hc i hi ⟨k, hk, hki⟩ j hjC (Matrix.reachable_of_apply_pos hpos)
              · refine hj ⟨hjC, c, hc, k + 1, k.succ_pos, ?_⟩
                rw [pow_succ, Matrix.mul_apply]
                exact Finset.sum_pos' (fun l _ => mul_nonneg
                  (Matrix.pow_apply_nonneg hM _ _ _) (hM _ _)) ⟨i, Finset.mem_univ _,
                  mul_pos hki hpos⟩
            simp [h0]
        · rw [if_neg hiD, mul_zero]
          exact Finset.sum_nonneg fun j _ => mul_nonneg (hM i j) (by positivity))
    intro c hc i hi hci
    have := congrFun h i
    simpa [show i ∈ D from ⟨hi, c, hc, hci⟩] using this
  have hblock : ∀ (y : V → ℂ), (∀ c ∈ C, ∀ i ∉ C, M.Reachable c i → y i = 0) → ∀ a : C,
      ((M.submatrix (Subtype.val : C → V) Subtype.val).map Complex.ofReal *ᵥ fun s : C => y s) a
        = (M.map Complex.ofReal *ᵥ y) a := fun y hy a => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ C)) (by simp)
      (fun j => ((M a j : ℝ) : ℂ) * y j)]
    refine Finset.sum_filter_of_ne fun j _ h => by_contra fun hj => h ?_
    by_cases h0 : M a j = 0
    · simp [h0]
    · rw [hy a a.2 j hj (Matrix.reachable_of_apply_pos (lt_of_le_of_ne (hM _ _) (Ne.symm h0))),
        mul_zero]
  have finish : ∀ y : V → ℂ, M.map Complex.ofReal *ᵥ y = μ • y → (∀ i ∈ C, y i = 0) → y = 0 :=
    fun y hy hyC => by
      have h := Z (fun i => ‖y i‖) (fun i => norm_nonneg _) (fun i hi => by simp [hyC i hi])
        fun i _ => (mul_le_mul_of_nonneg_right hge (norm_nonneg _)).trans
          (Matrix.le_mulVec_norm hM hy i)
      exact funext fun i => norm_eq_zero.1 (congrFun h i)
  have hvB : ∀ a : C, (M.submatrix (Subtype.val : C → V) Subtype.val *ᵥ fun s : C => v s) a =
      ρ * v a := fun a => by
    have h := hblock (fun i => (v i : ℂ)) (fun c hc i hi h => by simp [hdn c hc i hi h]) a
    have e := congrFun hvm a
    have h' : (((M.submatrix (Subtype.val : C → V) Subtype.val *ᵥ fun s : C => v s) a : ℝ) : ℂ) =
        ((M *ᵥ v) a : ℝ) := by simpa [Matrix.mulVec, dotProduct] using h
    rw [Complex.ofReal_inj.1 h', e]; rfl
  have hxB : (M.submatrix (Subtype.val : C → V) Subtype.val).map Complex.ofReal *ᵥ
      (fun s : C => x s) = μ • fun s : C => x s := funext fun a => by
    rw [hblock x hdown a, hMx]; rfl
  have hxCne : (fun s : C => x s) ≠ 0 := fun h =>
    hx0 (finish x hMx fun i hi => congrFun h ⟨i, hi⟩)
  obtain ⟨hμρ, τ, hτx⟩ :=
    IsPrimitive.eigenvector_eq_smul hprim (fun s : C => hvC s s.2) hvB hxB hge hxCne
  have hxv : x = τ • fun i => (v i : ℂ) := by
    refine sub_eq_zero.1 (finish _ ?_ fun i hi => ?_)
    · have e : M.map Complex.ofReal *ᵥ (fun i => (v i : ℂ)) = μ • fun i => (v i : ℂ) := by
        funext i
        have e := congrArg Complex.ofReal (congrFun hvm i)
        rw [hμρ]
        simpa [Matrix.mulVec, dotProduct] using e
      rw [Matrix.mulVec_sub, hMx, Matrix.mulVec_smul, e, smul_sub, smul_comm]
    · have := hτx ⟨i, hi⟩
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
      exact this
  have hτ : τ = 0 := by
    have hv' : ∑ i, (u i : ℂ) * v i = 1 := by exact_mod_cast congrArg Complex.ofReal huv
    rw [hxv] at hux
    rw [← mul_one τ, ← hv', Finset.mul_sum, ← hux]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  exact hx0 (by rw [hxv, hτ, zero_smul])

end

end Matrix
