/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.CyclicClassPowerLimits
import PricedGrammars.Classical.PolynomialSystem.YaglomCore
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SubcriticalSurvival

/-!
# The second-order remainder of the complement map

This module proves estimates on the complement map `Φ(y) = 1 - 𝔉(1 - y)` beyond its linear part:
its second-order expansion along `σ V₁ + σ² V₂`, and, when the powers of the mean matrix decay
geometrically, the bound on the distance of the depth tail from its linear evolution. The latter
gives the depth tail of a subcritical system with an irreducible periodic mean matrix, along each
residue class.

## Main results

* `MonotonePolySystem.tendsto_one_sub_evalReal_sub_mulVec_div_sq` — the second-order expansion.
* `MonotonePolySystem.abs_one_sub_iterate_sub_pow_mulVec_le` — the depth tail follows the powers
  of the mean matrix up to a geometric error.
* `MonotonePolySystem.tendsto_one_sub_iterate_div_pow_residue` — `(1 - 𝔉^n(0)_R) / ρ ^ n`
  converges along each residue class, to a positive multiple of the right Perron vector.

## Modeling decisions

* The geometric decay of the powers is the bound `∑ S, (M ^ k) R S ≤ C₀ ρ ^ k` on their row sums.
* The residue classes are those of a cyclic class map of the mean matrix.

## Scope

* Finite probabilistic systems.
* The survival asymptotics are proved for an irreducible mean matrix with Perron root `ρ` below
  one.
-/

@[expose] public section

open Matrix Filter
open scoped Topology

/-- **Gluing two vectors along a fibre.** Let the normalised sum
`H Σ_{c S = i} u_S v_S` over the fibre of `c` over `i` be one, and let `y` have
`H Σ_{c S = r} u_S y_S = A`. Then the vector `x` equal to `y` on the fibre over `r` and to `A v`
off it has `H Σ_{c S = i} u_S x_S = A`. -/
private theorem mul_sum_fibre_ite_eq {ι κ : Type*} [Fintype ι] [DecidableEq κ] {c : ι → κ}
    {u v y : ι → ℝ} {r i : κ} {H A : ℝ}
    (huv : H * ∑ S, (if c S = i then u S * v S else 0) = 1)
    (hy : H * ∑ S, (if c S = r then u S * y S else 0) = A) :
    H * ∑ S, (if c S = i then u S * (if c S = r then y S else A * v S) else 0) = A := by
  by_cases hi : i = r
  · subst hi
    refine Eq.trans ?_ hy
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> rfl
  · calc _ = A * (H * ∑ S, (if c S = i then u S * v S else 0)) := by
          rw [mul_left_comm, Finset.mul_sum (a := A)]
          congr 1
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hS : c S = i
          · simp only [if_pos hS, if_neg (show c S ≠ r by rw [hS]; exact hi)]; ring
          · simp [hS]
      _ = A := by rw [huv, mul_one]

namespace MonotonePolySystem

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V}

/-- **The second-order expansion of the complement map.** For a probabilistic system and
`V₁, V₂ ≥ 0`, `(Φ(σ V₁ + σ² V₂) - σ M V₁) / σ²` tends to `M V₂ - ½ 𝔉″(𝟙)[V₁, V₁]` as `σ` falls to
zero. Here `Φ(y) = 𝟙 - 𝔉(𝟙 - y)` and `M` is the mean matrix of the system `𝔉`. -/
theorem tendsto_one_sub_evalReal_sub_mulVec_div_sq (hF : F.IsProbabilistic) {V₁ V₂ : V → ℝ}
    (h1 : ∀ S, 0 ≤ V₁ S) (h2 : ∀ S, 0 ≤ V₂ S)
    (R : V) : Tendsto (fun σ : ℝ => (1 - F.evalReal (1 - (σ • V₁ + σ ^ 2 • V₂)) R -
      σ * (F.meanMatrix *ᵥ V₁) R) / σ ^ 2) (𝓝[>] 0)
      (𝓝 ((F.meanMatrix *ᵥ V₂) R - F.hessianOne V₁ R / 2)) := by
  set K := ∑ k, F.coeff R k * (∑ S, (F.exponent R k S : ℝ)) ^ 3
  have hc : Continuous fun σ : ℝ => (F.meanMatrix *ᵥ V₂) R - F.hessianOne (V₁ + σ • V₂) R / 2 :=
    continuous_const.sub (((continuous_apply R).comp (F.continuous_hessianOne.comp
      (continuous_const.add (continuous_id.smul continuous_const)))).div_const 2)
  have hg : Tendsto (fun σ : ℝ => (F.meanMatrix *ᵥ V₂) R - F.hessianOne (V₁ + σ • V₂) R / 2)
      (𝓝[>] 0) (𝓝 ((F.meanMatrix *ᵥ V₂) R - F.hessianOne V₁ R / 2)) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have hY1 : ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ S, (σ • V₁ + σ ^ 2 • V₂) S ≤ 1 := by
    refine eventually_all.2 fun S => ?_
    have : Continuous fun σ : ℝ => (σ • V₁ + σ ^ 2 • V₂) S := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Pi.zero_apply] at h
    exact h.eventually (ge_mem_nhds one_pos)
  have hE : Tendsto (fun σ : ℝ => K * σ * (∑ S, (V₁ S + σ * V₂ S)) ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun σ : ℝ => K * σ * (∑ S, (V₁ S + σ * V₂ S)) ^ 3 := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hd : Tendsto (fun σ : ℝ => (1 - F.evalReal (1 - (σ • V₁ + σ ^ 2 • V₂)) R -
      σ * (F.meanMatrix *ᵥ V₁) R) / σ ^ 2 -
      ((F.meanMatrix *ᵥ V₂) R - F.hessianOne (V₁ + σ • V₂) R / 2)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hE
    filter_upwards [hY1, self_mem_nhdsWithin] with σ hσ1 hσ
    have hσ0 : (0 : ℝ) < σ := hσ
    have ht := F.abs_one_sub_evalReal_one_sub_sub_le hF (y := σ • V₁ + σ ^ 2 • V₂)
      (fun S => add_nonneg (mul_nonneg hσ0.le (h1 S)) (mul_nonneg (sq_nonneg _) (h2 S))) hσ1 R
    have e1 : σ • V₁ + σ ^ 2 • V₂ = σ • (V₁ + σ • V₂) := by
      rw [smul_add, smul_smul, sq]
    have e2 : F.hessianOne (σ • V₁ + σ ^ 2 • V₂) R = σ ^ 2 * F.hessianOne (V₁ + σ • V₂) R := by
      rw [e1, F.hessianOne_smul]; rfl
    have e3 : (F.meanMatrix *ᵥ (σ • V₁ + σ ^ 2 • V₂)) R =
        σ * (F.meanMatrix *ᵥ V₁) R + σ ^ 2 * (F.meanMatrix *ᵥ V₂) R := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl
    have e4 : ∑ S, (σ • V₁ + σ ^ 2 • V₂) S = σ * ∑ S, (V₁ S + σ * V₂ S) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e2, e3, e4] at ht
    rw [Real.norm_eq_abs, ← mul_le_mul_iff_left₀ (pow_pos hσ0 2),
      ← abs_of_pos (pow_pos hσ0 2), ← abs_mul, abs_of_pos (pow_pos hσ0 2)]
    refine (le_of_eq ?_).trans (ht.trans (le_of_eq ?_))
    · congr 1
      field_simp
      ring
    · ring
  simpa using hd.add hg

/-- `𝔉` at `R` is monotone in the variables `S` where the entry `(R, S)` of the mean matrix is
nonzero: `b ≥ 0` below `a` there gives `𝔉(b)_R ≤ 𝔉(a)_R`. -/
theorem evalReal_le_of_le_of_meanMatrix_ne_zero {R : V} {a b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (h : ∀ S, F.meanMatrix R S ≠ 0 → b S ≤ a S) : F.evalReal b R ≤ F.evalReal a R := by
  refine Finset.sum_le_sum fun k _ => ?_
  rcases (F.coeff_nonneg R k).eq_or_lt with h0 | hk
  · rw [← h0, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun S _ => pow_nonneg (hb S) _)
      fun S _ => ?_) hk.le
    by_cases he : F.exponent R k S = 0
    · rw [he, pow_zero, pow_zero]
    · refine pow_le_pow_left₀ (hb S) (h S (ne_of_gt ?_)) _
      have hm : F.meanMatrix R S = ∑ k, F.coeff R k * (F.exponent R k S : ℝ) := rfl
      rw [hm]
      exact Finset.sum_pos' (fun j _ => mul_nonneg (F.coeff_nonneg R j) (Nat.cast_nonneg _))
        ⟨k, Finset.mem_univ k, mul_pos hk (by exact_mod_cast Nat.pos_of_ne_zero he)⟩

open scoped Classical in
omit [Fintype V] in
/-- The depth tail at `n + 1` is one step of the complement map applied to the depth tail at
`n`. -/
theorem one_sub_iterate_succ [Fintype V] (F : MonotonePolySystem V) (n : ℕ) (R : V) :
    1 - F.evalReal^[n + 1] 0 R = 1 - F.evalReal (1 - fun S => 1 - F.evalReal^[n] 0 S) R := by
  rw [Function.iterate_succ_apply']
  congr 2
  funext S
  simp

end

section

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- For a probabilistic system with mean matrix `M`, if the row sums of `M ^ k` are at most
`C₀ ρ ^ k` with `0 < ρ < 1`, the depth tail at `n + k` differs from `M ^ k` applied to the depth
tail at `n` by at most `C ρ ^ n ρ ^ (n + k)`, with one constant `C ≥ 0` for all `n` and `k`. -/
theorem abs_one_sub_iterate_sub_pow_mulVec_le (hF : F.IsProbabilistic) {ρ C₀ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    (hC : ∀ k R, ∑ S, (F.meanMatrix ^ k) R S ≤ C₀ * ρ ^ k) :
    ∃ C, 0 ≤ C ∧ ∀ n k R, |(1 - F.evalReal^[n + k] 0) R -
      (F.meanMatrix ^ k *ᵥ (1 - F.evalReal^[n] 0)) R| ≤ C * ρ ^ n * ρ ^ (n + k) := by
  obtain ⟨K, hK0, hK⟩ := F.exists_mulVec_sub_one_sub_evalReal_one_sub_le hF
  set M := F.meanMatrix
  have hM : ∀ i j, 0 ≤ M i j := F.meanMatrix_nonneg
  have hMk : ∀ k i j, 0 ≤ (M ^ k) i j := fun k => Matrix.pow_apply_nonneg hM k
  set y : ℕ → V → ℝ := fun n => 1 - F.evalReal^[n] 0 with hy
  have hy1 : ∀ n S, y n S ≤ 1 := fun n S => sub_le_self _ (by
    induction n generalizing S with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact F.evalReal_nonneg ih S)
  have hy0 : ∀ n S, 0 ≤ y n S := fun n S => sub_nonneg.2
    (iterate_evalReal_le_one_of_le_one hF (fun _ => le_rfl) (fun _ => zero_le_one) n S)
  set E : ℕ → V → ℝ := fun n => M *ᵥ y n - y (n + 1) with hE
  have hE0 : ∀ n S, 0 ≤ E n S := fun n S =>
    sub_nonneg.2 (F.one_sub_iterate_evalReal_succ_le_mulVec hF n S)
  have hflow : ∀ n k, M ^ k *ᵥ y n - y (n + k) =
      ∑ i ∈ Finset.range k, M ^ (k - 1 - i) *ᵥ E (n + i) := fun n k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : ∑ i ∈ Finset.range k, M ^ (k + 1 - 1 - i) *ᵥ E (n + i) =
          M *ᵥ ∑ i ∈ Finset.range k, M ^ (k - 1 - i) *ᵥ E (n + i) := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Matrix.mulVec_mulVec, ← pow_succ']
        congr 2; have := Finset.mem_range.1 hi; omega
      have e2 : M *ᵥ (M ^ k *ᵥ y n - y (n + k)) = M ^ (k + 1) *ᵥ y n - M *ᵥ y (n + k) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_succ']
      rw [Finset.sum_range_succ, e, ← ih, e2, show k + 1 - 1 - k = 0 by omega, pow_zero,
        Matrix.one_mulVec]
      simp only [hE, ← add_assoc]
      abel
  have hylin : ∀ n S, y n S ≤ C₀ * ρ ^ n := fun n S => by
    have h := congrFun (hflow 0 n) S
    simp only [Pi.sub_apply, Finset.sum_apply, zero_add] at h
    have h2 : 0 ≤ ∑ i ∈ Finset.range n, (M ^ (n - 1 - i) *ᵥ E i) S := Finset.sum_nonneg
      fun i _ => Finset.sum_nonneg fun T _ => mul_nonneg (hMk _ _ _) (hE0 i T)
    have h3 : (M ^ n *ᵥ y 0) S = ∑ T, (M ^ n) S T := by simp [hy, Matrix.mulVec, dotProduct]
    linarith [hC n S]
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hEle : ∀ n S, E n S ≤ K * (N * C₀) ^ 2 * (ρ ^ n) ^ 2 := fun n S => by
    have h := hK (y n) (hy0 n) (hy1 n) S
    have e : 1 - F.evalReal (1 - y n) S = y (n + 1) S := by
      simp only [hy, sub_sub_cancel, Pi.sub_apply, Pi.one_apply, Function.iterate_succ_apply']
    rw [e] at h
    refine h.trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun S _ => hy0 n S)
      ((Finset.sum_le_sum fun S _ => hylin n S).trans_eq ?_) 2) hK0
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]; ring
  set D : ℝ := K * (N * C₀) ^ 2
  have hD : 0 ≤ D := by positivity
  rcases isEmpty_or_nonempty V with hV | ⟨⟨R₁⟩⟩
  · exact ⟨0, le_rfl, fun n k R => isEmptyElim R⟩
  have hC₀ : 0 ≤ C₀ := by simpa using (hC 0 R₁).trans' (Finset.sum_nonneg fun S _ => hMk 0 _ S)
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  refine ⟨C₀ * D / ρ / (1 - ρ), by positivity, fun n k R => ?_⟩
  have h := congrFun (hflow n k) R
  simp only [Pi.sub_apply, Finset.sum_apply] at h
  have hnn : 0 ≤ ∑ i ∈ Finset.range k, (M ^ (k - 1 - i) *ᵥ E (n + i)) R := Finset.sum_nonneg
    fun i _ => Finset.sum_nonneg fun T _ => mul_nonneg (hMk _ _ _) (hE0 _ T)
  rw [abs_sub_comm]
  change |(M ^ k *ᵥ y n) R - y (n + k) R| ≤ _
  rw [h, abs_of_nonneg hnn]
  have hterm : ∀ i ∈ Finset.range k, (M ^ (k - 1 - i) *ᵥ E (n + i)) R ≤
      C₀ * D / ρ * ρ ^ n * ρ ^ (n + k) * ρ ^ i := fun i hi => by
    have hik := Finset.mem_range.1 hi
    calc (M ^ (k - 1 - i) *ᵥ E (n + i)) R
        ≤ ∑ T, (M ^ (k - 1 - i)) R T * (D * (ρ ^ (n + i)) ^ 2) :=
          Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hEle _ T) (hMk _ _ _)
      _ ≤ C₀ * ρ ^ (k - 1 - i) * (D * (ρ ^ (n + i)) ^ 2) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hC _ _) (by positivity)
      _ = C₀ * D / ρ * ρ ^ n * ρ ^ (n + k) * ρ ^ i := by
          obtain ⟨m, rfl⟩ : ∃ m, k = i + 1 + m := ⟨k - i - 1, by omega⟩
          rw [show i + 1 + m - 1 - i = m by omega]
          field_simp
          ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hg : ∑ i ∈ Finset.range k, ρ ^ i ≤ (1 - ρ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hρ.le hρ1]
    exact (summable_geometric_of_lt_one hρ.le hρ1).sum_le_tsum _ fun i _ => by positivity
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by ring)

/-- **The class sums of the depth tail do not increase.** For an irreducible mean matrix with
cyclic class map `c`, `u ≥ 0` with `u M = ρ u` and `ρ > 0`, the sum of
`u_S (1 - 𝔉^n(0))_S / ρ ^ n` over the `S` with `c S + n = j` is nonincreasing in `n`. -/
private theorem antitone_sum_cyclicClass_one_sub_iterate (hF : F.IsProbabilistic)
    (hM : F.meanMatrix.IsIrreducible) {i₀ : V} {h : ℕ} {c : V → ZMod h}
    (hc : F.meanMatrix.IsCyclicClassMap i₀ h c) {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 ≤ u R)
    (hum : u ᵥ* F.meanMatrix = ρ • u) (hρ : 0 < ρ) (j : ZMod h) :
    Antitone fun n : ℕ =>
      ∑ S, (if c S + n = j then u S * ((1 - F.evalReal^[n] 0) S / ρ ^ n) else 0) := by
  set M := F.meanMatrix
  have hM0 : ∀ i j, 0 ≤ M i j := hM.nonneg
  set y : ℕ → V → ℝ := fun n => 1 - F.evalReal^[n] 0 with hy
  have hy0 : ∀ n S, 0 ≤ y n S := fun n S => sub_nonneg.2
    (iterate_evalReal_le_one_of_le_one hF (fun _ => le_rfl) (fun _ => zero_le_one) n S)
  refine antitone_nat_of_succ_le fun n => ?_
  calc ∑ S, (if c S + (n + 1 : ℕ) = j then u S * (y (n + 1) S / ρ ^ (n + 1)) else 0)
      ≤ ∑ S, ∑ T, (if c T + n = j then u S * M S T * (y n T / ρ ^ (n + 1)) else 0) := by
        refine Finset.sum_le_sum fun S _ => ?_
        split_ifs with hS
        · have h1 := F.one_sub_iterate_evalReal_succ_le_mulVec hF n S
          calc u S * (y (n + 1) S / ρ ^ (n + 1))
              ≤ u S * ((M *ᵥ y n) S / ρ ^ (n + 1)) := mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right h1 (pow_nonneg hρ.le _)) (hu S)
            _ = _ := by
                simp only [Matrix.mulVec, dotProduct, Finset.sum_div, Finset.mul_sum]
                refine Finset.sum_congr rfl fun T _ => ?_
                by_cases hT : c T = c S + 1
                · rw [if_pos (by rw [hT, ← hS]; push_cast; ring)]; ring
                · simp [hc.apply_eq_zero_of_ne hM hT]
        · exact Finset.sum_nonneg fun T _ => by
            split_ifs <;> [exact mul_nonneg (mul_nonneg (hu S) (hM0 S T))
              (div_nonneg (hy0 n T) (pow_nonneg hρ.le _)); rfl]
    _ = ∑ T, (if c T + n = j then u T * (y n T / ρ ^ n) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        split_ifs with hT
        · have e : ∑ S, u S * M S T = ρ * u T := congrFun hum T
          rw [← Finset.sum_mul, e, pow_succ]
          field_simp
        · simp

/-- **The depth tail at a periodic mean matrix, along the residue classes.** For a probabilistic
system `𝔉` with an irreducible mean matrix of period `h` with cyclic class map `c`, Perron vectors
`u`, `v > 0` with `u ⬝ v = 1` and root `ρ` in `(0, 1)`, there are positive `κ j` with
`(1 - 𝔉^n(0)_R) / ρ ^ n → κ j v R` along the `n` with `c R + n = j`. -/
theorem tendsto_one_sub_iterate_div_pow_residue (hF : F.IsProbabilistic)
    (hM : F.meanMatrix.IsIrreducible) {i₀ : V}
    {h : ℕ} (hper : F.meanMatrix.IsPeriod i₀ h) {c : V → ZMod h}
    (hc : F.meanMatrix.IsCyclicClassMap i₀ h c) {u v : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R)
    (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = ρ • u) (hvm : F.meanMatrix *ᵥ v = ρ • v)
    (huv : u ⬝ᵥ v = 1) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ κ : ZMod h → ℝ, (∀ j, 0 < κ j) ∧ ∀ R j,
      Tendsto (fun n : ℕ => (1 - F.evalReal^[n] 0) R / ρ ^ n) (atTop ⊓ 𝓟 {n : ℕ | c R + n = j})
        (𝓝 (κ j * v R)) := by
  have : NeZero h := ⟨hper.pos.ne'⟩
  have hh : (0 : ℝ) < h := Nat.cast_pos.2 hper.pos
  set M := F.meanMatrix
  have hM0 : ∀ i j, 0 ≤ M i j := hM.nonneg
  set y : ℕ → V → ℝ := fun n => 1 - F.evalReal^[n] 0 with hy
  have hy0 : ∀ n S, 0 ≤ y n S := fun n S => sub_nonneg.2
    (iterate_evalReal_le_one_of_le_one hF (fun _ => le_rfl) (fun _ => zero_le_one) n S)
  set a : ZMod h → ℕ → ℝ := fun j n =>
    h * ∑ S, (if c S + n = j then u S * (y n S / ρ ^ n) else 0) with ha
  have ha0 : ∀ j n, 0 ≤ a j n := fun j n => mul_nonneg hh.le (Finset.sum_nonneg fun S _ => by
    split_ifs <;> [exact mul_nonneg (hu S).le (div_nonneg (hy0 n S) (pow_nonneg hρ.le _)); rfl])
  have hanti : ∀ j, Antitone (a j) := fun j m n hmn => mul_le_mul_of_nonneg_left
    (antitone_sum_cyclicClass_one_sub_iterate hF hM hc (fun R => (hu R).le) hum hρ j hmn) hh.le
  set κ : ZMod h → ℝ := fun j => ⨅ n, a j n
  have hbdd : ∀ j, BddBelow (Set.range (a j)) := fun j => ⟨0, by rintro _ ⟨n, rfl⟩; exact ha0 j n⟩
  have hlim : ∀ j, Tendsto (a j) atTop (𝓝 (κ j)) := fun j =>
    tendsto_atTop_ciInf (hanti j) (hbdd j)
  refine ⟨κ, fun j => ?_, fun R j => ?_⟩
  · -- the lower bound of the irreducible law
    have hδ : ∀ S, ∃ δ > 0, ∀ᶠ n in atTop, δ * v S ≤ y n S / ρ ^ n := fun S => by
      obtain ⟨b, hb, hbn⟩ := (F.isTheta_one_sub_iterate_evalReal_apply
          hF hM hu hum hρ hρ1 S).2.exists_pos
      refine ⟨(b * v S)⁻¹, inv_pos.2 (mul_pos hb (hv S)), ?_⟩
      filter_upwards [hbn.bound] with n hn
      rw [Real.norm_of_nonneg (pow_nonneg hρ.le _), Real.norm_of_nonneg (hy0 n S)] at hn
      rw [le_div_iff₀ (pow_pos hρ n), mul_inv, inv_mul_cancel_right₀ (hv S).ne',
        inv_mul_le_iff₀ hb]
      exact hn
    choose δ hδ0 hδn using hδ
    have : Nonempty V := ⟨i₀⟩
    set δ' := Finset.univ.inf' Finset.univ_nonempty δ
    have hδ' : 0 < δ' := (Finset.lt_inf'_iff _).2 fun S _ => hδ0 S
    refine hδ'.trans_le (ge_of_tendsto (hlim j) ?_)
    filter_upwards [eventually_all.2 hδn] with n hn
    have e := IsIrreducible.period_mul_sum_cyclicClass_eq_one hM hc hρ hum hvm huv (j - n)
    calc δ' = δ' * (h * ∑ S, (if c S = j - n then u S * v S else 0)) := by rw [e, mul_one]
      _ = h * ∑ S, (if c S = j - n then u S * (δ' * v S) else 0) := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      _ ≤ a j n := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => ?_) hh.le
          by_cases hS : c S = j - n
          · rw [if_pos hS, if_pos (by rw [hS]; ring)]
            exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
              (Finset.inf'_le _ (Finset.mem_univ S)) (hv S).le).trans (hn S)) (hu S).le
          · rw [if_neg hS, if_neg fun h => hS (eq_sub_of_add_eq h)]
  · obtain ⟨C₀, hC⟩ := Matrix.exists_sum_pow_apply_le_of_mulVec_eq hM0 hv hvm
    obtain ⟨C, hC0, happ⟩ := abs_one_sub_iterate_sub_pow_mulVec_le hF hρ hρ1 hC
    set r : ℕ := (j - c R).val with hr
    have hres : ∀ n : ℕ, c R + n = j ↔ n % h = r % h := fun n => by
      rw [← ZMod.natCast_eq_natCast_iff', hr, ZMod.natCast_zmod_val, eq_sub_iff_add_eq, add_comm]
    have : (atTop ⊓ 𝓟 {n : ℕ | c R + n = j}).NeBot := by
      rw [← frequently_mem_iff_neBot, frequently_atTop]
      exact fun b => ⟨r + h * b, (Nat.le_mul_of_pos_left b hper.pos).trans (Nat.le_add_left _ _),
        (hres _).2 (Nat.add_mul_mod_self_left _ _ _)⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : Tendsto (fun n : ℕ => C * ρ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1).const_mul C
    have h2 : Tendsto (fun n => a j n * v R) atTop (𝓝 (κ j * v R)) := (hlim j).mul_const _
    obtain ⟨n, ⟨hn1, hn2⟩, hnj⟩ := ((((h1.eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).and
      (h2.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 3)))).filter_mono
      (inf_le_left (b := 𝓟 {n : ℕ | c R + n = j}))).and
      (mem_inf_of_right (mem_principal_self _))).exists
    have hnj' : c R + n = j := hnj
    set x : V → ℝ := fun S => if c S = c R then y n S / ρ ^ n else a j n * v S with hx
    have hyA : (h : ℝ) * ∑ S, (if c S = c R then u S * (y n S / ρ ^ n) else 0) = a j n := by
      simp only [ha]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : c S = c R
      · rw [if_pos hS, if_pos (by rw [hS]; exact hnj')]
      · rw [if_neg hS, if_neg fun h => hS (add_right_cancel (h.trans hnj'.symm))]
    have hxc : ∀ i, (h : ℝ) * ∑ S, (if c S = i then u S * x S else 0) = a j n := fun i =>
      mul_sum_fibre_ite_eq
        (IsIrreducible.period_mul_sum_cyclicClass_eq_one hM hc hρ hum hvm huv i) hyA
    have h3 := IsIrreducible.tendsto_pow_period_mul_apply hM hper hc hu hv hρ hum hvm huv hxc R
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 h3 (ε / 3) (by positivity)
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop (n + h * K)] with N hN hNj
    obtain ⟨k, rfl⟩ : ∃ k, N = n + k := ⟨N - n, by omega⟩
    obtain ⟨m, rfl⟩ : h ∣ k := by
      have e := (hres _).1 hNj
      rw [← (hres _).1 hnj'] at e
      exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' n (by simpa [Nat.ModEq] using e))
    have hk := hK m (Nat.le_of_mul_le_mul_left (by omega) hper.pos)
    have e : (ρ ^ (h * m))⁻¹ * (M ^ (h * m) *ᵥ x) R = (M ^ (h * m) *ᵥ y n) R / ρ ^ (n + h * m) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : c S = c R
      · simp only [hx, if_pos hS, pow_add]; field_simp
      · rw [hc.pow_apply_eq_zero_of_ne hM (dvd_mul_right _ _) (Ne.symm hS)]; simp
    rw [e] at hk
    have ha' := happ n (h * m) R
    have hp := pow_pos hρ (n + h * m)
    rw [← div_le_iff₀ hp] at ha'
    nth_rewrite 1 [← abs_of_pos hp] at ha'
    rw [← abs_div, sub_div] at ha'
    rw [Real.dist_eq] at hk hn2 ⊢
    rw [abs_lt] at hk hn2 ⊢
    rw [abs_le] at ha'
    change _ < y (n + h * m) R / ρ ^ (n + h * m) - _ ∧ y (n + h * m) R / ρ ^ (n + h * m) - _ < _
    change _ ≤ y (n + h * m) R / ρ ^ (n + h * m) - (M ^ (h * m) *ᵥ y n) R / ρ ^ (n + h * m) ∧
      y (n + h * m) R / ρ ^ (n + h * m) - (M ^ (h * m) *ᵥ y n) R / ρ ^ (n + h * m) ≤ _ at ha'
    constructor <;> linarith

end

end MonotonePolySystem
