/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.Reachability
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.GDelta.MetrizableSpace
import PricedGrammars.Classical.Analysis.DepthTailLinearRecursion
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailDiagRecursion

/-!
# The diagonal limit of a doubly indexed critical recursion, split along a block

For a nonnegative matrix `M` and nonnegative `x n k` with `x n (k+1) = M x n k − e n k`,
`0 ≤ e ≤ c (Σ x)²` with `c ≥ 0`, a bound `(k+1) x n k ≤ P`, a fixed vector `τ = M τ`, and a set `T`
of rules with `ρ(M_TT) < 1`: if the diagonal `n x n n` and the shifted diagonals `n x n (n−1−i)`
converge to `τ` off `T`, then `n x n n → τ` everywhere.

## Main results

* `DepthTail.tendsto_diag_of_block` — the assembly.

## Modeling decisions

* The uniform bound `(k+1) x n k ≤ P` is a hypothesis.

## Scope

General mathematics on `V → ℝ`; no grammar appears.

## Tags

linear recursion, diagonal limit, block
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.DepthTail

open _root_.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **A forcing term of order `1 / (m + 1)`.** For a matrix `M` and constants `c`, `P` there is
`A ≥ 0` such that, whenever `(m + 1) x_S ≤ P` and `|y_S| ≤ x_S` at every `S` and
`|d| ≤ c (Σ x)²`, every coordinate of `M y`, less `d`, is at most `A / (m + 1)` in absolute
value. -/
private theorem exists_abs_mulVec_sub_le_div_add_one (M : Matrix V V ℝ) (c P : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (m : ℕ) (x y : V → ℝ) (d : ℝ) (R : V), (∀ S, |y S| ≤ x S) →
      |d| ≤ c * (∑ S, x S) ^ 2 → (∀ S, ((m : ℝ) + 1) * x S ≤ P) →
        |(M *ᵥ y) R - d| ≤ A / ((m : ℝ) + 1) := by
  set Mtot : ℝ := ∑ R, ∑ S, |M R S| with hMtot
  set Z : ℝ := (Fintype.card V : ℝ) * |P| with hZ
  refine ⟨Mtot * |P| + |c| * Z ^ 2, by positivity, fun m x y d R hy hd hP => ?_⟩
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hx0 : ∀ S, 0 ≤ x S := fun S => (abs_nonneg _).trans (hy S)
  have hxP : ∀ S, ((m : ℝ) + 1) * x S ≤ |P| := fun S => (hP S).trans (le_abs_self P)
  have hMy : ((m : ℝ) + 1) * |(M *ᵥ y) R| ≤ Mtot * |P| := by
    have h1 : |(M *ᵥ y) R| ≤ ∑ S, |M R S| * x S :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy S) (abs_nonneg _))
    have hrow : ∑ S, |M R S| ≤ Mtot :=
      Finset.single_le_sum (f := fun R => ∑ S, |M R S|)
        (fun R _ => Finset.sum_nonneg fun S _ => abs_nonneg _) (Finset.mem_univ R)
    calc ((m : ℝ) + 1) * |(M *ᵥ y) R| ≤ ((m : ℝ) + 1) * ∑ S, |M R S| * x S :=
          mul_le_mul_of_nonneg_left h1 hm.le
      _ = ∑ S, |M R S| * (((m : ℝ) + 1) * x S) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring
      _ ≤ ∑ S, |M R S| * |P| :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hxP S) (abs_nonneg _)
      _ = (∑ S, |M R S|) * |P| := by rw [Finset.sum_mul]
      _ ≤ Mtot * |P| := mul_le_mul_of_nonneg_right hrow (abs_nonneg P)
  have hd' : ((m : ℝ) + 1) * |d| ≤ |c| * Z ^ 2 := by
    have hs0 : 0 ≤ ∑ S, x S := Finset.sum_nonneg fun S _ => hx0 S
    have hsum : ((m : ℝ) + 1) * ∑ S, x S ≤ Z := by
      rw [Finset.mul_sum]
      calc ∑ S, ((m : ℝ) + 1) * x S ≤ ∑ S : V, |P| := Finset.sum_le_sum fun S _ => hxP S
        _ = Z := by simp [hZ]
    have h2 : ((m : ℝ) + 1) * (∑ S, x S) ^ 2 ≤ Z ^ 2 := by
      calc ((m : ℝ) + 1) * (∑ S, x S) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * (∑ S, x S) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ hm1 two_ne_zero) (sq_nonneg _)
        _ = (((m : ℝ) + 1) * ∑ S, x S) ^ 2 := by ring
        _ ≤ Z ^ 2 := pow_le_pow_left₀ (mul_nonneg hm.le hs0) hsum 2
    calc ((m : ℝ) + 1) * |d| ≤ ((m : ℝ) + 1) * (|c| * (∑ S, x S) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (hd.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _))) hm.le
      _ = |c| * (((m : ℝ) + 1) * (∑ S, x S) ^ 2) := by ring
      _ ≤ |c| * Z ^ 2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  rw [le_div_iff₀ hm]
  calc |(M *ᵥ y) R - d| * ((m : ℝ) + 1) ≤ (|(M *ᵥ y) R| + |d|) * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (abs_sub _ _) hm.le
    _ = ((m : ℝ) + 1) * |(M *ᵥ y) R| + ((m : ℝ) + 1) * |d| := by ring
    _ ≤ Mtot * |P| + |c| * Z ^ 2 := add_le_add hMy hd'

/-- **The diagonal limit split along a block.** Let `M` be nonnegative, `x n k ≥ 0` with
`x n (k+1) = M x n k − e n k`, `0 ≤ e n k ≤ c (Σ x n k)²` for a constant `c ≥ 0`, `(k+1) x n k ≤ P`
and `M τ = τ`. If `n x n n` and the shifted diagonals `n x n (n−1−i)` converge to `τ` off `T`, with
`ρ(M_TT) < 1`, `M_TT` the block of `M` on `T`, then `n x n n → τ`. -/
theorem tendsto_diag_of_block [Nonempty V] {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {T : Set V}
    (hρ : spectralRadius ℂ ((Matrix.blockOn M T).map Complex.ofReal) < 1)
    {x e : ℕ → ℕ → V → ℝ} (hx0 : ∀ n k S, 0 ≤ x n k S) (he0 : ∀ n k S, 0 ≤ e n k S)
    (hrec : ∀ n k, x n (k + 1) = M *ᵥ x n k - e n k) {c : ℝ} (hc0 : 0 ≤ c)
    (he1 : ∀ n k S, e n k S ≤ c * (∑ S', x n k S') ^ 2) {P : ℝ}
    (hP : ∀ (n k : ℕ) (S : V), ((k : ℝ) + 1) * x n k S ≤ P) {τ : V → ℝ} (hτ : M *ᵥ τ = τ)
    (hcl : ∀ (i : ℕ) (S : V), S ∉ T →
      Tendsto (fun n : ℕ => (n : ℝ) * x n (n - 1 - i) S) atTop (𝓝 (τ S)))
    (hcl0 : ∀ S, S ∉ T → Tendsto (fun n : ℕ => (n : ℝ) * x n n S) atTop (𝓝 (τ S))) :
    Tendsto (fun n : ℕ => (n : ℝ) • x n n) atTop (𝓝 τ) := by
  classical
  have hD : ∀ i j, 0 ≤ Matrix.blockOn M T i j := Matrix.blockOn_nonneg hM T
  obtain ⟨h, q, hh, hq0, hq1, hDh⟩ := exists_contraction hD hρ
  set D := Matrix.blockOn M T with hDdef
  set k : ℕ → ℕ → V → ℝ := fun n m S => if S ∈ T then 0 else x n m S with hk
  set w : ℕ → ℕ → V → ℝ := fun n m S => if S ∈ T then x n m S else 0 with hw
  set b : ℕ → ℕ → V → ℝ := fun n m R => if R ∈ T then (M *ᵥ k n m) R else 0 with hb
  set e' : ℕ → ℕ → V → ℝ := fun n m R => if R ∈ T then e n m R else 0 with he'
  set g : ℕ → ℕ → V → ℝ := fun n m R => b n m R - e' n m R with hg
  have he'0 : ∀ (n m : ℕ) (R : V), 0 ≤ e' n m R := fun n m R => by
    by_cases hR : R ∈ T <;> simp [he', hR, he0 n m R]
  have hrec' : ∀ (n m : ℕ), w n (m + 1) = D *ᵥ w n m + g n m := by
    intro n m
    funext R
    by_cases hR : R ∈ T
    · have hk' : Tᶜ.indicator (x n m) = k n m := funext fun S => by
        simp [hk, Set.indicator_apply]
      have hw' : T.indicator (x n m) = w n m := funext fun S => by simp [hw, Set.indicator_apply]
      have := congrFun (hrec n m) R
      rw [Pi.sub_apply, Matrix.mulVec_apply_eq_blockOn_mulVec_add M (x n m) hR, ← hDdef, hk',
        hw'] at this
      simp only [hg, hb, he', hR, if_true, Pi.add_apply]
      rw [show w n (m + 1) R = x n (m + 1) R by simp [hw, hR], this]; ring
    · simp [hw, hg, hb, he', hR, Matrix.mulVec, dotProduct, hDdef, Matrix.blockOn_of_notMem_left hR]
  -- bounds
  have hP0 : 0 ≤ P := by
    obtain ⟨S⟩ := ‹Nonempty V›
    have h1 := hP 0 0 S
    have h2 := hx0 0 0 S
    simp only [Nat.cast_zero, zero_add, one_mul] at h1
    linarith
  obtain ⟨A, hA0, hA⟩ := exists_abs_mulVec_sub_le_div_add_one M c P
  have hgA : ∀ (n m : ℕ) (R : V), |g n m R| ≤ A / ((m : ℝ) + 1) := by
    intro n m R
    by_cases hR : R ∈ T
    · simp only [hg, hb, he', hR, if_true]
      refine hA m (x n m) (k n m) _ R (fun S => ?_) ?_ (hP n m)
      · by_cases hS : S ∈ T
        · simp [hk, hS, hx0 n m S]
        · simp [hk, hS, abs_of_nonneg (hx0 n m S)]
      · rw [abs_of_nonneg (he0 n m R)]
        exact he1 n m R
    · simp only [hg, hb, he', hR, if_false, sub_zero, abs_zero]
      positivity
  have hw0 : ∀ n R, |w n 0 R| ≤ P := fun n R => by
    have := hP n 0 R
    have h0 := hx0 n 0 R
    simp only [Nat.cast_zero, zero_add, one_mul] at this
    by_cases hR : R ∈ T
    · simp only [hw, hR, if_true]; rw [abs_of_nonneg h0]; exact this
    · simp [hw, hR, hP0]
  -- the limit
  set β : V → ℝ := fun R => if R ∈ T then (M *ᵥ (fun S => if S ∈ T then 0 else τ S)) R else 0
    with hβ
  set L : V → ℝ := fun R => if R ∈ T then τ R else 0 with hL
  have hLeq : L = D *ᵥ L + β := by
    have hL' : T.indicator τ = L := funext fun S => by simp [hL, Set.indicator_apply]
    have hτ' : Tᶜ.indicator τ = fun S => if S ∈ T then 0 else τ S := funext fun S => by
      simp [Set.indicator_apply]
    have hβ' : T.indicator (M *ᵥ Tᶜ.indicator τ) = β := funext fun S => by
      simp [hβ, hτ', Set.indicator_apply]
    have := Matrix.blockOn_mulVec_add_eq_of_mulVec_eq hτ T
    rw [hL', hβ', ← hDdef] at this
    exact this.symm
  have hlim : ∀ i : ℕ, Tendsto (fun n : ℕ => (n : ℝ) • g n (n - 1 - i)) atTop (𝓝 β) := by
    intro i
    rw [tendsto_pi_nhds]
    intro R
    by_cases hR : R ∈ T
    · have hbl : Tendsto (fun n : ℕ => (n : ℝ) * b n (n - 1 - i) R) atTop (𝓝 (β R)) := by
        simp only [hb, hβ, hR, if_true, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine tendsto_finsetSum _ fun S _ => ?_
        by_cases hS : S ∈ T
        · simp [hk, hS]
        · have := (hcl i S hS).const_mul (M R S)
          simp only [hk, hS, if_false]
          exact this.congr fun n => by ring
      have hel : Tendsto (fun n : ℕ => (n : ℝ) * e' n (n - 1 - i) R) atTop (𝓝 0) := by
        refine tendsto_natCast_mul_zero_of_le_sq (e := fun n => e' n (n - 1 - i) R) (c := |c|)
          (y := fun n => ∑ S, x n (n - 1 - i) S) (S := (Fintype.card V : ℝ) * (P * (1 + i)))
          (Eventually.of_forall fun n => he'0 n (n - 1 - i) R)
          (Eventually.of_forall fun n => by
            simp only [he', hR, if_true, abs_of_nonneg hc0]; exact he1 _ _ R)
          (Eventually.of_forall fun n => Finset.sum_nonneg fun S _ => hx0 _ _ S) ?_
        filter_upwards [eventually_ge_atTop (i + 1)] with n hn
        have hcast : ((n - 1 - i : ℕ) : ℝ) + 1 + i = n := by
          have : (n - 1 - i) + 1 + i = n := by omega
          exact_mod_cast this
        have hnx : ∀ S, (n : ℝ) * x n (n - 1 - i) S ≤ P * (1 + i) := fun S => by
          have h1 := hP n (n - 1 - i) S
          have h2 := hx0 n (n - 1 - i) S
          have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          have hm : (0 : ℝ) ≤ ((n - 1 - i : ℕ) : ℝ) := Nat.cast_nonneg _
          rw [← hcast]
          calc (((n - 1 - i : ℕ) : ℝ) + 1 + i) * x n (n - 1 - i) S
              ≤ (((n - 1 - i : ℕ) : ℝ) + 1) * (1 + i) * x n (n - 1 - i) S := by
                refine mul_le_mul_of_nonneg_right ?_ h2
                linarith [mul_nonneg hm hi]
            _ = (1 + i) * ((((n - 1 - i : ℕ) : ℝ) + 1) * x n (n - 1 - i) S) := by ring
            _ ≤ (1 + i) * P := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = P * (1 + i) := by ring
        rw [Finset.mul_sum]
        calc ∑ S, (n : ℝ) * x n (n - 1 - i) S ≤ ∑ S : V, P * (1 + i) :=
              Finset.sum_le_sum fun S _ => hnx S
          _ = (Fintype.card V : ℝ) * (P * (1 + i)) := by simp
      have := hbl.sub hel
      simp only [sub_zero] at this
      refine this.congr fun n => ?_
      simp only [hg, Pi.smul_apply, smul_eq_mul]; ring
    · simp [hg, hb, he', hR, hβ]
  have hmain := tendsto_diag_recursion hD hh hDh hq0 hq1 hLeq hrec' hA0 hgA hw0 hlim
  rw [tendsto_pi_nhds]
  intro R
  by_cases hR : R ∈ T
  · have := (tendsto_pi_nhds.1 hmain) R
    simpa [hw, hL, hR] using this
  · simpa using hcl0 R hR

end PricedGrammars.DepthTail
