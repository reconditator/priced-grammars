/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.ResolventSquareRoot
public import PricedGrammars.DerivationLaw.Census.BranchingPressureGap
public import PricedGrammars.Pricing.SizeTiltLimitMiddle
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.Classical.Analysis.ProductFirstOrder
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.DerivationLaw.Census.CriticalSizeWall
import PricedGrammars.DerivationLaw.Collision.PoweredDivergenceRoot
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.Diversity.DiversityUnitReading
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.SizeTiltLimitCritical
import PricedGrammars.Pricing.WallDirectionLimits
import PricedGrammars.Skeleton.ChargedDerivation

/-!
# The square-root amplitude of the size transform on a critical component

On a critical component `C` of a critical proper strictly positive law `Q` on a productive skeleton,
with left and right Perron vectors `ℓ, v`, the deficit `δ_x = 1 − Z_x` of the size transform on `C`
solves `δ − Mδ = (1 − x)·d_x − ½F''[δ,δ] + e_x` with `e_x` of third order; the square-root law
`Matrix.tendsto_inv_smul_of_quadratic` then gives `(1 − Z_x(T))/√(1 − x) → a·v(T)`, when no critical
component reaches another, for `a > 0` with `a²⟨ℓ,F''[v,v]⟩ = 2⟨ℓ,d¹⟩`.

## Main results

* `abs_prod_one_sub_pow_sub_le` — the second-order expansion of `Π (1 − δ_i)^{c_i}` with a cubic
  remainder.
* `quadForm_apply_of_eq_half_sum` — the quadratic form of a matrix family whose coefficients are
  half a weighted sum of coefficients.
* `abs_term_le` — the scalar bound on one production's error term.
* `Skeleton.toReal_sizeTransform_node_of_le_one` — the real root split of the size transform.
* `Skeleton.tendsto_one_sub_sizeTransform_div_of_not_reachesCritical` — the derivative of the size
  transform at one, `(1 − Z_x(T))/(1 − x) → E_Q|τ|`, at a rule reaching no critical component.
* `Skeleton.tendsto_one_sub_sizeTransform_div_sqrt_of_isCriticalComponent` — the amplitude: when
  no critical component reaches another, `(1 − Z_x(T))/√(1 − x) → a·v(T)` for `a > 0` with
  `a²⟨ℓ,F''[v,v]⟩ = 2⟨ℓ,d¹⟩`.

## Modeling decisions

* The deficit is read on the whole rule type, cut to zero off `C`; the block of `C` is
  `Matrix.blockOn`.

## Scope

The derivative is proved at a rule reaching no critical component, and the amplitude on a critical
component when no critical component reaches another; the other rules are not treated here.
-/

@[expose] public section

open Filter Topology
open scoped Matrix ENNReal

namespace PricedGrammars

/-- One factor of the cubic remainder bound: if `0 ≤ N, 0 ≤ L ≤ N·m, 0 ≤ S ≤ N·m²` and
`|P − 1 + L − (L² − S)/2| ≤ N³·m³` with `0 ≤ a ≤ m ≤ 1`, the same bounds hold with
`(P·(1 − a), L + a, S + a², N + 1)` in place of `(P, L, S, N)`. -/
theorem prodRemainder_step {P L S N m a : ℝ} (hm : m ≤ 1)
    (h : 0 ≤ N ∧ 0 ≤ L ∧ L ≤ N * m ∧ 0 ≤ S ∧ S ≤ N * m ^ 2 ∧
      |P - 1 + L - (L ^ 2 - S) / 2| ≤ N ^ 3 * m ^ 3) (ha0 : 0 ≤ a) (ham : a ≤ m) :
    0 ≤ N + 1 ∧ 0 ≤ L + a ∧ L + a ≤ (N + 1) * m ∧ 0 ≤ S + a ^ 2 ∧
      S + a ^ 2 ≤ (N + 1) * m ^ 2 ∧
      |P * (1 - a) - 1 + (L + a) - ((L + a) ^ 2 - (S + a ^ 2)) / 2| ≤ (N + 1) ^ 3 * m ^ 3 := by
  obtain ⟨hN, hL0, hLN, hS0, hSN, hR⟩ := h
  have hm0 : 0 ≤ m := ha0.trans ham
  have ha2 : a ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ ha0 ham 2
  refine ⟨by linarith, by linarith, by linarith, by positivity, by linarith, ?_⟩
  have hid : P * (1 - a) - 1 + (L + a) - ((L + a) ^ 2 - (S + a ^ 2)) / 2 =
      (1 - a) * (P - 1 + L - (L ^ 2 - S) / 2) - a * ((L ^ 2 - S) / 2) := by ring
  have hL2 : L ^ 2 ≤ (N * m) ^ 2 := pow_le_pow_left₀ hL0 hLN 2
  have he : |(L ^ 2 - S) / 2| ≤ (N ^ 2 + N) * m ^ 2 / 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have ha1 : a ≤ 1 := ham.trans hm
  rw [hid]
  calc |(1 - a) * (P - 1 + L - (L ^ 2 - S) / 2) - a * ((L ^ 2 - S) / 2)|
      ≤ |(1 - a) * (P - 1 + L - (L ^ 2 - S) / 2)| + |a * ((L ^ 2 - S) / 2)| := abs_sub _ _
    _ = (1 - a) * |P - 1 + L - (L ^ 2 - S) / 2| + a * |(L ^ 2 - S) / 2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - a), abs_of_nonneg ha0]
    _ ≤ 1 * (N ^ 3 * m ^ 3) + m * ((N ^ 2 + N) * m ^ 2 / 2) := by
        gcongr
        linarith
    _ ≤ (N + 1) ^ 3 * m ^ 3 := by
        have hm3 : 0 ≤ m ^ 3 := by positivity
        nlinarith [mul_nonneg hN hm3, mul_nonneg (mul_nonneg hN hN) hm3]

/-- The cubic remainder bound, iterated over a power: if `0 ≤ N, 0 ≤ L ≤ N·m, 0 ≤ S ≤ N·m²` and
`|P − 1 + L − (L² − S)/2| ≤ N³·m³` with `0 ≤ a ≤ m ≤ 1`, the same bounds hold with
`(P·(1 − a)^k, L + k·a, S + k·a², N + k)` in place of `(P, L, S, N)`. -/
theorem prodRemainder_pow {P L S N m a : ℝ} (hm : m ≤ 1)
    (h : 0 ≤ N ∧ 0 ≤ L ∧ L ≤ N * m ∧ 0 ≤ S ∧ S ≤ N * m ^ 2 ∧
      |P - 1 + L - (L ^ 2 - S) / 2| ≤ N ^ 3 * m ^ 3) (ha0 : 0 ≤ a) (ham : a ≤ m) (k : ℕ) :
    0 ≤ N + k ∧ 0 ≤ L + k * a ∧ L + k * a ≤ (N + k) * m ∧ 0 ≤ S + k * a ^ 2 ∧
      S + k * a ^ 2 ≤ (N + k) * m ^ 2 ∧
      |P * (1 - a) ^ k - 1 + (L + k * a) - ((L + k * a) ^ 2 - (S + k * a ^ 2)) / 2| ≤
        (N + k) ^ 3 * m ^ 3 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := prodRemainder_step hm ih ha0 ham
    have h1 : N + ((k : ℝ) + 1) = N + k + 1 := by ring
    have h2 : L + ((k : ℝ) + 1) * a = L + k * a + a := by ring
    have h3 : S + ((k : ℝ) + 1) * a ^ 2 = S + k * a ^ 2 + a ^ 2 := by ring
    push_cast
    rw [h1, h2, h3, pow_succ (1 - a) k, ← mul_assoc]
    exact this

/-- **The second-order expansion of a product of powers with a cubic remainder.** If
`0 ≤ δ_i ≤ m ≤ 1` on `F`, then with `L = Σ c_i δ_i`, `S = Σ c_i δ_i²` and `N = Σ c_i`,
`|Π (1 − δ_i)^{c_i} − 1 + L − (L² − S)/2| ≤ N³·m³`, and `0 ≤ L ≤ N·m`, `0 ≤ S ≤ N·m²`. -/
theorem abs_prod_one_sub_pow_sub_le {ι : Type*} (F : Finset ι) (c : ι → ℕ) {δ : ι → ℝ}
    {m : ℝ} (hm : m ≤ 1) (hδ0 : ∀ i ∈ F, 0 ≤ δ i) (hδm : ∀ i ∈ F, δ i ≤ m) :
    0 ≤ (∑ i ∈ F, (c i : ℝ)) ∧ 0 ≤ ∑ i ∈ F, (c i : ℝ) * δ i ∧
      ∑ i ∈ F, (c i : ℝ) * δ i ≤ (∑ i ∈ F, (c i : ℝ)) * m ∧
      0 ≤ ∑ i ∈ F, (c i : ℝ) * δ i ^ 2 ∧
      ∑ i ∈ F, (c i : ℝ) * δ i ^ 2 ≤ (∑ i ∈ F, (c i : ℝ)) * m ^ 2 ∧
      |∏ i ∈ F, (1 - δ i) ^ c i - 1 + ∑ i ∈ F, (c i : ℝ) * δ i -
          ((∑ i ∈ F, (c i : ℝ) * δ i) ^ 2 - ∑ i ∈ F, (c i : ℝ) * δ i ^ 2) / 2| ≤
        (∑ i ∈ F, (c i : ℝ)) ^ 3 * m ^ 3 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert j F hj ih =>
    have h := prodRemainder_pow hm
      (ih (fun i hi => hδ0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hδm i (Finset.mem_insert_of_mem hi)))
      (hδ0 j (Finset.mem_insert_self j F)) (hδm j (Finset.mem_insert_self j F)) (c j)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    have h1 : (c j : ℝ) + ∑ i ∈ F, (c i : ℝ) = ∑ i ∈ F, (c i : ℝ) + c j := by ring
    have h2 : (c j : ℝ) * δ j + ∑ i ∈ F, (c i : ℝ) * δ i = ∑ i ∈ F, (c i : ℝ) * δ i + c j * δ j :=
      by ring
    have h3 : (c j : ℝ) * δ j ^ 2 + ∑ i ∈ F, (c i : ℝ) * δ i ^ 2 =
        ∑ i ∈ F, (c i : ℝ) * δ i ^ 2 + c j * δ j ^ 2 := by ring
    rw [h1, h2, h3, mul_comm ((1 - δ j) ^ c j)]
    exact h

/-- The quadratic part of the expansion:
`Σ_S Σ_T c_S (c_T − [S = T]) δ_S δ_T = (Σ_S c_S δ_S)² − Σ_S c_S δ_S²`. -/
theorem sum_sum_mul_sub_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (c δ : ι → ℝ) :
    ∑ S, ∑ T, c S * (c T - if S = T then 1 else 0) * δ S * δ T =
      (∑ S, c S * δ S) ^ 2 - ∑ S, c S * δ S ^ 2 := by
  have h : ∀ S T, c S * (c T - if S = T then 1 else 0) * δ S * δ T =
      c S * δ S * (c T * δ T) - if S = T then c S * δ S * δ T else 0 := by
    intro S T; split_ifs <;> ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [sq, Finset.sum_mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun S _ => by ring

/-- A production-weighted sum split into its pieces. -/
theorem sum_mul_combo {ι : Type*} (s : Finset ι) (q b A L K : ι → ℝ) (x : ℝ) :
    ∑ i ∈ s, q i * (x * b i * (1 - A i) - L i + 1 / 2 * K i) =
      x * ∑ i ∈ s, q i * b i - x * ∑ i ∈ s, q i * (A i * b i) - ∑ i ∈ s, q i * L i +
        1 / 2 * ∑ i ∈ s, q i * K i := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The scalar bound on one production's error term:
`|x·b·(1 − A) − L + (L² − S)/2| ≤ ε·(1 − x + m²)`. Here `0 < x < 1`, `0 ≤ b ≤ 1`,
`1 − b ≤ (g + 1)·(1 − x)`, `0 ≤ g`, `0 ≤ N`, `0 ≤ m ≤ 1`, `0 ≤ L ≤ N·m`, `0 ≤ S ≤ N·m²`,
`|A − 1 + L − (L² − S)/2| ≤ N³·m³` and `(N³ + (g + 2)·(2N + N²))·m ≤ ε`. -/
theorem abs_term_le {x b A L S N m g ε : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hB0 : 0 ≤ b)
    (hB1 : b ≤ 1) (hBg : 1 - b ≤ (g + 1) * (1 - x)) (hg : 0 ≤ g) (hN0 : 0 ≤ N) (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1) (hL0 : 0 ≤ L) (hLN : L ≤ N * m) (hS0 : 0 ≤ S) (hSN : S ≤ N * m ^ 2)
    (hRc : |A - 1 + L - (L ^ 2 - S) / 2| ≤ N ^ 3 * m ^ 3)
    (hsm : (N ^ 3 + (g + 2) * (2 * N + N ^ 2)) * m ≤ ε) :
    |x * b * (1 - A) - L + 1 / 2 * (L ^ 2 - S)| ≤ ε * (1 - x + m ^ 2) := by
  set K := N ^ 3 + (g + 2) * (2 * N + N ^ 2) with hK
  have hid : x * b * (1 - A) - L + 1 / 2 * (L ^ 2 - S) =
      -(x * b) * (A - 1 + L - (L ^ 2 - S) / 2) + (x * b - 1) * (L - (L ^ 2 - S) / 2) := by
    ring
  rw [hid]
  have hxb0 : 0 ≤ x * b := mul_nonneg hx0.le hB0
  have hxb1 : x * b ≤ 1 := by nlinarith
  have h1xb : 1 - x * b ≤ (g + 2) * (1 - x) := by nlinarith
  have hL2 : L ^ 2 ≤ (N * m) ^ 2 := pow_le_pow_left₀ hL0 hLN 2
  have hmm : m ^ 2 ≤ m := by nlinarith
  have hLq : |L - (L ^ 2 - S) / 2| ≤ (2 * N + N ^ 2) * m := by
    have h1 : N * m ^ 2 ≤ N * m := mul_le_mul_of_nonneg_left hmm hN0
    have h2 : (N * m) ^ 2 ≤ N ^ 2 * m := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hmm (sq_nonneg N)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg N]
  calc |-(x * b) * (A - 1 + L - (L ^ 2 - S) / 2) + (x * b - 1) * (L - (L ^ 2 - S) / 2)|
      ≤ |-(x * b)| * |A - 1 + L - (L ^ 2 - S) / 2| + |x * b - 1| * |L - (L ^ 2 - S) / 2| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * (N ^ 3 * m ^ 3) + ((g + 2) * (1 - x)) * ((2 * N + N ^ 2) * m) := by
        rw [abs_neg, abs_of_nonneg hxb0, abs_of_nonpos (show x * b - 1 ≤ 0 by linarith)]
        gcongr
        linarith
    _ = (g + 2) * (2 * N + N ^ 2) * m * (1 - x) + N ^ 3 * m * m ^ 2 := by ring
    _ ≤ K * m * (1 - x + m ^ 2) := by
        have h3 : 0 ≤ (g + 2) * (2 * N + N ^ 2) * m * m ^ 2 := by positivity
        have h4 : 0 ≤ N ^ 3 * m * (1 - x) := by
          have : 0 ≤ 1 - x := by linarith
          positivity
        have h5 : K * m * (1 - x + m ^ 2) - ((g + 2) * (2 * N + N ^ 2) * m * (1 - x) +
            N ^ 3 * m * m ^ 2) = N ^ 3 * m * (1 - x) + (g + 2) * (2 * N + N ^ 2) * m * m ^ 2 := by
          rw [hK]; ring
        linarith
    _ ≤ ε * (1 - x + m ^ 2) := by
        have : 0 ≤ 1 - x + m ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hsm this

/-- **The quadratic form of half a weighted sum of coefficients.** If
`H R S U = ½·∑_p q_p·F_p(S,U)` at every `S, U`, then the quadratic form of `H` at `x` has at `R` the
value `½·∑_p q_p·∑_S ∑_U F_p(S,U)·x_S·x_U`. -/
theorem quadForm_apply_of_eq_half_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H : ι → ι → ι → ℝ) (R : ι) (q : κ → ℝ) (F : κ → ι → ι → ℝ)
    (hH : ∀ S U, H R S U = 1 / 2 * ∑ p, q p * F p S U) (x : ι → ℝ) :
    Matrix.quadForm H x R = 1 / 2 * ∑ p, q p * ∑ S, ∑ U, F p S U * x S * x U := by
  simp only [Matrix.quadForm, hH]
  calc ∑ S, ∑ U, 1 / 2 * (∑ p, q p * F p S U) * x S * x U
      = ∑ S, ∑ U, ∑ p, 1 / 2 * (q p * (F p S U * x S * x U)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun U _ =>
          Finset.sum_congr rfl fun p _ => by ring
    _ = ∑ p, ∑ S, ∑ U, 1 / 2 * (q p * (F p S U * x S * x U)) :=
        (Finset.sum_congr rfl fun S _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A proper subcritical law with the same size transform at `T`.** On a productive skeleton,
at a proper strictly positive law `Q` whose mean matrix has spectral radius one and a rule `T`
reaching no critical component, there is a proper, strictly positive, subcritical law `P` with the
same size transform and the same expected size at `T` as `Q`. -/
theorem exists_spliced_isSubcriticalLaw (hprod : G.Productive)
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius = 1) {T : V} (hT : ¬ G.ReachesCritical Q T) :
    ∃ P : G.ProdFun, G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P ∧
      (∀ x : ℝ, BranchingGap.sizeTransform G Q x T = BranchingGap.sizeTransform G P x T) ∧
      G.expectedCharge G.unitCharge Q T = G.expectedCharge G.unitCharge P T := by
  classical
  have hV : Nonempty V := ⟨T⟩
  set D := Condensation.downClosure G T with hDdef
  have hTD : T ∈ D := (Condensation.mem_downClosure G T T).2 (Or.inl rfl)
  have hrad : ∀ S ∈ D, (G.meanMatrix Q).componentRadius (Condensation.component G S) < 1 := by
    intro S hS
    rcases componentRadius_lt_one_or_isCriticalComponent (fun R p => (hQ R p).le) hcrit.le S with
      h | h
    · exact h
    · exfalso
      refine hT ⟨_, h, S, (Condensation.mem_component_iff _ _ _).2 (Or.inl rfl), ?_⟩
      rcases (Condensation.mem_downClosure G T S).1 hS with rfl | hr
      · exact Relation.ReflTransGen.refl
      · exact Relation.reflTransGen_iff_eq_or_transGen.2 (Or.inr hr)
  obtain ⟨hWp, hW, hWs⟩ := sizeTiltRows_safe_of_realRadius_le_one hprod hQp hQ hcrit.le
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  set W := G.sizeTiltRows Q (1 / 2) with hWdef
  set f : G.ProdFun → G.ProdFun := fun X T q => if T ∈ D then X T q else W T q with hfdef
  have hfp : G.IsProperLaw (f Q) :=
    ⟨fun R q => by
      by_cases hR : R ∈ D
      · simp only [hfdef, if_pos hR]; exact hQp.1 R q
      · simp only [hfdef, if_neg hR]; exact hWp.1 R q,
     fun R => by
      by_cases hR : R ∈ D
      · simp only [hfdef, if_pos hR]; exact hQp.2 R
      · simp only [hfdef, if_neg hR]; exact hWp.2 R⟩
  have hfQ : G.IsPositiveLaw (f Q) := fun T q => by
    by_cases hT : T ∈ D
    · simp only [hfdef, if_pos hT]; exact hQ T q
    · simp only [hfdef, if_neg hT]; exact hW T q
  have hMrow : ∀ T ∈ D, ∀ S, G.meanMatrix (f Q) T S = G.meanMatrix Q T S := fun T hT S => by
    simp only [meanMatrix_apply, hfdef, if_pos hT]
  have hMrowW : ∀ T ∉ D, ∀ S, G.meanMatrix (f Q) T S = G.meanMatrix W T S := fun T hT S => by
    simp only [meanMatrix_apply, hfdef, if_neg hT]
  have hblock : ∀ A : Finset V, A ⊆ D →
      (G.meanMatrix (f Q)).blockOn (A : Set V) = (G.meanMatrix Q).blockOn (A : Set V) := by
    intro A hA
    ext i j
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · rw [Matrix.blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj),
          Matrix.blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj), hMrow i (hA hi)]
      · rw [Matrix.blockOn_of_notMem_right (fun h' => hj (Finset.mem_coe.1 h')),
          Matrix.blockOn_of_notMem_right (fun h' => hj (Finset.mem_coe.1 h'))]
    · rw [Matrix.blockOn_of_notMem_left (fun h' => hi (Finset.mem_coe.1 h')),
        Matrix.blockOn_of_notMem_left (fun h' => hi (Finset.mem_coe.1 h'))]
  have hnn : ∀ i j, 0 ≤ G.meanMatrix (f Q) i j := G.meanMatrix_nonneg fun T q => (hfQ T q).le
  have hDrad : (G.meanMatrix (f Q)).componentRadius D < 1 := by
    have h := PoweredDivergence.componentRadius_downClosure_lt_one (β := 1) (s := T) hfQ
      (fun C hC ⟨T', hTC, hTD'⟩ => by
        rw [poweredMatrix_one]
        have hCD : C ⊆ D := fun S hS => mem_downClosure_of_mem_cycComponents hC hTC hTD' hS
        rw [Matrix.componentRadius_eq, hblock C hCD, ← Matrix.componentRadius_eq,
          ← CensusShape.component_eq_of_mem_cycComponents hC hTC]
        exact hrad T' hTD')
    rwa [poweredMatrix_one] at h
  have hfwd : (G.meanMatrix (f Q)).ForwardClosed (D : Set V) := by
    intro i hi j hij
    rw [meanMatrix_apply] at hij
    obtain ⟨q, hq⟩ : ∃ q : G.Production i, G.mult i q j ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hij
    exact PoweredDivergence.mem_downClosure_of_mult (Finset.mem_coe.1 hi) hq
  have hsub : G.IsSubcriticalLaw (f Q) := by
    unfold IsSubcriticalLaw
    rw [Matrix.spectralRadius_eq_max_of_forwardClosed hnn hfwd]
    refine max_lt ((Matrix.realRadius_lt_one_iff _).1 hDrad) ?_
    have hc : (G.meanMatrix (f Q)).blockOn (D : Set V)ᶜ =
        (G.meanMatrix W).blockOn (D : Set V)ᶜ := by
      ext i j
      by_cases hi : i ∈ (D : Set V)ᶜ
      · by_cases hj : j ∈ (D : Set V)ᶜ
        · rw [Matrix.blockOn_of_mem hi hj, Matrix.blockOn_of_mem hi hj,
            hMrowW i (fun h => hi (Finset.mem_coe.2 h))]
        · rw [Matrix.blockOn_of_notMem_right hj, Matrix.blockOn_of_notMem_right hj]
      · rw [Matrix.blockOn_of_notMem_left hi, Matrix.blockOn_of_notMem_left hi]
    rw [hc]
    exact lt_of_le_of_lt (Matrix.spectralRadius_blockOn_le
      (G.meanMatrix_nonneg fun T q => (hW T q).le) _) hWs
  have hsz : ∀ x : ℝ, BranchingGap.sizeTransform G Q x T =
      BranchingGap.sizeTransform G (f Q) x T := fun x => by
    unfold BranchingGap.sizeTransform
    refine tsum_congr fun τ => ?_
    rw [Skeleton.prob_congr_of_reachClosed (D := D) (Q' := f Q)
      (fun T' hT' p S hS => PoweredDivergence.mem_downClosure_of_mult hT' (p := p) hS)
      (fun T' hT' p => by simp only [hfdef, if_pos hT']) τ hTD]
  refine ⟨f Q, hfp, hfQ, hsub, hsz, ?_⟩
  exact G.expectedCharge_congr_of_eqOn_downClosure (γ := G.unitCharge) (R := T)
    (fun T' hT' p => by simp only [hfdef]; rw [if_pos (show T' ∈ D from hT')]) T hTD

/-- **Derivative of the size transform of a subcritical law at one**: at a proper, positive,
subcritical law, `(1 − Z_x(T))/(1 − x) → E|τ|` as `x ↑ 1` (dominated convergence on the series).
Here `G` is productive. -/
theorem tendsto_one_sub_sizeTransform_div_of_isSubcriticalLaw (hprod : G.Productive)
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hsub : G.IsSubcriticalLaw P) (T : V) :
    Tendsto (fun x => (1 - (BranchingGap.sizeTransform G P x T).toReal) / (1 - x))
      (𝓝[<] 1) (𝓝 (G.expectedCharge G.unitCharge P T)) := by
  have hρ : (G.meanMatrix P).realRadius ≤ 1 := ((Matrix.realRadius_lt_one_iff _).2 hsub).le
  have hone := sizeTransform_one_eq_one_of_realRadius_le_one hprod hPp hPpos hρ T
  rw [BranchingGap.sizeTransform_one] at hone
  set p : G.Derivation T → ℝ := fun τ => τ.prob P with hpdef
  have hp0 : ∀ τ, 0 ≤ p τ := fun τ => Derivation.prob_nonneg hPp.1 τ
  have hpsum : Summable p := by
    have := ENNReal.summable_toReal (f := fun τ => ENNReal.ofReal (p τ))
      (by rw [hone]; exact ENNReal.one_ne_top)
    simpa [ENNReal.toReal_ofReal (hp0 _)] using this
  have hp1 : ∑' τ, p τ = 1 := by
    have := ENNReal.tsum_toReal_eq (f := fun τ => ENNReal.ofReal (p τ))
      (fun _ => ENNReal.ofReal_ne_top)
    simp only [ENNReal.toReal_ofReal (hp0 _)] at this
    rw [← this, hone]; simp
  set E := G.expectedCharge G.unitCharge P T with hEdef
  have hE0 : 0 ≤ E := ChargedChartBijection.expectedCharge_nonneg (γ := G.unitCharge)
    (fun _ _ => one_pos) hPp.1 T
  have hEsum : ∑' τ : G.Derivation T, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (p τ) = ENNReal.ofReal E :=
    tsum_nodeCount_mul_ofReal_prob_eq_expectedCharge hPp hsub T
  have hnsum : Summable (fun τ : G.Derivation T => (DerivationLaw.nodeCount τ : ℝ) * p τ) := by
    have := ENNReal.summable_toReal (f := fun τ : G.Derivation T =>
      (DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (p τ))
      (by rw [hEsum]; exact ENNReal.ofReal_ne_top)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp0 _)] using this
  have hn : ∑' τ : G.Derivation T, (DerivationLaw.nodeCount τ : ℝ) * p τ = E := by
    have := ENNReal.tsum_toReal_eq (f := fun τ : G.Derivation T =>
      (DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (p τ))
      (fun _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp0 _), ENNReal.toReal_natCast] at this
    rw [← this, hEsum, ENNReal.toReal_ofReal hE0]
  -- the series of the size transform
  have hZ : ∀ x : ℝ, 0 < x → x < 1 →
      (BranchingGap.sizeTransform G P x T).toReal =
        ∑' τ, x ^ DerivationLaw.nodeCount τ * p τ := by
    intro x hx0 hx1
    unfold BranchingGap.sizeTransform
    rw [ENNReal.tsum_toReal_eq (fun τ => ENNReal.mul_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)]
    refine tsum_congr fun τ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx0.le,
      ENNReal.toReal_ofReal (hp0 τ)]
  have hxsum : ∀ x : ℝ, 0 < x → x < 1 →
      Summable (fun τ => x ^ DerivationLaw.nodeCount τ * p τ) := fun x hx0 hx1 =>
    hpsum.of_nonneg_of_le (fun τ => mul_nonneg (pow_nonneg hx0.le _) (hp0 τ))
      (fun τ => mul_le_of_le_one_left (hp0 τ) (pow_le_one₀ hx0.le hx1.le))
  have hser : ∀ x : ℝ, 0 < x → x < 1 →
      (1 - (BranchingGap.sizeTransform G P x T).toReal) / (1 - x) =
        ∑' τ, (∑ k ∈ Finset.range (DerivationLaw.nodeCount τ), x ^ k) * p τ := by
    intro x hx0 hx1
    have h1 : (1 - x) ≠ 0 := by linarith
    have hnum : 1 - (BranchingGap.sizeTransform G P x T).toReal =
        ∑' τ, (p τ - x ^ DerivationLaw.nodeCount τ * p τ) := by
      rw [Summable.tsum_sub hpsum (hxsum x hx0 hx1), hp1, hZ x hx0 hx1]
    rw [hnum, ← tsum_div_const]
    refine tsum_congr fun τ => ?_
    have := mul_neg_geom_sum x (DerivationLaw.nodeCount τ)
    rw [div_eq_iff h1]
    linear_combination (-(p τ)) * this
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (1 : ℝ))
    (f := fun (x : ℝ) (τ : G.Derivation T) =>
      (∑ k ∈ Finset.range (DerivationLaw.nodeCount τ), x ^ k) * p τ)
    (g := fun τ => (DerivationLaw.nodeCount τ : ℝ) * p τ)
    (bound := fun τ => (DerivationLaw.nodeCount τ : ℝ) * p τ) hnsum
    (fun τ => by
      have : Tendsto (fun x : ℝ => (∑ k ∈ Finset.range (DerivationLaw.nodeCount τ), x ^ k) * p τ)
          (𝓝 1) (𝓝 ((∑ k ∈ Finset.range (DerivationLaw.nodeCount τ), (1 : ℝ) ^ k) * p τ)) :=
        ((continuous_finsetSum _ fun k _ => continuous_pow k).mul continuous_const).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds)
    (by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx τ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun k _ =>
        pow_nonneg hx.1.le _) (hp0 τ))]
      refine mul_le_mul_of_nonneg_right ?_ (hp0 τ)
      calc ∑ k ∈ Finset.range (DerivationLaw.nodeCount τ), x ^ k
          ≤ ∑ k ∈ Finset.range (DerivationLaw.nodeCount τ), (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => pow_le_one₀ hx.1.le hx.2.le
        _ = _ := by simp)
  rw [hn] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  exact (hser x hx.1 hx.2).symm

/-- **The derivative of the size transform at one below the critical components**: at a rule
reaching no critical component, `(1 − Z_x(T))/(1 − x) → E_Q|τ|` as `x ↑ 1`. Here `G` is productive
and `Q` is proper and strictly positive, with mean matrix of radius one. -/
theorem tendsto_one_sub_sizeTransform_div_of_not_reachesCritical (hprod : G.Productive)
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius = 1) {T : V} (hT : ¬ G.ReachesCritical Q T) :
    Tendsto (fun x => (1 - (BranchingGap.sizeTransform G Q x T).toReal) / (1 - x))
      (𝓝[<] 1) (𝓝 (G.expectedCharge G.unitCharge Q T)) := by
  obtain ⟨P, hPp, hPpos, hsub, hsz, hE⟩ := exists_spliced_isSubcriticalLaw hprod hQp hQ hcrit hT
  simp only [hsz, hE]
  exact tendsto_one_sub_sizeTransform_div_of_isSubcriticalLaw hprod hPp hPpos hsub T

omit [DecidableEq V] in
/-- The real reading of the root split of the size transform where it is at most one at every rule.
Here `Q` is nonnegative and `x ≥ 0`. -/
theorem toReal_sizeTransform_node_of_le_one {Q : G.ProdFun}
    (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    {x : ℝ} (hx0 : 0 ≤ x) (hle : ∀ W, BranchingGap.sizeTransform G Q x W ≤ 1) (R : V) :
    (BranchingGap.sizeTransform G Q x R).toReal = x * ∑ p : G.Production R, Q R p *
      ∏ W, (BranchingGap.sizeTransform G Q x W).toReal ^ G.mult R p W := by
  have hne : ∀ W, BranchingGap.sizeTransform G Q x W ≠ ⊤ := fun W =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hle W)
  rw [BranchingGap.sizeTransform_node hQ0 x R, ENNReal.toReal_sum (fun p _ => ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.prod_ne_top fun W _ => ENNReal.pow_ne_top (hne W))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx0,
    ENNReal.toReal_ofReal (hQ0 R p), ENNReal.toReal_prod]
  simp only [ENNReal.toReal_pow]
  ring

/-- **The deficit at a rule of a set, with its linear part taken off.** Let `z(R)` satisfy
`z(R) = x·∑_p Q(p|R)·∏_W z(W)^{c_p(W)}` at a rule `R` of the finite set `C`, and let `δ` be `1 − z`
on `C` and zero off `C`. With `B_p` the product of the `z(W)^{c_p(W)}` over `W` outside `C` and
`M` the block of the mean matrix of `Q` on `C`, `δ(R) − (Mδ)(R) − (1 − x·∑_p Q(p|R)·B_p)` equals
`∑_p Q(p|R)·(x·B_p·(1 − ∏_W (1 − δ(W))^{c_p(W)}) − ∑_W c_p(W)·δ(W))`. -/
private theorem deficit_sub_linear_part_eq (Q : G.ProdFun) (C : Finset V) {R : V} (hR : R ∈ C)
    {x : ℝ} {z δ : V → ℝ} (hδ : ∀ W, δ W = if W ∈ C then 1 - z W else 0)
    (hz : z R = x * ∑ p : G.Production R, Q R p * ∏ W, z W ^ G.mult R p W) :
    δ R - ((G.meanMatrix Q).blockOn (↑C : Set V) *ᵥ δ) R -
        (1 - x * ∑ p : G.Production R,
          Q R p * ∏ W ∈ Finset.univ.filter (· ∉ C), z W ^ G.mult R p W) =
      ∑ p : G.Production R, Q R p *
        (x * (∏ W ∈ Finset.univ.filter (· ∉ C), z W ^ G.mult R p W) *
          (1 - ∏ W, (1 - δ W) ^ G.mult R p W) - ∑ W, (G.mult R p W : ℝ) * δ W) := by
  have hMδ : ((G.meanMatrix Q).blockOn (↑C : Set V) *ᵥ δ) R = ∑ p : G.Production R, Q R p *
      ∑ W, (G.mult R p W : ℝ) * δ W := by
    rw [Matrix.blockOn_mulVec_apply_of_mem _ C _ hR,
      ← sum_univ_eq_sum_of_eq_zero C (f := fun W => G.meanMatrix Q R W * δ W)
        (fun W _ => rfl) (fun W hW => by simp [hδ, hW])]
    simp only [G.meanMatrix_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun W _ => by ring
  have hsplit : ∀ p : G.Production R, ∏ W, z W ^ G.mult R p W =
      (∏ W, (1 - δ W) ^ G.mult R p W) *
        ∏ W ∈ Finset.univ.filter (· ∉ C), z W ^ G.mult R p W := by
    intro p
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ C), Finset.prod_filter]
    congr 1
    refine Finset.prod_congr rfl fun W _ => ?_
    by_cases hW : W ∈ C <;> simp [hδ, hW]
  have hR1 := sum_mul_combo Finset.univ (Q R)
    (fun p => ∏ W ∈ Finset.univ.filter (· ∉ C), z W ^ G.mult R p W)
    (fun p => ∏ W, (1 - δ W) ^ G.mult R p W) (fun p => ∑ W, (G.mult R p W : ℝ) * δ W) 0 x
  simp only [Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero] at hR1
  rw [hR1, hMδ, hδ R, if_pos hR, hz]
  simp only [hsplit]
  ring

/-- **The square-root amplitude of the size transform on a critical component.** With no critical
component above another, at a rule `T` of a critical component `C` with Perron vectors `ℓ, v`, `(1 −
Z_x(T))/√(1 − x) → a·v(T)` for the `a > 0` with `a²·⟨ℓ,F''[v,v]⟩ = 2⟨ℓ,d¹⟩`. Here `G` is productive,
`Q` is proper and strictly positive with mean matrix of radius one, and the Perron vectors `ℓ` and
`v` are strictly positive on `C`. -/
theorem tendsto_one_sub_sizeTransform_div_sqrt_of_isCriticalComponent (hprod : G.Productive)
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hgen : ∀ C C', IsCriticalComponent G Q C → IsCriticalComponent G Q C' → C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T')
    {ℓ v : V → ℝ} {C : Finset V} (hC : IsCriticalComponent G Q C)
    (hperron : ∀ R ∈ C, 0 < ℓ R ∧ 0 < v R ∧
      ∑ S ∈ C, ℓ S * G.meanMatrix Q S R = ℓ R ∧ ∑ S ∈ C, G.meanMatrix Q R S * v S = v R)
    {a : ℝ} (ha : 0 < a)
    (ha2 : a ^ 2 * ∑ R ∈ C, ℓ R * ∑ p : G.Production R, Q R p * ∑ S ∈ C, ∑ T ∈ C,
        (G.mult R p S : ℝ) * ((G.mult R p T : ℝ) - if S = T then 1 else 0) * v S * v T =
      2 * ∑ R ∈ C, ℓ R * ∑ p : G.Production R, Q R p * (G.unitCharge R p +
        ∑ T ∈ Finset.univ.filter (· ∉ C), (G.mult R p T : ℝ) * G.expectedCharge G.unitCharge Q T))
    {T : V} (hT : T ∈ C) :
    Tendsto (fun x => (1 - (BranchingGap.sizeTransform G Q x T).toReal) / Real.sqrt (1 - x))
      (𝓝[<] 1) (𝓝 (a * v T)) := by
  classical
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQ R p).le
  set z : ℝ → V → ℝ := fun x W => (BranchingGap.sizeTransform G Q x W).toReal with hzdef
  have hZle : ∀ x, x ≤ 1 → ∀ W, BranchingGap.sizeTransform G Q x W ≤ 1 := fun x hx W =>
    (BranchingGap.sizeTransform_mono G Q hx W).trans
      (sizeTransform_one_eq_one_of_realRadius_le_one hprod hQp hQ hcrit.le W).le
  have hz01 : ∀ x, x ≤ 1 → ∀ W, 0 ≤ z x W ∧ z x W ≤ 1 := fun x hx W =>
    ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hZle x hx W)⟩
  have hzeq : ∀ x, 0 ≤ x → x ≤ 1 → ∀ R, z x R =
      x * ∑ p : G.Production R, Q R p * ∏ W, z x W ^ G.mult R p W := fun x hx0 hx1 R =>
    toReal_sizeTransform_node_of_le_one hQ0 hx0 (hZle x hx1) R
  have hzx : ∀ x, 0 ≤ x → x ≤ 1 → ∀ R, z x R ≤ x := by
    intro x hx0 hx1 R
    rw [hzeq x hx0 hx1 R]
    refine mul_le_of_le_one_right hx0 ?_
    calc ∑ p : G.Production R, Q R p * ∏ W, z x W ^ G.mult R p W
        ≤ ∑ p : G.Production R, Q R p := Finset.sum_le_sum fun p _ =>
          mul_le_of_le_one_right (hQ0 R p) (Finset.prod_le_one (fun W _ =>
            pow_nonneg (hz01 x hx1 W).1 _) fun W _ => pow_le_one₀ (hz01 x hx1 W).1 (hz01 x hx1 W).2)
      _ = 1 := hQp.2 R
  have hz1 : ∀ W, Tendsto (fun x => z x W) (𝓝[<] 1) (𝓝 1) :=
    tendsto_toReal_sizeTransform_nhdsLT_one hprod hQp hQ hcrit.le
  have hx1 : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hI : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x ∧ x < 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact hx
  -- a rule outside `C` met from `C` reaches no critical component
  have hbelow : ∀ R ∈ C, ∀ p : G.Production R, ∀ U ∉ C, G.mult R p U ≠ 0 →
      ¬ G.ReachesCritical Q U := by
    rintro R hR p U hUC hc ⟨C', hC', T', hT', hreach⟩
    by_cases hCC : C = C'
    · subst hCC
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 hreach with h | h
      · exact hUC (h ▸ hT')
      · apply hUC
        rw [← hC.component_eq hR, Condensation.mem_component_iff]
        refine Or.inr ⟨Relation.TransGen.single ⟨p, hc⟩, ?_⟩
        have hT'R := (Condensation.mem_component_iff _ _ _).1 (hC.component_eq hR ▸ hT')
        rcases hT'R with h' | h'
        · exact h' ▸ h
        · exact h.trans h'.2
    · exact hgen C C' hC hC' hCC
        ⟨R, hR, T', hT', Relation.ReflTransGen.head ⟨p, hc⟩ hreach⟩
  -- the objects
  set E : V → ℝ := fun W => G.expectedCharge G.unitCharge Q W with hEdef
  set B : ℝ → (R : V) → G.Production R → ℝ := fun x R p =>
    ∏ W ∈ Finset.univ.filter (· ∉ C), z x W ^ G.mult R p W with hBdef
  set gB : (R : V) → G.Production R → ℝ := fun R p =>
    ∑ W ∈ Finset.univ.filter (· ∉ C), (G.mult R p W : ℝ) * E W with hgBdef
  have hBlim : ∀ R ∈ C, ∀ p : G.Production R,
      Tendsto (fun x => (1 - B x R p) / (1 - x)) (𝓝[<] 1) (𝓝 (gB R p)) := fun R hR p =>
    Finset.tendsto_one_sub_prod_pow_div (Finset.univ.filter (· ∉ C)) (y := fun W x => z x W)
      (s := fun x => 1 - x) (g := E) (G.mult R p) (fun W _ _ => hz1 W)
      (fun W hW hc => tendsto_one_sub_sizeTransform_div_of_not_reachesCritical hprod hQp hQ hcrit
        (hbelow R hR p W (Finset.mem_filter.1 hW).2 hc))
  set δ : ℝ → V → ℝ := fun x W => if W ∈ C then 1 - z x W else 0 with hδdef
  set sq : ℝ → ℝ := fun x => Real.sqrt (1 - x) with hsq
  set M : Matrix V V ℝ := (G.meanMatrix Q).blockOn (↑C : Set V) with hM
  set ℓC : V → ℝ := fun R => if R ∈ C then ℓ R else 0 with hℓC
  set vC : V → ℝ := fun R => if R ∈ C then v R else 0 with hvC
  set H : V → V → V → ℝ := fun R S U => if R ∈ C then (1 / 2) * ∑ p : G.Production R,
    Q R p * ((G.mult R p S : ℝ) * ((G.mult R p U : ℝ) - if S = U then 1 else 0)) else 0 with hH
  set d : ℝ → V → ℝ := fun x R => if R ∈ C then
    1 + x * ∑ p : G.Production R, Q R p * ((1 - B x R p) / (1 - x)) else 0 with hd
  set d₀ : V → ℝ := fun R => if R ∈ C then 1 + ∑ p : G.Production R, Q R p * gB R p else 0
    with hd₀
  set e : ℝ → V → ℝ := fun x => δ x - M *ᵥ δ x - sq x ^ 2 • d x + Matrix.quadForm H (δ x)
    with he
  -- the Perron data on the padded block
  have hℓM : ℓC ᵥ* M = ℓC := Matrix.vecMul_blockOn_ite_eq_self _ C fun S hS => (hperron S hS).2.2.1
  have hMv : M *ᵥ vC = vC := Matrix.mulVec_blockOn_ite_eq_self _ C fun R hR => (hperron R hR).2.2.2
  have hinj := bordered_injective_of_isCriticalComponent hQ hC hperron
  obtain ⟨R₀, hR₀⟩ := PoweredComponent.nonempty_of_mem_cycComponents hC.1
  have hℓv : 0 < ℓC ⬝ᵥ vC := by
    rw [dotProduct, sum_univ_eq_sum_of_eq_zero C (h := fun R => ℓ R * v R)
      (fun R hR => by simp [hℓC, hvC, hR]) (fun R hR => by simp [hℓC, hR])]
    exact Finset.sum_pos (fun R hR => mul_pos (hperron R hR).1 (hperron R hR).2.1) ⟨R₀, hR₀⟩
  -- the two pairings with `ℓ`
  set D1 := ∑ R ∈ C, ℓ R * ∑ p : G.Production R, Q R p * (G.unitCharge R p +
    ∑ U ∈ Finset.univ.filter (· ∉ C), (G.mult R p U : ℝ) * G.expectedCharge G.unitCharge Q U)
    with hD1
  set Hs := ∑ R ∈ C, ℓ R * ∑ p : G.Production R, Q R p * ∑ S ∈ C, ∑ U ∈ C,
    (G.mult R p S : ℝ) * ((G.mult R p U : ℝ) - if S = U then 1 else 0) * v S * v U with hHs
  have hE0 : ∀ W, 0 ≤ E W := fun W =>
    ChargedChartBijection.expectedCharge_nonneg (fun _ _ => one_pos) hQ0 W
  have hgB0 : ∀ R (p : G.Production R), 0 ≤ gB R p := fun R p =>
    Finset.sum_nonneg fun W _ => mul_nonneg (Nat.cast_nonneg _) (hE0 W)
  have hℓd₀ : ℓC ⬝ᵥ d₀ = D1 := by
    rw [dotProduct]
    refine sum_univ_eq_sum_of_eq_zero C (fun R hR => ?_) (fun R hR => by simp [hℓC, hR])
    simp only [hℓC, hd₀, if_pos hR, unitCharge, mul_add, mul_one, Finset.sum_add_distrib,
      hQp.2 R]
    rfl
  have hD1pos : 0 < D1 := by
    rw [← hℓd₀, dotProduct, sum_univ_eq_sum_of_eq_zero C (h := fun R => ℓ R * d₀ R)
      (fun R hR => by simp [hℓC, hR]) (fun R hR => by simp [hℓC, hR])]
    refine Finset.sum_pos (fun R hR => mul_pos (hperron R hR).1 ?_) ⟨R₀, hR₀⟩
    simp only [hd₀, if_pos hR]
    exact add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun p _ => mul_nonneg (hQ0 R p) (hgB0 R p))
  have hHspos : 0 < Hs := by
    have h2 : 0 < a ^ 2 * Hs := by rw [ha2]; positivity
    exact pos_of_mul_pos_right h2 (by positivity)
  have hℓH : ℓC ⬝ᵥ Matrix.quadForm H vC = (1 / 2) * Hs := by
    rw [dotProduct, hHs, Finset.mul_sum]
    refine sum_univ_eq_sum_of_eq_zero C (fun R hR => ?_) (fun R hR => by simp [hℓC, hR])
    simp only [hℓC, if_pos hR]
    set F : G.Production R → V → V → ℝ := fun p S U =>
      (G.mult R p S : ℝ) * ((G.mult R p U : ℝ) - if S = U then 1 else 0)
    have hpad : ∀ p : G.Production R, ∑ S ∈ C, ∑ U ∈ C, F p S U * v S * v U =
        ∑ S, ∑ U, F p S U * vC S * vC U := fun p =>
      (sum_univ_eq_sum_of_eq_zero C (h := fun S => ∑ U ∈ C, F p S U * v S * v U)
        (fun S hS => sum_univ_eq_sum_of_eq_zero C (fun U hU => by simp [hvC, hS, hU])
          (fun U hU => by simp [hvC, hU]))
        (fun S hS => Finset.sum_eq_zero fun U _ => by simp [hvC, hS])).symm
    have hq := quadForm_apply_of_eq_half_sum H R (Q R) F
      (fun S U => by simp only [hH, if_pos hR]; rfl) vC
    rw [hq]
    simp only [← hpad]
    ring
  -- the deficit
  have hδ0 : Tendsto δ (𝓝[<] 1) (𝓝 0) := tendsto_pi_nhds.2 fun R => by
    by_cases hR : R ∈ C
    · simp only [hδdef, if_pos hR, Pi.zero_apply]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hz1 R)
    · simp only [hδdef, if_neg hR, Pi.zero_apply]
      exact tendsto_const_nhds
  have hδpos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < ℓC ⬝ᵥ δ x := by
    filter_upwards [hI] with x hx
    rw [dotProduct, sum_univ_eq_sum_of_eq_zero C (h := fun R => ℓ R * (1 - z x R))
      (fun R hR => by simp [hℓC, hδdef, hR]) (fun R hR => by simp [hℓC, hR])]
    exact Finset.sum_pos (fun R hR => mul_pos (hperron R hR).1
      (by linarith [hzx x hx.1.le hx.2.le R])) ⟨R₀, hR₀⟩
  have hs0 : Tendsto sq (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => Real.sqrt (1 - x)) (𝓝 1) (𝓝 (Real.sqrt (1 - 1))) :=
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).tendsto 1)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds this
  have hspos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < sq x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.sqrt_pos.2 (sub_pos.2 hx)
  have hdlim : Tendsto d (𝓝[<] 1) (𝓝 d₀) := tendsto_pi_nhds.2 fun R => by
    by_cases hR : R ∈ C
    · simp only [hd, hd₀, if_pos hR]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hx1.mul (tendsto_finsetSum
        Finset.univ fun p _ => tendsto_const_nhds.mul (hBlim R hR p)))
    · simp only [hd, hd₀, if_neg hR]
      exact tendsto_const_nhds
  have heq : ∀ᶠ x in 𝓝[<] (1 : ℝ),
      δ x - M *ᵥ δ x = sq x ^ 2 • d x - Matrix.quadForm H (δ x) + e x :=
    Eventually.of_forall fun x => by simp only [he]; abel
  have hee : ∀ ε > 0, ∀ᶠ x in 𝓝[<] (1 : ℝ), ‖e x‖ ≤ ε * (sq x ^ 2 + ‖δ x‖ ^ 2) := by
    intro ε hε
    -- the error at a rule of `C`, production by production
    have heR : ∀ x, 0 < x → x < 1 → ∀ R ∈ C, e x R = ∑ p : G.Production R, Q R p *
        (x * B x R p * (1 - ∏ W, (1 - δ x W) ^ G.mult R p W) - ∑ W, (G.mult R p W : ℝ) * δ x W +
          1 / 2 * ((∑ W, (G.mult R p W : ℝ) * δ x W) ^ 2 -
            ∑ W, (G.mult R p W : ℝ) * δ x W ^ 2)) := by
      intro x hx0 hx1 R hR
      have hqδ : Matrix.quadForm H (δ x) R = 1 / 2 * ∑ p : G.Production R, Q R p *
          ((∑ W, (G.mult R p W : ℝ) * δ x W) ^ 2 - ∑ W, (G.mult R p W : ℝ) * δ x W ^ 2) := by
        rw [quadForm_apply_of_eq_half_sum H R (Q R) (fun p S U =>
          (G.mult R p S : ℝ) * ((G.mult R p U : ℝ) - if S = U then 1 else 0))
          (fun S U => by simp only [hH, if_pos hR]) (δ x)]
        simp only [sum_sum_mul_sub_ite]
      have hsq2 : sq x ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
      have hdR : sq x ^ 2 * d x R = 1 - x * ∑ p : G.Production R, Q R p * B x R p := by
        simp only [hsq2, hd, if_pos hR]
        have h1x : (1 - x) ≠ 0 := by linarith
        have : ∑ p : G.Production R, Q R p * ((1 - B x R p) / (1 - x)) =
            (1 - ∑ p : G.Production R, Q R p * B x R p) / (1 - x) := by
          simp only [mul_div_assoc', ← Finset.sum_div, mul_sub, mul_one, Finset.sum_sub_distrib,
            hQp.2 R]
        rw [this]
        field_simp
        ring
      have hexp : e x R = δ x R - (M *ᵥ δ x) R - sq x ^ 2 * d x R + Matrix.quadForm H (δ x) R := by
        simp only [he, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hexp, hdR, hM, deficit_sub_linear_part_eq (G := G) Q C hR (x := x) (z := z x)
        (δ := δ x) (fun W => rfl) (hzeq x hx0.le hx1.le R), hqδ, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by simp only [hBdef]; ring
    have hterm : ∀ R ∈ C, ∀ p : G.Production R, ∀ᶠ x in 𝓝[<] (1 : ℝ),
        |x * B x R p * (1 - ∏ W, (1 - δ x W) ^ G.mult R p W) - ∑ W, (G.mult R p W : ℝ) * δ x W +
          1 / 2 * ((∑ W, (G.mult R p W : ℝ) * δ x W) ^ 2 -
            ∑ W, (G.mult R p W : ℝ) * δ x W ^ 2)| ≤ ε * (sq x ^ 2 + ‖δ x‖ ^ 2) := by
      intro R hR p
      set N : ℝ := ∑ W, (G.mult R p W : ℝ) with hN
      have hN0 : 0 ≤ N := Finset.sum_nonneg fun W _ => Nat.cast_nonneg _
      set K : ℝ := N ^ 3 + (gB R p + 2) * (2 * N + N ^ 2) with hK
      have hK0 : 0 ≤ K := by have := hgB0 R p; positivity
      have hsmall : ∀ᶠ x in 𝓝[<] (1 : ℝ), K * ‖δ x‖ ≤ ε := by
        have : Tendsto (fun x => K * ‖δ x‖) (𝓝[<] 1) (𝓝 0) := by
          simpa using (hδ0.norm).const_mul K
        exact this.eventually (eventually_le_nhds hε)
      have hBb : ∀ᶠ x in 𝓝[<] (1 : ℝ), (1 - B x R p) / (1 - x) ≤ gB R p + 1 :=
        (hBlim R hR p).eventually (eventually_le_nhds (lt_add_one _))
      filter_upwards [hI, hsmall, hBb] with x hx hsm hb
      have hx1' : 0 < 1 - x := by linarith [hx.2]
      have hδnn : ∀ W, 0 ≤ δ x W := by
        intro W
        simp only [hδdef]
        split_ifs
        · linarith [(hz01 x hx.2.le W).2]
        · exact le_rfl
      have hδm : ∀ W, δ x W ≤ ‖δ x‖ := fun W => by
        have := norm_le_pi_norm (δ x) W
        rwa [Real.norm_eq_abs, abs_of_nonneg (hδnn W)] at this
      have hm1 : ‖δ x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun W => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hδnn W)]
        simp only [hδdef]
        split_ifs
        · linarith [(hz01 x hx.2.le W).1]
        · exact zero_le_one
      obtain ⟨-, hL0, hLN, hS0, hSN, hRc⟩ := abs_prod_one_sub_pow_sub_le Finset.univ (G.mult R p)
        hm1 (fun W _ => hδnn W) (fun W _ => hδm W)
      have hB0 : 0 ≤ B x R p := Finset.prod_nonneg fun W _ => pow_nonneg (hz01 x hx.2.le W).1 _
      have hB1 : B x R p ≤ 1 := Finset.prod_le_one (fun W _ => pow_nonneg (hz01 x hx.2.le W).1 _)
        fun W _ => pow_le_one₀ (hz01 x hx.2.le W).1 (hz01 x hx.2.le W).2
      have hBg : 1 - B x R p ≤ (gB R p + 1) * (1 - x) := by rwa [div_le_iff₀ hx1'] at hb
      have hsq2 : sq x ^ 2 = 1 - x := Real.sq_sqrt hx1'.le
      rw [hsq2]
      rw [← hN] at hLN hSN hRc
      exact abs_term_le hx.1 hx.2 hB0 hB1 hBg (hgB0 R p) hN0 (norm_nonneg _) hm1 hL0 hLN hS0 hSN
        hRc hsm
    have hall : ∀ᶠ x in 𝓝[<] (1 : ℝ), ∀ R, R ∈ C → ∀ p : G.Production R,
        |x * B x R p * (1 - ∏ W, (1 - δ x W) ^ G.mult R p W) - ∑ W, (G.mult R p W : ℝ) * δ x W +
          1 / 2 * ((∑ W, (G.mult R p W : ℝ) * δ x W) ^ 2 -
            ∑ W, (G.mult R p W : ℝ) * δ x W ^ 2)| ≤ ε * (sq x ^ 2 + ‖δ x‖ ^ 2) := by
      refine Filter.eventually_all.2 fun R => ?_
      by_cases hR : R ∈ C
      · exact (Filter.eventually_all.2 (hterm R hR)).mono fun x h _ => h
      · exact Eventually.of_forall fun x h => absurd h hR
    filter_upwards [hall, hI] with x hall hx
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun R => ?_
    rw [Real.norm_eq_abs]
    by_cases hR : R ∈ C
    · rw [heR x hx.1 hx.2 R hR]
      calc _ ≤ ∑ p : G.Production R, |Q R p * _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : G.Production R, Q R p * (ε * (sq x ^ 2 + ‖δ x‖ ^ 2)) :=
            Finset.sum_le_sum fun p _ => by
              rw [abs_mul, abs_of_nonneg (hQ0 R p)]
              exact mul_le_mul_of_nonneg_left (hall R hR p) (hQ0 R p)
        _ = ε * (sq x ^ 2 + ‖δ x‖ ^ 2) := by rw [← Finset.sum_mul, hQp.2 R, one_mul]
    · have h0 : e x R = 0 := by
        have hMR : (M *ᵥ δ x) R = 0 := by
          simp [hM, Matrix.mulVec, dotProduct, Matrix.blockOn, hR]
        simp only [he, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hMR]
        simp [Matrix.quadForm, hH, hδdef, hd, hR]
      rw [h0, abs_zero]
      positivity
  have key := Matrix.tendsto_inv_smul_of_quadratic hℓM hMv hinj hℓv
    (by rw [hℓH]; positivity) hspos hs0 hδ0 hδpos hdlim hee heq
  have hval : Real.sqrt (ℓC ⬝ᵥ d₀ / ℓC ⬝ᵥ Matrix.quadForm H vC) = a := by
    rw [hℓd₀, hℓH]
    have : D1 / (1 / 2 * Hs) = a ^ 2 := by
      rw [div_eq_iff (by positivity)]
      linear_combination (-1 / 2 : ℝ) * ha2
    rw [this, Real.sqrt_sq ha.le]
  have h1 := tendsto_pi_nhds.1 key T
  rw [hval] at h1
  simp only [Pi.smul_apply, smul_eq_mul, hvC, if_pos hT] at h1
  refine h1.congr' ?_
  filter_upwards with x
  simp only [hδdef, if_pos hT, hsq, hzdef]
  rw [inv_mul_eq_div]

end Skeleton

end PricedGrammars
