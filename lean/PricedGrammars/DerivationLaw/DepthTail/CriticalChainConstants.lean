/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.BranchingPerronPair
import PricedGrammars.Classical.Analysis.DecayScale
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainSteps
import PricedGrammars.DerivationLaw.DepthTail.CriticalClassStep

/-!
# The depth tail along a chain of critical classes, with its constants

For a chain of critical classes with branching productions, each referencing the one before and,
outside itself, only earlier classes of the chain and rules of geometrically small depth tail, in a
probabilistic system, the depth tail `1 - 𝔉^n(0)` on the class at position `k` is asymptotically
`c k v k n ^ (-2 ^ (-k))`. The constants are given by the recursion `c 0 = 1 / B 0`,
`c (k + 1) = √(c k ⟨u (k + 1), M (v k)⟩ / B (k + 1))`, `B k` the class constant.

## Main results

* `PricedGrammars.DepthTail.tendsto_one_sub_iterate_div_of_chain` — the depth tail along a chain
  of critical classes.

## Modeling decisions

* The chain is a family `D 0, …, D m` of classes with their Perron vectors; rules referenced
  outside the chain have geometrically small depth tail.
* Consecutive classes of the chain are disjoint.

## Scope

* Finite probabilistic systems.
* The classes of the chain reference outside themselves only earlier classes of the chain and
  rules of geometrically small depth tail; other configurations are not treated here.
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V}

open scoped Classical in
/-- **Chains of critical classes**: `D 0, …, D m` critical classes of any size and period,
consecutive ones disjoint, each referencing outside itself only earlier classes of the chain and
rules of geometrically small depth tail, `D (k + 1)` referencing `D k`. Then the depth tail on `D k`
is `~ c_k v_k n ^ (-2 ^ (-k))`, with `c_0 = 1 / B_0` and
`c_{k+1} = √(c_k ⟨u_{k+1}, M v_k⟩ / B_{k+1})`. Here the system is probabilistic, and each class of
the chain has a Perron pair `u_k`, `v_k`, the constant `B_k = ½ ⟨u_k, 𝔉″(𝟙)[v_k, v_k]⟩` and a
production of positive coefficient with two references into the class. -/
theorem tendsto_one_sub_iterate_div_of_chain (hF : F.IsProbabilistic) {D : ℕ → Set V}
    {u v : ℕ → V → ℝ} {m : ℕ}
    (hC : ∀ k ≤ m, IsBranchingPerronPair F (D k) (u k) (v k)) {light : V → Prop} {K r : ℝ}
      (hK : 0 ≤ K)
    (hr0 : 0 < r) (hr1 : r < 1) (hlight : ∀ S, light S → ∀ n, 1 - F.evalReal^[n] 0 S ≤ K * r ^ n)
    (href : ∀ k ≤ m, ∀ R ∈ D k, ∀ S, S ∉ D k → F.meanMatrix R S ≠ 0 →
      light S ∨ ∃ i < k, S ∈ D i)
    (hdis : ∀ k < m, Disjoint (D k) (D (k + 1)))
    (hlink : ∀ k < m, ∃ R ∈ D (k + 1), ∃ S ∈ D k, F.meanMatrix R S ≠ 0) {c : ℕ → ℝ}
    (hc0 : c 0 = (u 0 ⬝ᵥ F.hessianOne (v 0) / 2)⁻¹)
    (hcs : ∀ k < m, c (k + 1) = Real.sqrt (c k * (u (k + 1) ⬝ᵥ (F.meanMatrix *ᵥ v k)) /
      (u (k + 1) ⬝ᵥ F.hessianOne (v (k + 1)) / 2))) :
    ∀ k ≤ m, 0 < c k ∧ ∀ R ∈ D k, Tendsto (fun n : ℕ =>
      (n : ℝ) ^ ((1 / 2 : ℝ) ^ k) * (1 - F.evalReal^[n] 0 R)) atTop (𝓝 (c k * v k R)) := by
  have hy0 : ∀ n S, 0 ≤ 1 - F.evalReal^[n] 0 S := fun n S =>
    sub_nonneg.2 (F.iterate_evalReal_le_one hF n S)
  have hvnn : ∀ k ≤ m, ∀ S, 0 ≤ v k S := fun k hk S => by
    by_cases h : S ∈ D k
    · exact ((hC k hk).right_pos S h).le
    · rw [(hC k hk).right_eq_zero S h]
  have hα1 : ∀ k, ((1 : ℝ) / 2) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  -- the statement at the scale `(n + 1) ^ (-2 ^ (-k))`
  have key : ∀ k, k ≤ m → ∀ i ≤ k, 0 < c i ∧ ∀ R ∈ D i, Tendsto (fun n : ℕ =>
      (1 - F.evalReal^[n] 0 R) / Real.decayScale ((1 / 2 : ℝ) ^ i) n) atTop (𝓝 (c i * v i R)) := by
    intro k
    induction k with
    | zero =>
      intro h0 i hi
      obtain rfl := Nat.le_zero.1 hi
      have hC0 := hC 0 h0
      obtain ⟨hirr, hum, hvm, huv, hB⟩ := hC0.restrictSystem
      refine ⟨by rw [hc0]; exact inv_pos.2 hB, fun R hR => ?_⟩
      have h := DepthTail.tendsto_class_of_below F (D 0) hF hirr (fun R => hC0.left_pos R R.2)
        (fun R => hC0.right_pos R R.2) hum hvm huv
          (DepthTail.exists_two_le_restrict F _ hC0.exists_two_le)
        hK hr0 hr1 (fun n R S hS hM => by
          rcases href 0 h0 R R.2 S hS hM with hl | ⟨i, hi, -⟩
          · exact hlight S hl n
          · exact absurd hi (Nat.not_lt_zero i))
      rw [DepthTail.dot_hessianOne_restrict F _ hC0.left_eq_zero hC0.right_eq_zero, ← hc0] at h
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F.evalReal^[n] 0 R)) atTop
          (𝓝 (c 0 * v 0 R)) := tendsto_pi_nhds.1 h ⟨R, hR⟩
      have h2 := h1.add (DepthTail.tendsto_zero_of_mul_tendsto h1)
      rw [add_zero] at h2
      refine h2.congr fun n => ?_
      rw [pow_zero, Real.decayScale, Real.rpow_neg_one, div_inv_eq_mul]
      ring
    | succ k ih =>
      intro hk i hi
      have ih' := ih (by omega)
      rcases Nat.lt_or_ge i (k + 1) with hlt | hge
      · exact ih' i (by omega)
      obtain rfl : i = k + 1 := by omega
      have hCk := hC (k + 1) hk
      have hB := hCk.restrictSystem.2.2.2.2
      obtain ⟨hck, hTk⟩ := ih' k le_rfl
      have hvD : ∀ S ∈ D (k + 1), v k S = 0 := fun S hS =>
        (hC k (by omega)).right_eq_zero S fun h => (Set.disjoint_left.1 (hdis k (by omega))) h hS
      set κ : V → ℝ := c k • v k with hκd
      have hφe : u (k + 1) ⬝ᵥ (F.meanMatrix *ᵥ κ) =
          c k * (u (k + 1) ⬝ᵥ (F.meanMatrix *ᵥ v k)) := by
        rw [hκd, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have hφ : 0 < u (k + 1) ⬝ᵥ (F.meanMatrix *ᵥ v k) := by
        obtain ⟨R, hR, S, hS, hM⟩ := hlink k (by omega)
        have hunn : ∀ R, 0 ≤ u (k + 1) R := fun R => by
          by_cases h : R ∈ D (k + 1)
          · exact (hCk.left_pos R h).le
          · rw [hCk.left_eq_zero R h]
        refine Finset.sum_pos' (fun R _ => mul_nonneg (hunn R) (Finset.sum_nonneg fun S _ =>
          mul_nonneg (F.meanMatrix_nonneg R S) (hvnn k (by omega) S)))
          ⟨R, Finset.mem_univ R, mul_pos (hCk.left_pos R hR) (Finset.sum_pos' (fun S _ =>
            mul_nonneg (F.meanMatrix_nonneg R S) (hvnn k (by omega) S))
            ⟨S, Finset.mem_univ S, mul_pos (lt_of_le_of_ne (F.meanMatrix_nonneg R S) (Ne.symm hM))
              ((hC k (by omega)).right_pos S hS)⟩)⟩
      have he : ((1 : ℝ) / 2) ^ (k + 1) = (1 / 2) ^ k / 2 := by rw [pow_succ]; ring
      have hα : ((1 : ℝ) / 2) ^ (k + 1) < 1 := by
        rw [he]; have := hα1 k; linarith
      have hstep := fun R (hR : R ∈ D (k + 1)) =>
        hCk.tendsto_one_sub_iterate_div hF (s := Real.decayScale ((1 / 2 : ℝ) ^ (k + 1)))
        (fun n => Real.decayScale_pos _ n) (Real.decayScale_antitone (pow_pos one_half_pos _).le)
        (Real.tendsto_decayScale_zero (pow_pos one_half_pos _)) (κ := κ)
        (fun S hS => by rw [hκd, Pi.smul_apply, hvD S hS, smul_zero])
        (fun S => mul_nonneg hck.le (hvnn k (by omega) S))
        (fun R hR S hS hM => by
          simp only [he, Real.decayScale_half_sq]
          by_cases hSk : S ∈ D k
          · exact hTk S hSk
          · have hz : κ S = 0 := by
              rw [hκd, Pi.smul_apply, (hC k (by omega)).right_eq_zero S hSk, smul_zero]
            rw [hz]
            rcases href (k + 1) hk R hR S hS hM with hl | ⟨i, hi, hSi⟩
            · exact Real.tendsto_div_decayScale_of_le_geometric (fun n => hy0 n S) hr0 hr1 (hα1 k)
                (hlight S hl)
            · have hik : i < k := by
                rcases Nat.lt_or_ge i k with h | h
                · exact h
                · obtain rfl : i = k := by omega
                  exact absurd hSi hSk
              have h1 := ((ih' i (by omega)).2 S hSi).mul (Real.tendsto_decayScale_zero (sub_pos.2
                (pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hik)))
              rw [mul_zero] at h1
              refine h1.congr fun n => ?_
              rw [← Real.decayScale_div_decayScale]
              have := (Real.decayScale_pos ((1 / 2 : ℝ) ^ i) n).ne'
              field_simp)
        (Real.tendsto_decayScale_sub_succ_div_sq (pow_pos one_half_pos _) hα)
          (by rw [hφe]; exact mul_pos hck hφ) hR
      rw [hφe, ← hcs k (by omega)] at hstep
      exact ⟨by rw [hcs k (by omega)]; exact Real.sqrt_pos.2 (div_pos (mul_pos hck hφ) hB), hstep⟩
  intro k hk
  obtain ⟨h1, h2⟩ := key k hk k le_rfl
  refine ⟨h1, fun R hR => ?_⟩
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ ((1 / 2 : ℝ) ^ k)) atTop (𝓝 1) := by
    have := (tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const
      (p := (1 / 2 : ℝ) ^ k) (Or.inr (pow_pos one_half_pos k).le)
    rwa [Real.one_rpow] at this
  have h4 := h3.mul (h2 R hR)
  rw [one_mul] at h4
  refine h4.congr fun n => ?_
  rw [Real.decayScale, Real.div_rpow (Nat.cast_nonneg n) (by positivity),
    Real.rpow_neg (by positivity)]
  have := (Real.rpow_pos_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity) ((1 / 2 : ℝ) ^ k)).ne'
  field_simp

end PricedGrammars.DepthTail
