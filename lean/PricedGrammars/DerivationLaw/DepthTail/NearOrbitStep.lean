/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.BranchingPerronPair
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.CriticalStepRecursion
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.RowSupportRemainder
import PricedGrammars.DerivationLaw.DepthTail.BranchingPerronPairSegments
import PricedGrammars.DerivationLaw.DepthTail.CriticalClassStep
import PricedGrammars.DerivationLaw.DepthTail.DepthTailSubOrbit

/-!
# A near-orbit on one critical class

A near-orbit of the complement map `y ↦ 1 - 𝔉(1 - y)` is compared on a critical class with the
vector `v s n`, where `s` is a scale and the rules referenced outside the class have limits `κ` at
the scale `s²`. This module proves the limit `√(⟨u, M κ⟩ / B) v` on the class, and the linear
step on a set of rules of radius below one.

## Main results

* `IsBranchingPerronPair.eventually_mul_le_nearOrbit` — the lower bound on a critical class.
* `IsBranchingPerronPair.eventually_subOrbit_div_lt` — the upper bound on a critical class.
* `IsBranchingPerronPair.tendsto_nearOrbit_div` — the limit on the class.
* `tendsto_nearOrbit_div_of_blockOn` — the limit on a set of rules of radius below one.

## Modeling decisions

* `u`, `v` are the Perron pair of a branching critical class (`IsBranchingPerronPair`), and
  `B = ⟨u, 𝔉″(𝟙)[v, v]⟩ / 2`.
* The lower and upper comparisons are separate hypotheses; the lower one holds up to a factor
  `1 - r n`.

## Scope

* Finite systems; one class or one set of rules at a time, the outer limits being given.

## Tags

critical branching, Perron pair, near-orbit
-/

@[expose] public section

open Filter MonotonePolySystem
open scoped Matrix Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V}

open scoped Classical in
/-- **The lower bound on a critical class.** If the rules referenced outside have limits `κ` at the
scale `s²`, `∑ s n` diverges, the defect `r n` is `o(s n)` and `l² B < ⟨u, M κ⟩`, then eventually
`l v_R s n ≤ x n R` on the class. Here the system is probabilistic, the class is a critical class
with a branching production and Perron pair `u`, `v`, `x` lies in the unit cube and is a super-orbit
of the complement map on the class up to a factor `1 - r n`, `0 ≤ r n ≤ 1`, the scale `s` is
positive, nonincreasing and tends to zero, `κ` vanishes on the class, `l > 0`, and
`B = ⟨u, 𝔉″(𝟙)[v, v]⟩ / 2`. -/
theorem IsBranchingPerronPair.eventually_mul_le_nearOrbit {D : Set V} {u v : V → ℝ}
    (hC : IsBranchingPerronPair F D u v) (hF : F.IsProbabilistic)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hsa : Antitone s) (hsl : Tendsto s atTop (𝓝 0))
    (hdiv : Tendsto (fun n => ∑ i ∈ Finset.range n, s i) atTop atTop)
    {x : ℕ → V → ℝ} (hx0 : ∀ n S, 0 ≤ x n S) (hx1 : ∀ n S, x n S ≤ 1)
    {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n ≤ 1)
    (hrs : Tendsto (fun n => r n / s n) atTop (𝓝 0))
    (hxs : ∀ n, ∀ R ∈ D, (1 - r n) * (1 - F.evalReal (fun S => 1 - x n S) R) ≤ x (n + 1) R)
    {κ : V → ℝ} (hκD : ∀ S ∈ D, κ S = 0)
    (hκ : ∀ R ∈ D, ∀ S, S ∉ D → F.meanMatrix R S ≠ 0 →
      Tendsto (fun n => x n S / s n ^ 2) atTop (𝓝 (κ S)))
    {l : ℝ} (hl : 0 < l)
    (hlt : l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) < u ⬝ᵥ (F.meanMatrix *ᵥ κ)) :
    ∀ᶠ n in atTop, ∀ R ∈ D, l * v R * s n ≤ x n R := by
  classical
  have hB : 0 < u ⬝ᵥ F.hessianOne v / 2 := hC.restrictSystem.2.2.2.2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = u ⬝ᵥ (F.meanMatrix *ᵥ fun _ => (1 : ℝ)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact hC.dotProduct_mulVec_one_nonneg
  obtain ⟨gap, hgap⟩ : ∃ gap : ℝ,
      gap = u ⬝ᵥ (F.meanMatrix *ᵥ κ) - l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) := ⟨_, rfl⟩
  have hgap0 : 0 < gap := by rw [hgap]; linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = gap / (2 * (c + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεc : ε * c ≤ gap / 2 := by
    have h1 : ε * (c + 1) = gap / 2 := by rw [hε]; field_simp
    nlinarith
  obtain ⟨τ, hτ⟩ : ∃ τ : V → ℝ, ∀ S, τ S = if S ∈ D then 0 else max (κ S - ε) 0 :=
    ⟨_, fun _ => rfl⟩
  have hτ0 : ∀ S, 0 ≤ τ S := fun S => by
    rw [hτ]; split_ifs
    · exact le_rfl
    · exact le_max_right _ _
  have hτD : ∀ S ∈ D, τ S = 0 := fun S hS => by rw [hτ, if_pos hS]
  have hφ : u ⬝ᵥ (F.meanMatrix *ᵥ κ) ≤ u ⬝ᵥ (F.meanMatrix *ᵥ τ) + ε * c := by
    rw [hc]
    exact hC.dotProduct_mulVec_le fun R _ S _ => by
      rw [hτ]
      split_ifs with h
      · rw [hκD S h]; linarith
      · linarith [le_max_left (κ S - ε) 0]
  have hlt' : l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) < u ⬝ᵥ (F.meanMatrix *ᵥ τ) := by linarith
  have hout : ∀ᶠ n in atTop, ∀ R ∈ D, ∀ S, S ∉ D → F.meanMatrix R S ≠ 0 →
      τ S * s n ^ 2 ≤ x n S := by
    have : ∀ R S, ∀ᶠ n in atTop, R ∈ D → S ∉ D → F.meanMatrix R S ≠ 0 →
        τ S * s n ^ 2 ≤ x n S := fun R S => by
      by_cases h : R ∈ D ∧ S ∉ D ∧ F.meanMatrix R S ≠ 0
      · by_cases hκS : κ S - ε ≤ 0
        · refine Eventually.of_forall fun n _ _ _ => ?_
          rw [hτ, if_neg h.2.1, max_eq_right hκS, zero_mul]
          exact hx0 n S
        · filter_upwards [(hκ R h.1 S h.2.1 h.2.2).eventually
            (lt_mem_nhds (sub_lt_self (κ S) hε0))] with n hn _ _ _
          rw [hτ, if_neg h.2.1, max_eq_left (not_le.1 hκS).le]
          exact ((lt_div_iff₀ (pow_pos (hs0 n) 2)).1 hn).le
      · exact Eventually.of_forall fun n h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
    filter_upwards [eventually_all.2 fun R => eventually_all.2 fun S => this R S]
      with n hn R hR S hS hM using hn R S hR hS hM
  have hφ0 : 0 < u ⬝ᵥ (F.meanMatrix *ᵥ κ) :=
    lt_of_le_of_lt (mul_nonneg (sq_nonneg l) hB.le) hlt
  obtain ⟨R', hR', S', hM', hκS'⟩ : ∃ R' ∈ D, ∃ S', F.meanMatrix R' S' ≠ 0 ∧ 0 < κ S' := by
    by_contra hcon
    have h1 := hC.dotProduct_mulVec_le (a := κ) (b := fun _ => 0) (ε := 0) fun R hR S hM => by
      have h2 : ¬ 0 < κ S := fun h => hcon ⟨R, hR, S, hM, h⟩
      have h3 := not_lt.1 h2
      change κ S ≤ 0 + 0
      linarith
    have h2 : u ⬝ᵥ (F.meanMatrix *ᵥ fun _ => (0 : ℝ)) = 0 := by
      simp [dotProduct, Matrix.mulVec]
    rw [h2, zero_add, zero_mul] at h1
    exact absurd hφ0 (not_lt.2 h1)
  have hS'D : S' ∉ D := fun h => by rw [hκD S' h] at hκS'; exact lt_irrefl _ hκS'
  have hS'ev : ∀ᶠ n in atTop, κ S' / 2 * s n ^ 2 ≤ x n S' := by
    filter_upwards [(hκ R' hR' S' hS'D hM').eventually (lt_mem_nhds (half_lt_self hκS'))]
      with n hn
    exact ((lt_div_iff₀ (pow_pos (hs0 n) 2)).1 hn).le
  have hr : Tendsto r atTop (𝓝 0) := by
    have := hrs.mul hsl
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [div_mul_cancel₀ _ (hs0 n).ne']
  obtain ⟨c', hc', hpos⟩ :=
    eventually_sq_le hC hF hs0 hsa hx0 hx1 hr hxs hR' hM' (half_pos hκS') hS'ev
  exact eventually_le_superOrbit hC hF hs0 hsa hsl hdiv hx1 hr0 hr1 hrs hxs hτ0 hτD hout hc' hpos hl
    hlt'

open scoped Classical in
/-- **The upper bound on a critical class.** For a sub-orbit that tends to zero on the class, with
`(s n - s (n + 1)) / s n² → 0` and outer limits `κ` at the scale `s²`: if `⟨u, M κ⟩ < l² B` and
`l v_R < a`, then eventually `x n R / s n < a`. Here the system is probabilistic, the class is a
critical class with a branching production and Perron pair `u`, `v`, the scale `s` is positive,
nonincreasing and tends to zero, `κ ≥ 0`, `l > 0`, and `B = ⟨u, 𝔉″(𝟙)[v, v]⟩ / 2`. -/
theorem IsBranchingPerronPair.eventually_subOrbit_div_lt {D : Set V} {u v : V → ℝ}
    (hC : IsBranchingPerronPair F D u v) (hF : F.IsProbabilistic)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hsa : Antitone s) (hsl : Tendsto s atTop (𝓝 0))
    (hsv : Tendsto (fun n => (s n - s (n + 1)) / s n ^ 2) atTop (𝓝 0))
    {x : ℕ → V → ℝ}
    (hxs : ∀ n, ∀ R ∈ D, x (n + 1) R ≤ 1 - F.evalReal (fun S => 1 - x n S) R)
    (hxD : ∀ R ∈ D, Tendsto (fun n => x n R) atTop (𝓝 0))
    {κ : V → ℝ} (hκ0 : ∀ S, 0 ≤ κ S)
    (hκ : ∀ R ∈ D, ∀ S, S ∉ D → F.meanMatrix R S ≠ 0 →
      Tendsto (fun n => x n S / s n ^ 2) atTop (𝓝 (κ S)))
    {l : ℝ} (hl : 0 < l)
    (hlt : u ⬝ᵥ (F.meanMatrix *ᵥ κ) < l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2))
    {R : V} (hR : R ∈ D) {a : ℝ} (hal : l * v R < a) :
    ∀ᶠ n in atTop, x n R / s n < a := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = u ⬝ᵥ (F.meanMatrix *ᵥ fun _ => (1 : ℝ)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact hC.dotProduct_mulVec_one_nonneg
  obtain ⟨gap, hgap⟩ : ∃ gap : ℝ,
      gap = l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) - u ⬝ᵥ (F.meanMatrix *ᵥ κ) := ⟨_, rfl⟩
  have hgap0 : 0 < gap := by rw [hgap]; linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = gap / (2 * (c + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεc : ε * c ≤ gap / 2 := by
    have h1 : ε * (c + 1) = gap / 2 := by rw [hε]; field_simp
    nlinarith
  obtain ⟨τ, hτ⟩ : ∃ τ : V → ℝ, ∀ S, τ S = if S ∈ D then 0 else κ S + ε := ⟨_, fun _ => rfl⟩
  have hτ0 : ∀ S, 0 ≤ τ S := fun S => by
    rw [hτ]; split_ifs
    · exact le_rfl
    · linarith [hκ0 S]
  have hτD : ∀ S ∈ D, τ S = 0 := fun S hS => by rw [hτ, if_pos hS]
  have hφ : u ⬝ᵥ (F.meanMatrix *ᵥ τ) ≤ u ⬝ᵥ (F.meanMatrix *ᵥ κ) + ε * c := by
    rw [hc]
    exact hC.dotProduct_mulVec_le fun R _ S _ => by
      rw [hτ]
      split_ifs
      · linarith [hκ0 S]
      · exact le_rfl
  have hlt' : u ⬝ᵥ (F.meanMatrix *ᵥ τ) < l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) := by linarith
  have hout' : ∀ᶠ n in atTop, ∀ R ∈ D, ∀ S, S ∉ D → F.meanMatrix R S ≠ 0 →
      x n S ≤ τ S * s n ^ 2 := by
    have : ∀ R S, ∀ᶠ n in atTop, R ∈ D → S ∉ D → F.meanMatrix R S ≠ 0 →
        x n S ≤ τ S * s n ^ 2 := fun R S => by
      by_cases h : R ∈ D ∧ S ∉ D ∧ F.meanMatrix R S ≠ 0
      · filter_upwards [(hκ R h.1 S h.2.1 h.2.2).eventually
          (gt_mem_nhds (lt_add_of_pos_right (κ S) hε0))] with n hn _ _ _
        rw [hτ, if_neg h.2.1]
        exact ((div_lt_iff₀ (pow_pos (hs0 n) 2)).1 hn).le
      · exact Eventually.of_forall fun n h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
    filter_upwards [eventually_all.2 fun R => eventually_all.2 fun S => this R S]
      with n hn R hR S hS hM using hn R S hR hS hM
  obtain ⟨w, j, N, hN⟩ := subOrbit_le hC hF hs0 hsa hsl hsv hxs hxD hτ0 hτD hout' hl hlt' hR
  have h1 : Tendsto (fun n => (s (n + j) * (l * v R) + s (n + j) ^ 2 * w) / s (n + j + N)) atTop
      (𝓝 (l * v R)) := by
    have h2 := ((tendsto_succ_div_of_tendsto_sub_div_sq hs0 hsl hsv N).comp
      (tendsto_add_atTop_nat j)).inv₀ one_ne_zero
    have h3 := h2.mul (((hsl.comp (tendsto_add_atTop_nat j)).mul_const w).const_add (l * v R))
    simp only [inv_one, zero_mul, add_zero, one_mul] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply]
    have := (hs0 (n + j)).ne'
    have := (hs0 (n + j + N)).ne'
    field_simp
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hal))
  refine eventually_atTop.2 ⟨n₁ + N + j, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + N + j := ⟨n - N - j, by omega⟩
  refine lt_of_le_of_lt ?_ (hn₁ m (by omega))
  rw [show m + j + N = m + N + j by omega]
  exact div_le_div_of_nonneg_right (hN m) (hs0 _).le

open scoped Classical in
/-- **One critical class above limits at the scale `s²`.** Let `x` be a sub-orbit of the complement
map on the critical class and a super-orbit up to a factor `1 - r n`, `r n = o(s n)`, with `∑ s n`
divergent. If `x n S / s n² → κ S` at the rules referenced outside the class, then
`x n R / s n → √(⟨u, M κ⟩ / B) v_R` on the class. `⟨u, M κ⟩ = 0` is allowed. Here the system is
probabilistic, the class is a critical class with a branching production and Perron pair `u`, `v`,
the scale `s` is positive, nonincreasing and tends to zero with `(s n - s (n + 1)) / s n ^ 2 → 0`,
`x` lies in the unit cube and tends to zero on the class, `0 ≤ r n ≤ 1`, `κ ≥ 0` vanishes on the
class, and `B = ⟨u, 𝔉″(𝟙)[v, v]⟩ / 2`. -/
theorem IsBranchingPerronPair.tendsto_nearOrbit_div {D : Set V} {u v : V → ℝ}
    (hC : IsBranchingPerronPair F D u v) (hF : F.IsProbabilistic)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hsa : Antitone s) (hsl : Tendsto s atTop (𝓝 0))
    (hsv : Tendsto (fun n => (s n - s (n + 1)) / s n ^ 2) atTop (𝓝 0))
    (hdiv : Tendsto (fun n => ∑ i ∈ Finset.range n, s i) atTop atTop)
    {x : ℕ → V → ℝ} (hx0 : ∀ n S, 0 ≤ x n S) (hx1 : ∀ n S, x n S ≤ 1)
    {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n ≤ 1)
    (hrs : Tendsto (fun n => r n / s n) atTop (𝓝 0))
    (hxle : ∀ n, ∀ R ∈ D, x (n + 1) R ≤ 1 - F.evalReal (fun S => 1 - x n S) R)
    (hxge : ∀ n, ∀ R ∈ D, (1 - r n) * (1 - F.evalReal (fun S => 1 - x n S) R) ≤ x (n + 1) R)
    (hxD : ∀ R ∈ D, Tendsto (fun n => x n R) atTop (𝓝 0))
    {κ : V → ℝ} (hκ0 : ∀ S, 0 ≤ κ S) (hκD : ∀ S ∈ D, κ S = 0)
    (hκ : ∀ R ∈ D, ∀ S, S ∉ D → F.meanMatrix R S ≠ 0 →
      Tendsto (fun n => x n S / s n ^ 2) atTop (𝓝 (κ S)))
    {R : V} (hR : R ∈ D) :
    Tendsto (fun n => x n R / s n) atTop
      (𝓝 (Real.sqrt (u ⬝ᵥ (F.meanMatrix *ᵥ κ) / (u ⬝ᵥ F.hessianOne v / 2)) * v R)) := by
  have hB := hC.restrictSystem.2.2.2.2
  have hunn : ∀ R', 0 ≤ u R' := fun R' => by
    by_cases h : R' ∈ D
    · exact (hC.left_pos R' h).le
    · rw [hC.left_eq_zero R' h]
  have hφ0 : 0 ≤ u ⬝ᵥ (F.meanMatrix *ᵥ κ) :=
    Finset.sum_nonneg fun R' _ => mul_nonneg (hunn R') (Finset.sum_nonneg fun S _ =>
      mul_nonneg (F.meanMatrix_nonneg R' S) (hκ0 S))
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = u ⬝ᵥ F.hessianOne v / 2 := ⟨_, rfl⟩
  obtain ⟨φ, hφd⟩ : ∃ φ : ℝ, φ = u ⬝ᵥ (F.meanMatrix *ᵥ κ) := ⟨_, rfl⟩
  rw [← hBd] at hB
  rw [← hφd] at hφ0
  rw [← hφd, ← hBd]
  obtain ⟨Λ, hΛd⟩ : ∃ Λ : ℝ, Λ = Real.sqrt (φ / B) := ⟨_, rfl⟩
  rw [← hΛd]
  have hΛ0 : 0 ≤ Λ := by rw [hΛd]; exact Real.sqrt_nonneg _
  have hΛ2 : Λ ^ 2 * B = φ := by
    rw [hΛd, Real.sq_sqrt (div_nonneg hφ0 hB.le), div_mul_cancel₀ _ hB.ne']
  have hv := hC.right_pos R hR
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · by_cases ha0 : a < 0
    · exact Eventually.of_forall fun n => ha0.trans_le (div_nonneg (hx0 n R) (hs0 n).le)
    · obtain ⟨l, hl1, hl2⟩ := exists_between ((div_lt_iff₀ hv).2 ha)
      have hl0 : 0 < l := lt_of_le_of_lt (div_nonneg (not_lt.1 ha0) hv.le) hl1
      have hal : a < l * v R := (div_lt_iff₀ hv).1 hl1
      have hlt : l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) < u ⬝ᵥ (F.meanMatrix *ᵥ κ) := by
        rw [← hBd, ← hφd, ← hΛ2]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hl2 hl0.le two_ne_zero) hB
      filter_upwards
        [eventually_mul_le_nearOrbit hC hF hs0 hsa hsl hdiv hx0 hx1 hr0 hr1 hrs hxge hκD hκ hl0
        hlt] with n hn
      exact hal.trans_le ((le_div_iff₀ (hs0 n)).2 (hn R hR))
  · obtain ⟨l, hl1, hl2⟩ := exists_between ((lt_div_iff₀ hv).2 ha)
    have hl0 : 0 < l := lt_of_le_of_lt hΛ0 hl1
    have hal : l * v R < a := (lt_div_iff₀ hv).1 hl2
    have hlt : u ⬝ᵥ (F.meanMatrix *ᵥ κ) < l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) := by
      rw [← hBd, ← hφd, ← hΛ2]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hl1 hΛ0 two_ne_zero) hB
    exact eventually_subOrbit_div_lt hC hF hs0 hsa hsl hsv hxle hxD hκ0 hκ hl0 hlt hR hal

open scoped Classical in
/-- **The linear step for a near-orbit.** On a set `L` of rules whose block has radius below one, a
sequence `y` that is a sub-orbit of the complement map on `L` and a super-orbit up to a factor
`1 - r n`, `r n → 0`, follows the rules referenced outside `L`: at a scale `s → 0` with
`s (n + 1) / s n → 1`, if `y n S / s n → κ_S` at every rule `S` outside `L` referenced from `L`, and
`κ` solves `κ = M κ` on `L`, then `y n R / s n → κ_R` on `L`. Here the system is probabilistic, `y`
lies in the unit cube, `r n ≥ 0` and the scale `s` is positive. -/
theorem tendsto_nearOrbit_div_of_blockOn [DecidableEq V] (hF : F.IsProbabilistic) {L : Set V}
    (hρ : spectralRadius ℂ ((Matrix.blockOn F.meanMatrix L).map Complex.ofReal) < 1)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hsl : Tendsto s atTop (𝓝 0))
    (hsr : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 1))
    {y : ℕ → V → ℝ} (hy0 : ∀ n S, 0 ≤ y n S) (hy1 : ∀ n S, y n S ≤ 1)
    {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hrt : Tendsto r atTop (𝓝 0))
    (hyle : ∀ n, ∀ R ∈ L, y (n + 1) R ≤ 1 - F.evalReal (fun S => 1 - y n S) R)
    (hyge : ∀ n, ∀ R ∈ L, (1 - r n) * (1 - F.evalReal (fun S => 1 - y n S) R) ≤ y (n + 1) R)
    {κ : V → ℝ} (hκL : ∀ R ∈ L, (F.meanMatrix *ᵥ κ) R = κ R)
    (hκ : ∀ R ∈ L, ∀ S, S ∉ L → F.meanMatrix R S ≠ 0 →
      Tendsto (fun n => y n S / s n) atTop (𝓝 (κ S)))
    {R : V} (hR : R ∈ L) : Tendsto (fun n => y n R / s n) atTop (𝓝 (κ R)) := by
  have hΦM : ∀ n R, 1 - F.evalReal (fun S => 1 - y n S) R ≤ (F.meanMatrix *ᵥ y n) R :=
    fun n R => by
      have h1 := F.one_sub_evalReal_le hF (y := fun S => 1 - y n S)
        (fun S => sub_nonneg.2 (hy1 n S)) (fun S => sub_le_self _ (hy0 n S)) R
      have e : (1 - fun S => 1 - y n S) = y n := funext fun S => sub_sub_cancel _ _
      rwa [e] at h1
  obtain ⟨K, -, hK⟩ := F.exists_mulVec_sub_one_sub_evalReal_le_rowSupportSum hF
  refine Matrix.tendsto_div_of_blockOn_of_defect_le (t := fun _ => K) (r := r)
    F.meanMatrix_nonneg hρ hs0 hsr hy0 (fun n R hR => (hyle n R hR).trans (hΦM n R))
    (by simpa using hsl.const_mul K) hrt (fun n R hR => ?_) hκL hκ hR
  have h1 := hK (y n) (hy0 n) (hy1 n) R
  have h2 := mul_le_mul_of_nonneg_left (hΦM n R) (hr0 n)
  have e : (1 - y n) = fun S => 1 - y n S := rfl
  rw [e] at h1
  linarith [hyge n R hR]

end PricedGrammars.DepthTail
