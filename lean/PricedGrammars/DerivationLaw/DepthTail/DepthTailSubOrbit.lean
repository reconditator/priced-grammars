/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.DecayScale
public import PricedGrammars.DerivationLaw.BranchingProcess.BranchingPerronPair
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.CriticalStepRecursion
import PricedGrammars.Classical.Analysis.DepthTailLinearRecursion
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.Classical.PolynomialSystem.ClosedVariableSets
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.SecondOrderRemainder
import PricedGrammars.Classical.PolynomialSystem.UnionBound
import PricedGrammars.Classical.PolynomialSystem.YaglomCore
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.CriticalClassStep
import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyClasses

/-!
# Sub-orbits of the complement map above a negligible forcing

For a sequence `x` with `x (n + 1) ≤ 1 - 𝔉(1 - x n)`, this module bounds `x` from above on a
critical class with a branching production by the right Perron vector at the scale `s`, shows that a
forcing of smaller order than `s ^ 2` leaves `x` of smaller order than `s`, and carries this through
the sets of spectral radius below one and through the critical heights. It applies this to the start
that marks the rules of critical height at least two.

## Main results

* `PricedGrammars.DepthTail.IsBranchingPerronPair.subOrbit_le` — the upper comparison along a
  sub-orbit on a critical class.
* `PricedGrammars.DepthTail.IsBranchingPerronPair.tendsto_subOrbit_div_zero` — a forcing
  `o(s n ^ 2)` leaves the class `o(s n)`.
* `PricedGrammars.DepthTail.tendsto_subOrbit_div_zero_of_blockOn` — the linear step.
* `PricedGrammars.DepthTail.tendsto_subOrbit_div_zero_of_ruleHeight_le` — one critical height.
* `PricedGrammars.DepthTail.tendsto_one_sub_iterate_heightLeOneIndicator_div` — at a rule of
  critical height at most `j + 1`, at spectral radius at most one with a branching production in
  every critical class, the probability that generation `n` holds a rule of critical height at least
  two is of smaller order than `(n + 1) ^ (-(1/2)^j)`.

## Modeling decisions

* The complement map is `Φ(y) = 1 - 𝔉(1 - y)`; a sub-orbit is a sequence with `x (n + 1) ≤
  Φ(x n)`, asked on the rules the statement names.
* The start that marks critical height at least two is zero there and one elsewhere.

## Scope

* Finite probabilistic systems; upper bounds only.
-/

@[expose] public section

open Filter MonotonePolySystem
open scoped Matrix Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

omit [DecidableEq V] in
open scoped Classical in
/-- **Upper comparison on a critical class along a sub-orbit** of the complement map. Suppose
`x (n + 1) ≤ 1 - 𝔉(1 - x n)` on the class, `x` tends to zero there, `x n ≤ τ s_n²` eventually at the
rules the class references outside it, `s` is positive, nonincreasing, tends to zero with
`(s n - s (n + 1)) / s n ^ 2 → 0`, `l > 0` and `⟨u, M τ⟩ < l² B`. Then at a rule of the class
`x (n + N + j)_R ≤ s (n + j) l v R + s (n + j) ^ 2 w` for some `w`, `j`, `N`. Here the system is
probabilistic, the class is a critical class with a branching production and Perron pair `u`, `v`,
`B = ⟨u, 𝔉″(𝟙)[v, v]⟩ / 2`, `τ ≥ 0`, and `τ` vanishes on the class. -/
theorem IsBranchingPerronPair.subOrbit_le {D : Set V} {u v : V → ℝ}
    (hC : IsBranchingPerronPair F D u v) (hF : F.IsProbabilistic)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hsa : Antitone s) (hsl : Tendsto s atTop (𝓝 0))
    (hsv : Tendsto (fun n => (s n - s (n + 1)) / s n ^ 2) atTop (𝓝 0))
    {x : ℕ → V → ℝ}
    (hxs : ∀ n, ∀ R ∈ D, x (n + 1) R ≤ 1 - F.evalReal (fun S => 1 - x n S) R)
    (hxD : ∀ R ∈ D, Tendsto (fun n => x n R) atTop (𝓝 0))
    {τ : V → ℝ} (hτ0 : ∀ S, 0 ≤ τ S) (hτD : ∀ S ∈ D, τ S = 0)
    (hout : ∀ᶠ n in atTop, ∀ R ∈ D, ∀ S, S ∉ D → F.meanMatrix R S ≠ 0 → x n S ≤ τ S * s n ^ 2)
    {l : ℝ} (hl : 0 < l) (hlt : u ⬝ᵥ (F.meanMatrix *ᵥ τ) < l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2))
    {R : V} (hR : R ∈ D) :
    ∃ (w : ℝ) (j N : ℕ), ∀ n, x (n + N + j) R ≤ s (n + j) * (l * v R) + s (n + j) ^ 2 * w := by
  obtain ⟨w, hw0, hwD, hw⟩ := hC.exists_testVector hF hτ0 hl.le
  set δ := u ⬝ᵥ (F.meanMatrix *ᵥ τ) - l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) with hδd
  have hδ : δ < 0 := sub_neg.2 hlt
  set Y : ℝ → V → ℝ := fun σ => σ • (l • v) + σ ^ 2 • (w + τ) with hY
  have hYD : ∀ σ, ∀ S ∈ D, Y σ S = σ * (l * v S) + σ ^ 2 * w S := fun σ S hS => by
    simp [hY, hτD S hS]
  have hgain : ∀ᶠ σ : ℝ in 𝓝[>] 0, (∀ S, Y σ S ≤ 1) ∧
      ∀ R ∈ D, 1 - F.evalReal (1 - Y σ) R ≤ Y σ R + δ * v R / 2 * σ ^ 2 := by
    refine (eventually_add_mul_sq_le_one _ _).and ?_
    have : ∀ R, ∀ᶠ σ : ℝ in 𝓝[>] 0, R ∈ D →
        1 - F.evalReal (1 - Y σ) R ≤ Y σ R + δ * v R / 2 * σ ^ 2 := fun R => by
      by_cases hR : R ∈ D
      · have hlt : δ * v R < δ * v R / 2 := by
          nlinarith [mul_neg_of_neg_of_pos hδ (hC.right_pos R hR)]
        filter_upwards [(hw R hR).eventually (gt_mem_nhds hlt), self_mem_nhdsWithin]
          with σ hσ hσ0 _
        rw [hYD σ R hR]
        have := (div_lt_iff₀ (pow_pos (show (0 : ℝ) < σ from hσ0) 2)).1 hσ
        linarith
      · exact Eventually.of_forall fun σ h => absurd h hR
    exact eventually_all.2 this
  obtain ⟨σ₀, hσ₀, hσ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hgain
  have hσ₀' : (0 : ℝ) < σ₀ := hσ₀
  have hloss : ∀ᶠ j in atTop, ∀ R, R ∈ D →
      Y (s j) R + δ * v R / 2 * s j ^ 2 ≤ Y (s (j + 1)) R := by
    refine eventually_all.2 fun R => ?_
    by_cases hR : R ∈ D
    · have h1 : Tendsto (fun j => (s j - s (j + 1)) / s j ^ 2 *
          (l * v R + (s j + s (j + 1)) * w R)) atTop (𝓝 0) := by
        have := hsv.mul (((hsl.add (hsl.comp (tendsto_add_atTop_nat 1))).mul_const
          (w R)).const_add (l * v R))
        simpa using this
      have hneg : 0 < -(δ * v R / 2) := by nlinarith [mul_neg_of_neg_of_pos hδ (hC.right_pos R hR)]
      filter_upwards [h1.eventually (gt_mem_nhds hneg)] with j hj _
      rw [hYD _ R hR, hYD _ R hR]
      have hp := pow_pos (hs0 j) 2
      rw [div_mul_eq_mul_div, div_lt_iff₀ hp] at hj
      nlinarith
    · exact Eventually.of_forall fun σ h => absurd h hR
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hout
  obtain ⟨j, hj⟩ := eventually_atTop.1 (hloss.and (hsl.eventually (gt_mem_nhds hσ₀')))
  have hstart : ∃ N, n₀ ≤ N ∧ ∀ R ∈ D, x (N + j) R ≤ Y (s j) R := by
    have : ∀ᶠ N in atTop, ∀ R, R ∈ D → x (N + j) R ≤ Y (s j) R := by
      refine eventually_all.2 fun R => ?_
      by_cases hR : R ∈ D
      · have hpos : 0 < Y (s j) R := by
          rw [hYD _ R hR]
          have h1 := mul_pos (hs0 j) (mul_pos hl (hC.right_pos R hR))
          have h2 := mul_nonneg (sq_nonneg (s j)) (hw0 R)
          linarith
        filter_upwards [((hxD R hR).comp (tendsto_add_atTop_nat j)).eventually
          (gt_mem_nhds hpos)] with N hN _
        exact hN.le
      · exact Eventually.of_forall fun σ h => absurd h hR
    obtain ⟨N, h1, h2⟩ := (this.and (eventually_ge_atTop n₀)).exists
    exact ⟨N, h2, h1⟩
  obtain ⟨N, hN0, hN⟩ := hstart
  have hind : ∀ n, ∀ R ∈ D, x (n + N + j) R ≤ Y (s (n + j)) R := fun n => by
    induction n with
    | zero => simpa using hN
    | succ n ih =>
      intro R hR
      obtain ⟨g3, g4⟩ := hj (n + j) (Nat.le_add_left _ _)
      obtain ⟨g1, g2⟩ := hσ ⟨hs0 (n + j), g4⟩
      calc x (n + 1 + N + j) R = x (n + N + j + 1) R := by congr 1; omega
        _ ≤ 1 - F.evalReal (fun S => 1 - x (n + N + j) S) R := hxs _ R hR
        _ ≤ 1 - F.evalReal (1 - Y (s (n + j))) R := by
          refine sub_le_sub_left (evalReal_le_of_le_of_meanMatrix_ne_zero
            (fun S => sub_nonneg.2 (g1 S)) fun S hM => ?_) _
          change 1 - Y (s (n + j)) S ≤ 1 - x (n + N + j) S
          refine sub_le_sub_left ?_ _
          by_cases hS : S ∈ D
          · exact ih S hS
          · have e : Y (s (n + j)) S = s (n + j) ^ 2 * τ S := by
              simp [hY, hC.right_eq_zero S hS, hwD S hS]
            rw [e]
            have h1 := hn₀ (n + N + j) (by omega) R hR S hS hM
            have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs0 (n + N + j)).le
              (hsa (show n + j ≤ n + N + j by omega)) 2) (hτ0 S)
            linarith
        _ ≤ Y (s (n + j)) R + δ * v R / 2 * s (n + j) ^ 2 := g2 R hR
        _ ≤ Y (s (n + j + 1)) R := g3 R hR
        _ = Y (s (n + 1 + j)) R := by congr 2; omega
  refine ⟨w R, j, N, fun n => ?_⟩
  rw [← hYD _ R hR]
  exact hind n R hR

omit [DecidableEq V] in
open scoped Classical in
/-- **A critical class above a negligible forcing is negligible one scale up**: if a sub-orbit tends
to zero on the class and is `o(s_n²)` at the rules the class references outside it, then it is
`o(s_n)` on the class, for a scale `s` that is positive, nonincreasing, tends to zero and has
`(s n - s (n + 1)) / s n ^ 2 → 0`. Here the system is probabilistic, the class is a critical class
with a branching production and a Perron pair, and `x ≥ 0`. -/
theorem IsBranchingPerronPair.tendsto_subOrbit_div_zero {D : Set V} {u v : V → ℝ}
    (hC : IsBranchingPerronPair F D u v)
    (hF : F.IsProbabilistic) {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hsa : Antitone s)
    (hsl : Tendsto s atTop (𝓝 0))
    (hsv : Tendsto (fun n => (s n - s (n + 1)) / s n ^ 2) atTop (𝓝 0))
    {x : ℕ → V → ℝ} (hx0 : ∀ n S, 0 ≤ x n S)
    (hxs : ∀ n, ∀ R ∈ D, x (n + 1) R ≤ 1 - F.evalReal (fun S => 1 - x n S) R)
    (hxD : ∀ R ∈ D, Tendsto (fun n => x n R) atTop (𝓝 0))
    (hout : ∀ R ∈ D, ∀ S, S ∉ D → F.meanMatrix R S ≠ 0 →
      Tendsto (fun n => x n S / s n ^ 2) atTop (𝓝 0)) {R : V} (hR : R ∈ D) :
    Tendsto (fun n => x n R / s n) atTop (𝓝 0) := by
  have hB := hC.restrictSystem.2.2.2.2
  have hv := hC.right_pos R hR
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (div_nonneg (hx0 n R) (hs0 n).le), fun a ha => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = a / (2 * v R) := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have hal : l * v R < a := by
    have : l * v R = a / 2 := by rw [hl]; field_simp
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = u ⬝ᵥ (F.meanMatrix *ᵥ fun _ => (1 : ℝ)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact hC.dotProduct_mulVec_one_nonneg
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) / (2 * (c + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεc : ε * c < l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) := by
    have h1 : ε * (c + 1) = l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) / 2 := by rw [hε]; field_simp
    have h2 : 0 < l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) := by positivity
    nlinarith
  obtain ⟨τ, hτ⟩ : ∃ τ : V → ℝ, ∀ S, τ S = if S ∈ D then 0 else ε := ⟨_, fun _ => rfl⟩
  have hτ0 : ∀ S, 0 ≤ τ S := fun S => by rw [hτ]; split_ifs <;> [exact le_rfl; exact hε0.le]
  have hτD : ∀ S ∈ D, τ S = 0 := fun S hS => by rw [hτ, if_pos hS]
  have hlt : u ⬝ᵥ (F.meanMatrix *ᵥ τ) < l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) := by
    have h1 := hC.dotProduct_mulVec_le (a := τ) (b := fun _ => 0) (ε := ε) fun R _ S _ => by
      rw [hτ]; split_ifs <;> linarith
    have h2 : u ⬝ᵥ (F.meanMatrix *ᵥ fun _ => (0 : ℝ)) = 0 := by
      simp [dotProduct, Matrix.mulVec]
    rw [h2, zero_add, ← hc] at h1
    exact h1.trans_lt hεc
  have hout' : ∀ᶠ n in atTop, ∀ R ∈ D, ∀ S, S ∉ D → F.meanMatrix R S ≠ 0 →
      x n S ≤ τ S * s n ^ 2 := by
    have : ∀ R S, ∀ᶠ n in atTop, R ∈ D → S ∉ D → F.meanMatrix R S ≠ 0 →
        x n S ≤ τ S * s n ^ 2 := fun R S => by
      by_cases h : R ∈ D ∧ S ∉ D ∧ F.meanMatrix R S ≠ 0
      · filter_upwards [(hout R h.1 S h.2.1 h.2.2).eventually (gt_mem_nhds hε0)] with n hn _ _ _
        rw [hτ, if_neg h.2.1]
        exact ((div_lt_iff₀ (pow_pos (hs0 n) 2)).1 hn).le
      · exact Eventually.of_forall fun n h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
    filter_upwards [eventually_all.2 fun R => eventually_all.2 fun S => this R S]
      with n hn R hR S hS hM using hn R S hR hS hM
  obtain ⟨w, j, N, hN⟩ := subOrbit_le hC hF hs0 hsa hsl hsv hxs hxD hτ0 hτD hout' hl0 hlt hR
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
/-- **The linear step for a negligible forcing.** On a set `L` of rules whose block has spectral
radius below one, a sub-orbit in the unit cube that is `o(s n)` at the rules referenced outside `L`
is `o(s n)` on `L`, at a positive scale with `s (n + 1) / s n → 1`. Here the system is
probabilistic. -/
theorem tendsto_subOrbit_div_zero_of_blockOn (hF : F.IsProbabilistic) {L : Set V}
    (hρ : spectralRadius ℂ ((Matrix.blockOn F.meanMatrix L).map Complex.ofReal) < 1)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n)
    (hsr : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 1))
    {x : ℕ → V → ℝ} (hx0 : ∀ n S, 0 ≤ x n S) (hx1 : ∀ n S, x n S ≤ 1)
    (hxs : ∀ n, ∀ R ∈ L, x (n + 1) R ≤ 1 - F.evalReal (fun S => 1 - x n S) R)
    (hout : ∀ R ∈ L, ∀ S, S ∉ L → F.meanMatrix R S ≠ 0 →
      Tendsto (fun n => x n S / s n) atTop (𝓝 0))
    {R : V} (hR : R ∈ L) : Tendsto (fun n => x n R / s n) atTop (𝓝 0) := by
  classical
  have hne : Nonempty V := ⟨R⟩
  have hMnn : ∀ i j, 0 ≤ F.meanMatrix i j := F.meanMatrix_nonneg
  have hBnn := Matrix.blockOn_nonneg hMnn L
  obtain ⟨h, q, hh, hq0, hq1, hBh⟩ := DepthTail.exists_contraction hBnn hρ
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 / (1 + q) := ⟨_, rfl⟩
  have hθ1 : 1 < θ := by rw [hθ, lt_div_iff₀ (by linarith)]; linarith
  have hθ0 : 0 < θ := zero_lt_one.trans hθ1
  have hθq : θ * q < 1 := by
    rw [hθ, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  have hstep : ∀ n, ∀ R ∈ L, x (n + 1) R ≤ ∑ S, F.meanMatrix R S * x n S := fun n R hR => by
    refine (hxs n R hR).trans ?_
    have := F.one_sub_evalReal_le hF (y := fun S => 1 - x n S)
      (fun S => sub_nonneg.2 (hx1 n S)) (fun S => sub_le_self _ (hx0 n S)) R
    refine this.trans (le_of_eq ?_)
    change ∑ S, F.meanMatrix R S * (1 - (1 - x n S)) = _
    exact Finset.sum_congr rfl fun S _ => by rw [sub_sub_cancel]
  have hrat : ∀ᶠ n in atTop, s n ≤ θ * s (n + 1) := by
    have h1 : (1 : ℝ) / θ < 1 := by rw [div_lt_one hθ0]; exact hθ1
    filter_upwards [hsr.eventually (lt_mem_nhds h1)] with n hn
    rw [div_lt_div_iff₀ hθ0 (hs0 n)] at hn
    linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hrat
  obtain ⟨o, ho⟩ : ∃ o : ℕ → V → ℝ, ∀ n R, o n R =
      if R ∈ L then ∑ S, if S ∈ L then 0 else F.meanMatrix R S * (x n S / s n) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have ho0 : ∀ n R, 0 ≤ o n R := fun n R => by
    rw [ho]; split_ifs
    · exact Finset.sum_nonneg fun S _ => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (hMnn R S) (div_nonneg (hx0 n S) (hs0 n).le)
    · exact le_rfl
  have hot : ∀ R, Tendsto (fun n => o n R) atTop (𝓝 0) := by
    intro R
    by_cases hR : R ∈ L
    · have hterm : ∀ S, Tendsto (fun n => if S ∈ L then 0 else
          F.meanMatrix R S * (x n S / s n)) atTop (𝓝 0) := by
        intro S
        by_cases hS : S ∈ L
        · simp only [if_pos hS]; exact tendsto_const_nhds
        · simp only [if_neg hS]
          by_cases hM : F.meanMatrix R S = 0
          · simp only [hM, zero_mul]; exact tendsto_const_nhds
          · simpa using (hout R hR S hS hM).const_mul (F.meanMatrix R S)
      have := tendsto_finsetSum Finset.univ fun S (_ : S ∈ Finset.univ) => hterm S
      simp only [Finset.sum_const_zero] at this
      refine this.congr fun n => ?_
      rw [ho, if_pos hR]
    · simp only [ho, if_neg hR]; exact tendsto_const_nhds
  obtain ⟨D, hD⟩ : ∃ D : Matrix V V ℝ, ∀ i j, D i j = θ * Matrix.blockOn F.meanMatrix L i j :=
    ⟨Matrix.of fun i j => θ * Matrix.blockOn F.meanMatrix L i j, fun _ _ => rfl⟩
  have hDnn : ∀ i j, 0 ≤ D i j := fun i j => by rw [hD]; exact mul_nonneg hθ0.le (hBnn i j)
  have hDv : ∀ (y : V → ℝ) i, (D *ᵥ y) i = θ * ∑ j, Matrix.blockOn F.meanMatrix L i j * y j :=
    fun y i => by
      change ∑ j, D i j * y j = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hD]; ring
  have hDh : ∀ i, (D *ᵥ h) i ≤ θ * q * h i := fun i => by
    rw [hDv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBh i) hθ0.le
  obtain ⟨E, hE0, hEs⟩ : ∃ E : ℕ → V → ℝ,
      (E 0 = fun R => if R ∈ L then x n₀ R / s n₀ else 0) ∧
      ∀ k, E (k + 1) = D *ᵥ E k + fun R => θ * o (k + n₀) R :=
    ⟨fun k => Nat.rec (fun R => if R ∈ L then x n₀ R / s n₀ else 0)
      (fun k Ek => D *ᵥ Ek + fun R => θ * o (k + n₀) R) k, rfl, fun _ => rfl⟩
  have hEt : Tendsto E atTop (𝓝 0) := by
    refine DepthTail.tendsto_zero_of_affine hDnn hh hDh (mul_nonneg hθ0.le hq0) hθq hEs ?_
    refine tendsto_pi_nhds.2 fun R => ?_
    have := ((hot R).comp (tendsto_add_atTop_nat n₀)).const_mul θ
    simpa using this
  have hEnn : ∀ k R, 0 ≤ E k R := fun k => by
    induction k with
    | zero =>
      intro R
      rw [hE0]
      change 0 ≤ if R ∈ L then x n₀ R / s n₀ else 0
      split_ifs
      · exact div_nonneg (hx0 _ _) (hs0 _).le
      · exact le_rfl
    | succ k ih =>
      intro R
      rw [hEs]
      change 0 ≤ (D *ᵥ E k) R + θ * o (k + n₀) R
      exact add_nonneg (Finset.sum_nonneg fun S _ => mul_nonneg (hDnn R S) (ih S))
        (mul_nonneg hθ0.le (ho0 _ _))
  have hdom : ∀ k, ∀ R ∈ L, x (k + n₀) R / s (k + n₀) ≤ E k R := fun k => by
    induction k with
    | zero =>
      intro R hR
      rw [hE0, zero_add]
      change x n₀ R / s n₀ ≤ if R ∈ L then x n₀ R / s n₀ else 0
      rw [if_pos hR]
    | succ k ih =>
      intro R hR
      have hsk := hs0 (k + n₀)
      have hsk1 := hs0 (k + n₀ + 1)
      have h2 : ∑ S, F.meanMatrix R S * x (k + n₀) S ≤
          s (k + n₀) * (∑ S, Matrix.blockOn F.meanMatrix L R S * E k S + o (k + n₀) R) := by
        rw [ho, if_pos hR, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hS : S ∈ L
        · rw [if_pos hS, add_zero, Matrix.blockOn_of_mem hR hS]
          have := mul_le_mul_of_nonneg_left (ih S hS) (hMnn R S)
          calc F.meanMatrix R S * x (k + n₀) S
              = s (k + n₀) * (F.meanMatrix R S * (x (k + n₀) S / s (k + n₀))) := by
                field_simp
            _ ≤ s (k + n₀) * (F.meanMatrix R S * E k S) :=
                mul_le_mul_of_nonneg_left this hsk.le
        · rw [if_neg hS, Matrix.blockOn_of_notMem_right hS, zero_mul, zero_add]
          exact le_of_eq (by field_simp)
      have h3 : s (k + n₀) ≤ θ * s (k + n₀ + 1) := hn₀ _ (Nat.le_add_left _ _)
      have h5 : 0 ≤ ∑ S, Matrix.blockOn F.meanMatrix L R S * E k S + o (k + n₀) R :=
        add_nonneg (Finset.sum_nonneg fun S _ => mul_nonneg (hBnn R S) (hEnn k S)) (ho0 _ _)
      rw [show k + 1 + n₀ = k + n₀ + 1 by omega, div_le_iff₀ hsk1, hEs]
      change x (k + n₀ + 1) R ≤ ((D *ᵥ E k) R + θ * o (k + n₀) R) * s (k + n₀ + 1)
      rw [hDv]
      calc x (k + n₀ + 1) R
          ≤ s (k + n₀) * (∑ S, Matrix.blockOn F.meanMatrix L R S * E k S + o (k + n₀) R) :=
            (hstep _ R hR).trans h2
        _ ≤ θ * s (k + n₀ + 1) *
            (∑ S, Matrix.blockOn F.meanMatrix L R S * E k S + o (k + n₀) R) :=
            mul_le_mul_of_nonneg_right h3 h5
        _ = _ := by ring
  have hfin : Tendsto (fun k => x (k + n₀) R / s (k + n₀)) atTop (𝓝 0) :=
    squeeze_zero (fun k => div_nonneg (hx0 _ _) (hs0 _).le) (fun k => hdom k R hR)
      (tendsto_pi_nhds.1 hEt R)
  exact (tendsto_add_atTop_iff_nat n₀).1 hfin

open scoped Classical in
/-- **One critical height, for a negligible sub-orbit.** If a sub-orbit in the unit cube is `o(s n)`
at the rules of critical height at most `j` and on the critical classes of critical height `j + 1`,
it is `o(s n)` at every rule of critical height at most `j + 1`. Here the system is probabilistic of
spectral radius at most one, and the scale `s` is positive with `s (n + 1) / s n → 1`. -/
theorem tendsto_subOrbit_div_zero_of_ruleHeight_le (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1) {j : ℕ} {s : ℕ → ℝ}
    (hs0 : ∀ n, 0 < s n) (hsr : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 1))
    {x : ℕ → V → ℝ} (hx0 : ∀ n S, 0 ≤ x n S) (hx1 : ∀ n S, x n S ≤ 1)
    (hxs : ∀ n R, x (n + 1) R ≤ 1 - F.evalReal (fun S => 1 - x n S) R)
    (hlow : ∀ S, ruleHeight F.meanMatrix S ≤ j → Tendsto (fun n => x n S / s n) atTop (𝓝 0))
    (hcrit : ∀ C, DepthTail.IsCriticalClass F.meanMatrix C →
      (∀ c ∈ C, j + 1 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 1) →
      ∀ c ∈ C, Tendsto (fun n => x n c / s n) atTop (𝓝 0)) :
    ∀ R, ruleHeight F.meanMatrix R ≤ j + 1 → Tendsto (fun n => x n R / s n) atTop (𝓝 0) := by
  classical
  intro R₀ hR₀
  have hne : Nonempty V := ⟨R₀⟩
  have hMnn : ∀ i j, 0 ≤ F.meanMatrix i j := F.meanMatrix_nonneg
  obtain ⟨L, hL⟩ : ∃ L : Set V, ∀ S, S ∈ L ↔ (j + 1 ≤ ruleHeight F.meanMatrix S ∧
      ruleHeight F.meanMatrix S ≤ j + 1 ∧ ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → S ∉ C) :=
    ⟨{S | j + 1 ≤ ruleHeight F.meanMatrix S ∧ ruleHeight F.meanMatrix S ≤ j + 1 ∧
      ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → S ∉ C}, fun _ => Iff.rfl⟩
  have hoff : ∀ S, S ∉ L → ruleHeight F.meanMatrix S ≤ j + 1 →
      Tendsto (fun n => x n S / s n) atTop (𝓝 0) := by
    intro S hSL h2
    by_cases h1 : j + 1 ≤ ruleHeight F.meanMatrix S
    · have hex : ∃ C, DepthTail.IsCriticalClass F.meanMatrix C ∧ S ∈ C := by
        by_contra hcon
        exact hSL ((hL S).2 ⟨h1, by omega, fun C hC hS => hcon ⟨C, hC, hS⟩⟩)
      obtain ⟨C, hC, hSC⟩ := hex
      have htop : ∀ c ∈ C, j + 1 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 1 :=
        fun c hc => ⟨h1.trans (ruleHeight_le_of_reachable hMnn (hC.1.connected c hc S hSC)),
          (ruleHeight_le_of_reachable hMnn (hC.1.connected S hSC c hc)).trans h2⟩
      exact hcrit C hC htop S hSC
    · exact hlow S (by omega)
  have hρ : spectralRadius ℂ ((Matrix.blockOn F.meanMatrix L).map Complex.ofReal) < 1 :=
    DepthTail.spectralRadius_blockOn_notReach_lt_one hMnn hrad fun C hC c hc hcL =>
      ((hL c).1 hcL).2.2 C hC hc
  by_cases hRL : R₀ ∈ L
  · refine tendsto_subOrbit_div_zero_of_blockOn hF hρ hs0 hsr hx0 hx1 (fun n R _ => hxs n R)
      (fun R hR S hS hM0 => ?_) hRL
    exact hoff S hS (Nat.le_of_lt_succ
      (ruleHeight_lt_of_apply_ne_zero F.meanMatrix_nonneg (k := j + 2) (Nat.lt_succ_of_le ((hL R).1
          hR).2.1) hM0))
  · exact hoff R₀ hRL hR₀

open scoped Classical in
/-- The start that marks every rule of critical height at least two: `0` there, `1` elsewhere. In a
probabilistic system `1 - 𝔉^n` of it at `R` is the probability that generation `n` from `R` holds a
rule of critical height at least two. -/
noncomputable def heightLeOneIndicator (M : Matrix V V ℝ) : V → ℝ := fun S => if 2 ≤
    ruleHeight M S then 0 else 1

/-- The start is nonnegative. -/
theorem heightLeOneIndicator_nonneg (M : Matrix V V ℝ) (S : V) : 0 ≤ heightLeOneIndicator M S := by
  unfold heightLeOneIndicator; split_ifs <;> norm_num

/-- The start is at most one. -/
theorem heightLeOneIndicator_le_one (M : Matrix V V ℝ) (S : V) : heightLeOneIndicator M S ≤ 1 := by
  unfold heightLeOneIndicator; split_ifs <;> norm_num

/-- A rule of critical height at most one has no descendant of critical height at least two in any
generation. Here the system is probabilistic. -/
theorem iterate_heightLeOneIndicator_eq_one (hF : F.IsProbabilistic) (n : ℕ) {R : V}
    (hR : ruleHeight F.meanMatrix R ≤ 1) : F.evalReal^[n] (heightLeOneIndicator F.meanMatrix) R =
      1 := by
  induction n generalizing R with
  | zero => simp [heightLeOneIndicator, hR]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := iterate_mem_Icc hF (heightLeOneIndicator_nonneg F.meanMatrix)
      (heightLeOneIndicator_le_one F.meanMatrix) n
    rw [Function.iterate_succ_apply']
    refine le_antisymm (F.evalReal_le_one hF h0 h1 R) ?_
    have h2 := evalReal_le_of_le_of_meanMatrix_ne_zero (F := F) (R := R)
      (a := F.evalReal^[n] (heightLeOneIndicator F.meanMatrix))
      (b := fun _ => 1) (fun _ => zero_le_one) fun S hS =>
        (ih (Nat.le_of_lt_succ
          (ruleHeight_lt_of_apply_ne_zero F.meanMatrix_nonneg (k := 2) (Nat.lt_succ_of_le hR)
              hS))).ge
    refine le_trans (le_of_eq ?_) h2
    have e : F.evalReal (fun _ => 1) R = ∑ k, F.coeff R k * ∏ S, (1 : ℝ) ^ F.exponent R k S :=
      rfl
    rw [e]
    simp [IsProbabilistic.sum_coeff_eq_one hF R]

open scoped Classical in
/-- **Generation `n` holds a rule of critical height at least two with a probability of smaller
order than the scale of the depth tail**: at a rule of critical height at most `j + 1`, that
probability is `o((n + 1) ^ (-(1/2)^j))`, when the spectral radius is at most one and every critical
class has a branching production. Here the system is probabilistic. -/
theorem tendsto_one_sub_iterate_heightLeOneIndicator_div (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) (j : ℕ) :
    ∀ R, ruleHeight F.meanMatrix R ≤ j + 1 →
      Tendsto (fun n => (1 - F.evalReal^[n] (heightLeOneIndicator F.meanMatrix) R) /
        Real.decayScale ((1 / 2 : ℝ) ^ j) n) atTop (𝓝 0) := by
  have hMnn : ∀ i j, 0 ≤ F.meanMatrix i j := F.meanMatrix_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℕ → V → ℝ, ∀ n S, x n S =
    1 - F.evalReal^[n] (heightLeOneIndicator F.meanMatrix) S :=
    ⟨_, fun _ _ => rfl⟩
  have hmem : ∀ n, (∀ S, 0 ≤ F.evalReal^[n] (heightLeOneIndicator F.meanMatrix) S) ∧
      ∀ S, F.evalReal^[n] (heightLeOneIndicator F.meanMatrix) S ≤ 1 := fun n =>
    iterate_mem_Icc hF (heightLeOneIndicator_nonneg F.meanMatrix)
      (heightLeOneIndicator_le_one F.meanMatrix) n
  have hx0 : ∀ n S, 0 ≤ x n S := fun n S => by rw [hx]; exact sub_nonneg.2 ((hmem n).2 S)
  have hx1 : ∀ n S, x n S ≤ 1 := fun n S => by rw [hx]; exact sub_le_self _ ((hmem n).1 S)
  have hxs : ∀ n R, x (n + 1) R ≤ 1 - F.evalReal (fun S => 1 - x n S) R := fun n R => by
    rw [hx, Function.iterate_succ_apply']
    refine le_of_eq ?_
    congr 2
    funext S
    rw [hx, sub_sub_cancel]
  have hxy : ∀ n S, x n S ≤ 1 - F.evalReal^[n] 0 S := fun n S => by
    rw [hx]
    exact sub_le_sub_left (iterate_evalReal_le_iterate_evalReal (fun _ => le_rfl)
      (heightLeOneIndicator_nonneg F.meanMatrix) n S) _
  simp only [← hx]
  induction j with
  | zero =>
    intro R hR
    refine tendsto_const_nhds.congr fun n => ?_
    rw [hx, iterate_heightLeOneIndicator_eq_one hF n hR, sub_self, zero_div]
  | succ j ih =>
    have he : ((1 : ℝ) / 2) ^ (j + 1) = (1 / 2) ^ j / 2 := by rw [pow_succ]; ring
    have hα1 : ((1 : ℝ) / 2) ^ (j + 1) < 1 := by
      rw [he]
      have : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    refine tendsto_subOrbit_div_zero_of_ruleHeight_le hF hrad (j := j + 1)
      (s := Real.decayScale ((1 / 2 : ℝ) ^ (j + 1)))
      (fun n => Real.decayScale_pos _ n) (Real.tendsto_decayScale_succ_div _) hx0 hx1 hxs
        (fun S hS => ?_)
      (fun C hC htop c hc => ?_)
    · have h1 :=
        (ih S hS).mul (Real.tendsto_decayScale_zero (α := (1 / 2 : ℝ) ^ j - (1 / 2) ^ (j + 1))
        (by rw [pow_succ]; have := pow_pos (one_half_pos (α := ℝ)) j; linarith))
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      rw [← Real.decayScale_div_decayScale]
      have h3 := (Real.decayScale_pos ((1 / 2 : ℝ) ^ j) n).ne'
      have h4 := (Real.decayScale_pos ((1 / 2 : ℝ) ^ (j + 1)) n).ne'
      field_simp
    · obtain ⟨u, v, hCC⟩ := IsCriticalClass.exists_isBranchingPerronPair F hC (hBR C hC)
      refine IsBranchingPerronPair.tendsto_subOrbit_div_zero hCC hF
        (fun n => Real.decayScale_pos _ n)
        (Real.decayScale_antitone (pow_pos one_half_pos _).le)
          (Real.tendsto_decayScale_zero (pow_pos one_half_pos _))
        (Real.tendsto_decayScale_sub_succ_div_sq (pow_pos one_half_pos _) hα1) hx0
          (fun n R _ => hxs n R) (fun R _ => ?_)
        (fun R hR S hS hM0 => ?_) hc
      · exact squeeze_zero (fun n => hx0 n R) (fun n => hxy n R)
          (tendsto_one_sub_iterate_zero hF hrad hBR R)
      · simp only [he, Real.decayScale_half_sq]
        refine ih S ?_
        have := ruleHeight_lt_of_exit hMnn hC hR hS (Matrix.reachable_of_apply_pos
          (lt_of_le_of_ne (hMnn R S) (Ne.symm hM0)))
        have := (htop R hR).2
        omega

end PricedGrammars.DepthTail
