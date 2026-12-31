/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Calculus.DyadicRoot
public import PricedGrammars.DerivationLaw.SizeLaw.SizeConstant
import Mathlib.Analysis.Analytic.Constructions
import PricedGrammars.DerivationLaw.SizeLaw.PolynomialSystemAtOne

/-!
# The form of the tree function at `z = 1`, and how a lower series enters a higher one

Let `𝔉` be a polynomial system that finishes, `y(z)` its tree function, `h(R)` the critical height
of a rule and `c` a vector on the rules. The form at one asks that near `z = 1` in the closed unit
disc `y_R(z) = 1 + t g(t)` with `t = (1 − z) ^ (2^{−h(R)})` and `g` analytic at `0`, `g(0) = −c_R`.
This module states the form and three facts that carry it from lower rules to higher ones: read in
the variable of a greater height it is `1 + t² ω(t)` with `ω` analytic; it passes from the open to
the closed disc; and an analytic branch of the system on a set of rules, with negative values at
`0`, is the tree function there.

## Main definitions

* `MonotonePolySystem.HasSeriesAtOne` — the form at one.

## Main results

* `MonotonePolySystem.HasSeriesAtOne.exists_lower` — a series of smaller height enters at the order
  `t²`, with the coefficient `−c_S` when its height is exactly one below and `0` when it is lower
  still.
* `MonotonePolySystem.exists_forall_norm_le_of_forall_norm_lt` — from the open to the closed disc,
  for a system that finishes (`leastSolution = 1`).
* `MonotonePolySystem.exists_treeFunction_eq_of_branch` — an analytic branch with negative values at
  `0` is the tree function, for a system that finishes, on a critical class or on a set of rules
  meeting no critical class, if it is the tree function at the rules referenced from the set and
  outside it.
* `PricedGrammars.DepthTail.IsSizeConstant.pos` — a solution of the recursion of the size constant
  is positive, for a system that finishes with a Perron pair at every critical class.

## Modeling decisions

* The variable `t` is `Complex.dyadicRoot (h R) (1 - z)`, a principal power; at `z = 1` it is `0`.
* The coefficient function `g` is a function on `ℂ` of which only the germ at `0` matters: the
  equation is asked for `|1 − z| < ε` in the closed disc.
* `HasSeriesAtOne` is a statement about one rule and any vector `c`; the recursion of `c` is a
  hypothesis where it is used.

## Scope

* The form is not proved for any rule here.
* Nothing is said about points of the circle other than those near `1`.

## Tags

tree function, Puiseux series, critical class, height, square-root singularity
-/

@[expose] public section

open Filter Matrix PricedGrammars PricedGrammars.DepthTail
open scoped Topology

noncomputable section

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- In a system that finishes, with a Perron pair at every critical class, a solution of the
recursion of the size constant is positive at every rule. -/
theorem IsSizeConstant.pos (hF : F.leastSolution = 1) {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v) {c : V → ℝ} (hc : IsSizeConstant F u v c) (R : V) :
    0 < c R := by
  obtain ⟨c₀, -, hpos, huniq⟩ := exists_isSizeConstant hF huv
  rw [huniq c hc]
  exact hpos R

end PricedGrammars.DepthTail

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] (F : MonotonePolySystem V)

/-- **The form of the tree function at `z = 1`.** For a vector `c` on the rules: there are `g`,
analytic at `0` with `g(0) = −c_R`, and `ε > 0` such that `y_R(z) = 1 + t g(t)`,
`t = (1 − z) ^ (2^{−h(R)})`, at every `z` with `|z| ≤ 1` and `|1 − z| < ε`; `h(R)` is the critical
height of `R`. -/
def HasSeriesAtOne (c : V → ℝ) (R : V) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = -(c R : ℂ) ∧ ∃ ε > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 - z‖ < ε →
    F.treeFunction z R = 1 + Complex.dyadicRoot (ruleHeight F.meanMatrix R) (1 - z) *
      g (Complex.dyadicRoot (ruleHeight F.meanMatrix R) (1 - z))

variable {F}

/-- **A lower series in the variable of a greater height.** If `S` has the form at one with a vector
`c` and its height is below `k`, then near `1` in the closed disc `y_S(z) = 1 + t² ω(t)`,
`t = (1 − z) ^ (2^{−k})`, with `ω` analytic at `0`; `ω(0) = −c_S` if the height of `S` is `k − 1`,
and `ω(0) = 0` if it is smaller. -/
theorem HasSeriesAtOne.exists_lower {c : V → ℝ} {S : V} (h : F.HasSeriesAtOne c S) {k : ℕ}
    (hk : ruleHeight F.meanMatrix S < k) :
    ∃ ω : ℂ → ℂ, AnalyticAt ℂ ω 0 ∧
      ω 0 = (if ruleHeight F.meanMatrix S + 1 = k then -(c S : ℂ) else 0) ∧
      ∃ ε > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 - z‖ < ε →
        F.treeFunction z S =
          1 + Complex.dyadicRoot k (1 - z) ^ 2 * ω (Complex.dyadicRoot k (1 - z)) := by
  obtain ⟨g, hg, hg0, ε, hε, h⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ (k - ruleHeight F.meanMatrix S) = m + 2 := by
    have h2 : 2 ^ 1 ≤ 2 ^ (k - ruleHeight F.meanMatrix S) :=
      Nat.pow_le_pow_right two_pos (by omega)
    exact ⟨2 ^ (k - ruleHeight F.meanMatrix S) - 2, by omega⟩
  refine ⟨fun t => t ^ m * g (t ^ (m + 2)), ?_, ?_, ε, hε, fun z hz hz1 => ?_⟩
  · have hpow : AnalyticAt ℂ (fun t : ℂ => t ^ (m + 2)) 0 := analyticAt_id.pow _
    exact (analyticAt_id.pow m).mul (AnalyticAt.fun_comp (by simpa using hg) hpow)
  · have h0 : (0 : ℂ) ^ (m + 2) = 0 := zero_pow (by omega)
    simp only [h0, hg0]
    split_ifs with hkS
    · have : m = 0 := by
        rw [← hkS, Nat.add_sub_cancel_left] at hm
        omega
      simp [this]
    · have : m ≠ 0 := by
        rintro rfl
        have h4 : 2 ^ 2 ≤ 2 ^ (k - ruleHeight F.meanMatrix S) :=
          Nat.pow_le_pow_right two_pos (by omega)
        omega
      simp [this]
  · rw [h z hz hz1, ← Complex.dyadicRoot_pow hk.le, hm]
    ring

/-- Finitely many statements, each true near `1` in the closed disc, are true together near `1` in
the closed disc. -/
theorem _root_.Complex.exists_forall_norm_le_of_forall_exists {ι : Type*} [Finite ι]
    {P : ι → ℂ → Prop}
    (h : ∀ R, ∃ ε > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 - z‖ < ε → P R z) :
    ∃ ε > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 - z‖ < ε → ∀ R, P R z := by
  have hev : ∀ᶠ z in 𝓝 (1 : ℂ), ∀ R, ‖z‖ ≤ 1 → P R z := by
    refine eventually_all.2 fun R => ?_
    obtain ⟨ε, hε, hR⟩ := h R
    refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun z hz hz1 => hR z hz1 ?_⟩
    rwa [dist_comm, dist_eq_norm] at hz
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, hε, fun z hz hz1 R => hall ?_ R hz⟩
  rwa [dist_comm, dist_eq_norm]

variable (hF : F.leastSolution = 1)
include hF

omit [DecidableEq V] in
/-- **From the open to the closed disc.** In a system that finishes let `g` be analytic at `0`. If
`y_R(z) = 1 + t g(t)`, `y` the tree function and `t = (1 − z) ^ (2^{−k})`, near `1` in the open unit
disc, then also near `1` in the closed one. -/
theorem exists_forall_norm_le_of_forall_norm_lt {R : V} {k : ℕ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ z : ℂ, ‖z‖ < 1 → ‖1 - z‖ < ε → F.treeFunction z R =
      1 + Complex.dyadicRoot k (1 - z) * g (Complex.dyadicRoot k (1 - z))) :
    ∃ ε' > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 - z‖ < ε' → F.treeFunction z R =
      1 + Complex.dyadicRoot k (1 - z) * g (Complex.dyadicRoot k (1 - z)) := by
  obtain ⟨δ, hδ, hgδ⟩ := Metric.eventually_nhds_iff.1 hg.eventually_analyticAt
  obtain ⟨ε₁, hε₁, hroot⟩ := Complex.exists_forall_norm_dyadicRoot_lt k hδ
  refine ⟨min ε ε₁, lt_min hε hε₁, fun z hz hz1 => ?_⟩
  have hzmem : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using hz
  have hcl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rwa [closure_ball _ one_ne_zero]
  have hne : (𝓝[Metric.ball (0 : ℂ) 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hleft : Tendsto (fun w => F.treeFunction w R) (𝓝[Metric.ball (0 : ℂ) 1] z)
      (𝓝 (F.treeFunction z R)) :=
    ((continuous_apply R).tendsto _).comp
      ((continuousOn_treeFunction_closedBall_one hF z hzmem).mono Metric.ball_subset_closedBall)
  have ht : ContinuousAt (fun w : ℂ => Complex.dyadicRoot k (1 - w)) z := by
    refine ContinuousAt.comp' (f := fun w : ℂ => 1 - w) ?_ (by fun_prop)
    refine Complex.continuousAt_dyadicRoot k (Or.inl ?_)
    simpa using (Complex.re_le_norm z).trans hz
  have hgt : ContinuousAt (fun w : ℂ => g (Complex.dyadicRoot k (1 - w))) z :=
    ContinuousAt.comp' (f := fun w : ℂ => Complex.dyadicRoot k (1 - w))
      (hgδ (by simpa using hroot _ (hz1.trans_le (min_le_right _ _)))).continuousAt ht
  have hright := ((continuousAt_const (y := (1 : ℂ))).add (ht.mul hgt)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Metric.ball (0 : ℂ) 1))
  refine tendsto_nhds_unique_of_eventuallyEq hleft hright ?_
  have hnear : ∀ᶠ w in 𝓝 z, ‖1 - w‖ < ε :=
    (by fun_prop : ContinuousAt (fun w : ℂ => ‖1 - w‖) z).eventually_lt_const
      (hz1.trans_le (min_le_left _ _))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with w hw hw1
  exact h w (by simpa using hw) hw1

/-- **A solution is the tree function, at one point.** In a system that finishes let `N` be a
critical class and `‖z‖ < 1`, or a set of rules meeting no critical class and `‖z‖ ≤ 1`. A point `x`
that agrees with the tree function at the rules off `N` referenced from `N`, and on `N` has modulus
at most one and solves `x_R = z 𝔉_R(x)`, is the tree function at `z` on `N`. -/
theorem treeFunction_eq_of_forall_eq_evalComplex {N : Set V} {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hN : IsCriticalClass F.meanMatrix N ∧ ‖z‖ < 1 ∨
      ∀ C, IsCriticalClass F.meanMatrix C → ∀ c ∈ C, c ∉ N) {x : V → ℂ}
    (hoff : ∀ S, S ∉ N → (∃ R ∈ N, 0 < F.meanMatrix R S) → F.treeFunction z S = x S)
    (hx : ∀ R ∈ N, ‖x R‖ ≤ 1) (heq : ∀ R ∈ N, x R = z * F.evalComplex x R) :
    ∀ R ∈ N, F.treeFunction z R = x R := by
  classical
  set Y : V → ℂ := fun S => if S ∈ N then x S else F.treeFunction z S with hYdef
  have hYN : ∀ R ∈ N, Y R = x R := fun R hR => if_pos hR
  have hYoff : ∀ S, S ∉ N → Y S = F.treeFunction z S := fun S hS => if_neg hS
  have hY1 : ∀ R ∈ N, ‖Y R‖ ≤ 1 := fun R hR => by rw [hYN R hR]; exact hx R hR
  have hYeq : ∀ R ∈ N, Y R = z * F.evalComplex Y R := fun R hR => by
    rw [hYN R hR, heq R hR]
    congr 1
    refine evalComplex_congr_of_meanMatrix_pos fun S hS => ?_
    by_cases hSN : S ∈ N
    · exact (hYN S hSN).symm
    · rw [hYoff S hSN, hoff S hSN ⟨R, hR, hS⟩]
  have hY : Y = F.treeFunction z := by
    rcases hN with ⟨hC, hz1⟩ | hN
    · exact eq_treeFunction_of_isCriticalClass hF hC hz1 hYoff hY1 hYeq
    · exact eq_treeFunction_of_forall_notMem hF hN hz hYoff hY1 hYeq
  exact fun R hR => by rw [← hY, hYN R hR]

/-- **An analytic branch is the tree function.** In a system that finishes let `N` be a critical
class or a set of rules meeting no critical class, and `k ≥ 1`. Let `κ(t)` be a point for each `t`
such that
* on `N` it is analytic at `0` with a negative value there, and
  `1 + t κ_R(t) = (1 − t^(2ᵏ)) 𝔉_R(𝟙 + t κ(t))` near `0`;
* at the rules off `N` referenced from `N`, `y_S(z) = 1 + t κ_S(t)`, `y` the tree function and
  `t = (1 − z) ^ (2^{−k})`, near `1` in the closed disc.

Then `y_R(z) = 1 + t κ_R(t)` on `N`, near `1` in the closed disc. -/
theorem exists_treeFunction_eq_of_branch {N : Set V}
    (hN : IsCriticalClass F.meanMatrix N ∨ ∀ C, IsCriticalClass F.meanMatrix C → ∀ c ∈ C, c ∉ N)
    {k : ℕ} (hk : 1 ≤ k) {κ : ℂ → V → ℂ} (hκ : ∀ R ∈ N, AnalyticAt ℂ (fun t => κ t R) 0)
    {c : V → ℝ} (hc : ∀ R ∈ N, 0 < c R) (hκ0 : ∀ R ∈ N, κ 0 R = -(c R : ℂ))
    (heq : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ R ∈ N,
      1 + t * κ t R = (1 - t ^ 2 ^ k) * F.evalComplex (fun S => 1 + t * κ t S) R)
    (hoff : ∃ ε > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 - z‖ < ε → ∀ S, S ∉ N → (∃ R ∈ N, 0 < F.meanMatrix R S) →
      F.treeFunction z S =
        1 + Complex.dyadicRoot k (1 - z) * κ (Complex.dyadicRoot k (1 - z)) S) :
    ∃ ε > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 - z‖ < ε → ∀ R ∈ N, F.treeFunction z R =
      1 + Complex.dyadicRoot k (1 - z) * κ (Complex.dyadicRoot k (1 - z)) R := by
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ R, R ∈ N → ‖t‖ / √2 ≤ t.re → ‖1 + t * κ t R‖ ≤ 1 := by
    refine eventually_all.2 fun R => ?_
    by_cases hR : R ∈ N
    · obtain ⟨δ, hδ, h⟩ :=
        Complex.exists_norm_one_add_mul_le_one (hκ R hR) (hc R hR) (hκ0 R hR)
      exact Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun t ht _ => h t (by simpa using ht)⟩
    · exact Eventually.of_forall fun t h => absurd h hR
  obtain ⟨δ, hδ, hδall⟩ := Metric.eventually_nhds_iff.1 (heq.and hsmall)
  obtain ⟨ε₁, hε₁, hroot⟩ := Complex.exists_forall_norm_dyadicRoot_lt k hδ
  obtain ⟨ε₂, hε₂, hoff⟩ := hoff
  have hpoint : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 - z‖ < min ε₁ ε₂ →
      (IsCriticalClass F.meanMatrix N ∧ ‖z‖ < 1 ∨
        ∀ C, IsCriticalClass F.meanMatrix C → ∀ c ∈ C, c ∉ N) → ∀ R ∈ N, F.treeFunction z R =
      1 + Complex.dyadicRoot k (1 - z) * κ (Complex.dyadicRoot k (1 - z)) R := by
    intro z hz hz1 hN'
    obtain ⟨he, hs⟩ := hδall (y := Complex.dyadicRoot k (1 - z))
      (by simpa using hroot _ (hz1.trans_le (min_le_left _ _)))
    have hre : 0 ≤ (1 - z).re := by simpa using (Complex.re_le_norm z).trans hz
    refine treeFunction_eq_of_forall_eq_evalComplex hF hz hN'
      (x := fun S => 1 + Complex.dyadicRoot k (1 - z) * κ (Complex.dyadicRoot k (1 - z)) S)
      (hoff z hz (hz1.trans_le (min_le_right _ _)))
      (fun R hR => hs R hR (Complex.norm_div_sqrt_two_le_re_dyadicRoot hk hre)) fun R hR => ?_
    have h := he R hR
    rwa [Complex.dyadicRoot_pow_self, sub_sub_cancel] at h
  rcases hN with hC | hN
  · refine Complex.exists_forall_norm_le_of_forall_exists
      (P := fun R z => R ∈ N → F.treeFunction z R =
        1 + Complex.dyadicRoot k (1 - z) * κ (Complex.dyadicRoot k (1 - z)) R) fun R => ?_
    by_cases hR : R ∈ N
    · obtain ⟨ε, hε, h⟩ := exists_forall_norm_le_of_forall_norm_lt hF (hκ R hR)
        (lt_min hε₁ hε₂) fun z hz hz1 => hpoint z hz.le hz1 (Or.inl ⟨hC, hz⟩) R hR
      exact ⟨ε, hε, fun z hz hz1 _ => h z hz hz1⟩
    · exact ⟨1, one_pos, fun _ _ _ h => absurd h hR⟩
  · exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun z hz hz1 => hpoint z hz hz1 (Or.inr hN)⟩

end MonotonePolySystem
