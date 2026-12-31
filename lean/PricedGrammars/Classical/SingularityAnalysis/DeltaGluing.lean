/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.ContourIntegral.DeltaContour

/-!
# Gluing local continuations into a Δ-domain

A function analytic on the open unit disc that continues analytically across every point of the
unit circle other than `1`, and across `1` into a notched ball (a ball about `1` with a closed
cone about the ray `[1, ∞)` removed), extends to a function analytic on a genuine Δ-domain
`Complex.deltaDomain R₂ θ` with `R₂ > 1`, the notch half-angle `θ` being the one at `1`.
This is the hypothesis the Δ-domain transfer theorems of
`PricedGrammars.Classical.SingularityAnalysis.DeltaTransferGeneral` take.

## Main results

* `Complex.norm_div_norm_sub_le_norm_sub` — the radial projection `z ↦ z / ‖z‖` of a point
  outside the open unit disc onto the unit circle does not increase its distance to a point of
  the closed unit disc.
* `Complex.ball_inter_ball_inter_ball_zero_one_nonempty` — two balls centred in the closed unit
  disc that meet also meet inside the open unit disc.
* `Complex.eqOn_ball_inter_ball_of_eqOn_ball_zero_one` — two functions analytic on the
  intersection of two such balls that agree on its part in the open unit disc agree on all of it.
* `Complex.exists_analyticOnNhd_deltaDomain_of_local_extensions` — **the gluing**: `f` analytic on
  the open unit disc, with an analytic continuation on a ball about every circle point `z₀ ≠ 1`
  (agreeing with `f` on the part of the ball in the disc) and an analytic continuation on the
  notched ball `‖z − 1‖ < r`, `(z − 1).re < ‖z − 1‖ cos θ` with `0 < θ < π/2` (agreeing with `f`
  on its part in the disc), has an extension `F` analytic on `deltaDomain R₂ θ` for some
  `R₂ > 1`, equal to `f` on the open unit disc.

## Modeling decisions

* A local continuation at a circle point is a function analytic on a ball about it that agrees
  with `f` where the ball meets the disc; nothing is assumed about how the continuations at
  different points compare. They agree on overlaps by the identity theorem, because every
  intersection of two of the balls used is convex and, when nonempty, meets the disc.
* The notch at `1` is written in the cone form of `Complex.mem_deltaDomain_iff`, so the notched
  ball and the Δ-domain share one half-angle `θ`; the conclusion is at that same `θ`. The balls at
  the other circle points are shrunk inside the cone's complement, so that their overlaps with the
  notched ball are intersections of two balls.
* `0 < θ < π/2` is required at `1`: for `θ ≥ π/2` the notched ball misses the points
  `1 + t e^{iψ}` with `θ' < |ψ| < π/2` and small `t > 0`, which lie outside the closed unit disc
  and inside every Δ-domain of half-angle `θ' < π/2` (the range of the transfer theorems).
* The glued function is defined pointwise by choice (`f` on the disc, the continuation at `1` on
  the notched ball, a chosen circle continuation elsewhere on the union, `0` off it); only its
  values on the Δ-domain and the disc are claimed.

## Scope

* Only existence is claimed: the radius `R₂ > 1` is not quantified (it comes from a compactness
  argument on the circle) and no bound on `F` is given; the growth hypothesis of the transfer
  theorems near `1` has to be supplied separately.
* Uniqueness of the extension on the Δ-domain is not stated here.
* Only the half-angle `θ` of the notch at `1` is used for the Δ-domain; wider half-angles follow
  from the inclusion of Δ-domains, which is not stated here.
* The local continuation hypotheses themselves (for instance for an implicitly defined function)
  are not derived here.

## Tags

Delta-domain, analytic continuation, identity theorem, gluing, singularity analysis

-/

@[expose] public section

open Set Metric Filter
open scoped Topology

noncomputable section

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The radial projection of a point outside the open unit disc onto the unit circle does not
increase its distance to a point of the closed unit disc. -/
theorem norm_div_norm_sub_le_norm_sub {z c : ℂ} (hz : 1 ≤ ‖z‖) (hc : ‖c‖ ≤ 1) :
    ‖z / (‖z‖ : ℂ) - c‖ ≤ ‖z - c‖ := by
  set ρ := ‖z‖ with hρ
  have hρ0 : 0 < ρ := by linarith
  set p := z / (ρ : ℂ) with hp
  have hzp : z = (ρ : ℂ) * p := by
    rw [hp]
    field_simp [ofReal_ne_zero.2 hρ0.ne']
  have hpn : ‖p‖ = 1 := by
    rw [hp, norm_div, norm_real, Real.norm_of_nonneg hρ0.le, div_self hρ0.ne']
  have hp1 : p.re ^ 2 + p.im ^ 2 = 1 := by
    rw [← sq_norm_eq_re_sq_add_im_sq, hpn]
    norm_num
  have hc1 : c.re ^ 2 + c.im ^ 2 ≤ 1 := by
    rw [← sq_norm_eq_re_sq_add_im_sq]
    nlinarith [norm_nonneg c]
  have hdot : p.re * c.re + p.im * c.im ≤ 1 := by
    nlinarith [sq_nonneg (p.re - c.re), sq_nonneg (p.im - c.im)]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq_norm_eq_re_sq_add_im_sq,
    sq_norm_eq_re_sq_add_im_sq]
  rw [hzp]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
  have h1 : 0 ≤ ρ - 1 := by linarith
  have h2 : 0 ≤ ρ + 1 - 2 * (p.re * c.re + p.im * c.im) := by linarith
  have h3 : ρ ^ 2 * (p.re ^ 2 + p.im ^ 2) = ρ ^ 2 := by rw [hp1, mul_one]
  nlinarith [mul_nonneg h1 h2]

/-- Two balls centred in the closed unit disc that meet also meet inside the open unit disc. -/
theorem ball_inter_ball_inter_ball_zero_one_nonempty {a b : ℂ} {r s : ℝ} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) (h : (ball a r ∩ ball b s).Nonempty) :
    (ball a r ∩ ball b s ∩ ball 0 1).Nonempty := by
  obtain ⟨z, hza, hzb⟩ := h
  by_cases hz : ‖z‖ < 1
  · exact ⟨z, ⟨hza, hzb⟩, mem_ball_zero_iff.2 hz⟩
  push Not at hz
  have hp : z / (‖z‖ : ℂ) ∈ ball a r ∩ ball b s := by
    rw [mem_ball, dist_eq_norm] at hza hzb
    exact ⟨by rw [mem_ball, dist_eq_norm]; exact (norm_div_norm_sub_le_norm_sub hz ha).trans_lt hza,
      by rw [mem_ball, dist_eq_norm]; exact (norm_div_norm_sub_le_norm_sub hz hb).trans_lt hzb⟩
  have hcl : z / (‖z‖ : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    have hz0 : 0 < ‖z‖ := by linarith
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_div, norm_real, norm_norm,
      div_self hz0.ne']
  exact mem_closure_iff.1 hcl _ (isOpen_ball.inter isOpen_ball) hp

/-- **The identity theorem on two overlapping balls.** Two functions analytic on the intersection
of two balls centred in the closed unit disc that agree on its part in the open unit disc agree
on the whole intersection. -/
theorem eqOn_ball_inter_ball_of_eqOn_ball_zero_one {g g' : ℂ → E} {a b : ℂ} {r s : ℝ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hg : AnalyticOnNhd ℂ g (ball a r ∩ ball b s))
    (hg' : AnalyticOnNhd ℂ g' (ball a r ∩ ball b s))
    (h : EqOn g g' (ball a r ∩ ball b s ∩ ball 0 1)) : EqOn g g' (ball a r ∩ ball b s) := by
  intro z hz
  obtain ⟨z₀, hz₀, hz₀1⟩ := ball_inter_ball_inter_ball_zero_one_nonempty ha hb ⟨z, hz⟩
  refine hg.eqOn_of_preconnected_of_eventuallyEq hg'
    ((convex_ball a r).inter (convex_ball b s)).isPreconnected hz₀ ?_ hz
  filter_upwards [((isOpen_ball.inter isOpen_ball).inter isOpen_ball).mem_nhds ⟨hz₀, hz₀1⟩]
    with w hw using h hw

/-- **Gluing local continuations into a Δ-domain.** A function analytic on the open unit disc,
with an analytic continuation on a ball about every point `z₀ ≠ 1` of the unit circle and an
analytic continuation on the notched ball `‖z − 1‖ < r`, `(z − 1).re < ‖z − 1‖ cos θ` about `1`
(`0 < θ < π/2`), each agreeing with `f` where its domain meets the disc, extends to a function
analytic on the Δ-domain `deltaDomain R₂ θ` for some `R₂ > 1`, equal to `f` on the disc. -/
theorem exists_analyticOnNhd_deltaDomain_of_local_extensions {f : ℂ → E}
    (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hcirc : ∀ z₀ : ℂ, ‖z₀‖ = 1 → z₀ ≠ 1 → ∃ r > 0, ∃ g : ℂ → E,
      AnalyticOnNhd ℂ g (ball z₀ r) ∧ EqOn f g (ball z₀ r ∩ ball 0 1))
    {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) {g₁ : ℂ → E}
    (hg₁ : AnalyticOnNhd ℂ g₁ (ball 1 r ∩ {z | (z - 1).re < ‖z - 1‖ * Real.cos θ}))
    (hfg₁ : EqOn f g₁ (ball 1 r ∩ {z | (z - 1).re < ‖z - 1‖ * Real.cos θ} ∩ ball 0 1)) :
    ∃ R₂ > 1, ∃ F : ℂ → E, AnalyticOnNhd ℂ F (deltaDomain R₂ θ) ∧ EqOn F f (ball 0 1) := by
  classical
  set A : Set ℂ := {z | (z - 1).re < ‖z - 1‖ * Real.cos θ} with hA
  have hAo : IsOpen A := isOpen_lt (by fun_prop) (by fun_prop)
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  set N : Set ℂ := ball 1 r ∩ A with hN
  have hNo : IsOpen N := isOpen_ball.inter hAo
  -- continuations at the circle points, shrunk into the complement of the cone
  have key : ∀ w : ℂ, ∃ ρ : ℝ, ∃ g : ℂ → E, (‖w‖ = 1 ∧ w ≠ 1 → 0 < ρ) ∧
      (0 < ρ → ‖w‖ = 1) ∧ AnalyticOnNhd ℂ g (ball w ρ) ∧ EqOn f g (ball w ρ ∩ ball 0 1) ∧
      ball w ρ ⊆ A := by
    intro w
    by_cases hw : ‖w‖ = 1 ∧ w ≠ 1
    · obtain ⟨ρ, hρ, g, hg, hfg⟩ := hcirc w hw.1 hw.2
      have hwA : w ∈ A := by
        have hre : (w - 1).re ≤ 0 := by
          rw [sub_re, one_re]
          linarith [re_le_norm w, hw.1]
        have hn : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.2)
        change (w - 1).re < ‖w - 1‖ * Real.cos θ
        nlinarith [mul_pos hn hcos]
      obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 hAo w hwA
      exact ⟨min ρ ε, g, fun _ => lt_min hρ hε, fun _ => hw.1,
        hg.mono (ball_subset_ball (min_le_left _ _)),
        hfg.mono (inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))),
        (ball_subset_ball (min_le_right _ _)).trans hεA⟩
    · refine ⟨0, f, fun h => absurd h hw, fun h => absurd h (lt_irrefl 0), ?_, ?_, ?_⟩ <;>
        simp [ball_zero]
  choose ρ g hρpos hρcirc hg hfg hgA using key
  -- the glued function
  let F : ℂ → E := fun z => if z ∈ ball (0 : ℂ) 1 then f z else if z ∈ N then g₁ z else
    if h : ∃ w, z ∈ ball w (ρ w) then g h.choose z else 0
  have hFf : EqOn F f (ball 0 1) := fun z hz => by simp only [F, if_pos hz]
  -- agreement of the continuation at `1` with each circle continuation
  have h1w : ∀ w, EqOn g₁ (g w) (ball 1 r ∩ ball w (ρ w)) := by
    intro w z hz
    have hw1 : ‖w‖ ≤ 1 := (hρcirc w (pos_of_mem_ball hz.2)).le
    have hsub : ball 1 r ∩ ball w (ρ w) ⊆ N := fun y hy => ⟨hy.1, hgA w hy.2⟩
    refine eqOn_ball_inter_ball_of_eqOn_ball_zero_one (by simp) hw1 (hg₁.mono hsub)
      ((hg w).mono inter_subset_right) ?_ hz
    intro y hy
    rw [← hfg₁ ⟨hsub hy.1, hy.2⟩, hfg w ⟨hy.1.2, hy.2⟩]
  -- agreement of two circle continuations
  have hww : ∀ w w', EqOn (g w) (g w') (ball w (ρ w) ∩ ball w' (ρ w')) := by
    intro w w' z hz
    refine eqOn_ball_inter_ball_of_eqOn_ball_zero_one (hρcirc w (pos_of_mem_ball hz.1)).le
      (hρcirc w' (pos_of_mem_ball hz.2)).le ((hg w).mono inter_subset_left)
      ((hg w').mono inter_subset_right) ?_ hz
    intro y hy
    rw [← hfg w ⟨hy.1.1, hy.2⟩, hfg w' ⟨hy.1.2, hy.2⟩]
  have hFN : EqOn F g₁ N := by
    intro z hz
    by_cases h0 : z ∈ ball (0 : ℂ) 1
    · simp only [F, if_pos h0]
      exact hfg₁ ⟨hz, h0⟩
    · simp only [F, if_neg h0, if_pos hz]
  have hFg : ∀ w, EqOn F (g w) (ball w (ρ w)) := by
    intro w z hz
    by_cases h0 : z ∈ ball (0 : ℂ) 1
    · simp only [F, if_pos h0]
      exact hfg w ⟨hz, h0⟩
    by_cases hzN : z ∈ N
    · simp only [F, if_neg h0, if_pos hzN]
      exact h1w w ⟨hzN.1, hz⟩
    have hex : ∃ w, z ∈ ball w (ρ w) := ⟨w, hz⟩
    simp only [F, if_neg h0, if_neg hzN, dif_pos hex]
    exact hww _ w ⟨hex.choose_spec, hz⟩
  -- analyticity of the glued function on the union of the pieces
  have hFU : AnalyticOnNhd ℂ F (ball 0 1 ∪ N ∪ ⋃ w, ball w (ρ w)) := by
    rintro z ((hz | hz) | hz)
    · exact (hf z hz).congr (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hFf.symm)
    · exact (hg₁ z hz).congr (Filter.eventuallyEq_of_mem (hNo.mem_nhds hz) hFN.symm)
    · obtain ⟨w, hw⟩ := mem_iUnion.1 hz
      exact (hg w z hw).congr
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) (hFg w).symm)
  -- the geometry: a Δ-domain inside the union
  set K : Set ℂ := sphere 0 1 ∩ {w | r / 2 ≤ ‖w - 1‖} with hK
  have hKc : IsCompact K :=
    (isCompact_sphere 0 1).inter_right (isClosed_le continuous_const (by fun_prop))
  have hKW : K ⊆ ⋃ w, ball w (ρ w) := by
    intro w hw
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw.1
    have hwne : w ≠ 1 := by
      intro h
      have := hw.2
      simp only [mem_ofPred_eq, h, sub_self, norm_zero] at this
      linarith
    exact mem_iUnion.2 ⟨w, mem_ball_self (hρpos w ⟨hw1, hwne⟩)⟩
  obtain ⟨δ, hδ, hδW⟩ := hKc.exists_thickening_subset_open
    (isOpen_iUnion fun w => isOpen_ball) hKW
  set η := min δ (r / 2) with hη
  have hη0 : 0 < η := lt_min hδ (by linarith)
  refine ⟨1 + η / 2, by linarith, F, ?_, hFf⟩
  refine hFU.mono ?_
  intro z hz
  rw [mem_deltaDomain_iff hθ0 (by linarith [Real.pi_pos])] at hz
  obtain ⟨hzR, hzA⟩ := hz
  by_cases h0 : ‖z‖ < 1
  · exact Or.inl (Or.inl (mem_ball_zero_iff.2 h0))
  by_cases h1 : ‖z - 1‖ < r
  · exact Or.inl (Or.inr ⟨by rw [mem_ball, dist_eq_norm]; exact h1, hzA⟩)
  push Not at h0 h1
  refine Or.inr (hδW ?_)
  have hz0 : 0 < ‖z‖ := by linarith
  set p := z / (‖z‖ : ℂ) with hp
  have hzp : ‖z - p‖ = ‖z‖ - 1 := by
    have : z - p = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z := by
      rw [hp]
      push_cast
      field_simp [ofReal_ne_zero.2 hz0.ne']
    rw [this, norm_mul, norm_real, Real.norm_of_nonneg, sub_mul, inv_mul_cancel₀ hz0.ne',
      one_mul]
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ h0
  have hpK : p ∈ K := by
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, hp, norm_div, norm_real, norm_norm, div_self hz0.ne']
    · change r / 2 ≤ ‖p - 1‖
      have htri : ‖z - 1‖ ≤ ‖z - p‖ + ‖p - 1‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub z p 1
      have : η ≤ r / 2 := min_le_right _ _
      linarith
  rw [mem_thickening_iff]
  refine ⟨p, hpK, ?_⟩
  rw [dist_eq_norm, hzp]
  have : η ≤ δ := min_le_left _ _
  linarith

end Complex
