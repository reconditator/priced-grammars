/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareScaleChart
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.Analysis.FinitePositiveLowerBound
import PricedGrammars.Pricing.MaskLimitOperator
import PricedGrammars.Pricing.OneReferenceCeiling
import PricedGrammars.Pricing.SolvedChargeParityEmbedding
import PricedGrammars.Pricing.ThomsonEquality

/-!
# A lower bound for the growth of the solved charge on every approach to the wall

On a productive skeleton let shares tend to a closed share vector, a limit in which some shares
vanish. Say that the support of the limit does not *finish* a rule `R` if no derivation from `R`
uses productions of the support alone. The solved charge of such a rule leaves every bound, and this
module bounds it from below at each point of the way, whatever the approach. If the productions off
the support have a normalised total share of at most `ε` at every rule, and every charge is at least
`g > 0`, then `g ≤ √(2ε)·Γ̄(R)` at every rule `R` that the support does not finish. So the solved
charge grows at least like the inverse square root of the vanishing shares, also on an approach that
has no single rate. At unnormalised shares the share scale may exceed one, by at most `δ` say, and
the bound reads `g² ≤ δ·g·Γ̄(R) + ε·Γ̄(R)·(g + Γ̄(R))`.

The reason is short. Among the rules that the support does not finish take one of least solved
charge. Each of its productions in the support references such a rule, so the charge through it is
at least the solved charge of the rule plus `g`; only the vanishing productions can bring the mean
down.

## Main results

On a productive skeleton, at charges of at least `g > 0`:

* `Skeleton.sq_le_mul_chargedLfp_of_not_isMaskProductive` — the bound at unnormalised shares, for
  any sets of kept productions and any rule they do not finish.
* `Skeleton.sq_le_mul_chargedLfp_of_closedShare` — the same with the support of a closed share
  vector as the kept productions.
* `Skeleton.le_sqrt_mul_chargedLfp_of_closedShare` — at share vectors, `g ≤ √(2ε)·Γ̄(R)`.
* `Skeleton.le_sqrt_mul_iSup_chargedLfp_of_closedShare` — at share vectors, `g ≤ √(2ε)·max_R Γ̄(R)`
  when the support of the closed share vector leaves a rule unproductive.
* `Skeleton.tendsto_chargedLfp_atTop_of_not_isProductive_maskSub` — along unnormalised shares that
  tend to a closed share vector the solved charge of each rule that the support does not finish
  tends to infinity.

## Modeling decisions

* The bounds are statements about one vector of shares, so they hold at every point of an approach.
  The closed share vector enters them through its support only.
* The kept productions are given as a set at each rule, and "does not finish" is the negation of
  `Skeleton.IsMaskProductive`, or of productivity of the subgraph on the support.

## Scope

* The bounds are from below. No bound from above in terms of `ε` is proved in this module.
* Nothing is proved here about a rule that the kept productions finish.

## Tags

solved charge, closed share vector, wall, unnormalised shares, rate of divergence
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

section Bound

variable (hG : G.Productive) {γ m : G.ProdFun} {g : ℝ} (hg : 0 < g) (hγ : ∀ S p, g ≤ γ S p)

include hG hg hγ

open Classical in
/-- **A bound from below at any unnormalised shares.** On a productive skeleton, at charges of at
least `g > 0`, let `R` be a rule that the productions in `A` do not finish, let the share scale be
at most `1 + δ`, `δ ≥ 0`, at every rule, and let the shares outside `A` have at every rule a
normalised total of at most `ε`. Then `g² ≤ δ·g·Γ̄(R) + ε·Γ̄(R)·(g + Γ̄(R))`, `Γ̄(R)` the solved
charge of `R` at these shares. -/
theorem sq_le_mul_chargedLfp_of_not_isMaskProductive (hm : G.IsUnnormalizedShares m)
    (A : ∀ S, Finset (G.Production S)) {δ ε : ℝ} (hδ : 0 ≤ δ) (hs : ∀ S, G.shareScale m S ≤ 1 + δ)
    (hε : ∀ S, ∑ p with p ∉ A S, m S p / G.n S ≤ ε) {R : V} (hR : ¬ G.IsMaskProductive A R) :
    g ^ 2 ≤ δ * g * G.chargedLfp γ m R +
      ε * (G.chargedLfp γ m R * (g + G.chargedLfp γ m R)) := by
  have hγ0 : G.IsPositiveCharge γ := fun S p => hg.trans_le (hγ S p)
  let U : Finset V := Finset.univ.filter fun S => ¬ G.IsMaskProductive A S
  have hRU : R ∈ U := by simp [U, hR]
  have hfix := sum_mul_inv_prodCharge_fixed (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ0 hm hG)
  have hpos : ∀ S, 0 < G.chargedLfp γ m S := chargedLfp_pos hG hγ0 hm
  set Γ := G.chargedLfp γ m
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image U Γ ⟨R, hRU⟩
  have hT' : ¬ G.IsMaskProductive A T := (Finset.mem_filter.1 hT).2
  have hy0 := hpos T
  have hn : (0 : ℝ) < G.n T := Nat.cast_pos.2 (G.n_pos T)
  have hmn : ∀ p : G.Production T, 0 < m T p / G.n T := fun p => div_pos (hm T p) hn
  have hgp : ∀ p : G.Production T, g ≤ G.prodCharge γ Γ p := fun p => by
    have := Finset.sum_nonneg fun S (_ : S ∈ Finset.univ) =>
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (G.mult T p S)) (hpos S).le
    simp only [prodCharge]
    linarith [hγ T p]
  have hterm : ∀ p : G.Production T, m T p / G.n T * (G.prodCharge γ Γ p)⁻¹ ≤
      m T p / G.n T * (g + Γ T)⁻¹ + if p ∉ A T then m T p / G.n T * g⁻¹ else 0 := by
    intro p
    by_cases hp : p ∈ A T
    · obtain ⟨S, hS, hSU⟩ : ∃ S, G.mult T p S ≠ 0 ∧ S ∈ U := by
        by_contra hcon
        push Not at hcon
        exact hT' (.step p hp fun S hS => by simpa [U] using hcon S hS)
      have h1 : g + Γ T ≤ G.prodCharge γ Γ p := by
        simp only [prodCharge]
        have h2 : (G.mult T p S : ℝ) * Γ S ≤ ∑ S, (G.mult T p S : ℝ) * Γ S :=
          Finset.single_le_sum (f := fun S => (G.mult T p S : ℝ) * Γ S)
            (fun S _ => mul_nonneg (Nat.cast_nonneg _) (hpos S).le) (Finset.mem_univ S)
        have h3 : (1 : ℝ) ≤ G.mult T p S := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hS
        have h4 := hmin S hSU
        nlinarith [hpos S, hγ T p]
      simp only [hp, not_true_eq_false, if_false, add_zero]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) h1) (hmn p).le
    · rw [if_pos hp]
      have h1 := mul_le_mul_of_nonneg_left (inv_anti₀ hg (hgp p)) (hmn p).le
      have : 0 ≤ m T p / G.n T * (g + Γ T)⁻¹ :=
        mul_nonneg (hmn p).le (inv_nonneg.2 (by linarith))
      linarith
  have heq : ∑ p : G.Production T, m T p / G.n T * (G.prodCharge γ Γ p)⁻¹ = (Γ T)⁻¹ := by
    calc _ = (∑ p : G.Production T, m T p * (G.prodCharge γ Γ p)⁻¹) / G.n T := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ = _ := by rw [hfix T, div_div, mul_comm, ← div_div, div_self hn.ne', one_div]
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hterm p
  rw [heq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← G.shareScale_apply m T,
    ← Finset.sum_filter, ← Finset.sum_mul] at hsum
  have h1 : (Γ T)⁻¹ ≤ (1 + δ) * (g + Γ T)⁻¹ + ε * g⁻¹ := by
    have h2 := mul_le_mul_of_nonneg_right (hε T) (inv_nonneg.2 hg.le)
    have h3 := mul_le_mul_of_nonneg_right (hs T) (inv_nonneg.2 (by linarith : 0 ≤ g + Γ T))
    linarith
  have h2 : g ^ 2 ≤ δ * g * Γ T + ε * (Γ T * (g + Γ T)) := by
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ g * Γ T * (g + Γ T))
    have h4 : (Γ T)⁻¹ * (g * Γ T * (g + Γ T)) = g * (g + Γ T) := by field_simp
    have h5 : ((1 + δ) * (g + Γ T)⁻¹ + ε * g⁻¹) * (g * Γ T * (g + Γ T)) =
        (1 + δ) * (g * Γ T) + ε * (Γ T * (g + Γ T)) := by field_simp
    rw [h4, h5] at h3
    linarith
  have hε0 : 0 ≤ ε := (Finset.sum_nonneg fun p _ => (hmn p).le).trans (hε T)
  have h6 := hmin R hRU
  refine h2.trans (add_le_add (mul_le_mul_of_nonneg_left h6 (mul_nonneg hδ hg.le))
    (mul_le_mul_of_nonneg_left ?_ hε0))
  exact mul_le_mul h6 (by linarith) (by linarith) (hpos R).le

open Classical in
/-- **A bound from below on every approach to a closed share vector.** On a productive skeleton, at
charges of at least `g > 0`, let `m̄` be a closed share vector and `R` a rule that is not productive
on its support. At unnormalised shares whose share scale is at most `1 + δ`, `δ ≥ 0`, and whose
normalised total outside the support is at most `ε` at every rule,
`g² ≤ δ·g·Γ̄(R) + ε·Γ̄(R)·(g + Γ̄(R))`, `Γ̄(R)` the solved charge of `R` at these shares. -/
theorem sq_le_mul_chargedLfp_of_closedShare {mbar : G.ProdFun} (hmbar : G.IsClosedShare mbar)
    (hm : G.IsUnnormalizedShares m) {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hs : ∀ S, G.shareScale m S ≤ 1 + δ)
    (hε : ∀ S, ∑ p with p ∉ G.supportMask mbar S, m S p / G.n S ≤ ε) {R : V}
    (hR : ¬ (G.maskSub hmbar.support).IsProductive R) :
    g ^ 2 ≤ δ * g * G.chargedLfp γ m R +
      ε * (G.chargedLfp γ m R * (g + G.chargedLfp γ m R)) :=
  sq_le_mul_chargedLfp_of_not_isMaskProductive hG hg hγ hm _ hδ hs hε fun h =>
    hR ((G.isProductive_maskSub_iff hmbar.support).2 h)

open Classical in
/-- **The inverse square root of the vanishing shares**: at a share vector with normalised total at
most `ε` outside the support of the closed share vector `m̄` at every rule, `g ≤ √(2ε)·Γ̄(R)` at
every rule `R` that is not productive on the support. Here the skeleton is productive, `g > 0` and
every charge is at least `g`. -/
theorem le_sqrt_mul_chargedLfp_of_closedShare {mbar : G.ProdFun} (hmbar : G.IsClosedShare mbar)
    (hm : G.IsShareVector m) {ε : ℝ}
    (hε : ∀ S, ∑ p with p ∉ G.supportMask mbar S, m S p / G.n S ≤ ε) {R : V}
    (hR : ¬ (G.maskSub hmbar.support).IsProductive R) :
    g ≤ √(2 * ε) * G.chargedLfp γ m R := by
  have h1 := sq_le_mul_chargedLfp_of_closedShare hG hg hγ hmbar hm.1 le_rfl (fun S => by
    rw [shareScale_apply, hm.2 S, div_self (Nat.cast_ne_zero.2 (G.n_ne_zero S)), add_zero]) hε hR
  have h2 := le_chargedLfp_of_forall_terminal_le hG hm (fun S p => hg.trans_le (hγ S p))
    (fun S p _ => hγ S p) R
  have hε0 : 0 ≤ ε := (Finset.sum_nonneg fun p _ =>
    (div_pos (hm.1 R p) (Nat.cast_pos.2 (G.n_pos R))).le).trans (hε R)
  have h3 : 0 < G.chargedLfp γ m R := hg.trans_le h2
  rw [zero_mul, zero_mul, zero_add] at h1
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) h3.le)
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  have h4 : G.chargedLfp γ m R * (g + G.chargedLfp γ m R) ≤ 2 * G.chargedLfp γ m R ^ 2 := by
    nlinarith
  linarith [mul_le_mul_of_nonneg_left h4 hε0]

open Classical in
/-- **The greatest solved charge at every approach to a wall point.** If the support of the closed
share vector `m̄` leaves a rule unproductive, then `g ≤ √(2ε)·max_R Γ̄(R)` at every share vector
with normalised total at most `ε` outside the support at every rule. Here the skeleton is
productive, `g > 0` and every charge is at least `g`. -/
theorem le_sqrt_mul_iSup_chargedLfp_of_closedShare {mbar : G.ProdFun}
    (hmbar : G.IsClosedShare mbar) (hnp : ¬ (G.maskSub hmbar.support).Productive)
    (hm : G.IsShareVector m) {ε : ℝ}
    (hε : ∀ S, ∑ p with p ∉ G.supportMask mbar S, m S p / G.n S ≤ ε) :
    g ≤ √(2 * ε) * ⨆ R, G.chargedLfp γ m R := by
  obtain ⟨R, hR⟩ := not_forall.1 hnp
  exact (le_sqrt_mul_chargedLfp_of_closedShare hG hg hγ hmbar hm hε hR).trans
    (mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range _).bddAbove R) (Real.sqrt_nonneg _))

end Bound

/-- **Divergence rule by rule.** On a productive skeleton, at a positive charge, along unnormalised
shares that tend to a closed share vector `m̄`, the solved charge of every rule that is not
productive on the support of `m̄` tends to infinity. -/
theorem tendsto_chargedLfp_atTop_of_not_isProductive_maskSub (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {mbar : G.ProdFun} (hmbar : G.IsClosedShare mbar) {ι : Type*}
    {l : Filter ι} {m : ι → G.ProdFun} (hm : ∀ i, G.IsUnnormalizedShares (m i))
    (hlim : Tendsto m l (𝓝 mbar)) {R : V} (hR : ¬ (G.maskSub hmbar.support).IsProductive R) :
    Tendsto (fun i => G.chargedLfp γ (m i) R) l atTop := by
  classical
  obtain ⟨g, hg, hg'⟩ := Finite.exists_pos_le_of_forall_pos
    (f := fun i : Σ S, G.Production S => γ i.1 i.2) fun i => hγ _ _
  have hgγ : ∀ S p, g ≤ γ S p := fun S p => hg' ⟨S, p⟩
  have hc : ∀ S p, Tendsto (fun i => m i S p) l (𝓝 (mbar S p)) := fun S p =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim S) p
  refine tendsto_atTop.2 fun B => ?_
  -- a small excess of the scale and a small vanishing share exclude values below `B`
  set B' := max B 1
  have hB' : 0 < B' := lt_max_of_lt_right one_pos
  obtain ⟨d, hd, hdB⟩ : ∃ d : ℝ, 0 < d ∧ d * g * B' + d * (B' * (g + B')) < g ^ 2 := by
    have hD : 0 < g * B' + B' * (g + B') := by positivity
    refine ⟨g ^ 2 / (2 * (g * B' + B' * (g + B'))), by positivity, ?_⟩
    have : g ^ 2 / (2 * (g * B' + B' * (g + B'))) * g * B' +
        g ^ 2 / (2 * (g * B' + B' * (g + B'))) * (B' * (g + B')) = g ^ 2 / 2 := by
      field_simp
    rw [this]
    exact half_lt_self (by positivity)
  have h1 : ∀ᶠ i in l, ∀ S, G.shareScale (m i) S ≤ 1 + d := eventually_all.2 fun S => by
    have h2 : Tendsto (fun i => G.shareScale (m i) S) l (𝓝 1) := by
      have := (tendsto_finsetSum Finset.univ fun p (_ : p ∈ Finset.univ) => hc S p).div_const
        (G.n S : ℝ)
      rwa [hmbar.2 S, div_self (Nat.cast_ne_zero.2 (G.n_ne_zero S))] at this
    exact (h2.eventually (gt_mem_nhds (lt_add_of_pos_right 1 hd))).mono fun _ h => h.le
  have h2 : ∀ᶠ i in l, ∀ S, ∑ p with p ∉ G.supportMask mbar S, m i S p / G.n S ≤ d :=
    eventually_all.2 fun S => by
      have h3 := tendsto_finsetSum (Finset.univ.filter fun p => p ∉ G.supportMask mbar S)
        fun p _ => (hc S p).div_const (G.n S : ℝ)
      have h4 : ∑ p with p ∉ G.supportMask mbar S, mbar S p / G.n S = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have h5 := (Finset.mem_filter.1 hp).2
        rw [mem_supportMask] at h5
        rw [le_antisymm (not_lt.1 h5) (hmbar.1 S p), zero_div]
      rw [h4] at h3
      exact (h3.eventually (gt_mem_nhds hd)).mono fun _ h => h.le
  filter_upwards [h1, h2] with i hi1 hi2
  refine (le_max_left B 1).trans ?_
  by_contra hcon
  push Not at hcon
  have h3 := sq_le_mul_chargedLfp_of_closedShare hG hg hgγ hmbar (hm i) hd.le hi1 hi2 hR
  have h4 := chargedLfp_pos hG hγ (hm i) R
  have h5 : d * g * G.chargedLfp γ (m i) R ≤ d * g * B' := by gcongr
  have h6 : d * (G.chargedLfp γ (m i) R * (g + G.chargedLfp γ (m i) R)) ≤
      d * (B' * (g + B')) := by gcongr
  linarith

end Skeleton

end PricedGrammars
