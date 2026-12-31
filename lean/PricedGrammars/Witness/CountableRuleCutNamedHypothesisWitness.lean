/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCutLowerEnd
public import PricedGrammars.Countable.RuleTruncationSurvivors
public import PricedGrammars.Witness.CountableComputablePresentationWitness
public import PricedGrammars.Witness.CountableLeastFixedPointWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real

/-!
# Witness: the hypotheses of the rule cut's statements, each at a named grammar

The convergence of the lower end of the rule cut, its order with the rescaled cut and the cut at
the kept shares, the convergence of the rescaled cut, and the lower system of the joint bracket each
ask hypotheses on the shares and on the tail stop's charge. For nine of them this module names a
small grammar, a charge, shares, kept sets and, where one is read, a tail stop's charge at which the
hypothesis fails and so does the conclusion, with explicit values. A tenth statement names a grammar
on which the rescaled cuts at the survivors and at the kept productions of the rule truncation
differ, an eleventh shows that the rescaled rule truncations need share scale one, and a twelfth
repeats the ninth hypothesis at kept sets that drop a production.

## Main definitions

* `CountableSkeleton.RuleCutHypothesisWitness.starOverTerminals` — `R_*` with one production
  `⟨R_k⟩` for every `k ≥ 0`, every `R_j` with terminal productions `t_k`, `k ≥ 0`.
* `CountableSkeleton.RuleCutHypothesisWitness.twoTerminals` — one rule, two terminal productions.
* `CountableSkeleton.RuleCutHypothesisWitness.threeRules` — `R_0 → a | ⟨R_1⟩`,
  `R_1 → ⟨R_1⟩ | ⟨R_2⟩`, `R_2 → b | b′`.

## Main results

* `CountableSkeleton.RuleCutHypothesisWitness.starOverTerminals_not_tendsto_ruleCutLowerEnd`
* `CountableSkeleton.RuleCutHypothesisWitness.terminalSkeleton_not_tendsto_of_shareScale_eq_top`
* `CountableSkeleton.RuleCutHypothesisWitness.terminalSkeleton_not_tendsto_of_not_monotone`
* `CountableSkeleton.RuleCutHypothesisWitness.twoTerminals_rescaled_lt_ruleCutLowerEnd`
* `CountableSkeleton.RuleCutHypothesisWitness.terminalRule_keptShares_lt_rescaled`
* `CountableSkeleton.RuleCutHypothesisWitness.twoTerminals_rescaled_lt_of_lt_tailStopCharge`
* `CountableSkeleton.RuleCutHypothesisWitness.twoTerminals_not_tendsto_chargedLfp_rescaled`
* `CountableSkeleton.RuleCutHypothesisWitness.twoTerminals_not_tendsto_rescaled_ruleTruncation`
* `CountableSkeleton.RuleCutHypothesisWitness.threeRules_truncationKept_ne_truncationSurvivors`
* `CountableSkeleton.RuleCutHypothesisWitness.twoTerminals_chargedLfp_lt_lfp_layerPhiAtShares`
* `CountableSkeleton.RuleCutHypothesisWitness.terminalRule_chargedLfp_lt_lfp_layerPhiAtShares`
* `CountableSkeleton.RuleCutHypothesisWitness.twoTerminals_lt_lfp_layerPhiAtShares_of_dropped`

## Modeling decisions

* **The data stand in the statements.** Each statement binds by `let` its skeleton `G`, charge `γ`,
  shares `m`, kept sets `A`, tail stop's charge `g`, indexing `e` or level `N`, as far as it reads
  them, and states hypotheses that hold, the one that fails and the values.
* The rule with infinitely many terminal productions is
  `CountableSkeleton.LeastFixedPointWitness.terminalSkeleton`, the rule with one is
  `CountableSkeleton.ComputablePresentationWitness.terminalRule`.

## Scope

This module is a witness: every grammar in it is hand-built, and nothing here is a result about
every admissible grammar. A statement shows that one hypothesis cannot be dropped while those it
lists hold. It does not show which weaker hypothesis would suffice.

## Tags

witness, countable skeleton, rule cut, lower end, tail stop, rescaled shares, joint bracket, share
scale
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace RuleCutHypothesisWitness

/-- **The star over terminal rules**: `none` is `R_*`, whose production `k` references `R_k` once;
`some j` is `R_j`, whose productions `k : ℕ` are terminal. -/
abbrev starOverTerminals : CountableSkeleton (Option ℕ) where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult o k := o.elim (Finsupp.single (some k) 1) fun _ => 0

/-- **One rule with two terminal productions.** -/
abbrev twoTerminals : CountableSkeleton Unit where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := 0

/-- **Three rules in a row**: `R_0 → a | ⟨R_1⟩`, `R_1 → ⟨R_1⟩ | ⟨R_2⟩`, `R_2 → b | b′`; at `R_0` and
`R_1` the production `true` is `⟨R_1⟩`. -/
abbrev threeRules : CountableSkeleton (Fin 3) where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R p := if R = 2 then 0 else if p then Finsupp.single 1 1
    else if R = 0 then 0 else Finsupp.single 2 1

/-- **The positive rule floor (RF) is needed for the limit of the lower end.** On the rules `R_*`
and `R_j`, where the `k`-th production of `R_*` references `R_k` at charge and share `2^{−(k+1)}`
and the `k`-th production of `R_j` is terminal at charge one and share `2^{−(k+1)}`, let the kept
sets hold every production of `R_*` at every `N` and those of `R_j` from `N = j + 1` on, and charge
the tail stop `1` at `R_*` and `2^{−(j+1)}` at `R_j`. The skeleton is productive, the charge
positive, the shares a share profile, and (RF) fails. The lower end at `R_*` is `0` at every `N`,
and the least fixed point there is at least `1`. -/
theorem starOverTerminals_not_tendsto_ruleCutLowerEnd :
    let G := starOverTerminals
    let γ : ∀ R, G.Production R → ℝ≥0 := fun o (k : ℕ) => o.elim (2⁻¹ ^ (k + 1)) fun _ => 1
    let m : ∀ R, G.Production R → ℝ≥0∞ := fun _ (k : ℕ) => 2⁻¹ ^ (k + 1)
    let A : ℕ → ∀ R, Set (G.Production R) := fun N o => o.elim Set.univ fun j => {_k | j < N}
    let g : ℕ → Option ℕ → ℝ≥0 := fun _ o => o.elim 1 fun j => 2⁻¹ ^ (j + 1)
    G.Productive ∧ (∀ R p, 0 < γ R p) ∧ G.IsShareProfile m ∧ ¬ G.HasPositiveRuleFloor γ m ∧
      (∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) ∧ (∀ R p, ∃ N, p ∈ A N R) ∧
      Monotone g ∧ (∀ R, 0 < g 0 R) ∧ (∀ N R p, p ∉ A N R → g N R ≤ γ R p) ∧
      (∀ N, G.ruleCutLowerEnd γ m (A N) (g N) none = 0) ∧ 1 ≤ G.chargedLfp γ m none ∧
      ¬ Tendsto (fun N => G.ruleCutLowerEnd γ m (A N) (g N) none) atTop
        (𝓝 (G.chargedLfp γ m none)) := by
  intro G γ m A g
  have hgeo : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) = 1 := by
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hpos : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≠ 0 := fun k => by simp
  have hfin : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≠ ⊤ := fun k => by simp
  have hpcN : ∀ (x : Option ℕ → ℝ≥0∞) (k : ℕ),
      G.prodCharge γ x (R := none) k = 2⁻¹ ^ (k + 1) + x (some k) := fun x k => by
    simp [prodCharge, G, γ, ← ENNReal.inv_pow]
  have hpcS : ∀ (x : Option ℕ → ℝ≥0∞) (j k : ℕ), G.prodCharge γ x (R := some j) k = 1 :=
    fun x j k => by simp [prodCharge, G, γ]
  -- the lower end vanishes at the rule `none`
  have hL0 : ∀ N, G.ruleCutLowerEnd γ m (A N) (g N) none = 0 := by
    intro N
    let y : Option ℕ → ℝ≥0∞ := fun o => o.elim 0 fun k => if k < N then 1 else 2⁻¹ ^ (k + 1)
    have hy : G.ruleCutLowerEnd γ m (A N) (g N) ≤ y := by
      refine chargedLfp_le_of_isSupersolution fun o => ?_
      rw [← inv_inv (G.withTailStop.chargedPhiAtShares _ _ y o),
        inv_withTailStop_chargedPhiAtShares_apply]
      cases o with
      | none =>
        suffices h : ∑' p, (G.keptShares m (A N) none p / G.prodCharge γ y p +
            (A N none)ᶜ.indicator (m none) p / g N none) = ⊤ by
          rw [h, ENNReal.inv_top]
          exact zero_le
        refine top_unique ?_
        calc (⊤ : ℝ≥0∞) = ∑' _k : ℕ, (2⁻¹ : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero
              (by simp)).symm
          _ ≤ ∑' k : ℕ, (G.keptShares m (A N) none (k + N) / G.prodCharge γ y (k + N) +
              (A N none)ᶜ.indicator (m none) (k + N) / g N none) := by
            refine ENNReal.tsum_le_tsum fun k => le_add_right ?_
            rw [hpcN]
            simp only [keptShares_apply, A, Option.elim, Set.indicator_univ, m, y,
              show ¬ (k + N < N) by omega, if_false]
            rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)), ← two_mul,
              ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
          _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective N) _
      | some k =>
        by_cases hk : k < N
        · have hyk : y (some k) = 1 := by simp [y, hk]
          have hS : ∑' p, (G.keptShares m (A N) (some k) p / G.prodCharge γ y p) = 1 := by
            simp only [hpcS, div_one, keptShares_apply, A, Option.elim, hk, Set.ofPred_true,
              Set.indicator_univ, m]
            exact hgeo
          rw [hyk, ENNReal.inv_le_one, ENNReal.tsum_add, hS]
          exact le_self_add
        · have hyk : y (some k) = 2⁻¹ ^ (k + 1) := by simp [y, hk]
          have hT : ∑' p, (A N (some k))ᶜ.indicator (m (some k)) p / g N (some k) =
              (2⁻¹ ^ (k + 1))⁻¹ := by
            simp only [A, Option.elim, hk, Set.ofPred_false, Set.compl_empty, Set.indicator_univ,
              m, g, div_eq_mul_inv]
            rw [ENNReal.tsum_mul_right, hgeo, one_mul]
            push_cast
            rfl
          rw [hyk, ENNReal.inv_le_iff_inv_le, ENNReal.tsum_add, hT]
          exact le_add_left le_rfl
    exact le_antisymm ((hy none).trans_eq rfl) zero_le
  have hΓS : ∀ k, G.chargedLfp γ m (some k) = 1 := fun k => by
    have h := congrFun (chargedPhiAtShares_chargedLfp γ m) (some k)
    rw [chargedPhiAtShares_apply] at h
    simp only [hpcS, div_one, m] at h
    rw [hgeo, inv_one] at h
    exact h.symm
  have hΓ1 : 1 ≤ G.chargedLfp γ m none := by
    conv_rhs => rw [← chargedPhiAtShares_chargedLfp γ m]
    rw [chargedPhiAtShares_apply, ENNReal.one_le_inv]
    simp only [hpcN, hΓS]
    calc ∑' k : ℕ, m none k / (2⁻¹ ^ (k + 1) + 1) ≤ ∑' k : ℕ, m none k :=
          ENNReal.tsum_le_tsum fun k =>
            ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' le_add_self)
      _ = 1 := hgeo
  have hSprod : ∀ j, G.IsProductive (some j) := fun j =>
    .step (R := some j) (0 : ℕ) fun S h => by simp [G] at h
  refine ⟨fun o => ?_, fun o p => ?_,
    ⟨fun _ p => ⟨pos_iff_ne_zero.2 (hpos p), hfin p⟩, fun _ => hgeo⟩, fun hRF => ?_,
    fun N N' hNN' o => ?_, fun o p => ?_, fun _ _ _ => le_rfl, fun o => ?_,
    fun N o p hp => ?_, hL0, hΓ1, fun h => ?_⟩
  · cases o with
    | none =>
      refine .step (R := none) (0 : ℕ) fun S h => ?_
      cases S with
      | none => simp [G] at h
      | some j => exact hSprod j
    | some j => exact hSprod j
  · cases o with
    | none => exact pow_pos (by norm_num) _
    | some _ => simp [γ]
  · refine hRF none (top_unique ?_)
    have h1 : ∀ k, m none k / (γ none k : ℝ≥0∞) = 1 := fun k => by
      simp only [m, γ, Option.elim]
      rw [ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
      exact ENNReal.div_self (hpos k) (hfin k)
    rw [tsum_congr h1, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  · cases o with
    | none => exact subset_rfl
    | some j =>
      intro p hp
      simp only [A, Option.elim, Set.mem_ofPred_eq] at hp ⊢
      omega
  · cases o with
    | none => exact ⟨0, Set.mem_univ _⟩
    | some j => exact ⟨j + 1, by simp [A]⟩
  · cases o <;> simp [g]
  · cases o with
    | none => exact absurd (Set.mem_univ p) hp
    | some j =>
      simp only [g, γ, Option.elim]
      exact pow_le_one₀ (by simp) (by norm_num)
  · have h0 : Tendsto (fun N => G.ruleCutLowerEnd γ m (A N) (g N) none) atTop (𝓝 0) := by
      simp only [hL0]
      exact tendsto_const_nhds
    have := tendsto_nhds_unique h h0
    rw [this] at hΓ1
    exact absurd hΓ1 (by simp)

/-- **A finite share scale is needed for the limit of the lower end.** One rule with terminal
productions of charge `2^k`, `k ≥ 0`, at share one each, the first `N` kept, the tail stop's charge
one: productive, under a charge floor, at unnormalised shares of share scale `∞` with the positive
rule floor (RF). The lower end is `0` at every `N`, and the least fixed point is `1/2`. -/
theorem terminalSkeleton_not_tendsto_of_shareScale_eq_top :
    let G := LeastFixedPointWitness.terminalSkeleton
    let γ : ∀ R, G.Production R → ℝ≥0 := fun _ (k : ℕ) => 2 ^ k
    let m : ∀ R, G.Production R → ℝ≥0∞ := fun _ _ => 1
    let A : ℕ → ∀ R, Set (G.Production R) := fun N _ => {k : ℕ | k < N}
    let g : ℕ → Unit → ℝ≥0 := fun _ _ => 1
    G.Productive ∧ G.HasChargeFloor γ ∧ G.IsUnnormalizedShares m ∧
      (∀ R, G.shareScale m R = ⊤) ∧ G.HasPositiveRuleFloor γ m ∧
      (∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) ∧ (∀ R p, ∃ N, p ∈ A N R) ∧
      Monotone g ∧ (∀ R, 0 < g 0 R) ∧ (∀ N R p, g N R ≤ γ R p) ∧
      (∀ N, G.ruleCutLowerEnd γ m (A N) (g N) () = 0) ∧ G.chargedLfp γ m () = 2⁻¹ ∧
      ¬ Tendsto (fun N => G.ruleCutLowerEnd γ m (A N) (g N) ()) atTop
        (𝓝 (G.chargedLfp γ m ())) := by
  intro G γ m A g
  have hpc : ∀ (x : Unit → ℝ≥0∞) (k : ℕ), G.prodCharge γ x (R := ()) k = 2 ^ k :=
    fun x k => by simp [prodCharge, G, γ]
  -- the series of the shares over the charges is `2`
  have hser : ∑' k : ℕ, m () k / (2 : ℝ≥0∞) ^ k = 2 := by
    have h : ∀ k : ℕ, m () k / (2 : ℝ≥0∞) ^ k = 2⁻¹ ^ k := fun k => by
      simp only [m, one_div, ENNReal.inv_pow]
    rw [tsum_congr h, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  -- the tail share is `⊤` at every kept set
  have htail : ∀ N, G.tailShare m (A N) () = ⊤ := fun N => by
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ∑' _k : ℕ, (1 : ℝ≥0∞) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ ≤ ∑' k : ℕ, (A N ())ᶜ.indicator (m ()) (k + N) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          rw [Set.indicator_of_mem (show k + N ∉ A N () from fun h => by
            have h' : k + N < N := h
            omega)]
      _ ≤ G.tailShare m (A N) () :=
          ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective N) _
  have hL0 : ∀ N, G.ruleCutLowerEnd γ m (A N) (g N) () = 0 := by
    intro N
    refine le_antisymm ((chargedLfp_le_of_isSupersolution (y := 0) fun R => ?_) ()) zero_le
    rw [withTailStop_chargedPhiAtShares_apply, htail]
    simp [g]
  have hΓ : G.chargedLfp γ m () = 2⁻¹ := by
    have hconst : ∀ x, G.chargedPhiAtShares γ m x = G.chargedPhiAtShares γ m 0 := fun x => by
      funext R
      simp only [chargedPhiAtShares_apply, hpc]
    rw [le_antisymm (chargedLfp_le_of_isSupersolution (hconst _).le)
      (chargedPhiAtShares_zero_le_chargedLfp γ m), chargedPhiAtShares_apply]
    simp only [hpc]
    rw [hser]
  refine ⟨fun R => .step (R := R) (0 : ℕ) fun S h => by simp [G] at h,
    ⟨1, one_pos, fun _ k => one_le_pow₀ (by norm_num)⟩, fun _ _ => ⟨by simp [m], by simp [m]⟩,
    fun R => ?_, fun R => by
      have hcoe : ∀ k : ℕ, ((γ () k : ℝ≥0) : ℝ≥0∞) = 2 ^ k := fun k => by
        rw [show γ () k = (2 : ℝ≥0) ^ k from rfl, ENNReal.coe_pow, ENNReal.coe_ofNat]
      change ∑' k : ℕ, m () k / (γ () k : ℝ≥0∞) ≠ ⊤
      simp only [hcoe]
      rw [hser]
      exact ENNReal.ofNat_ne_top,
    fun N N' hNN' R k hk => lt_of_lt_of_le hk hNN', fun R k => ⟨k + 1, Nat.lt_succ_self _⟩,
    fun _ _ _ => le_rfl, fun _ => one_pos, fun N R k => one_le_pow₀ (by norm_num), hL0, hΓ,
    fun h => ?_⟩
  · rw [shareScale_apply]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  · have h0 : Tendsto (fun N => G.ruleCutLowerEnd γ m (A N) (g N) ()) atTop (𝓝 0) := by
      simp only [hL0]
      exact tendsto_const_nhds
    have := tendsto_nhds_unique h h0
    rw [hΓ] at this
    exact absurd this (by simp)

/-- **The tail stop's charges must be nondecreasing in `N` for the limit of the lower end.** One
rule with terminal productions of charge one at the shares `2^{−(k+1)}`, `k ≥ 0`, the first `N`
kept, the tail stop charged `4^{−N}` at `N`: productive, under a charge floor, at a share profile
with the positive rule floor (RF). The lower end is at most `2·2^{−N}`, and the least fixed point is
`1`. -/
theorem terminalSkeleton_not_tendsto_of_not_monotone :
    let G := LeastFixedPointWitness.terminalSkeleton
    let γ : ∀ R, G.Production R → ℝ≥0 := fun _ _ => 1
    let m : ∀ R, G.Production R → ℝ≥0∞ := fun _ (k : ℕ) => 2⁻¹ ^ (k + 1)
    let A : ℕ → ∀ R, Set (G.Production R) := fun N _ => {k : ℕ | k < N}
    let g : ℕ → Unit → ℝ≥0 := fun N _ => 4⁻¹ ^ N
    G.Productive ∧ G.HasChargeFloor γ ∧ G.IsShareProfile m ∧ (∀ R, G.shareScale m R ≠ ⊤) ∧
      G.HasPositiveRuleFloor γ m ∧
      (∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) ∧ (∀ R p, ∃ N, p ∈ A N R) ∧
      ¬ Monotone g ∧ (∀ N R, 0 < g N R) ∧ (∀ N R p, g N R ≤ γ R p) ∧
      G.chargedLfp γ m () = 1 ∧ (∀ N, G.ruleCutLowerEnd γ m (A N) (g N) () ≤ 2 * 2⁻¹ ^ N) ∧
      ¬ Tendsto (fun N => G.ruleCutLowerEnd γ m (A N) (g N) ()) atTop
        (𝓝 (G.chargedLfp γ m ())) := by
  intro G γ m A g
  have hgeo : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1 := by
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hpc : ∀ (x : Unit → ℝ≥0∞) (k : ℕ), G.prodCharge γ x (R := ()) k = 1 :=
    fun x k => by simp [prodCharge, G, γ]
  have hscale : ∀ R, G.shareScale m R = 1 := fun R => hgeo
  have hΓ : G.chargedLfp γ m () = 1 := by
    rw [← congrFun (chargedPhiAtShares_chargedLfp γ m) (), chargedPhiAtShares_apply]
    simp only [hpc, div_one]
    rw [show ∑' k : ℕ, m () k = 1 from hgeo, inv_one]
  have hL : ∀ N, G.ruleCutLowerEnd γ m (A N) (g N) () ≤ 2 * 2⁻¹ ^ N := by
    intro N
    rw [ruleCutLowerEnd, ← congrFun (chargedPhiAtShares_chargedLfp _ _) (),
      withTailStop_chargedPhiAtShares_apply]
    have ht : (2⁻¹ : ℝ≥0∞) ^ (N + 1) ≤ G.tailShare m (A N) () := by
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum N)
      exact (Set.indicator_of_mem (show N ∈ (A N ())ᶜ from lt_irrefl N) (m ())).symm
    calc _ ≤ (G.tailShare m (A N) () / (g N () : ℝ≥0∞))⁻¹ := ENNReal.inv_le_inv.mpr le_add_self
      _ ≤ ((2⁻¹ : ℝ≥0∞) ^ (N + 1) / (g N () : ℝ≥0∞))⁻¹ :=
          ENNReal.inv_le_inv.mpr (ENNReal.div_le_div_right ht _)
      _ = 2 * 2⁻¹ ^ N := by
          have h2 : (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by simp
          have h4 : (4⁻¹ : ℝ≥0) = 2⁻¹ * 2⁻¹ := by
            rw [← mul_inv]; norm_num
          simp only [g]
          rw [h2, ← ENNReal.coe_pow, ← ENNReal.coe_div (by positivity),
            ← ENNReal.coe_inv (by positivity), ← ENNReal.coe_pow, ← ENNReal.coe_ofNat,
            ← ENNReal.coe_mul, ENNReal.coe_inj, h4, mul_pow, pow_succ]
          field_simp
  have h0 : Tendsto (fun N : ℕ => 2 * (2⁻¹ : ℝ≥0∞) ^ N) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)) (Or.inr ENNReal.ofNat_ne_top)
  refine ⟨fun R => .step (R := R) (0 : ℕ) fun S h => by simp [G] at h,
    ⟨1, one_pos, fun _ _ => le_rfl⟩,
    ⟨fun _ k => ⟨ENNReal.pow_pos (by norm_num) _, ENNReal.pow_ne_top (by simp)⟩, hscale⟩,
    fun R => by rw [hscale]; exact ENNReal.one_ne_top, fun R => ?_,
    fun N N' h R k hk => lt_of_lt_of_le hk h, fun R k => ⟨k + 1, Nat.lt_succ_self _⟩, fun h => ?_,
    fun N R => pow_pos (by norm_num) N, fun N R p => pow_le_one₀ zero_le
      (inv_le_one_of_one_le₀ (by norm_num : (1 : ℝ≥0) ≤ 4)),
    hΓ, hL, fun h => ?_⟩
  · change ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) / ((1 : ℝ≥0) : ℝ≥0∞) ≠ ⊤
    simp only [ENNReal.coe_one, div_one]
    rw [hgeo]
    exact ENNReal.one_ne_top
  · have h01 := h (zero_le_one : (0 : ℕ) ≤ 1) ()
    simp only [g, pow_zero, pow_one] at h01
    exact absurd h01 (not_le.mpr (inv_lt_one_of_one_lt₀ (by norm_num)))
  · rw [hΓ] at h
    exact absurd (le_of_tendsto_of_tendsto' h h0 hL) (by norm_num)

/-- **Share scale at least one is needed for the lower end below the rescaled cut.** One rule with
two terminal productions of charge one at shares `1/4` each, one of them kept, the tail stop's
charge one: the lower end is `2` and the rescaled cut's least fixed point is `1`. -/
theorem twoTerminals_rescaled_lt_ruleCutLowerEnd :
    let G := twoTerminals
    let γ : ∀ R, G.Production R → ℝ≥0 := fun _ _ => 1
    let m : ∀ R, G.Production R → ℝ≥0∞ := fun _ _ => 4⁻¹
    let A : ∀ R, Set (G.Production R) := fun _ => {true}
    let g : Unit → ℝ≥0 := fun _ => 1
    (∀ R, G.shareScale m R = 2⁻¹) ∧ (∀ R p, g R ≤ γ R p) ∧
      G.ruleCutLowerEnd γ m A g () = 2 ∧
      G.chargedLfp γ
        (fun R p => G.keptShares m A R p / G.shareScale (G.keptShares m A) R) () = 1 := by
  intro G
  dsimp only
  have hconst : ∀ (K : CountableSkeleton Unit) (γ : ∀ R, K.Production R → ℝ≥0)
      (m : ∀ R, K.Production R → ℝ≥0∞),
      (∀ x, K.chargedPhiAtShares γ m x = K.chargedPhiAtShares γ m 0) →
        K.chargedLfp γ m = K.chargedPhiAtShares γ m 0 := fun K γ m h =>
    le_antisymm (chargedLfp_le_of_isSupersolution (h _).le)
      (chargedPhiAtShares_zero_le_chargedLfp γ m)
  have hpc : ∀ (γ : ∀ R, G.Production R → ℝ≥0) (x : Unit → ℝ≥0∞) (p : G.Production ()),
      G.prodCharge γ x p = γ () p := fun γ x p => by simp [prodCharge, G]
  have hb : ∀ f : G.Production () → ℝ≥0∞, ∑ p, f p = f true + f false := fun f =>
    Fintype.sum_bool f
  have h4 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  refine ⟨fun _ => ?_,
    fun _ _ => le_rfl, ?_, ?_⟩
  · rw [shareScale_apply, tsum_fintype, hb]
    exact h4
  · have hL := hconst G.withTailStop (G.tailStopCharge (fun _ _ => 1) fun _ => 1)
      (G.tailStopShares (fun _ _ => 4⁻¹) fun _ => {true}) fun x => by
        funext R
        simp only [withTailStop_chargedPhiAtShares_apply, hpc]
    rw [ruleCutLowerEnd, hL, withTailStop_chargedPhiAtShares_apply]
    simp only [hpc, tailShare, keptShares_apply, tsum_fintype]
    simp only [hb, Set.indicator_apply]
    simp [h4]
  · have hk : G.shareScale (G.keptShares (fun _ _ => 4⁻¹) fun _ => {true}) () = 4⁻¹ := by
      rw [shareScale_apply, tsum_fintype]
      simp [keptShares_apply, Set.indicator_apply]
    rw [hconst G _ _ fun x => by funext R; simp only [chargedPhiAtShares_apply, hpc],
      chargedPhiAtShares_apply, hk]
    simp only [hpc, tsum_fintype]
    simp only [hb, keptShares_apply, Set.indicator_apply]
    simp [ENNReal.div_self (show (4 : ℝ≥0∞)⁻¹ ≠ 0 by simp) (show (4 : ℝ≥0∞)⁻¹ ≠ ⊤ by simp)]

/-- **A kept share scale at most one is needed for the rescaled cut below the cut.** One rule with
one terminal production of charge one at share `2`, kept: the rescaled cut's least fixed point is
`1` and the cut's is `1/2`. -/
theorem terminalRule_keptShares_lt_rescaled :
    let G := ComputablePresentationWitness.terminalRule
    let γ : ∀ R, G.Production R → ℝ≥0 := fun _ _ => 1
    let m : ∀ R, G.Production R → ℝ≥0∞ := fun _ _ => 2
    let A : ∀ R, Set (G.Production R) := fun _ => Set.univ
    G.Productive ∧ G.HasChargeFloor γ ∧ G.IsUnnormalizedShares m ∧
      (∀ R, G.shareScale (G.keptShares m A) R = 2) ∧
      G.chargedLfp γ
        (fun R p => G.keptShares m A R p / G.shareScale (G.keptShares m A) R) () = 1 ∧
      G.chargedLfp γ (G.keptShares m A) () = 2⁻¹ ∧
      ¬ G.chargedLfp γ (fun R p => G.keptShares m A R p / G.shareScale (G.keptShares m A) R) ≤
        G.chargedLfp γ (G.keptShares m A) := by
  intro G
  dsimp only
  have hs : ∀ R, G.shareScale (G.keptShares (fun _ _ => 2) fun _ => Set.univ) R = 2 := fun R => by
    simp [shareScale_apply, keptShares_apply, G]
  have h1 : G.chargedLfp (fun _ _ => 1) (fun R p => G.keptShares (fun _ _ => 2) (fun _ => Set.univ)
      R p / G.shareScale (G.keptShares (fun _ _ => 2) fun _ => Set.univ) R) () = 1 := by
    rw [← congrFun (chargedPhiAtShares_chargedLfp _ _) (), chargedPhiAtShares_apply, hs]
    simp [prodCharge, keptShares_apply, G, ENNReal.div_self]
  have h2 : G.chargedLfp (fun _ _ => 1) (G.keptShares (fun _ _ => 2) fun _ => Set.univ) () =
      2⁻¹ := by
    rw [← congrFun (chargedPhiAtShares_chargedLfp _ _) (), chargedPhiAtShares_apply]
    simp [prodCharge, keptShares_apply, G]
  refine ⟨fun R => .step (R := R) () fun S h => by simp [G] at h, ⟨1, one_pos, fun _ _ => le_rfl⟩,
    fun _ _ => ⟨by norm_num, by norm_num⟩, hs, h1, h2, fun h => ?_⟩
  have := h ()
  rw [h1, h2] at this
  norm_num at this

/-- **The tail stop's charge must be at most every kept charge for the lower end to be at most the
rescaled cut.** One rule with two terminal productions at share `1/2` each, the kept one charged
`1/2` and
the dropped one `1`, the tail stop's charge `1`: the lower end is `2/3` and the rescaled cut's least
fixed point is `1/2`. -/
theorem twoTerminals_rescaled_lt_of_lt_tailStopCharge :
    let G := twoTerminals
    let γ : ∀ R, G.Production R → ℝ≥0 := fun _ (p : Bool) => cond p 2⁻¹ 1
    let m : ∀ R, G.Production R → ℝ≥0∞ := fun _ _ => 2⁻¹
    let A : ∀ R, Set (G.Production R) := fun _ => {true}
    let g : Unit → ℝ≥0 := fun _ => 1
    G.Productive ∧ G.HasChargeFloor γ ∧ G.IsShareProfile m ∧ (∀ R, G.shareScale m R = 1) ∧
      (∀ R p, p ∉ A R → g R ≤ γ R p) ∧ ¬ (∀ R p, p ∈ A R → g R ≤ γ R p) ∧
      G.ruleCutLowerEnd γ m A g () = 2 / 3 ∧
      G.chargedLfp γ
        (fun R p => G.keptShares m A R p / G.shareScale (G.keptShares m A) R) () = 2⁻¹ := by
  intro G
  dsimp only
  have hconst : ∀ (K : CountableSkeleton Unit) (γ : ∀ R, K.Production R → ℝ≥0)
      (m : ∀ R, K.Production R → ℝ≥0∞),
      (∀ x, K.chargedPhiAtShares γ m x = K.chargedPhiAtShares γ m 0) →
        K.chargedLfp γ m = K.chargedPhiAtShares γ m 0 := fun K γ m h =>
    le_antisymm (chargedLfp_le_of_isSupersolution (h _).le)
      (chargedPhiAtShares_zero_le_chargedLfp γ m)
  have hpc : ∀ (γ : ∀ R, G.Production R → ℝ≥0) (x : Unit → ℝ≥0∞) (p : G.Production ()),
      G.prodCharge γ x p = γ () p := fun γ x p => by simp [prodCharge, G]
  have hb : ∀ f : G.Production () → ℝ≥0∞, ∑ p, f p = f true + f false := fun f =>
    Fintype.sum_bool f
  have hs : ∀ R, G.shareScale (fun _ _ => 2⁻¹) R = 1 := fun R => by
    rw [shareScale_apply, tsum_fintype, hb]
    exact ENNReal.inv_two_add_inv_two
  refine ⟨fun R => .step (R := R) false fun S h => by simp [G] at h,
    ⟨2⁻¹, by norm_num, fun _ p => by cases p <;> simp⟩,
    ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, hs⟩, hs, fun _ p hp => ?_, fun h => ?_, ?_, ?_⟩
  · cases p
    · simp
    · simp at hp
  · have h1 : (1 : ℝ≥0) ≤ 2⁻¹ := h () true rfl
    exact absurd h1 (not_le.mpr (inv_lt_one_of_one_lt₀ (by norm_num)))
  · have hL := hconst G.withTailStop (G.tailStopCharge (fun _ (p : Bool) => cond p 2⁻¹ 1)
      fun _ => 1) (G.tailStopShares (fun _ _ => 2⁻¹) fun _ => {true}) fun x => by
        funext R
        simp only [withTailStop_chargedPhiAtShares_apply, hpc]
    rw [ruleCutLowerEnd, hL, withTailStop_chargedPhiAtShares_apply]
    simp only [hpc, tailShare, keptShares_apply, tsum_fintype]
    simp only [hb, Set.indicator_apply]
    simp only [Set.mem_singleton_iff, ↓reduceIte, cond_true, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, ENNReal.coe_inv, ENNReal.coe_ofNat, reduceCtorEq, cond_false,
      ENNReal.coe_one, div_one, add_zero, Set.mem_compl_iff, not_true_eq_false, zero_add]
    have h1 : (1 + 2⁻¹ : ℝ≥0∞) = ((1 + 2⁻¹ : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
    have h2 : (2 / 3 : ℝ≥0∞) = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div (by norm_num)]; rfl
    rw [ENNReal.div_self (by simp) (by simp), h1, ← ENNReal.coe_inv (by positivity), h2,
      ENNReal.coe_inj]
    norm_num
  · have hk : G.shareScale (G.keptShares (fun _ _ => 2⁻¹) fun _ => {true}) () = 2⁻¹ := by
      rw [shareScale_apply, tsum_fintype]
      simp [keptShares_apply, Set.indicator_apply]
    rw [hconst G _ _ fun x => by funext R; simp only [chargedPhiAtShares_apply, hpc],
      chargedPhiAtShares_apply, hk]
    simp only [hpc, tsum_fintype]
    simp only [hb, keptShares_apply, Set.indicator_apply]
    simp only [Set.mem_singleton_iff, ↓reduceIte, cond_true, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, ENNReal.coe_inv, ENNReal.coe_ofNat, reduceCtorEq, ENNReal.zero_div,
      cond_false, ENNReal.coe_one, div_one, add_zero, inv_inj]
    rw [ENNReal.div_self (by simp) (by simp), one_div, inv_inv]

/-- **Share scale one is needed for the limit of the rescaled cut.** One rule with two terminal
productions of charge one at shares `1/4` each, both kept at every `N`: the rescaled cut's least
fixed point is `1` at every `N`, and the least fixed point is `2`.

Kept, though the proof does not read it: `N ≤ N′`, in the clause that the kept sets grow. The list
repeats the property as the clause asks it, so that the reader sees that only one hypothesis of the
clause is missing. -/
theorem twoTerminals_not_tendsto_chargedLfp_rescaled :
    let G := twoTerminals
    let γ : ∀ R, G.Production R → ℝ≥0 := fun _ _ => 1
    let m : ∀ R, G.Production R → ℝ≥0∞ := fun _ _ => 4⁻¹
    let A : ℕ → ∀ R, Set (G.Production R) := fun _ _ => Set.univ
    G.Productive ∧ G.HasChargeFloor γ ∧ G.IsUnnormalizedShares m ∧
      (∀ R, G.shareScale m R = 2⁻¹) ∧
      (∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) ∧ (∀ R p, ∃ N, p ∈ A N R) ∧
      (∀ N, G.chargedLfp γ
        (fun R p => G.keptShares m (A N) R p / G.shareScale (G.keptShares m (A N)) R) () = 1) ∧
      G.chargedLfp γ m () = 2 ∧
      ¬ Tendsto (fun N => G.chargedLfp γ
        (fun R p => G.keptShares m (A N) R p / G.shareScale (G.keptShares m (A N)) R) ()) atTop
        (𝓝 (G.chargedLfp γ m ())) := by
  intro G
  dsimp only
  have h4 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have hs : ∀ R, G.shareScale (fun _ _ => 4⁻¹) R = 2⁻¹ := fun R => by
    rw [shareScale_apply, tsum_fintype, Fintype.sum_bool]
    exact h4
  have hk : G.keptShares (fun _ _ => 4⁻¹) (fun _ => Set.univ) = fun _ _ => 4⁻¹ := by
    funext R p
    simp [keptShares_apply]
  have hr : ∀ N, G.chargedLfp (fun _ _ => 1) (fun R p => G.keptShares (fun _ _ => 4⁻¹)
      ((fun _ _ => Set.univ : ℕ → ∀ R, Set (G.Production R)) N) R p /
        G.shareScale (G.keptShares (fun _ _ => 4⁻¹)
          ((fun _ _ => Set.univ : ℕ → ∀ R, Set (G.Production R)) N)) R) () = 1 := fun N => by
    simp only [hk]
    rw [← congrFun (chargedPhiAtShares_chargedLfp _ _) (), chargedPhiAtShares_apply, hs,
      tsum_fintype, Fintype.sum_bool]
    simp only [prodCharge, G, Finsupp.support_zero, Finset.sum_empty, add_zero, ENNReal.coe_one,
      div_one]
    rw [ENNReal.div_eq_inv_mul, inv_inv, ← mul_add, h4,
      ENNReal.mul_inv_cancel (by simp) (by simp), inv_one]
  have hΓ : G.chargedLfp (fun _ _ => 1) (fun _ _ => 4⁻¹) () = 2 := by
    rw [← congrFun (chargedPhiAtShares_chargedLfp _ _) (), chargedPhiAtShares_apply,
      tsum_fintype, Fintype.sum_bool]
    simp only [prodCharge, G, Finsupp.support_zero, Finset.sum_empty, add_zero, ENNReal.coe_one,
      div_one]
    rw [h4, inv_inv]
  refine ⟨fun R => .step (R := R) true fun S h => by simp [G] at h, ⟨1, one_pos, fun _ _ => le_rfl⟩,
    fun _ _ => ⟨by norm_num, by norm_num⟩, hs, fun _ _ _ _ => subset_rfl,
    fun _ _ => ⟨0, Set.mem_univ _⟩, hr, hΓ, fun h => ?_⟩
  rw [hΓ] at h
  exact absurd (tendsto_nhds_unique tendsto_const_nhds (Tendsto.congr hr h)) (by norm_num)

/-- **Share scale one is needed for the rescaled rule truncations.** One rule with two terminal
productions of charge one at the shares `1/4` each: at every indexing `e` of the rule neither the
rescaled cut at the survivors, nor the one at the productions whose references are productive within
the level, nor the rule truncation restricted to the rules productive within the level converges to
the least fixed point, which is `2`. From the index of the rule on, each has the value `1`. -/
theorem twoTerminals_not_tendsto_rescaled_ruleTruncation (e : Unit → ℕ) :
    let G := twoTerminals
    let γ : ∀ R, G.Production R → ℝ≥0 := fun _ _ => 1
    let m : ∀ R, G.Production R → ℝ≥0∞ := fun _ _ => 4⁻¹
    G.Productive ∧ G.HasChargeFloor γ ∧ G.IsUnnormalizedShares m ∧
      (∀ R, G.shareScale m R = 2⁻¹) ∧ G.chargedLfp γ m () = 2 ∧
      ¬ Tendsto (fun N => G.chargedLfp γ (fun R p =>
          G.keptShares m (G.truncationSurvivors e N) R p /
            G.shareScale (G.keptShares m (G.truncationSurvivors e N)) R) ()) atTop
        (𝓝 (G.chargedLfp γ m ())) ∧
      ¬ Tendsto (fun N => G.chargedLfp γ (fun R p =>
          G.keptShares m (G.truncationKept e N) R p /
            G.shareScale (G.keptShares m (G.truncationKept e N)) R) ()) atTop
        (𝓝 (G.chargedLfp γ m ())) ∧
      ¬ Tendsto (fun N : {N : ℕ // G.IsProductiveWithin e N ()} =>
          (G.truncationRestriction e N.1).chargedLfp (fun R p => γ R.1 p.1)
            (fun R p => m R.1 p.1 / G.shareScale (G.keptShares m (G.truncationKept e N.1)) R.1)
              ⟨(), N.2⟩) atTop (𝓝 (G.chargedLfp γ m ())) := by
  intro G γ m
  obtain ⟨hP, hfl, hm, hs, -, -, h1, hΓ, -⟩ := twoTerminals_not_tendsto_chargedLfp_rescaled
  have hnoref : ∀ R (p : G.Production R) S, G.mult R p S = 0 := fun _ _ _ => rfl
  have hall : ∀ A : ∀ R, Set (G.Production R), (∀ R p, p ∈ A R) → G.chargedLfp γ (fun R p =>
      G.keptShares m A R p / G.shareScale (G.keptShares m A) R) () = 1 := fun A hA => by
    rw [show A = fun _ => Set.univ from funext fun R => Set.eq_univ_of_forall (hA R)]
    exact h1 0
  have hsurv : ∀ N, e () ≤ N → ∀ R p, p ∈ G.truncationSurvivors e N R :=
    fun N hN R p => ⟨hN, fun S h => absurd (hnoref R p S) h⟩
  have hkept : ∀ N R p, p ∈ G.truncationKept e N R := fun N R p S h => absurd (hnoref R p S) h
  have h12 : ∀ {ι : Type} {l : Filter ι} [l.NeBot] {f : ι → ℝ≥0∞}, (∀ᶠ i in l, f i = 1) →
      ¬ Tendsto f l (𝓝 (G.chargedLfp γ m ())) := by
    intro ι l _ f hf h
    rw [show G.chargedLfp γ m () = 2 from hΓ] at h
    exact absurd (tendsto_nhds_unique (tendsto_const_nhds.congr' (hf.mono fun _ hi => hi.symm)) h)
      (by norm_num)
  refine ⟨hP, hfl, hm, hs, hΓ, h12 (eventually_atTop.2 ⟨e (), fun N hN => hall _ (hsurv N hN)⟩),
    h12 (Eventually.of_forall fun N => hall _ (hkept N)), ?_⟩
  obtain ⟨N₀, hN₀⟩ := (hP ()).exists_isProductiveWithin (e := e)
  have : Nonempty {N : ℕ // G.IsProductiveWithin e N ()} := ⟨⟨N₀, hN₀⟩⟩
  exact h12 (Eventually.of_forall fun N =>
    (chargedLfp_truncationRestriction (N := N.1) γ m ⟨(), N.2⟩).trans (hall _ (hkept N.1)))

/-- **The rescaled cuts at the kept productions of the rule truncation and at its survivors
differ.** On `R_0 → a | ⟨R_1⟩`, `R_1 → ⟨R_1⟩ | ⟨R_2⟩`, `R_2 → b | b′`, indexed `0`, `1`, `2`, at
equal shares `1/2`, the charge one and the level `1`: productive, under a charge floor, at a share
profile, `R_0` productive within the level. At `R_0` the first is `1` and the second `2`. -/
theorem threeRules_truncationKept_ne_truncationSurvivors :
    let G := threeRules
    let γ : ∀ R, G.Production R → ℝ≥0 := fun _ _ => 1
    let m : ∀ R, G.Production R → ℝ≥0∞ := fun _ _ => 2⁻¹
    let e : Fin 3 → ℕ := Fin.val
    let N : ℕ := 1
    G.IsShareProfile m ∧ G.HasChargeFloor γ ∧ G.Productive ∧ G.IsProductiveWithin e N 0 ∧
      G.chargedLfp γ (fun R p => G.keptShares m (G.truncationKept e N) R p /
        G.shareScale (G.keptShares m (G.truncationKept e N)) R) 0 = 1 ∧
      G.chargedLfp γ (fun R p => G.keptShares m (G.truncationSurvivors e N) R p /
        G.shareScale (G.keptShares m (G.truncationSurvivors e N)) R) 0 = 2 := by
  intro G
  dsimp only
  have hpc : ∀ (x : Fin 3 → ℝ≥0∞) (R : Fin 3) (p : Bool), G.prodCharge (fun _ _ => 1) x (R := R) p =
      1 + if R = 2 then 0 else if p then x 1 else if R = 0 then 0 else x 2 := fun x R p => by
    rcases p <;> fin_cases R <;> simp [prodCharge, G]
  have hwithin : ∀ R, G.IsProductiveWithin Fin.val 1 R → R = 0 := fun R h => by
    induction h with
    | @step R hR p _ ih =>
      fin_cases R
      · rfl
      · rcases p
        · exact absurd (ih 2 (by simp [G])) (by decide)
        · exact absurd (ih 1 (by simp [G])) (by decide)
      · exact absurd hR (by decide)
  have hP2 : G.IsProductive 2 := .step (R := 2) true fun S h => by simp [G] at h
  have hdiv : (2⁻¹ : ℝ≥0∞) / 2⁻¹ = 1 := ENNReal.div_self (by simp) (by simp)
  refine ⟨⟨fun _ _ => ⟨by simp, by simp⟩, fun R => ?_⟩, ⟨1, one_pos, fun _ _ => le_rfl⟩,
    fun R => ?_,
    .step (by decide) false fun S h => by simp [G] at h, ?_, ?_⟩
  · rw [shareScale_apply, tsum_bool, ENNReal.inv_two_add_inv_two]
  · fin_cases R
    · exact .step (R := 0) false fun S h => by simp [G] at h
    · refine .step (R := 1) false fun S h => ?_
      have hS : S = 2 := by by_contra hne; simp [G, hne] at h
      exact hS ▸ hP2
    · exact hP2
  · have hk : ∀ p, p ∈ G.truncationKept Fin.val 1 0 ↔ p = false := fun p => by
      rcases p
      · simp [truncationKept, G]
      · simp only [truncationKept, Set.mem_ofPred_eq, reduceCtorEq, iff_false, not_forall]
        exact ⟨1, by simp [G], fun h => absurd (hwithin 1 h) (by decide)⟩
    rw [← congrFun (chargedPhiAtShares_chargedLfp _ _) 0, chargedPhiAtShares_apply, tsum_bool,
      shareScale_apply, tsum_bool]
    simp [keptShares_apply, hk, hpc, hdiv]
  · set z := G.chargedLfp (fun _ _ => 1) (fun R p => G.keptShares (fun _ _ => 2⁻¹)
      (G.truncationSurvivors Fin.val 1) R p / G.shareScale (G.keptShares (fun _ _ => 2⁻¹)
        (G.truncationSurvivors Fin.val 1)) R)
    have hfix : ∀ R, z R = G.chargedPhiAtShares (fun _ _ => 1) (fun R p => G.keptShares
        (fun _ _ => 2⁻¹) (G.truncationSurvivors Fin.val 1) R p / G.shareScale (G.keptShares
          (fun _ _ => 2⁻¹) (G.truncationSurvivors Fin.val 1)) R) z R := fun R =>
      (congrFun (chargedPhiAtShares_chargedLfp _ _) R).symm
    clear_value z
    have h0 : ∀ p, p ∈ G.truncationSurvivors Fin.val 1 0 := fun p => by
      rcases p <;> simp [truncationSurvivors, G, Finsupp.single_apply_ne_zero]
    have h1 : ∀ p, p ∈ G.truncationSurvivors Fin.val 1 1 ↔ p = true := fun p => by
      rcases p <;> simp [truncationSurvivors, G, Finsupp.single_apply_ne_zero]
    have hz1 : z 1 = 1 + z 1 := by
      conv_lhs => rw [hfix 1, chargedPhiAtShares_apply, tsum_bool, shareScale_apply, tsum_bool]
      simp [keptShares_apply, h1, hpc, hdiv]
    have hz1top : z 1 = ⊤ := by
      by_contra hne
      lift z 1 to ℝ≥0 using hne with t
      have : (t : ℝ≥0∞) = ((1 + t : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_add, ENNReal.coe_one]; exact hz1
      exact (lt_add_of_pos_left t one_pos).ne (ENNReal.coe_injective this)
    rw [hfix 0, chargedPhiAtShares_apply, tsum_bool, shareScale_apply, tsum_bool]
    simp [keptShares_apply, h0, hpc, hz1top, ENNReal.inv_two_add_inv_two]

/-- **Share scale at most one is needed for the lower system.** One rule of index `1` with two
terminal productions of charge one at share one each, both kept, the tail stop's charge one: at the
level `0` the lower system's least fixed point is `1`, above the least fixed point `1/2`.

Kept, though the proof does not read it: `N ≤ N′`, in the clause that the kept sets grow. The list
repeats the property as the clause asks it, so that the reader sees that only one hypothesis of the
clause is missing. -/
theorem twoTerminals_chargedLfp_lt_lfp_layerPhiAtShares :
    let G := twoTerminals
    let γ : ∀ R, G.Production R → ℝ≥0 := fun _ _ => 1
    let m : ∀ R, G.Production R → ℝ≥0∞ := fun _ _ => 1
    let g : Unit → ℝ≥0 := fun _ => 1
    let A : ℕ → ∀ R, Set (G.Production R) := fun _ _ => Set.univ
    let e : Unit → ℕ := fun _ => 1
    G.Productive ∧ G.HasChargeFloor γ ∧ G.IsUnnormalizedShares m ∧
      (∀ R, G.shareScale m R = 2) ∧ (∀ R, 0 < g R) ∧ (∀ R p, g R ≤ γ R p) ∧
      (∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) ∧ (∀ R p, ∃ N, p ∈ A N R) ∧
      G.chargedLfp γ m () = 2⁻¹ ∧
      ∀ N, OrderHom.lfp (G.withTailStop.layerPhiAtShares (G.tailStopCharge γ g)
          (G.tailStopShares m (A N)) {R | 0 < e R} (fun R => (g R : ℝ≥0∞))) () = 1 ∧
        ¬ OrderHom.lfp (G.withTailStop.layerPhiAtShares (G.tailStopCharge γ g)
          (G.tailStopShares m (A N)) {R | 0 < e R} (fun R => (g R : ℝ≥0∞))) ≤
          G.chargedLfp γ m := by
  intro G
  dsimp only
  classical
  have hΓ : G.chargedLfp (fun _ _ => 1) (fun _ _ => 1) () = 2⁻¹ := by
    rw [← congrFun (chargedPhiAtShares_chargedLfp _ _) (), chargedPhiAtShares_apply,
      tsum_fintype, Fintype.sum_bool]
    simp [prodCharge, G, one_add_one_eq_two]
  have hlo : ∀ N, OrderHom.lfp (G.withTailStop.layerPhiAtShares
      (G.tailStopCharge (fun _ _ => 1) fun _ => 1)
      (G.tailStopShares (fun _ _ => 1) ((fun _ _ => Set.univ : ℕ → ∀ R, Set (G.Production R)) N))
      {R | 0 < (fun _ => 1 : Unit → ℕ) R} (fun R => (((fun _ => 1 : Unit → ℝ≥0) R : ℝ≥0)
        : ℝ≥0∞))) () = 1 := fun N => by
    generalize hF : {R | 0 < (fun _ => 1 : Unit → ℕ) R} = F
    have hmem : () ∈ F := by rw [← hF]; exact Nat.one_pos
    rw [← OrderHom.map_lfp, layerPhiAtShares_apply, Set.piecewise_eq_of_mem _ _ _ hmem]
    simp
  refine ⟨fun R => .step (R := R) true fun S h => by simp [G] at h, ⟨1, one_pos, fun _ _ => le_rfl⟩,
    fun _ _ => ⟨by norm_num, by norm_num⟩, fun R => ?_, fun _ => one_pos, fun _ _ => le_rfl,
    fun _ _ _ _ => subset_rfl, fun _ _ => ⟨0, Set.mem_univ _⟩, hΓ,
    fun N => ⟨hlo N, fun h => ?_⟩⟩
  · rw [shareScale_apply, tsum_fintype, Fintype.sum_bool, one_add_one_eq_two]
  · have := h ()
    rw [hlo N, hΓ] at this
    norm_num at this

/-- **The tail stop's charge must be at most every charge of its rule for the lower system.** One
rule of index `1` with one terminal production of charge `1/2` at share one, kept, the tail stop's
charge one: at the level `0` the lower system's least fixed point is `1`, above the least fixed
point `1/2`.

Kept, though the proof does not read it: `N ≤ N′`, in the clause that the kept sets grow. The list
repeats the property as the clause asks it, so that the reader sees that only one hypothesis of the
clause is missing. -/
theorem terminalRule_chargedLfp_lt_lfp_layerPhiAtShares :
    let G := ComputablePresentationWitness.terminalRule
    let γ : ∀ R, G.Production R → ℝ≥0 := fun _ _ => 2⁻¹
    let m : ∀ R, G.Production R → ℝ≥0∞ := fun _ _ => 1
    let g : Unit → ℝ≥0 := fun _ => 1
    let A : ℕ → ∀ R, Set (G.Production R) := fun _ _ => Set.univ
    let e : Unit → ℕ := fun _ => 1
    G.Productive ∧ G.HasChargeFloor γ ∧ G.IsShareProfile m ∧ (∀ R, G.shareScale m R ≤ 1) ∧
      (∀ R, 0 < g R) ∧ (∀ N R p, p ∉ A N R → g R ≤ γ R p) ∧ ¬ (∀ R p, g R ≤ γ R p) ∧
      (∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) ∧ (∀ R p, ∃ N, p ∈ A N R) ∧
      G.chargedLfp γ m () = 2⁻¹ ∧
      ∀ N, OrderHom.lfp (G.withTailStop.layerPhiAtShares (G.tailStopCharge γ g)
          (G.tailStopShares m (A N)) {R | 0 < e R} (fun R => (g R : ℝ≥0∞))) () = 1 ∧
        ¬ OrderHom.lfp (G.withTailStop.layerPhiAtShares (G.tailStopCharge γ g)
          (G.tailStopShares m (A N)) {R | 0 < e R} (fun R => (g R : ℝ≥0∞))) ≤
          G.chargedLfp γ m := by
  intro G
  dsimp only
  classical
  have hΓ : G.chargedLfp (fun _ _ => 2⁻¹) (fun _ _ => 1) () = 2⁻¹ := by
    rw [← congrFun (chargedPhiAtShares_chargedLfp _ _) (), chargedPhiAtShares_apply]
    simp [prodCharge, G]
  have hlo : ∀ N, OrderHom.lfp (G.withTailStop.layerPhiAtShares
      (G.tailStopCharge (fun _ _ => 2⁻¹) fun _ => 1)
      (G.tailStopShares (fun _ _ => 1) ((fun _ _ => Set.univ : ℕ → ∀ R, Set (G.Production R)) N))
      {R | 0 < (fun _ => 1 : Unit → ℕ) R} (fun R => (((fun _ => 1 : Unit → ℝ≥0) R : ℝ≥0)
        : ℝ≥0∞))) () = 1 := fun N => by
    generalize hF : {R | 0 < (fun _ => 1 : Unit → ℕ) R} = F
    have hmem : () ∈ F := by rw [← hF]; exact Nat.one_pos
    rw [← OrderHom.map_lfp, layerPhiAtShares_apply, Set.piecewise_eq_of_mem _ _ _ hmem]
    simp
  have hs : ∀ R, G.shareScale (fun _ _ => 1) R = 1 := fun R => by simp [shareScale_apply, G]
  refine ⟨fun R => .step (R := R) () fun S h => by simp [G] at h,
    ⟨2⁻¹, by norm_num, fun _ _ => le_rfl⟩,
    ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, hs⟩, fun R => (hs R).le, fun _ => one_pos,
    fun _ _ _ hp => absurd (Set.mem_univ _) hp, fun h => ?_,
    fun _ _ _ _ => subset_rfl, fun _ _ => ⟨0, Set.mem_univ _⟩, hΓ,
    fun N => ⟨hlo N, fun h => ?_⟩⟩
  · have h1 : (1 : ℝ≥0) ≤ 2⁻¹ := h () ()
    exact absurd h1 (not_le.mpr (inv_lt_one_of_one_lt₀ (by norm_num)))
  · have := h ()
    rw [hlo N, hΓ] at this
    norm_num at this

/-- **The tail stop's charge must be at most every charge of its rule, also when a production is
dropped.** One rule of index `1` with two terminal productions, of charges `1/2` and `1`, at share
`1/2` each; the second is dropped at the level `N = 0` and kept from `N = 1` on; the tail stop's
charge is one, at most the charge of the dropped production and above the charge of the other. The
least fixed point is `2/3`; at the level `0` the lower system's least fixed point is `1`, above
it. -/
theorem twoTerminals_lt_lfp_layerPhiAtShares_of_dropped :
    let G := twoTerminals
    let γ : ∀ R, G.Production R → ℝ≥0 := fun _ (p : Bool) => if p then 2⁻¹ else 1
    let m : ∀ R, G.Production R → ℝ≥0∞ := fun _ _ => 2⁻¹
    let g : Unit → ℝ≥0 := fun _ => 1
    let A : ℕ → ∀ R, Set (G.Production R) := fun N _ => {p : Bool | p = true ∨ 1 ≤ N}
    let e : Unit → ℕ := fun _ => 1
    G.Productive ∧ G.HasChargeFloor γ ∧ G.IsShareProfile m ∧ (∀ R, G.shareScale m R ≤ 1) ∧
      (∀ R, 0 < g R) ∧ (∃ p, p ∉ A 0 ()) ∧ (∀ N R p, p ∉ A N R → g R ≤ γ R p) ∧
      ¬ (∀ R p, g R ≤ γ R p) ∧
      (∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) ∧ (∀ R p, ∃ N, p ∈ A N R) ∧
      G.chargedLfp γ m () = 2 / 3 ∧
      ∀ N, OrderHom.lfp (G.withTailStop.layerPhiAtShares (G.tailStopCharge γ g)
          (G.tailStopShares m (A N)) {R | 0 < e R} (fun R => (g R : ℝ≥0∞))) () = 1 ∧
        ¬ OrderHom.lfp (G.withTailStop.layerPhiAtShares (G.tailStopCharge γ g)
          (G.tailStopShares m (A N)) {R | 0 < e R} (fun R => (g R : ℝ≥0∞))) ≤
          G.chargedLfp γ m := by
  intro G γ m g A e
  classical
  have hΓ : G.chargedLfp γ m () = 2 / 3 := by
    rw [← congrFun (chargedPhiAtShares_chargedLfp _ _) (), chargedPhiAtShares_apply,
      tsum_fintype, Fintype.sum_bool]
    have h1 : G.prodCharge γ (G.chargedLfp γ m) (R := ()) true = 2⁻¹ := by simp [prodCharge, G, γ]
    have h2 : G.prodCharge γ (G.chargedLfp γ m) (R := ()) false = 1 := by simp [prodCharge, G, γ]
    rw [h1, h2]
    have h3 : (2⁻¹ : ℝ≥0∞) / 2⁻¹ + 2⁻¹ / 1 = 3 / 2 := by
      rw [ENNReal.div_self (by simp) (by simp), div_one, ← ENNReal.toReal_eq_toReal_iff'
        (by finiteness) (by finiteness)]
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num
    change ((2⁻¹ : ℝ≥0∞) / 2⁻¹ + 2⁻¹ / 1)⁻¹ = 2 / 3
    rw [h3, ENNReal.inv_div (by simp) (by simp)]
  have hlo : ∀ N, OrderHom.lfp (G.withTailStop.layerPhiAtShares (G.tailStopCharge γ g)
      (G.tailStopShares m (A N)) {R | 0 < e R} (fun R => (g R : ℝ≥0∞))) () = 1 := fun N => by
    generalize hF : {R | 0 < e R} = F
    have hmem : () ∈ F := by rw [← hF]; exact Nat.one_pos
    rw [← OrderHom.map_lfp, layerPhiAtShares_apply, Set.piecewise_eq_of_mem _ _ _ hmem]
    simp [g]
  have hs : ∀ R, G.shareScale m R = 1 := fun R => by
    rw [shareScale_apply, tsum_fintype, Fintype.sum_bool]
    exact ENNReal.inv_two_add_inv_two
  refine ⟨fun R => .step (R := R) true fun S h => by simp [G] at h,
    ⟨2⁻¹, by norm_num, fun _ p => ?_⟩, ⟨fun _ _ => ⟨by simp [m], by simp [m]⟩, hs⟩,
    fun R => (hs R).le, fun _ => one_pos, ⟨false, fun h => h.elim Bool.false_ne_true (by omega)⟩,
    fun N _ p hp => ?_, fun h => ?_, fun N N' h _ p hp => hp.imp id fun h1 => h1.trans h,
    fun _ _ => ⟨1, Or.inr le_rfl⟩, hΓ,
    fun N => ⟨hlo N, fun h => ?_⟩⟩
  · rcases p
    · exact inv_le_one_of_one_le₀ (by norm_num)
    · exact le_rfl
  · rcases p
    · exact le_rfl
    · exact absurd (Or.inl rfl) hp
  · have h1 : (1 : ℝ≥0) ≤ 2⁻¹ := h () true
    exact absurd h1 (not_le.mpr (inv_lt_one_of_one_lt₀ (by norm_num)))
  · have h1 := h ()
    rw [hlo N, hΓ, ENNReal.le_div_iff_mul_le (by simp) (by simp)] at h1
    norm_num at h1

end RuleCutHypothesisWitness

end CountableSkeleton

end PricedGrammars
