/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.LiftBudgetCeiling
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.StructureChange.LiftLaw

/-!
# The total stay output of a one-rule skeleton as its exits grow dear

On a one-rule skeleton whose productions reference the rule at most once, with one referencing
nothing, let the charge be `t` on the productions referencing nothing and any fixed positive charge
on the others. At equal shares the probability the pricing gives to the productions referencing the
rule, the *total stay output*, is at most the fraction `k/n` of those productions at every `t > 0`
and tends to it as `t → ∞`. On the chain lifts of `s → ⟨s⟩ | e` the fraction is `L/(L + 1)`, the
selection bound and the ceiling constant of the lift (`BlockLift.stayChainBlocks_ceiling`): the
total stay output approaches the ceiling.

## Main definitions

* `BlockLift.exitCharge` — the charge `t` on the productions referencing nothing, `γ` elsewhere.
* `BlockLift.stayOutput` — the probability of the productions referencing the rule.

## Main results

* `BlockLift.stayOutput_le`, `BlockLift.tendsto_stayOutput` — on a productive one-rule skeleton
  as above, `stayOutput ≤ k/n` at every positive charge, and `stayOutput → k/n` as the exits' charge
  grows.
* `BlockLift.tendsto_stayOutput_stayChainBlocks`, `BlockLift.stayChain_stayOutput_of_eq` — on the
  chain lift of orders `2, …, L` of `s → ⟨s⟩ | e` both hold with `k/n = L/(L + 1)`.

## Modeling decisions

* The productions referencing nothing are the exits of the rule and all carry the one charge `t`;
  the stays keep a charge `γ` that does not vary with `t`.
* The proof reads the pricing equation at the solved charge `Γ`: the exits' probabilities sum to
  `e·Γ/(n·t)` and to at least `e/n`, so `Γ ≥ t`, and each stay has the probability
  `Γ/(n(γ_p + Γ))`.

## Scope

One rule, equal shares. No rate is stated, and nothing is said about a charge that grows on the
stays as well.

## Tags

block lift, stay output, charge ceiling, witness
-/

@[expose] public section

open scoped BigOperators Topology

namespace PricedGrammars

namespace BlockLift

open Skeleton

section OneRule

variable {G : Skeleton Unit}

/-- **The charge `t` on the productions referencing nothing** of a one-rule skeleton, `γ` on the
others. -/
noncomputable def exitCharge (γ : G.ProdFun) (t : ℝ) : G.ProdFun :=
  fun _ p => if G.mult () p () = 0 then t else γ () p

/-- **The total stay output** of a one-rule skeleton at a charge and a share vector: the
probability the pricing gives to the productions referencing the rule. -/
noncomputable def stayOutput (G : Skeleton Unit) (γ m : G.ProdFun) : ℝ :=
  ∑ p with G.mult () p () ≠ 0, G.chart γ m () p

/-- **The total stay output at equal shares is at most the fraction of the stays**, the productions
referencing the rule, at every positive charge on a productive one-rule skeleton whose productions
reference the rule at most once. -/
theorem stayOutput_le (hpr : G.Productive) (hle : ∀ p, G.mult () p () ≤ 1) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) :
    stayOutput G γ G.equalShares ≤
      ((Finset.univ.filter fun p => G.mult () p () ≠ 0).card : ℝ) / (G.n () : ℝ) := by
  have hfp := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ isShareVector_equalShares.1 hpr
  have hΓ : 0 < G.chargedLfp γ G.equalShares () :=
    chargedLfp_pos_of_fixedPoint hγ isShareVector_equalShares.isClosedShare hfp ()
  have hn : (0 : ℝ) < G.n () := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero ()))
  unfold stayOutput
  refine (Finset.sum_le_card_nsmul _ _ (1 / (G.n () : ℝ)) fun p hp => ?_).trans (le_of_eq ?_)
  · have h1 : G.mult () p () = 1 := by
      have := hle p
      have := (Finset.mem_filter.1 hp).2
      omega
    have h2 := hγ () p
    rw [chart_eq, pricingOutput_apply]
    simp only [prodCharge, Fintype.sum_unique]
    change 1 * G.chargedLfp γ G.equalShares () / ((G.n () : ℝ) * (γ () p +
      (G.mult () p () : ℝ) * G.chargedLfp γ G.equalShares ())) ≤ _
    rw [h1, one_mul, Nat.cast_one, one_mul, div_le_div_iff₀ (by positivity) hn]
    nlinarith
  · rw [nsmul_eq_mul, mul_one_div]

/-- **The total stay output at equal shares, from both sides.** On a productive one-rule skeleton
whose productions reference the rule at most once, with one referencing nothing, at a positive
charge equal to `t` on the productions referencing nothing and at most `c ≥ 0` on the others, the
total stay output is at most the fraction `k/n` of the productions referencing the rule and at least
`t/(c + t)` times it. -/
theorem stayOutput_bounds (hpr : G.Productive) (hle : ∀ p, G.mult () p () ≤ 1)
    (hex : ∃ p, G.mult () p () = 0) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {t c : ℝ}
    (ht : ∀ p, G.mult () p () = 0 → γ () p = t) (hc0 : 0 ≤ c)
    (hc : ∀ p, G.mult () p () ≠ 0 → γ () p ≤ c) :
    stayOutput G γ G.equalShares ≤
        ((Finset.univ.filter fun p => G.mult () p () ≠ 0).card : ℝ) / (G.n () : ℝ) ∧
      ((Finset.univ.filter fun p => G.mult () p () ≠ 0).card : ℝ) / (G.n () : ℝ) *
          (t / (c + t)) ≤ stayOutput G γ G.equalShares := by
  have hfp := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ isShareVector_equalShares.1 hpr
  have hΓ : 0 < G.chargedLfp γ G.equalShares () :=
    chargedLfp_pos_of_fixedPoint hγ
      isShareVector_equalShares.isClosedShare hfp ()
  have hprop := (ChargedChartBijection.chart_mem hpr hγ isShareVector_equalShares).1.2 ()
  set Γ := G.chargedLfp γ G.equalShares () with hΓdef
  have ht0 : 0 < t := by
    obtain ⟨p, hp⟩ := hex
    exact ht p hp ▸ hγ () p
  have hn : (0 : ℝ) < G.n () := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero ()))
  have hrow : ∀ p : G.Production (), G.chart γ G.equalShares () p =
      Γ / ((G.n () : ℝ) * (γ () p + (G.mult () p () : ℝ) * Γ)) := fun p => by
    rw [chart_eq, pricingOutput_apply]
    simp only [prodCharge, Fintype.sum_unique]
    change 1 * Γ / _ = _
    rw [one_mul]
  have hstay : ∀ p : G.Production (), G.mult () p () ≠ 0 →
      G.chart γ G.equalShares () p = Γ / ((G.n () : ℝ) * (γ () p + Γ)) := fun p hp => by
    have h1 : G.mult () p () = 1 := by have := hle p; omega
    rw [hrow, h1, Nat.cast_one, one_mul]
  have hexit : ∀ p : G.Production (), G.mult () p () = 0 →
      G.chart γ G.equalShares () p = Γ / ((G.n () : ℝ) * t) := fun p hp => by
    rw [hrow, hp, Nat.cast_zero, zero_mul, add_zero, ht p hp]
  set k : ℝ := ((Finset.univ.filter fun p => G.mult () p () ≠ 0).card : ℝ) with hk
  set e : ℝ := ((Finset.univ.filter fun p => G.mult () p () = 0).card : ℝ) with he
  have hke : e + k = (G.n () : ℝ) := by
    rw [he, hk, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]
    rfl
  have he0 : 0 < e := by
    obtain ⟨p, hp⟩ := hex
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩⟩)
  have hupper := stayOutput_le hpr hle hγ
  refine ⟨hupper, ?_⟩
  have hsplit : e * (Γ / ((G.n () : ℝ) * t)) + stayOutput G γ G.equalShares = 1 := by
    rw [← hprop, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : G.Production () => G.mult () p () = 0)]
    congr 1
    rw [Finset.sum_congr rfl fun p hp => hexit p (Finset.mem_filter.1 hp).2, Finset.sum_const,
      nsmul_eq_mul]
  have htΓ : t ≤ Γ := by
    have h1 : e / (G.n () : ℝ) ≤ e * (Γ / ((G.n () : ℝ) * t)) := by
      have : e / (G.n () : ℝ) = 1 - k / (G.n () : ℝ) := by
        rw [eq_sub_iff_add_eq, ← add_div, hke, div_self hn.ne']
      linarith
    rw [mul_div_assoc', div_le_div_iff₀ hn (by positivity)] at h1
    have h2 : 0 < e * (G.n () : ℝ) := by positivity
    nlinarith
  calc k / (G.n () : ℝ) * (t / (c + t))
      = (Finset.univ.filter fun p => G.mult () p () ≠ 0).card •
          (t / ((G.n () : ℝ) * (c + t))) := by
        rw [nsmul_eq_mul, ← hk]
        have : c + t ≠ 0 := by positivity
        field_simp
    _ ≤ stayOutput G γ G.equalShares := by
        unfold stayOutput
        refine Finset.card_nsmul_le_sum _ _ _ fun p hp => ?_
        have hp' := (Finset.mem_filter.1 hp).2
        rw [hstay p hp']
        have h1 := hγ () p
        have h2 := hc p hp'
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : t * (γ () p + Γ) ≤ Γ * (c + t) := by nlinarith
        nlinarith

/-- **The total stay output tends to the fraction of the stays as the exits grow dear.** On a
productive one-rule skeleton whose productions reference the rule at most once, with one
referencing nothing, at a fixed positive charge on the productions referencing the rule and the
charge `t` on the others, at equal shares: as `t → ∞` the total stay output tends to the fraction
`k/n` of the productions referencing the rule. -/
theorem tendsto_stayOutput (hpr : G.Productive) (hle : ∀ p, G.mult () p () ≤ 1)
    (hex : ∃ p, G.mult () p () = 0) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    Filter.Tendsto (fun t : ℝ => stayOutput G (exitCharge γ t) G.equalShares) Filter.atTop
      (𝓝 (((Finset.univ.filter fun p => G.mult () p () ≠ 0).card : ℝ) / (G.n () : ℝ))) := by
  set c : ℝ := ∑ p : G.Production (), γ () p with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun p _ => (hγ () p).le
  have hb : ∀ t : ℝ, 0 < t → _ := fun t ht => stayOutput_bounds (γ := exitCharge γ t) (t := t)
    (c := c) hpr hle hex
    (fun _ p => by
      unfold exitCharge
      split_ifs
      · exact ht
      · exact hγ () p)
    (fun p hp => if_pos hp) hc0
    (fun p hp => (le_of_eq (if_neg hp)).trans
      (Finset.single_le_sum (fun q _ => (hγ () q).le) (Finset.mem_univ p)))
  have hlim : Filter.Tendsto (fun t : ℝ => t / (c + t)) Filter.atTop (𝓝 1) := by
    have h1 : Filter.Tendsto (fun t : ℝ => 1 - c / (c + t)) Filter.atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (Filter.Tendsto.div_atTop tendsto_const_nhds
        (Filter.tendsto_atTop_add_const_left _ c Filter.tendsto_id))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with t ht
    have : c + t ≠ 0 := by positivity
    field_simp
    ring
  have hlow := hlim.const_mul
    (((Finset.univ.filter fun p => G.mult () p () ≠ 0).card : ℝ) / (G.n () : ℝ))
  rw [mul_one] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with t ht using (hb t ht).2
  · filter_upwards [Filter.eventually_gt_atTop 0] with t ht using (hb t ht).1

end OneRule

/-- **The productions of the chain lift** of `s → ⟨s⟩ | e` by the chain blocks of orders `2, …, L`,
`L ≥ 1`: each references the rule at most once, one references nothing, `L` reference the rule, and
there are `L + 1`. -/
theorem stayChainBlocks_counts {L : ℕ} (hL : 1 ≤ L) :
    (∀ p, (liftGraph stayWitness (stayChainBlocks L)).mult () p () ≤ 1) ∧
    (∃ p, (liftGraph stayWitness (stayChainBlocks L)).mult () p () = 0) ∧
    (liftGraph stayWitness (stayChainBlocks L)).n () = L + 1 ∧
    (Finset.univ.filter fun p =>
      (liftGraph stayWitness (stayChainBlocks L)).mult () p () ≠ 0).card = L := by
  set G' := liftGraph stayWitness (stayChainBlocks L)
  have hfr : ∀ β : blocksAt stayWitness (stayChainBlocks L) (), β.1.frontierMult () = 1 := by
    rintro ⟨β, hmem⟩
    rw [blocksAt_stayChainBlocks, Finset.mem_map] at hmem
    obtain ⟨k, -, hk⟩ := hmem
    change β.frontierMult () = 1
    rw [← hk]
    exact frontierMult_stayChain k ()
  have hle : ∀ p, G'.mult () p () ≤ 1 := by
    rintro ((_ | _) | β)
    · exact Nat.zero_le 1
    · exact le_rfl
    · exact (hfr β).le
  set x : G'.Production () := Sum.inl (show stayWitness.Production () from false)
  have hex : ∃ p, G'.mult () p () = 0 := ⟨x, rfl⟩
  have hzero : (Finset.univ.filter fun p => G'.mult () p () = 0) = {x} := by
    ext p
    rw [Finset.mem_filter, Finset.mem_singleton]
    rcases p with (_ | _) | β
    · exact ⟨fun _ => rfl, fun _ => ⟨Finset.mem_univ _, rfl⟩⟩
    · exact ⟨fun h => absurd h.2 one_ne_zero,
        fun h => absurd (Sum.inl.inj h) (by decide : (true : Bool) ≠ false)⟩
    · refine ⟨fun h => absurd h.2 ?_, fun h => absurd h Sum.inr_ne_inl⟩
      change β.1.frontierMult () ≠ 0
      rw [hfr β]
      exact one_ne_zero
  have hn : G'.n () = L + 1 := by
    rw [liftGraph_n, blocksAt_stayChainBlocks, Finset.card_map, Nat.card_Icc]
    change Fintype.card Bool + _ = _
    rw [Fintype.card_bool]
    omega
  have hk : (Finset.univ.filter fun p => G'.mult () p () ≠ 0).card = L := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun p : G'.Production () => G'.mult () p () = 0)
    rw [hzero, Finset.card_singleton, Finset.card_univ] at h
    change 1 + _ = G'.n () at h
    change (Finset.univ.filter fun p => ¬ G'.mult () p () = 0).card = L
    omega
  exact ⟨hle, hex, hn, hk⟩

/-- **On the chain lifts the total stay output tends to the ceiling.** On `s → ⟨s⟩ | e` lifted by
the chain blocks of orders `2, …, L`, `L ≥ 1`, at equal shares: at every positive charge the
total stay output is at most `L/(L + 1)`, the ceiling constant of the lift, and as the exit's charge
grows, the stays' charges held, it tends to it. -/
theorem tendsto_stayOutput_stayChainBlocks {L : ℕ} (hL : 1 ≤ L)
    {γ : (liftGraph stayWitness (stayChainBlocks L)).ProdFun}
    (hγ : (liftGraph stayWitness (stayChainBlocks L)).IsPositiveCharge γ) :
    stayOutput (liftGraph stayWitness (stayChainBlocks L)) γ
        (liftGraph stayWitness (stayChainBlocks L)).equalShares ≤ L / (L + 1) ∧
      Filter.Tendsto (fun t : ℝ => stayOutput (liftGraph stayWitness (stayChainBlocks L))
        (exitCharge γ t) (liftGraph stayWitness (stayChainBlocks L)).equalShares) Filter.atTop
        (𝓝 (L / (L + 1))) := by
  obtain ⟨hle, hex, hn, hk⟩ := stayChainBlocks_counts hL
  have hpr := liftGraph_productive stayWitness (stayChainBlocks L)
    RigidSelfLoopWitness.skeleton_productive
  have hq : ((Finset.univ.filter fun p =>
      (liftGraph stayWitness (stayChainBlocks L)).mult () p () ≠ 0).card : ℝ) /
        ((liftGraph stayWitness (stayChainBlocks L)).n () : ℝ) = L / (L + 1) := by
    rw [hk, hn]
    push_cast
    rfl
  rw [← hq]
  exact ⟨stayOutput_le hpr hle hγ, tendsto_stayOutput hpr hle hex hγ⟩


/-- **On the chain lifts of `s → ⟨s⟩ | e` the total stay output tends to the ceiling, for any
function obeying the recursion of the chain blocks**: order `0` is the hole and order `k + 1` is a
stay node above order `k`. The set of the chain blocks of orders `2, …, L`, `L ≥ 1`, is given by its
members. At equal shares the total stay output of the lift by that set is at most `L/(L + 1)` at
every positive charge, and it tends to `L/(L + 1)` as the exit's charge grows, the stays' charges
held.
-/
theorem stayChain_stayOutput_of_eq (chain : ℕ → Fragment stayWitness ())
    (h0 : chain 0 = .hole ()) (hs : ∀ k, chain (k + 1) = .node true fun _ _ => chain k) {L : ℕ}
    (hL : 1 ≤ L) :
    ∃ ℬ : BlockSet stayWitness,
      (∀ β, β ∈ ℬ ↔ ∃ k : ℕ, 2 ≤ k ∧ k ≤ L ∧ β = ⟨(), chain k⟩) ∧
      ∀ γ : (liftGraph stayWitness ℬ).ProdFun, (liftGraph stayWitness ℬ).IsPositiveCharge γ →
        stayOutput (liftGraph stayWitness ℬ) γ (liftGraph stayWitness ℬ).equalShares ≤
            L / (L + 1) ∧
          Filter.Tendsto (fun t : ℝ => stayOutput (liftGraph stayWitness ℬ) (exitCharge γ t)
            (liftGraph stayWitness ℬ).equalShares) Filter.atTop (𝓝 (L / (L + 1))) := by
  have hc : chain = stayChain := by
    funext k
    induction k with
    | zero => exact h0
    | succ k ih => rw [hs, ih]; rfl
  subst hc
  exact ⟨stayChainBlocks L, fun _ => mem_stayChainBlocks,
    fun _ hγ => tendsto_stayOutput_stayChainBlocks hL hγ⟩

end BlockLift

end PricedGrammars
