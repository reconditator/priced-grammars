/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Epochs
public import PricedGrammars.Solver.ResolveChange
import PricedGrammars.ChargedOperator.ChargedRate
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.ChargedDerivationClosedForm
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.Solver.ChargedNewtonSchedule
import PricedGrammars.Solver.ChargedResidualBound

/-!
# Re-solving after a change: what the old solution still gives

`PricedGrammars.Solver.ResolveChange` names the objects of a warm-started re-solve after a
grammar at `(γ, m)` with fixed point `Γ̄` is changed into a grammar at `(γ', m')` with fixed
point `Γ̄'`: the origin map, the carried and changed rules, the unaffected rules, the carried
state, the checked starts and the predictor across a step of the unnormalised shares. This file
proves what these objects are for.

## Main results

* `GrammarChange.chargedPhiAtShares_carriedState_of_isCarriedRule` — at a carried rule the new
  operator evaluated at the carried state returns the old operator's value at its origin.
* `Skeleton.isRefClosed_unaffectedRulesIn` — the rules whose down-closure avoids a set are
  closed under references.
* `GrammarChange.eq_of_isRefClosed_of_isCarriedRule` — on a reference-closed set of carried
  rules the new fixed point is the old one read through the origin map.
* `GrammarChange.unaffectedRules_resolve` — the unaffected rules are reference-closed, the new
  fixed point equals the old one there, and the new fixed point off them is a fixed point of the
  layer priced in at the carried state.
* `Skeleton.cutShareStep_resolve` — for a fixed point of the cut skeleton, a step of the
  unnormalised shares on one component leaves every other rule unaffected in the cut reading, leaves
  the fixed point's values off the component unchanged, and the new fixed point's values on the
  component solve the component's layer priced in at the old fixed point's values.
* `GrammarChange.carriedState_resolve_tendsto` — at a positive charge and a share vector, every fair
  iteration from a nonnegative carried state converges to the new fixed point, with the warm-start
  envelopes.
* `Skeleton.checkedStarts_of_isNonnegFixedPoint` — on a productive skeleton, a proposed start (the
  carried state, or the predictor across a share step) that passes the check lies above the fixed
  point and the Newton iteration from it meets the step count; the checked start with the structural
  bound, or with the Newton step at a non-abstaining from-below iterate, as fallback is a
  supersolution.
* `GrammarChange.not_isSupersolution_carriedState` — when a change raises the solved charge of a
  rule with an origin, no carried state passes the check.

## Modeling decisions

* **Uniqueness on the closed subsystem through the layer.** The subsystem on a reference-closed set
  `D` is the layer over the complement of `D`: its rules are those of `D`, and no reference of a
  rule of `D` is priced in, so the priced-in values do not matter there. The new fixed point and the
  carried state both restrict to fixed points of that layer, which has at most one nonnegative fixed
  point at a positive charge and positive unnormalised shares
  (`ChargedSolveDynamics.isNonnegFixedPoint_unique`).
* **Checked starts by case split.** A checked start is either the proposal, when it passes the
  check, or the fallback; each is a supersolution in its branch.

## Scope

The results are stated at a general positive charge and general positive unnormalised shares (share
vectors where a rate result needs them), for every change of skeleton, charge or
unnormalised shares recorded by an origin map. Nothing here bounds the share step under which the
predictor passes the check, or says that the predictor is a first-order approximation of the new
solution. No probability row is formed.
-/

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The rules whose down-closure avoids a set are closed under references.** -/
theorem isRefClosed_unaffectedRulesIn (H : Skeleton V) (X : Finset V) :
    H.IsRefClosed (unaffectedRulesIn H X) := by
  intro R hR p S hS
  rw [mem_unaffectedRulesIn] at hR ⊢
  intro T hT
  refine hR T ?_
  have hSR : S ∈ Condensation.downClosure H R :=
    PoweredDivergence.mem_downClosure_of_mult ((Condensation.mem_downClosure H R R).2 (Or.inl rfl))
      hS
  rw [Condensation.mem_downClosure] at hSR hT ⊢
  exact Condensation.eq_or_reach_trans H hSR hT

end Skeleton

namespace GrammarChange

open Skeleton

variable {V V' : Type*} [Fintype V] [Fintype V']
variable {G : Skeleton V} {G' : Skeleton V'} (chg : GrammarChange G G')

/-- **At a carried rule the new operator reads the old state.** If `R'` is carried from its origin
`R`, the new operator at the carried state of an old state `x` returns at `R'` the old operator at
`x` evaluated at `R`; for a fixed point `x` this is `x R`. -/
theorem chargedPhiAtShares_carriedState_of_isCarriedRule {γ m : G.ProdFun} {γ' m' : G'.ProdFun}
    (x : V → ℝ) (v : V' → ℝ) {R' : V'} {R : V} (hR : chg.origin R' = some R)
    (hc : chg.IsCarriedRule γ m γ' m' R') :
    G'.chargedPhiAtShares γ' m' (chg.carriedState x v) R' = G.chargedPhiAtShares γ m x R := by
  classical
  obtain ⟨R₁, hR₁, e, he⟩ := hc
  rw [hR] at hR₁
  cases hR₁
  have hcond : ∀ p', G'.prodCharge γ' (chg.carriedState x v) p' = G.prodCharge γ x (e p') := by
    intro p'
    obtain ⟨hγ, -, href, hsum⟩ := he p'
    simp only [prodCharge, hγ]
    congr 1
    rw [← Finset.sum_fiberwise Finset.univ chg.origin, Fintype.sum_option]
    have hnone : ∑ S' ∈ Finset.univ with chg.origin S' = none,
        (G'.mult R' p' S' : ℝ) * chg.carriedState x v S' = 0 := by
      refine Finset.sum_eq_zero fun S' hS' => ?_
      rw [Finset.mem_filter] at hS'
      by_cases h0 : G'.mult R' p' S' = 0
      · rw [h0, Nat.cast_zero, zero_mul]
      · exact absurd hS'.2 (href S' h0)
    rw [hnone, zero_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hfib : ∀ S' ∈ Finset.univ.filter (fun S' => chg.origin S' = some S),
        (G'.mult R' p' S' : ℝ) * chg.carriedState x v S' = (G'.mult R' p' S' : ℝ) * x S := by
      intro S' hS'
      rw [Finset.mem_filter] at hS'
      rw [chg.carriedState_of_origin_eq_some x v hS'.2]
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_mul, ← Nat.cast_sum, hsum S]
  have hn : G'.n R' = G.n R := Fintype.card_congr e
  simp only [chargedPhiAtShares, hn]
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [(he p').2.1, hcond p']

/-- **On a reference-closed set of carried rules the new fixed point is the old one.** Let `Γ` be a
nonnegative fixed point of the old skeleton at `(γ, m)` and `Γ'` one of the new skeleton at
`(γ', m')`, with `γ'` a positive charge and `m'` positive unnormalised shares. If a reference-closed
set `D` of new rules consists of carried rules, then `Γ' R' = Γ R` at every `R' ∈ D` with origin
`R`. -/
theorem eq_of_isRefClosed_of_isCarriedRule {γ m : G.ProdFun} {γ' m' : G'.ProdFun} {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hγ' : G'.IsPositiveCharge γ') (hm' :
        G'.IsUnnormalizedShares m')
    {Γ' : V' → ℝ} (hΓ' : G'.IsNonnegFixedPoint γ' m' Γ') {D : Finset V'} (hD :
        G'.IsRefClosed D)
    (hcar : ∀ R' ∈ D, chg.IsCarriedRule γ m γ' m' R') :
    ∀ R' ∈ D, ∀ R : V, chg.origin R' = some R → Γ' R' = Γ R := by
  classical
  set c := chg.carriedState Γ (fun _ => 0) with hc
  have hc0 : ∀ R', 0 ≤ c R' := chg.carriedState_nonneg hΓ.1 fun _ => le_rfl
  have h1 := ChargedLayer.isNonnegFixedPoint_layerRestrict hΓ' Dᶜ
  have h2 : (G'.layerSkeleton Dᶜ).IsNonnegFixedPoint (G'.layerCharge Dᶜ γ' Γ')
      (G'.layerShares Dᶜ m') (layerRestrict Dᶜ c) := by
    refine ⟨fun R => hc0 R.1, fun R => ?_⟩
    have hRD : R.1 ∈ D := by simpa using R.2
    change G'.layerPhiAtShares Dᶜ γ' m' Γ' (layerRestrict Dᶜ c) R = c R.1
    rw [G'.layerPhiAtShares_apply]
    have hcongr : G'.chargedPhiAtShares γ' m' (layerExtend Dᶜ Γ' (layerRestrict Dᶜ c)) R.1
        = G'.chargedPhiAtShares γ' m' c R.1 := by
      refine ChargedLayer.chargedPhiAtShares_congr_of_prodCharge fun p => ?_
      simp only [prodCharge]
      refine congrArg (fun s : ℝ => γ' R.1 p + s) (Finset.sum_congr rfl fun S _ => ?_)
      by_cases h0 : G'.mult R.1 p S = 0
      · rw [h0, Nat.cast_zero, zero_mul, zero_mul]
      · have hS : S ∉ Dᶜ := by simpa using hD R.1 hRD p S h0
        rw [layerExtend_of_not_mem _ _ hS, layerRestrict_apply]
    rw [hcongr]
    obtain ⟨R₀, hR₀, -⟩ := hcar R.1 hRD
    rw [chg.chargedPhiAtShares_carriedState_of_isCarriedRule Γ _ hR₀ (hcar R.1 hRD), hΓ.2 R₀, hc,
      chg.carriedState_of_origin_eq_some Γ _ hR₀]
  have hpos : (G'.layerSkeleton Dᶜ).IsPositiveCharge (G'.layerCharge Dᶜ γ' Γ') :=
    ChargedLayer.layerCharge_isPositiveCharge hγ' Dᶜ fun S _ => hΓ'.1 S
  have hmul : (G'.layerSkeleton Dᶜ).IsUnnormalizedShares (G'.layerShares Dᶜ m') := fun R p => hm'
      R.1 p
  have heq := ChargedSolveDynamics.isNonnegFixedPoint_unique hpos hmul h2 h1
  intro R' hR' R hR
  have hR'c : R' ∉ Dᶜ := by simpa using hR'
  have := congrFun heq ⟨R', hR'c⟩
  simp only [layerRestrict_apply] at this
  rw [← this, hc, chg.carriedState_of_origin_eq_some Γ _ hR]

/-- Every unaffected rule is carried: it lies in its own down-closure, which avoids the changed
rules. -/
theorem isCarriedRule_of_mem_unaffectedRules [DecidableEq V'] {γ m : G.ProdFun}
    {γ' m' : G'.ProdFun} {R' : V'} (hR' : R' ∈ chg.unaffectedRules γ m γ' m') :
    chg.IsCarriedRule γ m γ' m' R' := by
  rw [unaffectedRules, mem_unaffectedRulesIn] at hR'
  have h := hR' R' ((Condensation.mem_downClosure G' R' R').2 (Or.inl rfl))
  rw [mem_changedRules] at h
  exact not_not.1 h

/-- **Re-solving after a change: the unaffected rules.** Let `Γ` be a fixed point of the old
skeleton at `(γ, m)` and `Γ'` one of the new skeleton at `(γ', m')`, at a positive charge `γ'`
and positive unnormalised shares `m'`. The unaffected rules are reference-closed; the new fixed
point is the old one there, read through the origin map; and, whatever the values `v` on new rules,
the new fixed point off the unaffected rules is a fixed point of the layer over them priced in at
the carried state. -/
theorem unaffectedRules_resolve [DecidableEq V'] {γ m : G.ProdFun} {γ' m' : G'.ProdFun}
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (hγ' : G'.IsPositiveCharge γ')
    (hm' : G'.IsUnnormalizedShares m') {Γ' : V' → ℝ} (hΓ' : G'.IsNonnegFixedPoint γ' m' Γ')
        :
    G'.IsRefClosed (chg.unaffectedRules γ m γ' m') ∧
    (∀ R' ∈ chg.unaffectedRules γ m γ' m', ∀ R : V, chg.origin R' = some R → Γ' R' = Γ R) ∧
    ∀ v : V' → ℝ,
      (G'.layerSkeleton (chg.unaffectedRules γ m γ' m')).IsNonnegFixedPoint
        (G'.layerCharge (chg.unaffectedRules γ m γ' m') γ' (chg.carriedState Γ v))
        (G'.layerShares (chg.unaffectedRules γ m γ' m') m')
        (layerRestrict (chg.unaffectedRules γ m γ' m') Γ') := by
  have hD : G'.IsRefClosed (chg.unaffectedRules γ m γ' m') :=
    isRefClosed_unaffectedRulesIn G' _
  have heq := chg.eq_of_isRefClosed_of_isCarriedRule hΓ hγ' hm' hΓ' hD
    fun R' hR' => chg.isCarriedRule_of_mem_unaffectedRules hR'
  refine ⟨hD, heq, fun v => ?_⟩
  rw [layerCharge_congr G' _ γ' (u' := Γ') fun S hS => by
    obtain ⟨S₀, hS₀, -⟩ := chg.isCarriedRule_of_mem_unaffectedRules hS
    rw [chg.carriedState_of_origin_eq_some Γ v hS₀, heq S hS S₀ hS₀]]
  exact ChargedLayer.isNonnegFixedPoint_layerRestrict hΓ' _

/-- **Convergence from the carried state.** At a positive charge and a share vector on a new
skeleton, with a nonnegative fixed point `Γ'`: from the carried state of a nonnegative `x` with
nonnegative values `v` on new rules, every fair iteration converges to `Γ'`; and if the carried
state is at most `a·Γ'` (`a ≥ 1`), the warm-start envelopes hold along any epochs. -/
theorem carriedState_resolve_tendsto [DecidableEq V'] {x : V → ℝ} (hx : ∀ R, 0 ≤ x R)
    {γ' m' : G'.ProdFun}
    (hγ' : G'.IsPositiveCharge γ') (hm' : G'.IsShareVector m') {Γ' : V' → ℝ}
    (hΓ' : G'.IsNonnegFixedPoint γ' m' Γ') :
    ∀ v : V' → ℝ, (∀ R, 0 ≤ v R) →
      (∀ U : ℕ → Finset V', Skeleton.IsFair U →
        Tendsto (G'.chargedIter γ' m' U (chg.carriedState x v)) atTop (𝓝 Γ')) ∧
      ∀ a : ℝ, 1 ≤ a → (∀ R, chg.carriedState x v R ≤ a * Γ' R) →
        ∀ U : ℕ → Finset V', ∀ b : ℕ → ℕ,
          (∀ j, Epochs.IsEpoch G' U (b j) (b (j + 1))) → ∀ (j : ℕ) (R : V'),
            -((1 - G'.chargedFloorModulus γ' m' Γ') ^ j * Γ' R) ≤
              G'.chargedIter γ' m' U (chg.carriedState x v) (b j) R - Γ' R ∧
            G'.chargedIter γ' m' U (chg.carriedState x v) (b j) R - Γ' R ≤
              (1 - G'.chargedFloorModulus γ' m' Γ') ^ j * (a - 1) * Γ' R := by
  intro v hv
  have hc := chg.carriedState_nonneg hx hv
  exact ⟨fun U hU => ChargedSolveDynamics.tendsto_chargedIter hγ' hm'.1 hΓ' hU hc,
    fun a ha hle => ChargedRate.warmStart_envelopes G' γ' m' hγ' hm' Γ' hΓ'
      (chg.carriedState x v) a ha hc hle⟩

/-- **A raised solved charge rules out every carried state.** If the new fixed point exceeds the old
solved charge at some rule with an origin, no carried state is a supersolution of the new operator.
Here `γ'` is a positive charge, `m'` is a vector of unnormalised shares and the new fixed point `Γ'`
is nonnegative. -/
theorem not_isSupersolution_carriedState {Γ : V → ℝ} {γ' m' : G'.ProdFun}
    (hγ' : G'.IsPositiveCharge γ') (hm' : G'.IsUnnormalizedShares m') {Γ' : V' → ℝ}
    (hΓ' : G'.IsNonnegFixedPoint γ' m' Γ') :
    (∃ (R' : V') (R : V), chg.origin R' = some R ∧ Γ R < Γ' R') →
      ∀ v : V' → ℝ, ¬ G'.IsSupersolution γ' m' (chg.carriedState Γ v) := by
  rintro ⟨R', R, hR, hlt⟩ v hsup
  have hle := ChargedSolveDynamics.le_of_isSupersolution hγ' hm' hΓ' hsup R'
  rw [chg.carriedState_of_origin_eq_some Γ v hR] at hle
  exact absurd hle (not_le.2 hlt)

end GrammarChange

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **Certified starts for a re-solve.** At a positive charge and positive unnormalised shares on a
productive skeleton, with nonnegative fixed point `Γ`, and for any proposed start `x`: if `x` passes
the supersolution check it lies above `Γ` and the Newton iteration from it is within `ε > 0` of `Γ`
in the weighted error norm from the step count on; the checked start with the structural bound as
fallback is a supersolution; and so is the checked start whose fallback is the Newton step at any
iterate of a from-below run whose tangent bracket does not abstain. -/
theorem checkedStarts_of_isNonnegFixedPoint [DecidableEq V] (hG
    : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (x : V → ℝ) :
    (G.IsSupersolution γ m x →
      (∀ R, Γ R ≤ x R) ∧
      ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, stepCount (errorNorm Γ x) ε ≤ j →
        errorNorm Γ (G.newtonIter γ m x j) ≤ ε) ∧
    G.IsSupersolution γ m (G.boundStart γ m x) ∧
    ∀ U : ℕ → Finset V, ∀ t : ℕ,
      ¬ G.BracketAbstains γ m (G.chargedIter γ m U 0 t) →
      G.IsSupersolution γ m (G.checkedStart γ m x (G.newtonStep γ m (G.chargedIter γ m U 0 t))) :=
  ⟨fun hx => ⟨fun R => ChargedSolveDynamics.le_of_isSupersolution hγ hm hΓ hx R,
      fun _ hε _ hj => errorNorm_newtonIter_le_of_stepCount_le hγ hm hΓ hx hε hj⟩,
    G.isSupersolution_checkedStart x
      (ChargedSolveBracket.isSupersolution_structuralBound hG hγ hm),
    fun U t hab => G.isSupersolution_checkedStart x
      (newtonBracket_chargedIter_zero hγ hm hΓ U t (not_le.1 hab)).2.2.1⟩

variable [DecidableEq V]

/-- **A share step on one component of the cut skeleton.** Let `Γ` and `Γ'` be nonnegative fixed
points of the cut skeleton at a positive charge `γ` and unnormalised shares `m`, `m'` that agree off
the component `C` of `R₀`. Every rule off `C` is unaffected in the cut reading of the identity
change; the fixed point off `C` is unchanged; and the new fixed point on `C` is a fixed point of the
cut skeleton's layer over the complement of `C`, priced in at the old fixed point. -/
theorem cutShareStep_resolve {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {m m' : G.ProdFun}
    (hm' : G.IsUnnormalizedShares m') (R₀ : V)
    (hshares : ∀ R : V, R ∉ Condensation.component G R₀ → ∀ p : G.Production R, m' R p = m R p)
    {Γ Γ' : V → ℝ} (hΓ : (Condensation.cutGraph G).IsNonnegFixedPoint γ m Γ)
    (hΓ' : (Condensation.cutGraph G).IsNonnegFixedPoint γ m' Γ') :
    (Condensation.component G R₀)ᶜ ⊆ (GrammarChange.refl G).cutUnaffectedRules γ m γ m' ∧
    (∀ R : V, R ∉ Condensation.component G R₀ → Γ' R = Γ R) ∧
    ((Condensation.cutGraph G).layerSkeleton (Condensation.component G
        R₀)ᶜ).IsNonnegFixedPoint
      ((Condensation.cutGraph G).layerCharge (Condensation.component G R₀)ᶜ γ Γ)
      ((Condensation.cutGraph G).layerShares (Condensation.component G R₀)ᶜ m')
      (layerRestrict (Condensation.component G R₀)ᶜ Γ') := by
  have hout : ∀ {R S : V}, R ∉ Condensation.component G R₀ → S ∈ Condensation.component G R →
      S ∉ Condensation.component G R₀ := by
    intro R S hR hS hS0
    apply hR
    rw [← Condensation.component_eq_of_mem G hS0, Condensation.component_eq_of_mem G hS]
    exact Condensation.mem_component_self G R
  have hD : (Condensation.cutGraph G).IsRefClosed (Condensation.component G R₀)ᶜ := by
    intro R hR p S hS
    rw [Finset.mem_compl] at hR ⊢
    by_cases hSR : S ∈ Condensation.component G R
    · exact hout hR hSR
    · exact absurd (Condensation.cutGraph_mult_of_not_mem G p hSR) hS
  have heq := (GrammarChange.refl (Condensation.cutGraph G)).eq_of_isRefClosed_of_isCarriedRule
    hΓ hγ hm' hΓ' hD fun R hR =>
      GrammarChange.isCarriedRule_refl (fun _ => rfl) (hshares R (Finset.mem_compl.1 hR))
  have hoff : ∀ R : V, R ∉ Condensation.component G R₀ → Γ' R = Γ R :=
    fun R hR => heq R (Finset.mem_compl.2 hR) R rfl
  refine ⟨fun R hR => ?_, hoff, ?_⟩
  · rw [Finset.mem_compl] at hR
    rw [GrammarChange.cutUnaffectedRules, mem_unaffectedRulesIn]
    intro S hS hch
    have hSR : S ∈ Condensation.component G R := by
      rcases (Condensation.mem_downClosure _ R S).1 hS with h | h
      · rw [h]
        exact Condensation.mem_component_self G R
      · exact mem_component_of_cutGraph_reach G ((reach_iff_eq_or_reach _).2 (Or.inr h))
    obtain ⟨p, hp⟩ := (G.mem_differingRules γ m γ m' S).1
      (GrammarChange.changedRules_refl_subset γ m γ m' hch)
    rcases hp with h | h
    · exact h rfl
    · exact h (hshares S (hout hR hSR) p)
  · rw [layerCharge_congr (Condensation.cutGraph G) _ γ (u' := Γ') fun S hS =>
      (hoff S (Finset.mem_compl.1 hS)).symm]
    exact ChargedLayer.isNonnegFixedPoint_layerRestrict hΓ' _

end Skeleton

end PricedGrammars
