/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SingleExitExhaustion
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.ComputablePricingAtOneRule
import PricedGrammars.Countable.ExitPointValueWindow
import PricedGrammars.Countable.RuleTruncation
import PricedGrammars.Countable.RuleTruncationCertificates
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# On a single-exit skeleton the second solved charge differs at the rule itself

On a computable presentation with computable charges and shares, at a skeleton under the positive
rule floor exhausted by finite windows each left through one rule, with the start reaching every
rule through productions of nonzero share, a value of a solved charge that is not computable is
never forced: another solved charge takes another value at that very rule. A weaker statement
(`CountableSkeleton.ComputablePresentation.exists_isSolvedCharge_ne_of_isSingleExitExhaustion`)
gives a second solved charge that differs somewhere.

## Main results

* `CountableSkeleton.IsSingleExitExhaustion.iInf_lfp_layerPhiAtShares_top_apply_eq` — under the
  positive rule floor, on the class, if every solved charge takes one value at a rule `R`, that
  value is the limit at `R` of the rule truncations.
* `CountableSkeleton.ComputablePresentation.exists_isSolvedCharge_apply_ne` — on a computable
  presentation with computable charges and shares, under the positive rule floor, on the class, a
  solved charge whose value at `R` is not computable has a second solved charge with another value
  at `R`.

## Modeling decisions

* The class of skeletons, the positive rule floor and the presentations are those of
  `PricedGrammars.Countable.SingleExitExhaustion`.

## Scope

* The truncations are read along any indexing with finitely many rules at each level.

## Tags

countable skeleton, solved charge, computable real, single exit, rule truncation
-/

@[expose] public section

noncomputable section

open Filter Topology Set

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {W : ℕ → Set V} {g : ℕ → V} {R₀ : V}

/-- **On a finite set of rules no production of nonzero share leaves, the rule truncations are at
most the fixed point**: if `F` is finite, every production of nonzero share of a rule of `F`
references only rules of `F`, and `x` is a fixed point, the limit of the rule truncations is at most
`x` on `F`; no hypothesis on the charge or the shares. -/
theorem iInf_lfp_layerPhiAtShares_top_apply_le_of_closed {x : V → ℝ≥0∞}
    (hx : G.chargedPhiAtShares γ m x = x) {F : Set V} (hF : F.Finite)
    (hcl : ∀ R ∈ F, ∀ p, m R p ≠ 0 → ∀ S ∈ (G.mult R p).support, S ∈ F) (e : V → ℕ) {R : V}
    (hR : R ∈ F) :
    (⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} fun _ ↦ ⊤)) R ≤ x R := by
  obtain ⟨N, hN⟩ := (hF.image e).bddAbove
  have hFN : ∀ S ∈ F, S ∉ {R | N < e R} := fun S hS h ↦
    absurd (hN (Set.mem_image_of_mem e hS)) (not_le.mpr h)
  refine (iInf_le (fun N ↦ OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} fun _ ↦ ⊤)) N
    R).trans ?_
  generalize {R | N < e R} = Z at hFN ⊢
  classical
  have hle : OrderHom.lfp (G.layerPhiAtShares γ m Z fun _ ↦ ⊤) ≤ F.piecewise x fun _ ↦ ⊤ := by
    refine OrderHom.lfp_le _ fun S ↦ ?_
    by_cases hS : S ∈ F
    · rw [layerPhiAtShares_apply, Set.piecewise_eq_of_notMem _ _ _ (hFN S hS),
        Set.piecewise_eq_of_mem _ _ _ hS]
      refine (chargedPhiAtShares_apply_le_of_le_on_refs γ m fun p hp S' hS' ↦ ?_).trans
        (congrFun hx S).le
      have h' := hcl S hS p hp S' hS'
      rw [Set.piecewise_eq_of_notMem _ _ _ (hFN S' h'), Set.piecewise_eq_of_mem _ _ _ h']
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
      exact le_top
  exact (hle R).trans (by rw [Set.piecewise_eq_of_mem _ _ _ hR])

/-- **A value every solved charge takes is the rule-truncation limit**: under the positive rule
floor, on a skeleton exhausted by finite windows each left through one rule, with the start
reaching every rule through productions of nonzero share, if every solved charge takes at `R` the
value of the solved charge `x`, the limit of the rule truncations at `R` is that value, for every
indexing with finitely many rules at each level. -/
theorem IsSingleExitExhaustion.iInf_lfp_layerPhiAtShares_top_apply_eq
    (hW : G.IsSingleExitExhaustion m W g R₀) (hRF : G.HasPositiveRuleFloor γ m) {x : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) {R : V} (huniq : ∀ y, G.IsSolvedCharge γ m y → y R = x R)
    {e : V → ℕ} (he : ∀ N, {S | e S ≤ N}.Finite) :
    (⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {S | N < e S} fun _ ↦ ⊤)) R = x R := by
  set z := ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {S | N < e S} fun _ ↦ ⊤)
  set L := G.chargedLfp γ m
  have hL : G.IsSolvedCharge γ m L := isSolvedCharge_chargedLfp_of_isSolvedCharge hRF hx
  have hLz : L ≤ z := hL.le_iInf_lfp_layerPhiAtShares_top hRF he
  have hz : G.chargedPhiAtShares γ m z = z := chargedPhiAtShares_iInf_lfp_layerPhiAtShares_top γ m e
  have hrise : ∀ {w : V → ℝ≥0∞} {A B : V}, G.chargedPhiAtShares γ m w = w → L ≤ w →
      Relation.ReflTransGen (fun R S ↦ ∃ p, m R p ≠ 0 ∧ G.mult R p S ≠ 0) A B → L B < w B →
      L A < w A := fun {w A B} hw hLw hAB hlt ↦
    apply_lt_apply_of_reflTransGen (Z := ∅) (g := B)
      (fun _ _ _ _ _ _ hS ↦ absurd hS (Set.notMem_empty _)) (fun R _ ↦ congrFun hL.fixed R)
      (fun R _ ↦ (hL.pos R).ne') (fun R _ ↦ hL.ne_top R) (hL.ne_top B)
      (fun R _ ↦ (congrFun hw R).le) hLw hlt (Set.notMem_empty A) hAB
  rw [← huniq L hL]
  by_contra hne
  have hlt : L R < z R := lt_of_le_of_ne (hLz R) (Ne.symm hne)
  obtain ⟨a, hLa, haz⟩ := exists_between (hrise hz hLz (hW.reach R) hlt)
  obtain ⟨y, hy, hya⟩ := hW.exists_isSolvedCharge_apply_eq hRF hL hLa.le haz
  have hLy : L ≤ y := OrderHom.lfp_le _ hy.fixed.le
  obtain ⟨k, hk⟩ := hW.exhaust R
  by_cases hg : Relation.ReflTransGen (fun R S ↦ ∃ p, m R p ≠ 0 ∧ G.mult R p S ≠ 0) R (g k)
  · -- the rule reaches the exit point: `y` and the least fixed point agree there and on the window
    have hgk : y (g k) = L (g k) := by
      by_contra h
      have := hrise hy.fixed hLy hg (lt_of_le_of_ne (hLy _) (Ne.symm h))
      rw [huniq y hy, huniq L hL] at this
      exact lt_irrefl _ this
    have hZ : ((W k)ᶜ)ᶜ.Finite := by simpa using hW.finite k
    have hexitPoint : ∀ R, R ∉ (W k)ᶜ → ∀ p, m R p ≠ 0 → ∀ S ∈ (G.mult R p).support,
        S ∈ (W k)ᶜ → S = g k := fun R hR p hp S hS hSW ↦
      (hW.single_exit k R (not_not.mp hR) p hp S (Finsupp.mem_support_iff.mp hS)).resolve_left hSW
    have h0 : R₀ ∉ (W k)ᶜ := not_not.mpr (hW.mono (Nat.zero_le k) hW.start_mem)
    classical
    have h1 := lfp_layerPhiAtShares_update_top_eq hRF hZ hexitPoint
      (fun R _ ↦ congrFun hy.fixed R) (fun R _ ↦ hy.ne_top R) R₀ h0
    have h2 := lfp_layerPhiAtShares_update_top_eq hRF hZ hexitPoint
      (fun R _ ↦ congrFun hL.fixed R) (fun R _ ↦ hL.ne_top R) R₀ h0
    rw [hgk, h2, hya] at h1
    exact hLa.ne h1
  · -- the rule reaches finitely many rules, and the truncations settle on them
    set F : Set V := {S | Relation.ReflTransGen
      (fun R S ↦ ∃ p, m R p ≠ 0 ∧ G.mult R p S ≠ 0) R S}
    have hFW : F ⊆ W k := fun S hS ↦ by
      induction hS with
      | refl => exact hk
      | @tail A B hA hAB ih =>
        obtain ⟨p, hp, hB⟩ := hAB
        refine (hW.single_exit k A ih p hp B hB).resolve_right fun h ↦ hg ?_
        rw [← h]
        exact hA.tail ⟨p, hp, hB⟩
    exact absurd (iInf_lfp_layerPhiAtShares_top_apply_le_of_closed hL.fixed
      ((hW.finite k).subset hFW) (fun S hS p hp S' hS' ↦
        Relation.ReflTransGen.tail hS ⟨p, hp, Finsupp.mem_support_iff.mp hS'⟩) e
      Relation.ReflTransGen.refl) (not_le.mpr hlt)

/-- **A non-computable value is never forced on the class**: on a computable presentation of a
family of countable skeletons with computable charges and shares, at a member under the positive
rule floor exhausted by finite windows each left through one rule, with the start reaching every
rule through productions of nonzero share, a solved charge whose value at `R` is not computable has
a second solved charge that takes another value at `R`. -/
theorem ComputablePresentation.exists_isSolvedCharge_apply_ne {α : Type*}
    {V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
    {γ : ∀ a, ∀ R, (G a).Production R → ℝ≥0} {m : ∀ a, ∀ R, (G a).Production R → ℝ≥0∞}
    (P : ComputablePresentation G) (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    (hm : P.IsComputableRow m) (a : α) (hRF : (G a).HasPositiveRuleFloor (γ a) (m a))
    {W : ℕ → Set V} {g : ℕ → V} {R₀ : V} (hW : (G a).IsSingleExitExhaustion (m a) W g R₀)
    {x : V → ℝ≥0∞} (hx : (G a).IsSolvedCharge (γ a) (m a) x) (R : V)
    (hnc : ¬ ENNReal.IsComputable fun _ : Unit ↦ x R) :
    ∃ y, (G a).IsSolvedCharge (γ a) (m a) y ∧ y R ≠ x R := by
  by_contra h
  push Not at h
  have he : ∀ N, {S : V | Encodable.encode S ≤ N}.Finite := fun N ↦
    (Set.finite_Iic N).preimage Encodable.encode_injective.injOn
  have hz := hW.iInf_lfp_layerPhiAtShares_top_apply_eq hRF hx h he
  refine hnc ⟨?_, ?_⟩
  · rw [← h _ (isSolvedCharge_chargedLfp_of_isSolvedCharge hRF hx)]
    exact P.isLowerSemicomputable_chargedLfp_apply hγ hm a hRF R
  · rw [← hz]
    exact P.isUpperSemicomputable_iInf_lfp_layerPhiAtShares_top_apply hγ hm a hRF he R

end CountableSkeleton

end PricedGrammars
