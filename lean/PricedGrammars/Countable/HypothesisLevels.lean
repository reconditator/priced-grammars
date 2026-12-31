/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Countable.EnumeratedPresentation
import Mathlib.Algebra.CharP.Defs
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Classical.Computability.RefutableProjection
import PricedGrammars.Classical.Computability.RefutableUniversal
import PricedGrammars.Classical.Computability.SemicomputableLevels
import PricedGrammars.Countable.CodedHypothesisRefutation
import PricedGrammars.Countable.ComputableReach
import PricedGrammars.Countable.EnumeratedCodedHypothesisRefutation
import PricedGrammars.Countable.EnumeratedOfComputablePresentation

/-!
# The levels of the hypotheses on a presented charge, share vector or law

The theorems that compute the pricing on presented skeletons take hypotheses that nobody checks for
the caller: that the charge is positive, that the shares are a share profile, that the charge has a
floor, that a code gives the share scale. For a presented family each hypothesis is a predicate of
the parameter, and this file places each at a level of the arithmetical hierarchy. What decides the
level is what the hypothesis says of a rule with infinitely many productions, and whether it asks
for one bound over all rules or for one at each rule.

## Main results

* `EnumeratedPresentation.isPi_one_forall_pos` — "every entry of a computable row is positive" (a
  positive charge, positive shares, a strictly positive law) is `Π⁰₁`.
* `ComputablePresentation.isPi_one_isShareProfile`,
  `EnumeratedPresentation.isPi_two_isShareProfile` — "the shares are a share profile" is `Π⁰₁`
  where every rule has finitely many productions, listed at once, and `Π⁰₂` where the productions
  are enumerated.
* `EnumeratedPresentation.isLowerSemicomputable_shareScale`,
  `EnumeratedPresentation.isPi_two_isShareScaleCode` — the share scale is approximated from below,
  and "this code gives the share scale from above" is `Π⁰₂`.
* `EnumeratedPresentation.isSigma_two_hasChargeFloor` — "one floor below every charge" is `Σ⁰₂`.
* `EnumeratedPresentation.isPi_three_hasPerRuleChargeFloor`,
  `EnumeratedPresentation.isPi_three_shareScale_ne_top`,
  `EnumeratedPresentation.isPi_three_hasPositiveRuleFloor` — "a charge floor at every rule",
  "finite share scale at every rule" and "`Σ m/γ` finite at every rule" are `Π⁰₃`.
* `HasFiniteProductions.hasPerRuleChargeFloor_iff`,
  `ComputablePresentation.isPi_one_hasPerRuleChargeFloor` — with finitely many productions at each
  rule a floor at every rule is a positive charge, a `Π⁰₁` condition.
* `EnumeratedPresentation.rePred_refs`, `EnumeratedPresentation.rePred_reach` — "this rule
  references that one" and "this rule reaches that one" are recursively enumerable.
* `EnumeratedPresentation.isPi_two_isPositiveLaw_and_isIrreducible` — "the law is strictly positive
  with an irreducible mean matrix" is `Π⁰₂`.

## Modeling decisions

* **Entries are computed exactly.** A computable row names each entry by a fraction code, so the
  sign of an entry is decided. For entries that are only approximated the levels are others.
* **The hypothesis is a predicate of the parameter of a presented family**, not of a grammar: the
  level is that of the question asked uniformly over the family.

## Scope

* Upper bounds. That each level is attained is shown on witness families in the modules
  `PricedGrammars.Witness.CountablePositivityLevelWitness`,
  `PricedGrammars.Witness.CountableHypothesisLevelWitness`,
  `PricedGrammars.Witness.CountableRuleFloorLevelWitness` and
  `PricedGrammars.Witness.CountableIrreducibleLevelWitness`.

## Tags

countable skeleton, computable presentation, arithmetical hierarchy, share profile, charge floor
-/

@[expose] public section

open ArithmeticalHierarchy
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- Where every rule has finitely many productions, a floor at each rule is a positive charge. -/
theorem HasFiniteProductions.hasPerRuleChargeFloor_iff {V : Type*} {G : CountableSkeleton V}
    (hG : G.HasFiniteProductions) (γ : ∀ R, G.Production R → ℝ≥0) :
    G.HasPerRuleChargeFloor γ ↔ G.IsPositiveCharge γ := by
  refine ⟨fun h R p ↦ ?_, fun h R ↦ ?_⟩
  · obtain ⟨c, hc, hp⟩ := h R
    exact hc.trans_le (hp p)
  · have := hG R
    have := G.nonempty R
    obtain ⟨p, hp⟩ := Finite.exists_min (γ R)
    exact ⟨γ R p, h R p, hp⟩

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}

section Enumerated

variable (E : EnumeratedPresentation G)

include E

/-- **"Every entry of a computable row is positive" is `Π⁰₁`** on every enumerated presentation: a
positive charge, positive shares, a strictly positive law. -/
theorem EnumeratedPresentation.isPi_one_forall_pos
    {f : ∀ a R, (G a).Production R → ℝ≥0∞}
    (hf : E.IsComputableRow f) : IsPi 1 fun a ↦ ∀ R p, 0 < f a R p := by
  obtain ⟨c, hc, hval⟩ := hf
  have hg : Computable₂ fun (a : α) (y : V × ℕ) ↦
      !(E.enum a y).isSome || FracCode.blt (FracCode.ofNat 0) (c a y) :=
    (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp (Primrec.option_isSome.to_comp.comp
      E.computable_enum)) (FracCode.primrec₂_blt.to_comp.comp (Computable.const _) hc)).to₂
  refine isPi_one_iff.2 <| (REPred.not_forall_of_computable₂ hg).of_eq fun a ↦ not_congr ?_
  simp only [Bool.or_eq_true, Bool.not_eq_true', FracCode.blt_iff, ENNReal.ofFracCode_ofNat,
    Nat.cast_zero, Prod.forall]
  refine ⟨fun h R p ↦ ?_, fun h R k ↦ ?_⟩
  · rw [hval]
    refine (h R (E.prodEquiv a R p)).resolve_left ?_
    simp [(E.prodEquiv a R p).2]
  · by_cases hk : (E.enum a (R, k)).isSome
    · right
      have := h R ((E.prodEquiv a R).symm ⟨k, hk⟩)
      rwa [hval, Equiv.apply_symm_apply] at this
    · left; simpa using hk

/-- **The share scale is approximated from below** on every enumerated presentation. Here the shares
are a computable row. -/
theorem EnumeratedPresentation.isLowerSemicomputable_shareScale
    {m : ∀ a R, (G a).Production R → ℝ≥0∞} (hm : E.IsComputableRow m) :
    ENNReal.IsLowerSemicomputable fun x : α × V ↦ (G x.1).shareScale (m x.1) x.2 := by
  obtain ⟨c, hc, hval⟩ := hm
  let t : α × V → ℕ → FracCode := fun x k ↦
    bif (E.enum x.1 (x.2, k)).isSome then c x.1 (x.2, k) else FracCode.ofNat 0
  have ht : Computable₂ t := by
    have hy : Computable fun y : (α × V) × ℕ ↦ (y.1.2, y.2) :=
      (Computable.snd.comp Computable.fst).pair Computable.snd
    exact (Computable.cond (Primrec.option_isSome.to_comp.comp
      (E.computable_enum.comp (Computable.fst.comp Computable.fst) hy))
      (hc.comp (Computable.fst.comp Computable.fst) hy) (Computable.const _)).to₂
  refine ⟨fun x N ↦ FracCode.sum ((List.range N).map (t x)), ?_, fun x ↦ ?_⟩
  · exact (FracCode.primrec_sum.to_comp.comp (Computable.list_map
      (Primrec.list_range.to_comp.comp Computable.snd)
      (ht.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂)).to₂
  · obtain ⟨a, R⟩ := x
    have h1 : (G a).shareScale (m a) R = ∑' k, ENNReal.ofFracCode (t (a, R) k) := by
      rw [shareScale, ← (E.prodEquiv a R).symm.tsum_eq]
      rw [← tsum_subtype_eq_of_support_subset (s := {k | (E.enum a (R, k)).isSome})]
      · refine tsum_congr fun k ↦ ?_
        have hk : (E.enum a (R, (k : ℕ))).isSome = true := k.2
        rw [hval, Equiv.apply_symm_apply]
        simp [t, hk]
      · intro k hk
        by_contra h
        exact hk (by simp [t, show (E.enum a (R, k)).isSome = false by simpa using h])
    refine h1.trans ?_
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_congr fun N ↦ ?_
    rw [ENNReal.ofFracCode_sum, List.map_map]
    rfl

/-- **"The shares are a share profile" is `Π⁰₂`** on every enumerated presentation. Here the shares
are a computable row. -/
theorem EnumeratedPresentation.isPi_two_isShareProfile
    {m : ∀ a R, (G a).Production R → ℝ≥0∞} (hm : E.IsComputableRow m) :
    IsPi 2 fun a ↦ (G a).IsShareProfile (m a) := by
  have h1 : ENNReal.IsUpperSemicomputable fun _ : α × V ↦ (1 : ℝ≥0∞) := by
    simpa using (ENNReal.isComputable_ofFracCode (ι := α × V)
      (Computable.const (FracCode.ofNat 1))).2
  refine (((E.isPi_one_forall_pos hm).succ.and
    (isPi_one_iff.2 (E.rePred_not_forall_shareScale_le_one hm)).succ).and
    (h1.isPi_two_forall_le (E.isLowerSemicomputable_shareScale hm))).of_eq fun a ↦ ?_
  refine ⟨fun ⟨⟨hp, hl⟩, hg⟩ ↦ ⟨fun R p ↦ ⟨hp R p, ?_⟩, fun R ↦ le_antisymm (hl R) (hg R)⟩,
    fun h ↦ ⟨⟨fun R p ↦ (h.1 R p).1, fun R ↦ (h.2 R).le⟩, fun R ↦ (h.2 R).ge⟩⟩
  exact ((ENNReal.le_tsum p).trans (hl R)).trans_lt ENNReal.one_lt_top |>.ne

/-- **"The code `u` gives the share scale from above" is `Π⁰₂`** on every enumerated presentation.
Here the shares are a computable row and the code `u` is computable. -/
theorem EnumeratedPresentation.isPi_two_isShareScaleCode
    {m : ∀ a R, (G a).Production R → ℝ≥0∞} (hm : E.IsComputableRow m)
    {u : α × V → ℕ → FracCode} (hu : Computable₂ u) :
    IsPi 2 fun a ↦ ∀ R, (G a).shareScale (m a) R = ⨅ k, ENNReal.ofFracCode (u (a, R) k) := by
  have hl := E.isLowerSemicomputable_shareScale hm
  have h1 : REPred fun a ↦ ¬ ∀ x : V × ℕ, (G a).shareScale (m a) x.1 ≤
      ENNReal.ofFracCode (u (a, x.1) x.2) := by
    obtain ⟨d, hd, hdv⟩ := hl
    have hf : Computable₂ fun (a : α) (x : (V × ℕ) × ℕ) ↦
        FracCode.ble (d (a, x.1.1) x.2) (u (a, x.1.1) x.1.2) := by
      have hx : Computable fun y : α × ((V × ℕ) × ℕ) ↦ (y.1, y.2.1.1) :=
        Computable.fst.pair (Computable.fst.comp (Computable.fst.comp Computable.snd))
      exact (FracCode.primrec₂_ble.to_comp.comp
        (hd.comp hx (Computable.snd.comp Computable.snd))
        (hu.comp hx (Computable.snd.comp (Computable.fst.comp Computable.snd)))).to₂
    refine (REPred.not_forall_of_computable₂ hf).of_eq fun a ↦ not_congr ?_
    simp only [FracCode.ble_iff]
    refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
    · exact (hdv (a, x.1)).trans_le (iSup_le fun n ↦ h (x, n))
    · exact (le_iSup (fun n ↦ ENNReal.ofFracCode (d (a, x.1.1) n)) x.2).trans
        ((hdv (a, x.1.1)).symm.trans_le (h x.1))
  have hus : ENNReal.IsUpperSemicomputable fun x : α × V ↦ ⨅ k, ENNReal.ofFracCode (u x k) :=
    ⟨u, hu, fun _ ↦ rfl⟩
  refine ((isPi_one_iff.2 h1).succ.and (hus.isPi_two_forall_le hl)).of_eq fun a ↦ ?_
  exact ⟨fun h R ↦ le_antisymm (le_iInf fun k ↦ h.1 (R, k)) (h.2 R),
    fun h ↦ ⟨fun x ↦ (h x.1).trans_le (iInf_le _ x.2), fun R ↦ (h R).ge⟩⟩

/-- **"The charge has a floor" is `Σ⁰₂`** on every enumerated presentation. Here the charge is a
computable row. -/
theorem EnumeratedPresentation.isSigma_two_hasChargeFloor
    {γ : ∀ a R, (G a).Production R → ℝ≥0}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) :
    IsSigma 2 fun a ↦ (G a).HasChargeFloor (γ a) := by
  refine isPi_not_iff.1 <| (IsSigma.forall
    (p := fun a (q : FracCode) ↦ ¬ (G a).IsChargeFloorCode (γ a) q)
    (isSigma_one_iff.2 (E.rePred_not_isChargeFloorCode hγ))).of_eq fun a ↦ ?_
  rw [← not_exists, not_iff_not]
  refine ⟨fun ⟨q, hq⟩ ↦ hq.hasChargeFloor, fun ⟨c, hc, h⟩ ↦ ?_⟩
  obtain ⟨q, h0, hq⟩ := ENNReal.exists_ofFracCode_some_btwn (ENNReal.coe_pos.2 hc)
  exact ⟨some q, h0.ne', ENNReal.ofFracCode_some_ne_top q,
    fun R p ↦ hq.le.trans (ENNReal.coe_le_coe.2 (h R p))⟩

/-- **"Every rule has a charge floor of its own" is `Π⁰₃`** on every enumerated presentation. Here
the charge is a computable row. -/
theorem EnumeratedPresentation.isPi_three_hasPerRuleChargeFloor
    {γ : ∀ a R, (G a).Production R → ℝ≥0}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) :
    IsPi 3 fun a ↦ (G a).HasPerRuleChargeFloor (γ a) := by
  obtain ⟨c, hc, hval'⟩ := hγ
  have hval : ∀ a R p, (γ a R p : ℝ≥0∞) = ENNReal.ofFracCode (c a (R, E.prodEquiv a R p)) := hval'
  refine IsSigma.forall (p := fun a R ↦ ∃ d : ℝ≥0, 0 < d ∧ ∀ p, d ≤ γ a R p) ?_
  -- a floor at `R` is a fraction `q ≠ 0, ∞` below every charge at `R`
  have hg : Computable₂ fun (x : (α × V) × FracCode) (k : ℕ) ↦
      (FracCode.blt (FracCode.ofNat 0) x.2 && FracCode.blt x.2 none) &&
        (!(E.enum x.1.1 (x.1.2, k)).isSome || FracCode.ble x.2 (c x.1.1 (x.1.2, k))) := by
    have ha : Computable fun y : ((α × V) × FracCode) × ℕ ↦ y.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hk : Computable fun y : ((α × V) × FracCode) × ℕ ↦ (y.1.1.2, y.2) :=
      (Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd
    have hq : Computable fun y : ((α × V) × FracCode) × ℕ ↦ y.1.2 :=
      Computable.snd.comp Computable.fst
    exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
      (FracCode.primrec₂_blt.to_comp.comp (Computable.const _) hq)
      (FracCode.primrec₂_blt.to_comp.comp hq (Computable.const none)))
      (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp (Primrec.option_isSome.to_comp.comp
        (E.computable_enum.comp ha hk))) (FracCode.primrec₂_ble.to_comp.comp hq
          (hc.comp ha hk)))).to₂
  refine isPi_not_iff.1 <| (IsSigma.forall (p := fun (x : α × V) (q : FracCode) ↦ ¬ ∀ k : ℕ,
      ((FracCode.blt (FracCode.ofNat 0) q && FracCode.blt q none) &&
        (!(E.enum x.1 (x.2, k)).isSome || FracCode.ble q (c x.1 (x.2, k)))) = true)
    (isSigma_one_iff.2 (REPred.not_forall_of_computable₂ hg))).of_eq fun x ↦ ?_
  obtain ⟨a, R⟩ := x
  rw [← not_exists, not_iff_not]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', FracCode.blt_iff,
    FracCode.ble_iff, ENNReal.ofFracCode_ofNat, Nat.cast_zero, ENNReal.ofFracCode_none]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨⟨h0, ht⟩, -⟩ := hq 0
    refine ⟨(ENNReal.ofFracCode q).toNNReal, ENNReal.toNNReal_pos h0.ne' ht.ne, fun p ↦ ?_⟩
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal ht.ne, hval a R p]
    refine ((hq (E.prodEquiv a R p)).2).resolve_left ?_
    simp [(E.prodEquiv a R p).2]
  · rintro ⟨d, hd, h⟩
    obtain ⟨q, h0, hq⟩ := ENNReal.exists_ofFracCode_some_btwn (ENNReal.coe_pos.2 hd)
    refine ⟨some q, fun k ↦ ⟨⟨h0, lt_top_iff_ne_top.2 (ENNReal.ofFracCode_some_ne_top q)⟩, ?_⟩⟩
    by_cases hk : (E.enum a (R, k)).isSome
    · right
      have h1 := hval a R ((E.prodEquiv a R).symm ⟨k, hk⟩)
      rw [Equiv.apply_symm_apply] at h1
      exact hq.le.trans ((ENNReal.coe_le_coe.2 (h _)).trans_eq h1)
    · left; simpa using hk

/-- **"The share scale is finite at every rule" is `Π⁰₃`** on every enumerated presentation. Here
the shares are a computable row. -/
theorem EnumeratedPresentation.isPi_three_shareScale_ne_top
    {m : ∀ a R, (G a).Production R → ℝ≥0∞} (hm : E.IsComputableRow m) :
    IsPi 3 fun a ↦ ∀ R, (G a).shareScale (m a) R ≠ ⊤ :=
  IsSigma.forall (p := fun a R ↦ (G a).shareScale (m a) R ≠ ⊤)
    (ENNReal.IsLowerSemicomputable.isSigma_two_ne_top (E.isLowerSemicomputable_shareScale hm))

/-- **"`Σ m/γ` is finite at every rule", the floor of the solved charge, is `Π⁰₃`** on every
enumerated presentation. Here the charge and the shares are computable rows. -/
theorem EnumeratedPresentation.isPi_three_hasPositiveRuleFloor
    {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m) :
    IsPi 3 fun a ↦ (G a).HasPositiveRuleFloor (γ a) (m a) := by
  obtain ⟨c, hc, hcv⟩ := hγ
  obtain ⟨d, hd, hdv⟩ := hm
  have h : E.IsComputableRow fun a R p ↦ m a R p / (γ a R p : ℝ≥0∞) :=
    ⟨fun a y ↦ FracCode.div (d a y) (c a y), (FracCode.primrec₂_div.to_comp.comp hd hc).to₂,
      fun a R p ↦ by rw [ENNReal.ofFracCode_div, ← hdv, ← hcv]⟩
  exact E.isPi_three_shareScale_ne_top h

end Enumerated

section Computable

variable (P : ComputablePresentation G)

include P

/-- **"The shares are a share profile" is `Π⁰₁`** where each rule has finitely many productions,
listed at once. Here the shares are a computable row. -/
theorem ComputablePresentation.isPi_one_isShareProfile
    {m : ∀ a R, (G a).Production R → ℝ≥0∞} (hm : P.IsComputableRow m) :
    IsPi 1 fun a ↦ (G a).IsShareProfile (m a) := by
  have hge : IsPi 1 fun a ↦ ∀ R, 1 ≤ (G a).shareScale (m a) R := by
    obtain ⟨c, hc, hval⟩ := id hm
    let s : α → V → FracCode := fun a R ↦
      FracCode.sum ((List.range (P.refLists a R).length).map fun k ↦ c a (R, k))
    have hs : Computable₂ s := by
      have hlen : Computable fun x : α × V ↦ (P.refLists x.1 x.2).length :=
        Primrec.list_length.to_comp.comp (P.computable_rows.comp Computable.fst Computable.snd)
      exact (FracCode.primrec_sum.to_comp.comp (Computable.list_map
        (Primrec.list_range.to_comp.comp hlen)
        (hc.comp (Computable.fst.comp Computable.fst)
          ((Computable.snd.comp Computable.fst).pair Computable.snd)).to₂)).to₂
    have hf : Computable₂ fun a R ↦ FracCode.ble (FracCode.ofNat 1) (s a R) :=
      (FracCode.primrec₂_ble.to_comp.comp (Computable.const _) hs).to₂
    refine isPi_one_iff.2 <| (REPred.not_forall_of_computable₂ hf).of_eq fun a ↦
      not_congr (forall_congr' fun R ↦ ?_)
    have hsum : (G a).shareScale (m a) R = ENNReal.ofFracCode (s a R) := by
      rw [shareScale, P.tsum_eq_sum_range (φ := fun k ↦ ENNReal.ofFracCode (c a (R, k)))
        (fun p ↦ hval a R p), ENNReal.ofFracCode_sum, List.map_map]
      rfl
    rw [FracCode.ble_iff, ENNReal.ofFracCode_ofNat, Nat.cast_one, hsum]
  refine (((P.toEnumeratedPresentation.isPi_one_forall_pos hm.toEnumeratedPresentation).and
    (isPi_one_iff.2 (P.rePred_not_forall_shareScale_le_one hm))).and hge).of_eq fun a ↦ ?_
  refine ⟨fun ⟨⟨hp, hl⟩, hg⟩ ↦ ⟨fun R p ↦ ⟨hp R p, ?_⟩, fun R ↦ le_antisymm (hl R) (hg R)⟩,
    fun h ↦ ⟨⟨fun R p ↦ (h.1 R p).1, fun R ↦ (h.2 R).le⟩, fun R ↦ (h.2 R).ge⟩⟩
  exact ((ENNReal.le_tsum p).trans (hl R)).trans_lt ENNReal.one_lt_top |>.ne

/-- "The charge is positive" is `Π⁰₁` on every computable presentation. Here the charge is a
computable row. -/
theorem ComputablePresentation.isPi_one_isPositiveCharge {γ : ∀ a R, (G a).Production R → ℝ≥0}
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) :
    IsPi 1 fun a ↦ (G a).IsPositiveCharge (γ a) :=
  (P.toEnumeratedPresentation.isPi_one_forall_pos hγ.toEnumeratedPresentation).of_eq fun a ↦ by
    simp only [ENNReal.coe_pos]
    exact Iff.rfl

/-- **A floor at every rule is `Π⁰₁`** where each rule has finitely many productions, listed at
once. Here the charge is a computable row. -/
theorem ComputablePresentation.isPi_one_hasPerRuleChargeFloor {γ : ∀ a R, (G a).Production R → ℝ≥0}
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) :
    IsPi 1 fun a ↦ (G a).HasPerRuleChargeFloor (γ a) :=
  (P.toEnumeratedPresentation.isPi_one_forall_pos hγ.toEnumeratedPresentation).of_eq fun a ↦ by
    simp only [ENNReal.coe_pos]
    exact ((P.hasFiniteProductions a).hasPerRuleChargeFloor_iff (γ a)).symm

end Computable

/-! ### Strongly connected references -/

section Reach

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  (E : EnumeratedPresentation G)

include E

/-- A reference is seen in the cut skeleton at some stage. -/
theorem EnumeratedPresentation.refs_iff_exists_cutSkeleton (a : α) (R S : V) :
    (G a).Refs R S ↔ ∃ N, (E.cutSkeleton (a, N)).Refs R S := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨E.prodEquiv a R p, Fin.last _, ?_⟩
    simpa [(E.prodEquiv a R p).2] using hp
  · rintro ⟨N, k, hk⟩
    by_cases h : (E.enum a (R, k)).isSome
    · exact ⟨(E.prodEquiv a R).symm ⟨k, h⟩, by simpa [h] using hk⟩
    · exact absurd (by simp [h]) hk

/-- A reference seen at one stage is seen at every later one. -/
theorem EnumeratedPresentation.refs_cutSkeleton_mono (a : α) {N N' : ℕ} (h : N ≤ N') {R S : V}
    (hr : (E.cutSkeleton (a, N)).Refs R S) : (E.cutSkeleton (a, N')).Refs R S := by
  obtain ⟨k, hk⟩ := hr
  exact ⟨⟨k, by have := k.2; simp only at this ⊢; omega⟩, hk⟩

/-- A reference path is seen in the cut skeleton at some stage. -/
theorem EnumeratedPresentation.reach_iff_exists_cutSkeleton (a : α) (R S : V) :
    (G a).Reach R S ↔ ∃ N, (E.cutSkeleton (a, N)).Reach R S := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, Relation.ReflTransGen.refl⟩
    | tail _ h ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨N', hN'⟩ := (E.refs_iff_exists_cutSkeleton a _ _).1 h
      exact ⟨max N N', (Relation.ReflTransGen.mono
        (fun _ _ ↦ E.refs_cutSkeleton_mono a (le_max_left N N')) _ _ hN).tail
          (E.refs_cutSkeleton_mono a (le_max_right N N') hN')⟩
  · rintro ⟨N, hN⟩
    exact Relation.ReflTransGen.mono
      (fun _ _ h ↦ (E.refs_iff_exists_cutSkeleton a _ _).2 ⟨N, h⟩) _ _ hN

/-- **Reaching is recursively enumerable** on every enumerated presentation, uniformly in the
parameter, the start and the target. -/
theorem EnumeratedPresentation.rePred_reach :
    REPred fun q : α × V × V ↦ (G q.1).Reach q.2.1 q.2.2 := by
  have h := isSigma_one_iff.2 E.cutPresentation.rePred_reach
  refine (REPred.exists_of_prod (p := fun (q : α × V × V) (N : ℕ) ↦
    (E.cutSkeleton (q.1, N)).Reach q.2.1 q.2.2) (isSigma_one_iff.1 (h.comp
    (f := fun y : (α × V × V) × ℕ ↦ ((y.1.1, y.2), y.1.2))
    (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
      (Computable.snd.comp Computable.fst))))).of_eq fun q ↦ ?_
  exact (E.reach_iff_exists_cutSkeleton q.1 _ _).symm

/-- Being referenced is recursively enumerable on every enumerated presentation. -/
theorem EnumeratedPresentation.rePred_refs :
    REPred fun q : α × V × V ↦ (G q.1).Refs q.2.1 q.2.2 := by
  classical
  have hc : Computable₂ fun (q : α × V × V) (N : ℕ) ↦
      ((E.cutPresentation.refLists (q.1, N) q.2.1).flatten).any fun T ↦ decide (T = q.2.2) :=
    (Computable.list_any (Primrec.list_flatten.to_comp.comp (E.cutPresentation.computable_rows.comp
      ((Computable.fst.comp Computable.fst).pair Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.fst))))
      (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.snd.comp (Computable.snd.comp
        (Computable.fst.comp Computable.fst)))).to₂).to₂
  refine (REPred.exists_of_computable₂ hc).of_eq fun q ↦ ?_
  rw [E.refs_iff_exists_cutSkeleton]
  refine exists_congr fun N ↦ ?_
  rw [E.cutPresentation.refs_iff_mem_flatten]
  simp

/-- **"The law is strictly positive and its mean matrix is irreducible" is `Π⁰₂`** on every
enumerated presentation, at a proper law with computable rows. -/
theorem EnumeratedPresentation.isPi_two_isPositiveLaw_and_isIrreducible
    {Q : ∀ a, (G a).ProperLaw} (hQ : E.IsComputableRow fun a ↦ (Q a).rows) :
    IsPi 2 fun a ↦ IsPositiveLaw (Q a) ∧ ((G a).meanMatrix (Q a).rows).IsIrreducible := by
  have h1 : IsSigma 1 fun x : (α × V) × V ↦ Relation.TransGen (G x.1.1).Refs x.1.2 x.2 := by
    refine (IsSigma.exists (p := fun (x : (α × V) × V) (T : V) ↦
      (G x.1.1).Refs x.1.2 T ∧ (G x.1.1).Reach T x.2) (IsSigma.and
        ((isSigma_one_iff.2 E.rePred_refs).comp (f := fun y : ((α × V) × V) × V ↦
          (y.1.1.1, y.1.1.2, y.2)) ?_)
        ((isSigma_one_iff.2 E.rePred_reach).comp (f := fun y : ((α × V) × V) × V ↦
          (y.1.1.1, y.2, y.1.2)) ?_))).of_eq fun x ↦ Relation.TransGen.head'_iff.symm
    · exact (Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)
    · exact (Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.pair (Computable.snd.comp Computable.fst))
  have h2 : IsPi 2 fun a ↦ ∀ R S, Relation.TransGen (G a).Refs R S :=
    IsPi.forall (p := fun a R ↦ ∀ S, Relation.TransGen (G a).Refs R S)
      (IsPi.forall (p := fun (x : α × V) S ↦ Relation.TransGen (G x.1).Refs x.2 S) h1.isPi_succ)
  exact ((E.isPi_one_forall_pos hQ).succ.and h2).of_eq fun a ↦
    ⟨fun h ↦ ⟨h.1, (isIrreducible_meanMatrix_iff h.1).2 h.2⟩,
      fun h ↦ ⟨h.1, (isIrreducible_meanMatrix_iff h.1).1 h.2⟩⟩

end Reach

end CountableSkeleton

end PricedGrammars
