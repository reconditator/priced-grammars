/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ChangeShares
public import PricedGrammars.StructureChange.SharePolicy
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConditionedKeptLikelihood
import PricedGrammars.StructureChange.HandOnSafety
import PricedGrammars.StructureChange.KeepLawAgreement
import PricedGrammars.StructureChange.StructureChangeAdmissibility

/-!
# The law vector and the keep vector of the restriction to the productive part

At a start `s` that derives (`hs : G.IsProductive s`) the restriction to the productive part
`restrictToProductive s hs` keeps the rules reached from `s` through productions that finish,
each with the productions that finish. Its offer `restrictionShareRules` carries two share
vectors: the keep vector (the old shares, rescaled over the kept productions) and the law vector
(the chart's read-off of the old pricing conditioned on finishing inside the kept productions).
This file shows that the law vector keeps that conditioned law, and that the two vectors agree at
every rule below which nothing is removed.

## Main results

* `Skeleton.prob_restrictionConditionedRows_of_forget` — for a strictly positive proper law `Q`
  of `G`, a derivation of the restriction from the start reading `τ` in `G` has, under the
  conditioned rows `restrictionConditionedRows`, the probability `τ.prob Q` divided by the kept
  probability of the start.
* `Skeleton.restrictionShareRules_law_keeps` — on an admissible `G` at a share vector, with the
  restriction productive at a positive charge `γ'`: the law vector is a share vector
  pricing the restriction to the conditioned rows, the only one at `γ'`, and a derivation reading
  `τ` in `G` has `τ`'s probability divided by the kept probability of the start.
* `Skeleton.restrictionShareRules_keep_eq_law_of_univ` — charged by a family satisfying the
  contract on both skeletons, on a productive `G` at a share vector, with the restriction
  productive: the keep vector and the law vector agree at every production of every
  rule `x` of the restriction such that every rule `G` reaches from `x` keeps all its productions.

## Modeling decisions

* **The rows are read at the surviving rules.** The rules of the restriction are a subtype of
  the rules of `G` and its productions the kept ones, so the conditioned rows
  `restrictionConditionedRows` and the keep vector `restrictionKeepShares` are the rows of the
  productive kept set read at the surviving rules; a derivation of the restriction is read in `G`
  by `restrictCoarsening`.
* **Agreement below a fully kept rule.** Below a rule every rule of whose reach keeps all its
  productions, `G` and the restriction agree (through the productive kept set, in a private
  step); the family's locality gives the charges there.
* **Pricing coordinates.** No probability row is edited: the conditioned rows only name the law
  the law vector is priced to.

## Scope

The likelihood identity is stated for derivations of the restriction from its start. The
agreement of the keep and law vectors is shown only at rules below which every production is kept;
nothing is claimed here at a rule that reaches a removed production.

## Tags

restriction, productive part, conditioned law, keep vector, law vector, likelihood
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

section Restriction

variable {V : Type} [Fintype V] {G : Skeleton V}

/-- A productive production is a production of the restriction along the productive
productions. -/
private theorem mem_keptProductiveMask_productiveMask {R : V} {p : G.Production R}
    (hp : p ∈ G.productiveMask R) : p ∈ G.keptProductiveMask G.productiveMask R :=
  (G.mem_keptProductiveMask _).2 ⟨hp, fun S hS =>
    isMaskProductive_productiveMask_of_isProductive ((G.mem_productiveMask).1 hp S hS)⟩

/-- The restriction to the productive part, at a start that derives, coarsens onto the restriction
along the productive productions: a rule to itself, a production to itself. -/
private noncomputable def productiveKeptCoarsening (s : V) (hs : G.IsProductive s) :
    GrammarCoarsening.Coarsening (G.restrictToProductive s hs)
      (G.restrictToKept G.productiveMask s
        (isMaskProductive_productiveMask_of_isProductive hs)) where
  vmap R := ⟨R.1, (G.mem_keptReachSet _ _).2 (CountFlow.UsedReaches.mono
    (fun _ _ hq => mem_keptProductiveMask_productiveMask hq) ((G.mem_productiveReachSet hs).1 R.2))⟩
  emap := fun _ p => ⟨p.1, mem_keptProductiveMask_productiveMask p.2⟩
  ref := fun R p =>
    { toFun := fun x => ⟨⟨x.1.1, (G.mem_productiveReachSet hs).2
          (((G.mem_productiveReachSet hs).1 R.2).step p.1 p.2
            fun h0 => (Fin.cast h0 x.2).elim0)⟩, x.2⟩
      invFun := fun y => ⟨⟨y.1.1, (G.mem_keptReachSet _ _).2 (CountFlow.UsedReaches.mono
          (fun _ _ hq => mem_keptProductiveMask_productiveMask hq)
          ((G.mem_productiveReachSet hs).1 y.1.2))⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ref_fst := fun _ _ _ => rfl

/-- The likelihood of a derivation of the restriction read on the restriction along the productive
productions, under the conditioned rows there, is its likelihood under the conditioned rows read on
the restriction. Here the start derives. -/
private theorem prob_productiveKeptCoarsening_forget (s : V) (hs : G.IsProductive s)
    (Q : G.ProdFun) {R : {R : V // R ∈ G.productiveReachSet s hs}}
    (t : (G.restrictToProductive s hs).Derivation R) :
    ((G.productiveKeptCoarsening s hs).forget R t).prob (G.keptConditionedRows Q G.productiveMask s
        (isMaskProductive_productiveMask_of_isProductive hs)) =
      t.prob (G.restrictionConditionedRows s hs Q) := by
  rw [Derivation.prob_eq, Derivation.prob_eq, GrammarCoarsening.Coarsening.uses_forget,
    Multiset.map_map]
  rfl

/-- Reading a derivation of the restriction on the restriction along the productive productions and
then in `G` is reading it in `G` along `restrictCoarsening`. Here the start derives. -/
private theorem forget_productiveKeptCoarsening (s : V) (hs : G.IsProductive s)
    {R : {R : V // R ∈ G.productiveReachSet s hs}}
    (t : (G.restrictToProductive s hs).Derivation R) :
    (G.restrictToKeptCoarsening G.productiveMask s
        (isMaskProductive_productiveMask_of_isProductive hs)).forget _
        ((G.productiveKeptCoarsening s hs).forget R t) =
      (G.restrictCoarsening s hs).forget R t := by
  rw [← GrammarCoarsening.Coarsening.forget_comp]
  rfl

/-- **The conditioned rows read on the restriction give a kept derivation its conditioned
probability**: for a strictly positive proper law `Q` of `G`, a derivation of the restriction from
its start reading `τ` in `G` has, under the rows of `Q` conditioned on the productive part read on
the restriction (`restrictionConditionedRows`), the probability `τ.prob Q` divided by the kept
probability of the start. -/
theorem prob_restrictionConditionedRows_of_forget {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (s : V) (hs : G.IsProductive s)
    (τ' : (G.restrictToProductive s hs).Derivation (G.restrictStart s hs)) (τ : G.Derivation s)
    (h : (G.restrictCoarsening s hs).forget (G.restrictStart s hs) τ' = τ) :
    τ'.prob (G.restrictionConditionedRows s hs Q) =
      τ.prob Q / (G.keptProb Q G.productiveMask s).toReal := by
  rw [← G.prob_productiveKeptCoarsening_forget s hs Q τ',
    (prob_keptConditionedRows hQ hpos G.productiveMask
      (isMaskProductive_productiveMask_of_isProductive hs)
      ((G.productiveKeptCoarsening s hs).forget _ τ')).1,
    forget_productiveKeptCoarsening, h]
  rfl

/-- The productive productions, a kept set (`hk`), agree with the restriction to the productive part
below a surviving rule. Here the start derives. -/
private noncomputable def restrictAgreement (G : Skeleton V) (s : V) (hs : G.IsProductive s)
    (hk : G.IsKeptSet G.productiveMask) (R : {R : V // R ∈ G.productiveReachSet s hs}) :
    (G.maskSub ⟨G.productiveMask, hk⟩).ReachAgreement (G.restrictToProductive s hs) R.1 R where
  ruleEquiv :=
    have fwd : ∀ S, (G.maskSub ⟨G.productiveMask, hk⟩).Reach R.1 S →
        ∃ hS : S ∈ G.productiveReachSet s hs, (G.restrictToProductive s hs).Reach R ⟨S, hS⟩ := by
      intro S h
      induction h with
      | refl => exact ⟨R.2, CountFlow.UsedReaches.refl⟩
      | step _ q _ hm ih =>
        obtain ⟨hT, ih⟩ := ih
        exact ⟨(G.mem_productiveReachSet hs).2
          (((G.mem_productiveReachSet hs).1 hT).step q.1 q.2 hm), ih.step q trivial hm⟩
    have bwd : ∀ S', (G.restrictToProductive s hs).Reach R S' →
        (G.maskSub ⟨G.productiveMask, hk⟩).Reach R.1 S'.1 := by
      intro S' h
      induction h with
      | refl => exact CountFlow.UsedReaches.refl
      | step _ q _ hm ih => exact ih.step q trivial hm
    { toFun := fun S => ⟨⟨S.1, (fwd S.1 S.2).1⟩, (fwd S.1 S.2).2⟩
      invFun := fun S' => ⟨S'.1.1, bwd S'.1 S'.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ruleEquiv_root := rfl
  productionEquiv _ := Equiv.refl _
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

variable [DecidableEq V]

/-- **The restriction to the productive part keeps the law conditioned on finishing in the kept
productions.** On an admissible `G` at a charge `γ` and a share vector `m`, with the restriction
productive at a positive charge `γ'`, the law vector is a share vector pricing the restriction to
the rows of the law `χ_γ(m)` of `G` conditioned on the productive part, the only one at `γ'`, and a
derivation of the restriction from its start reading `τ` in `G` has under those rows `τ`'s
probability under `χ_γ(m)` divided by the kept probability of the start. -/
theorem restrictionShareRules_law_keeps (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (hs : G.IsProductive s)
    (γ' : (G.restrictToProductive s hs).ProdFun)
    (hp' : (G.restrictToProductive s hs).Productive)
    (hγ' : (G.restrictToProductive s hs).IsPositiveCharge γ') :
    (∃ m' : (G.restrictToProductive s hs).ProdFun,
      (G.restrictionShareRules s hs γ' γ m).law = some m' ∧
      (G.restrictToProductive s hs).IsShareVector m' ∧
      (G.restrictToProductive s hs).chart γ' m' = G.restrictionConditionedRows s hs (G.chart γ m) ∧
      ∀ m'' : (G.restrictToProductive s hs).ProdFun,
        (G.restrictToProductive s hs).IsShareVector m'' →
        (G.restrictToProductive s hs).chart γ' m'' =
          G.restrictionConditionedRows s hs (G.chart γ m) →
          m'' = m') ∧
    ∀ (τ' : (G.restrictToProductive s hs).Derivation (G.restrictStart s hs)) (τ : G.Derivation s),
      (G.restrictCoarsening s hs).forget (G.restrictStart s hs) τ' = τ →
        τ'.prob (G.restrictionConditionedRows s hs (G.chart γ m)) =
          τ.prob (G.chart γ m) / (G.keptProb (G.chart γ m) G.productiveMask s).toReal := by
  obtain ⟨hP, hPos, -⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  obtain ⟨h1, h2, h3⟩ := restrictionConditionedRows_chart_safe hadm.productive
    hadm.charge_pos hm s hs
  exact ⟨keepsLaw_of_law_eq_lawShares hp' hγ' h1 h2 h3 rfl,
    fun τ' τ h => prob_restrictionConditionedRows_of_forget hP hPos s hs τ' τ h⟩

/-- **KEEP and LAW of the restriction to the productive part agree away from the removed
productions.** Charged by a family satisfying the contract on both skeletons, on a
productive `G` at a share vector, with the restriction productive, the keep vector
and the law vector agree at every production of every rule `x` of the restriction such that every
rule `G` reaches from `x` keeps all its productions. -/
theorem restrictionShareRules_keep_eq_law_of_univ (G : Skeleton V) (s : V) (hs : G.IsProductive s)
    (𝓕 : UniformCostFamily.{0}) (hc : 𝓕.SatisfiesContract) (hp : G.Productive)
    (m : G.ProdFun) (hm : G.IsShareVector m)
    (hp' : (G.restrictToProductive s hs).Productive) :
    ∃ k l : (G.restrictToProductive s hs).ProdFun,
      (G.restrictionShareRules s hs ((𝓕.family _).charge (G.restrictToProductive s hs))
          ((𝓕.family V).charge G) m).keep = some k ∧
      (G.restrictionShareRules s hs ((𝓕.family _).charge (G.restrictToProductive s hs))
          ((𝓕.family V).charge G) m).law = some l ∧
      ∀ x : {R : V // R ∈ G.productiveReachSet s hs},
        (∀ T : V, G.Reach x.1 T → G.productiveMask T = Finset.univ) →
        ∀ e : (G.restrictToProductive s hs).Production x, k x e = l x e := by
  refine ⟨G.restrictionKeepShares s hs m, _, rfl, rfl,
    fun x hA e => ?_⟩
  have hγ' := hc.isLocal.isPositiveCharge_of_hasSkeletonTickets hc.ticket hp'
  have hγ := hc.isLocal.isPositiveCharge_of_hasSkeletonTickets hc.ticket hp
  obtain ⟨hP, -, hsub⟩ := ChargedChartBijection.chart_mem hp hγ hm
  -- on a productive `G` the productive productions are a kept set
  have hk : G.IsKeptSet G.productiveMask := fun R => by
    cases hp R with
    | step p hch => exact ⟨p, (G.mem_productiveMask).2 hch⟩
  -- where every production is productive, the keep vector of the restriction is the old share
  have hkeep : ∀ Y : {R : V // R ∈ G.productiveReachSet s hs}, G.productiveMask Y.1 = Finset.univ →
      ∀ q : (G.restrictToProductive s hs).Production Y,
        G.restrictionKeepShares s hs m Y q = m Y.1 q.1 := by
    intro Y hY q
    have hall : ∀ r : G.Production Y.1, r ∈ G.productiveMask Y.1 := fun r =>
      hY ▸ Finset.mem_univ r
    have hsum : ∑ r : (G.restrictToProductive s hs).Production Y, m Y.1 r.1 = G.n Y.1 := by
      rw [← hm.2 Y.1]
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ _ fun _ => rfl
    have hn : (G.restrictToProductive s hs).n Y = G.n Y.1 :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv hall)
    rw [restrictionKeepShares, rescaleRows_apply, hsum, hn,
      mul_div_cancel_left₀ _ (by exact_mod_cast G.n_ne_zero Y.1 : (G.n Y.1 : ℝ) ≠ 0)]
  let a := (maskAgreement ⟨G.productiveMask, hk⟩ x.1 hA).trans
    (restrictAgreement G s hs hk x)
  refine (a.lawShares_eq_of_agree hp' hγ'
    (G.isShareVector_restrictionKeepShares s hs hm.1)
    (γ := (𝓕.family V).charge G) (m := m) (fun S hS p => ?_) (fun S hS p => ?_)
    (fun S hS p => ?_) x CountFlow.UsedReaches.refl e).symm
  · exact hc.isLocal.charge_eq_of_reach hp hp' a hS p
  · exact hkeep _ (hA S hS) _
  · exact maskConditionedRows_eq_of_reach hP hsub ⟨G.productiveMask, hk⟩
      (fun T hT => hA T (CountFlow.UsedReaches.trans hS hT)) (R := S) ⟨p, _⟩

end Restriction

end Skeleton

end PricedGrammars
