/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
public import PricedGrammars.Diversity.DiversityTicket
public import PricedGrammars.StructureChange.ChargedSplit
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.DerivationLaw.Collision.DiversityLadderRows
import PricedGrammars.Diversity.DiversityAcyclicCount
import PricedGrammars.Diversity.DiversityExportSolve
import PricedGrammars.Diversity.DiversityFieldBounds
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Pricing.ReachAgreementSolve

/-!
# The Diversity charge across agreements, merges and terminal masks: locality, merge invariance, the
  family contract

This module establishes how the Diversity charge behaves when the skeleton is changed in three ways
that should not, or should only predictably, move it.

* **Locality.** The Diversity charge on the productions of the component of a rule `R` is computed
  from the sub-skeleton reachable from `R` alone. Two productive skeletons, on
  possibly different types of rules, that agree on the sub-skeletons reachable from `R` and `R'`
  (`Skeleton.ReachAgreement`) carry the same Diversity charge at corresponding productions of
  every reachable rule, at every share vector agreeing on the reachable productions. At equal
  shares the registered Diversity family on every type of rules is local.
* **Merge invariance.** Let `c` be a coarsening of a skeleton `G` onto `G'` whose production maps
  are bijections and whose rule map matches the components of the two dependency graphs. At an
  export vector on `G'` pulled back to `G` along the rule map (the *tied* export vector), the cut
  solve of `G` is the cut solve of `G'` read at the image rule, production by production; the
  derivations of `G` from a rule are in bijection with those of `G'` from its image, at equal
  probability; hence the diversity of the cut law, the export map, and — by its uniqueness — the
  Diversity export vector and the Diversity charge all pull back along the coarsening. With
  locality, the Diversity family on every type of rules satisfies the full contract of a cost
  family.
* **Terminal masks.** A *terminal rule* is a rule all of whose productions reference no rule.
  Masking such a rule `S` down to a single production, and keeping every production of every other
  rule, leaves the dependency graph, reachability and the components untouched, so the Diversity
  export vector at every rule that does not reach `S` is unchanged. At `S` the Diversity export
  vector falls from `n_S` to `1`; so the count below a production that references `S` from outside
  its component — and whose other outside references do not reach `S` — falls strictly when `n_S ≥
  2`, and its Diversity charge rises strictly.

## Main definitions

* `Skeleton.terminalMaskAgreement` — away from `S`, the agreement of the masked skeleton with
  the unmasked one on everything a rule reaches.

## Main results

Locality (productive, on both sides):

* `Skeleton.ReachAgreement.diversityRows_transport`,
  `ReachAgreement.logDiversity_transport`, `ReachAgreement.exportMap_transport`,
  `ReachAgreement.exportIter_transport`, `ReachAgreement.diversityExportVectorAt_transport`,
  `ReachAgreement.diversityChargeAt_transport` — the Diversity rows, the log-diversity, the export
  map, its lagged iteration, the Diversity export vector and the charge at the Diversity export
  vector agree at corresponding reachable rules.
* `Skeleton.diversityChargeAt_local` — locality of the Diversity charge at every share
  vector, at the rule of the agreement and on its component.
* `UniformCostFamily.diversity_isLocal` — the Diversity family on every type of rules is local.

Merge invariance (a class-matching coarsening with bijective production maps; the coarse skeleton
productive; equal shares):

* `Skeleton.derivationDiversity_tied` — the diversity of a tied law from a rule is the
  diversity of the coarse law from its image.
* `Skeleton.exportMap_tied` — the export map at equal shares commutes with tying.
* `Skeleton.diversityExportVector_tied` — the Diversity export vector of `G` is the tied Diversity
  export vector of `G'`.
* `Skeleton.diversityCharge_tied` — the Diversity charge of a production is the Diversity
  charge of its image.
* `UniformCostFamily.diversity_isMergeInvariant` — the Diversity family on every type of rules is
  merge invariant.
* `UniformCostFamily.diversity_satisfiesContract` — the Diversity family on every type of rules
  satisfies the contract: ticket, locality, naming invariance and merge invariance.

Terminal masks (productive; `S` terminal, masked to one production):

* `Skeleton.diversityExportVector_maskSub_of_not_reach` — the Diversity export vector is unchanged
  at every rule that does not reach `S`.
* `Skeleton.diversityExportVector_maskSub_terminal` — the Diversity export vector at `S` falls to
  `1`.
* `Skeleton.diversityCharge_lt_maskSub_of_terminal` — for `n_S ≥ 2`, the Diversity export vector at
  `S` is `n_S` before the mask and `1` after it, and the charge of every production referencing `S`
  from outside its component, whose other outside references do not reach `S`, rises strictly.

## Modeling decisions

* **Transport through the ledger.** The diversity of a proper subcritical law is the exponential
  of the Neumann solve of its ledger, a series whose terms read only the reachable part; the
  series is compared term by term across the agreement, with no summability needed.
* **The cut skeletons agree.** The solved charges of the Diversity pricing are fixed points of the
  cut skeletons; an agreement of two skeletons restricts to one of their cut skeletons, since it
  matches the components, and the transport of fixed points and pricing outputs applies.
* **The pass counts differ harmlessly.** The Diversity export vector is pass `|V|` of the lagged
  iteration on one skeleton and pass `|V'|` on the other; both are exact from the closure size on,
  so both are read at pass `|V| + |V'|`, where the iterations agree pass by pass.
* **The Diversity export vector is tied by uniqueness, not by iteration.** Under a merge the pass
  index (the number of rules) changes; the tied coarse export vector is instead shown to be an
  export vector of the fine skeleton, and the uniqueness of the Diversity export vector closes the
  tie.
* **Derivations through images.** The derivations of the fine skeleton from a rule map onto those
  of the coarse skeleton from its image by taking images; bijective production maps make this a
  bijection, and a tied law gives each derivation the probability of its image. The entropy sums
  are compared through this bijection, with no summability needed. Productivity is asked of the
  coarse skeleton only; the fine skeleton inherits it.
* **The mask as a hypothesis.** The mask `A` is a kept set (`Skeleton.KeptSet`) constrained by
  three hypotheses: `A S = {p₀}`, `A T = univ` for `T ≠ S`, and every production of `S` references
  nothing; these already keep a production at every rule, so the bundle narrows nothing. The
  masked skeleton is `Skeleton.maskSub`. The Diversity export vector at a rule that does not reach
  `S` is carried across by locality, through an explicit agreement whose rule bijection is the
  identity.
* **Lemmas from other modules.** Sums and products vanishing (one) off the reachable parts agree
  across an agreement (`Skeleton.ReachAgreement.sum_eq_of_reach`,
  `Skeleton.ReachAgreement.prod_eq_of_reach`, of `GrammarIso`); the matching of components, the
  induced agreement of the cut skeletons, and the transport of the charge at an export vector and of
  the Neumann solve are `ReachAgreementSolve`'s
  (`Skeleton.ReachAgreement.mem_component_iff_of_reach`, `Skeleton.ReachAgreement.cut`,
  `Skeleton.ReachAgreement.charge_transport`, `Skeleton.ReachAgreement.neumannSolve_transport`).
  That a terminal mask keeps the reference digraph and every component, that a nonempty chain of
  references through the productions of a family keeping every production but a terminal rule's
  exists exactly when one of the skeleton does (`Skeleton.reach_maskSub_iff_of_terminal` is stated
  along the plain family, with no kept set), and that the masked skeleton stays productive, are
  `ReachAcyclicDerivations`'s (`Skeleton.refs_maskSub_iff_of_terminal`,
  `Skeleton.reach_maskSub_iff_of_terminal`, `Skeleton.component_maskSub_eq_of_terminal`,
  `Skeleton.productive_maskSub_of_terminal`). All are used here.

## Scope

* Locality: productive skeletons on both sides, share vectors on both sides agreeing
  on the reachable productions. Nothing is asked of the shares or the rules off the reachable
  parts.
* Merge invariance is proved at equal shares, the shares of the charge. A coarsening that
  fuses or divides a component is outside every statement here, and nothing is claimed for a
  coarsening whose production maps are not bijections.
* Terminal masks: the unmasked skeleton is productive; nothing else is assumed of it (cyclic or
  acyclic components, any recursion shape, any surcharge field). The mask touches the productions of
  the single terminal rule `S` only. The strict rise of the charge is claimed only for productions
  whose outside references other than `S` do not reach `S`; for a production with an outside
  reference to another rule that reaches `S` nothing is claimed.

## Tags

Diversity, locality, agreement, cut skeleton, export vector, cost family, merge invariance,
coarsening, contract, mask, terminal rule, charge
-/

@[expose] public section
section Locality

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace ReachAgreement

variable {V : Type*} [Fintype V] [DecidableEq V] {V' : Type*} [Fintype V'] [DecidableEq V']
  {G : Skeleton V} {G' : Skeleton V'} {R₀ : V} {R₀' : V'}

/-! ### Sums and products over the reachable parts -/

/-! ### Components and the cut skeletons -/

/-! ### The Diversity objects across an agreement -/

/-- **The Diversity rows agree** at corresponding reachable productions: on productive skeletons,
at positive export vectors and positive unnormalised shares agreeing at corresponding
reachable rules and productions. -/
theorem diversityRows_transport (a : G.ReachAgreement G' R₀ R₀') (hG : G.Productive)
    (hG' : G'.Productive) {pool : V → ℝ}
    {pool' : V' → ℝ} (hpos : ∀ S, 0 < pool S) (hpos' : ∀ S, 0 < pool' S)
    (hpool : ∀ S : {S : V // G.Reach R₀ S}, pool' (a.ruleEquiv S).1 = pool S.1)
    {m : G.ProdFun} {m' : G'.ProdFun} (hm : G.IsUnnormalizedShares m) (hm' : G'.IsUnnormalizedShares
        m')
    (hmm : ∀ (S : {S : V // G.Reach R₀ S}) (p : G.Production S.1),
      m' (a.ruleEquiv S).1 (a.productionEquiv S p) = m S.1 p)
    (T : {S : V // G.Reach R₀ S}) (p : G.Production T.1) :
    G'.diversityRows pool' m' (a.ruleEquiv T).1 (a.productionEquiv T p) =
      G.diversityRows pool m T.1 p :=
  ((a.restrict T.2 _ rfl).cut).pricingOutput_eq (γ := Condensation.charge G pool) (m := m)
    (γ' := Condensation.charge G' pool') (m' := m')
    (fun S _ q => Condensation.charge_pos G pool hpos S q) (fun S _ q => hm S q)
    (fun S hS q => a.charge_transport hpool
      ⟨S, CountFlow.UsedReaches.trans T.2 (Condensation.reach_of_reach_cutGraph G hS)⟩ q)
    (fun S hS q => hmm
      ⟨S, CountFlow.UsedReaches.trans T.2 (Condensation.reach_of_reach_cutGraph G hS)⟩ q)
    (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpos hm).1
    (G'.diversityChargedLfp_isNonnegFixedPoint_and_pos hG' hpos' hm').1 T.1
    CountFlow.UsedReaches.refl p

/-- **The diversity ledger agrees** at corresponding reachable rules, for assignments agreeing
at corresponding reachable productions. -/
theorem logDiversity_transport (a : G.ReachAgreement G' R₀ R₀') {Q : G.ProdFun}
    {Q' : G'.ProdFun}
    (hQ : ∀ (S : {S : V // G.Reach R₀ S}) (p : G.Production S.1),
      Q' (a.ruleEquiv S).1 (a.productionEquiv S p) = Q S.1 p)
    (T : {S : V // G.Reach R₀ S}) :
    DerivationLaw.logDiversity G' Q' (a.ruleEquiv T).1 = DerivationLaw.logDiversity G Q T.1 := by
  refine a.neumannSolve_transport (fun T S hS => ?_) (fun T' hT' S' hS' => ?_) (fun T S => ?_)
    (fun T => ?_) T
  · obtain ⟨p, hp⟩ := refs_of_meanMatrix_ne_zero hS
    exact T.2.step p trivial hp
  · obtain ⟨p, hp⟩ := refs_of_meanMatrix_ne_zero hS'
    exact hT'.step p trivial hp
  · exact a.meanMatrix_eq (fun S hS p => hQ ⟨S, hS⟩ p) T.1 T.2 S.1 S.2
  · rw [DerivationLaw.ruleEntropy_def, DerivationLaw.ruleEntropy_def]
    exact (Fintype.sum_equiv (a.productionEquiv T) _ _ fun p => by rw [hQ T p]).symm

/-- **The export map agrees** at corresponding reachable rules: on productive skeletons,
at positive export vectors and share vectors agreeing at corresponding reachable rules and
productions. -/
theorem exportMap_transport (a : G.ReachAgreement G' R₀ R₀') (hG : G.Productive)
    (hG' : G'.Productive) {pool : V → ℝ}
    {pool' : V' → ℝ} (hpos : ∀ S, 0 < pool S) (hpos' : ∀ S, 0 < pool' S)
    (hpool : ∀ S : {S : V // G.Reach R₀ S}, pool' (a.ruleEquiv S).1 = pool S.1)
    {m : G.ProdFun} {m' : G'.ProdFun} (hm : G.IsShareVector m) (hm' : G'.IsShareVector m')
    (hmm : ∀ (S : {S : V // G.Reach R₀ S}) (p : G.Production S.1),
      m' (a.ruleEquiv S).1 (a.productionEquiv S p) = m S.1 p)
    (T : {S : V // G.Reach R₀ S}) :
    G'.exportMap m' pool' (a.ruleEquiv T).1 = G.exportMap m pool T.1 := by
  obtain ⟨hP, -, hS, -⟩ := G.diversityRows_isProperLaw_and_summable hG hpos hm
  obtain ⟨hP', -, hS', -⟩ := G'.diversityRows_isProperLaw_and_summable hG' hpos' hm'
  rw [exportMap_apply, exportMap_apply, BatchCollision.derivationDiversity_eq_diversity hP' hS',
    BatchCollision.derivationDiversity_eq_diversity hP hS, DerivationLaw.diversity,
    DerivationLaw.diversity,
    a.logDiversity_transport (a.diversityRows_transport hG hG' hpos hpos' hpool
      hm.1 hm'.1 hmm) T]

/-- **The lagged export iterations agree** pass by pass at corresponding reachable rules, from
positive starts agreeing at corresponding reachable rules. Here `G` and `G'` are productive, and `m`
and `m'` are share vectors that agree on corresponding productions of reachable rules. -/
theorem exportIter_transport (a : G.ReachAgreement G' R₀ R₀') (hG : G.Productive)
    (hG' : G'.Productive) {m : G.ProdFun}
    {m' : G'.ProdFun} (hm : G.IsShareVector m) (hm' : G'.IsShareVector m')
    (hmm : ∀ (S : {S : V // G.Reach R₀ S}) (p : G.Production S.1),
      m' (a.ruleEquiv S).1 (a.productionEquiv S p) = m S.1 p)
    {pool₀ : V → ℝ} {pool₀' : V' → ℝ} (hpos : ∀ S, 0 < pool₀ S) (hpos' : ∀ S, 0 < pool₀' S)
    (h₀ : ∀ S : {S : V // G.Reach R₀ S}, pool₀' (a.ruleEquiv S).1 = pool₀ S.1) (k : ℕ) :
    ∀ T : {S : V // G.Reach R₀ S},
      G'.exportIter m' pool₀' k (a.ruleEquiv T).1 = G.exportIter m pool₀ k T.1 := by
  induction k with
  | zero => exact h₀
  | succ k ih =>
    intro T
    rw [exportIter_succ, exportIter_succ]
    exact a.exportMap_transport hG hG' (G.exportIter_pos m pool₀ hpos k)
      (G'.exportIter_pos m' pool₀' hpos' k) ih hm hm' hmm T

/-- **The Diversity export vectors agree** at corresponding reachable rules, at share vectors
agreeing at corresponding reachable productions, although the two export vectors are passes `|V|`
and `|V'|`. Here `G` and `G'` are productive. -/
theorem diversityExportVectorAt_transport (a : G.ReachAgreement G' R₀ R₀') (hG : G.Productive)
    (hG' : G'.Productive) {m : G.ProdFun}
    {m' : G'.ProdFun} (hm : G.IsShareVector m) (hm' : G'.IsShareVector m')
    (hmm : ∀ (S : {S : V // G.Reach R₀ S}) (p : G.Production S.1),
      m' (a.ruleEquiv S).1 (a.productionEquiv S p) = m S.1 p)
    (T : {S : V // G.Reach R₀ S}) :
    G'.diversityExportVectorAt m' (a.ruleEquiv T).1 = G.diversityExportVectorAt m T.1 := by
  rw [← G.exportIter_eq_diversityExportVectorAt_of_closureSize_le m 1 T.1 (Finset.card_le_univ _)
      (Nat.le_add_right (Fintype.card V) (Fintype.card V')),
    ← G'.exportIter_eq_diversityExportVectorAt_of_closureSize_le m' 1 _ (Finset.card_le_univ _)
      (Nat.le_add_left (Fintype.card V') (Fintype.card V))]
  exact a.exportIter_transport hG hG' hm hm' hmm (fun _ => one_pos)
    (fun _ => one_pos) (fun _ => rfl) _ T

/-- **The charges at the Diversity export vectors agree** at corresponding reachable productions, at
share vectors agreeing at corresponding reachable productions. Here `G` and `G'` are productive. -/
theorem diversityChargeAt_transport (a : G.ReachAgreement G' R₀ R₀') (hG : G.Productive)
    (hG' : G'.Productive) {m : G.ProdFun}
    {m' : G'.ProdFun} (hm : G.IsShareVector m) (hm' : G'.IsShareVector m')
    (hmm : ∀ (S : {S : V // G.Reach R₀ S}) (p : G.Production S.1),
      m' (a.ruleEquiv S).1 (a.productionEquiv S p) = m S.1 p)
    (T : {S : V // G.Reach R₀ S}) (p : G.Production T.1) :
    G'.diversityChargeAt m' (a.ruleEquiv T).1 (a.productionEquiv T p) = G.diversityChargeAt m T.1 p
        :=
  a.charge_transport (a.diversityExportVectorAt_transport hG hG' hm hm' hmm) T p

end ReachAgreement

variable {V : Type*} [Fintype V] [DecidableEq V] {V' : Type*} [Fintype V'] [DecidableEq V']

/-- **Locality of the Diversity charge at every share vector.** Two productive skeletons,
on possibly different types of rules, agreeing from `R` and `R'`, with share vectors
agreeing on the productions of the rules reachable from `R`, carry the same charge at the export
vector on the productions of `R` and of every rule reachable from `R`. -/
theorem diversityChargeAt_local (G : Skeleton V) (G' : Skeleton V')
    (hG : G.Productive) (hG' : G'.Productive)
    (R : V) (R' : V') (a : G.ReachAgreement G' R R')
    (m : G.ProdFun) (m' : G'.ProdFun) (hm : G.IsShareVector m) (hm' : G'.IsShareVector m')
    (hmagree : ∀ (S : {S : V // G.Reach R S}) (p : G.Production S.1),
      m' (a.ruleEquiv S).1 (a.productionEquiv S p) = m S.1 p) :
    (∀ p : G.Production R, G'.diversityChargeAt m' R' (a.rootEquiv p) = G.diversityChargeAt m R p) ∧
    ∀ (S : V) (hS : G.Reach R S), ∀ p : G.Production S,
      G'.diversityChargeAt m' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) =
        G.diversityChargeAt m S p := by
  refine ⟨fun p => ?_, fun S hS p =>
    a.diversityChargeAt_transport hG hG' hm hm' hmagree ⟨S, hS⟩ p⟩
  rw [a.apply_rootEquiv (G'.diversityChargeAt m')]
  exact a.diversityChargeAt_transport hG hG' hm hm' hmagree (G.reachRoot R) p

end Skeleton

namespace UniformCostFamily

universe u

/-- **The Diversity family on every type of rules is local**: two productive skeletons
agreeing from `R` and `R'` carry the same Diversity charge on corresponding productions of
`R` and `R'`. -/
theorem diversity_isLocal : UniformCostFamily.diversity.{u}.IsLocal := by
  intro V _ _ V' _ _ G G' hG hG' R R' a p
  exact (Skeleton.diversityChargeAt_local G G' hG hG' R R' a G.equalShares
    G'.equalShares G.isShareVector_equalShares G'.isShareVector_equalShares
    (fun _ _ => rfl)).1 p

end UniformCostFamily

end PricedGrammars

end Locality

section MergeInvariance

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening

variable {V : Type*} [Fintype V] [DecidableEq V] {V' : Type*} [Fintype V'] [DecidableEq V']

omit [DecidableEq V] [DecidableEq V'] in
/-- **The diversity of a tied law is the diversity of the coarse law**: along a coarsening with
bijective production maps, the diversity of the law `Q' ∘ c` from a rule is the diversity of the
law `Q'` from its image. -/
theorem derivationDiversity_tied (G : Skeleton V) (G' : Skeleton V')
    (c : Coarsening G G') (hbij : ∀ R, Function.Bijective (c.emap R)) (Q' : G'.ProdFun)
    (R : V) :
    G.derivationDiversity (fun S p => Q' (c.vmap S) (c.emap S p)) R =
      G'.derivationDiversity Q' (c.vmap R) := by
  rw [derivationDiversity_eq, derivationDiversity_eq, derivationEntropy_eq, derivationEntropy_eq]
  refine congrArg Real.exp ?_
  let e : G.Derivation R ≃ G'.Derivation (c.vmap R) :=
    Equiv.ofBijective (c.forget R)
      ⟨fun a b h => c.forget_inj (fun S => (hbij S).1) a b h,
        fun t => Condensation.exists_forget_eq_self G G' c hbij R t⟩
  rw [← e.tsum_eq]
  refine tsum_congr fun τ => congrArg Real.negMulLog ?_
  rw [EntropyLedger.prob_eq_treeProb, EntropyLedger.prob_eq_treeProb]
  exact (Condensation.derivProbAt_forget_of_tied G G' c Q' _ (fun _ _ => rfl) τ).symm

/-- **The export map at equal shares commutes with tying**: along a coarsening with bijective
production maps matching the components, onto a productive skeleton, the export map of
the fine skeleton at a tied positive export vector is the tied export map of the coarse skeleton. -/
theorem exportMap_tied (G : Skeleton V) (G' : Skeleton V') (c : Coarsening G G')
    (hbij : ∀ R, Function.Bijective (c.emap R)) (hpres : Condensation.PreservesCondensation G G' c)
    (hG' : G'.Productive) {pool : V' → ℝ} (hpool : ∀ S, 0 < pool S)
    (R : V) :
    G.exportMap G.equalShares (fun S => pool (c.vmap S)) R =
      G'.exportMap G'.equalShares pool (c.vmap R) := by
  have hG : G.Productive := Condensation.productive_of_isRowBijective G G' c hbij hG'
  have hrows : Condensation.baseAssign G (fun S => pool (c.vmap S)) =
      fun S p => Condensation.baseAssign G' pool (c.vmap S) (c.emap S p) :=
    funext fun S => funext fun p =>
      Condensation.baseAssign_tied G G' c hbij hpres pool hpool hG' S p
  rw [exportMap_apply, exportMap_apply,
    G.diversityRows_equalShares_eq_baseAssign hG (fun S => hpool (c.vmap S)),
    G'.diversityRows_equalShares_eq_baseAssign hG' hpool, hrows]
  exact G.derivationDiversity_tied G' c hbij _ R

/-- **The Diversity export vector is tied**: along a coarsening with bijective production maps
matching the components, onto a productive skeleton, the Diversity export vector of
the fine skeleton is the coarse Diversity export vector read at the images. -/
theorem diversityExportVector_tied (G : Skeleton V) (G' : Skeleton V') (c : Coarsening G G')
    (hbij : ∀ R, Function.Bijective (c.emap R)) (hpres : Condensation.PreservesCondensation G G' c)
    (hG' : G'.Productive) :
    G.diversityExportVector = fun S => G'.diversityExportVector (c.vmap S) := by
  have h' := G'.isDiversityExportVector_diversityExportVectorAt G'.equalShares
  refine G.eq_of_isDiversityExportVector (G.isDiversityExportVector_diversityExportVectorAt _)
    ⟨fun S => h'.1 (c.vmap S), funext fun R => ?_⟩
  exact (G.exportMap_tied G' c hbij hpres hG' h'.1 R).trans (congrFun h'.2 (c.vmap R))

/-- **The Diversity charge is tied**: along a coarsening with bijective production maps matching
the components, onto a productive skeleton, the Diversity charge of the image of a
production is the Diversity charge of the production. -/
theorem diversityCharge_tied (G : Skeleton V) (G' : Skeleton V') (c : Coarsening G G')
    (hbij : ∀ R, Function.Bijective (c.emap R)) (hpres : Condensation.PreservesCondensation G G' c)
    (hG' : G'.Productive) (R : V) (p : G.Production R) :
    G'.diversityCharge (c.vmap R) (c.emap R p) = G.diversityCharge R p := by
  rw [diversityCharge_eq, diversityCharge_eq, G.diversityExportVector_tied G' c hbij hpres hG']
  exact (Condensation.charge_tied G G' c hpres G'.diversityExportVector R p).symm

end Skeleton

namespace UniformCostFamily

universe u

/-- **The Diversity family on every type of rules is merge invariant**: a merge fusing no
components between productive skeletons keeps the Diversity charge of every
production. -/
theorem diversity_isMergeInvariant : UniformCostFamily.diversity.{u}.IsMergeInvariant := by
  intro V _ _ V' _ _ G G' s s' _ hG' μ hμ R p
  exact G.diversityCharge_tied G' μ.toCoarsening μ.emap_bijective hμ hG' R p

/-- **The Diversity family on every type of rules satisfies the contract of a cost family**: it
has the skeleton ticket on every type of rules, and it is local, naming invariant and merge
invariant. -/
theorem diversity_satisfiesContract : UniformCostFamily.diversity.{u}.SatisfiesContract :=
  ⟨fun V _ _ => diversityFamily_hasSkeletonTicket V, diversity_isLocal,
    diversity_isLocal.isNamingInvariant, diversity_isMergeInvariant⟩

end UniformCostFamily

end PricedGrammars

end MergeInvariance

section TerminalMask

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **Away from the masked terminal rule the masked skeleton agrees with `G`**: from a rule `U` that
does not reach `S`, the rules reachable in `G` and in the masked skeleton are the same, and each
keeps all its productions, multiplicities and surcharges. Here no production of `S` references a
rule, and the mask keeps every production of every rule other than `S`. -/
noncomputable def terminalMaskAgreement {A : G.KeptSet} {S : V}
    (hterm : ∀ (q : G.Production S) (T : V), G.mult S q T = 0)
    (hAother : ∀ T, T ≠ S → A T = Finset.univ) (U : V) (hU : ¬ G.Reach U S) :
    G.ReachAgreement (G.maskSub A) U U where
  ruleEquiv := Equiv.subtypeEquivRight fun X => by
    have h : Condensation.Refs (G.maskSub A) = Condensation.Refs G :=
      funext fun R => funext fun W => propext ⟨Condensation.refs_of_refs_maskSub G A,
        fun ⟨p, hp⟩ => by
          have hR : R ≠ S := by
            rintro rfl
            exact hp (hterm p W)
          exact ⟨⟨p, by rw [hAother R hR]; exact Finset.mem_univ p⟩, hp⟩⟩
    rw [G.reach_iff_eq_or_reach, (G.maskSub A).reach_iff_eq_or_reach]
    change _ ∨ Relation.TransGen _ U X ↔ _ ∨ Relation.TransGen _ U X
    rw [h]
  ruleEquiv_root := rfl
  productionEquiv X := ((Equiv.subtypeUnivEquiv fun p => by
    have hX : X.1 ≠ S := fun h => hU (h ▸ X.2)
    rw [hAother X.1 hX]
    exact Finset.mem_univ p).symm : G.Production X.1 ≃ (G.maskSub A).Production X.1)
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

/-- **The Diversity export vector is unchanged away from the masked terminal rule**: at a rule that
does not reach `S`, the Diversity export vector of the masked skeleton is that of `G`. Here `G` is
productive, `S` is a terminal rule and the mask `A` keeps a single production of `S` and every
production of the other rules. -/
theorem diversityExportVector_maskSub_of_not_reach [DecidableEq V] {A : G.KeptSet} {S : V}
    (hG : G.Productive)
    (hterm : ∀ (q : G.Production S) (T : V), G.mult S q T = 0) (p₀ : G.Production S) (hAS : A S
        = {p₀})
    (hAother : ∀ T, T ≠ S → A T = Finset.univ) (U : V) (hU : ¬ G.Reach U S) :
    (G.maskSub A).diversityExportVector U = G.diversityExportVector U := by
  have h := (G.terminalMaskAgreement hterm hAother U hU).diversityExportVectorAt_transport hG
    (G.productive_maskSub_of_terminal hG hterm p₀ hAS hAother)
    G.isShareVector_equalShares
    (G.maskSub A).isShareVector_equalShares (fun _ _ => rfl) (G.reachRoot U)
  exact h

/-- **The Diversity export vector at the masked terminal rule is one**: its single kept production
references nothing. Here `G` is productive, no production of `S` references a rule, and the kept set
keeps every production at every other rule. -/
theorem diversityExportVector_maskSub_terminal [DecidableEq V] {A : G.KeptSet} {S : V}
    (hG : G.Productive)
    (hterm : ∀ (q : G.Production S) (T : V), G.mult S q T = 0) (p₀ : G.Production S) (hAS : A S
        = {p₀})
    (hAother : ∀ T, T ≠ S → A T = Finset.univ) :
    (G.maskSub A).diversityExportVector S = 1 := by
  rw [(G.maskSub A).diversityExportVector_eq_n_of_forall_mult_eq_zero
    (G.productive_maskSub_of_terminal hG hterm p₀ hAS hAother)
    (fun p U => hterm p.1 U),
    maskSub_n, maskDeg, hAS, Finset.card_singleton, Nat.cast_one]

/-- **Masking a terminal rule moves the varieties.** Masking a terminal rule `S` with `n_S ≥ 2`
productions down to one, keeping everything else, drops its export vector from `n_S` to `1`, and
strictly raises the Diversity charge of every kept production referencing `S` from outside its
component whose other references from outside the component do not reach `S`. Here `G` is
productive. -/
theorem diversityCharge_lt_maskSub_of_terminal [DecidableEq V] (hG : G.Productive)
    (A : G.KeptSet) (S : V)
    (hterm : ∀ (q : G.Production S) (T : V), G.mult S q T = 0) (hn : 2 ≤ G.n S) (p₀ : G.Production
        S)
    (hAS : A S = {p₀}) (hAother : ∀ T, T ≠ S → A T = Finset.univ) :
    G.diversityExportVector S = (G.n S : ℝ) ∧ (G.maskSub A).diversityExportVector S = 1 ∧
    ∀ T (q : G.Production T) (hq : q ∈ A T), S ∉ Condensation.component G T → G.mult T q S ≠ 0 →
      (∀ U, U ≠ S → U ∉ Condensation.component G T → G.mult T q U ≠ 0 → ¬ G.Reach U S) →
      G.diversityCharge T q < (G.maskSub A).diversityCharge T ⟨q, hq⟩ := by
  have hfS : G.diversityExportVector S = (G.n S : ℝ) :=
    G.diversityExportVector_eq_n_of_forall_mult_eq_zero hG hterm
  have hfS' := G.diversityExportVector_maskSub_terminal hG hterm p₀ hAS hAother
  refine ⟨hfS, hfS', fun T q hq hST hqS hother => ?_⟩
  rw [diversityCharge_eq, diversityCharge_eq]
  unfold Condensation.charge Condensation.below
  rw [G.component_maskSub_eq_of_terminal hterm hAother T]
  have hSmem : S ∈ Finset.univ.filter (fun U => U ∉ Condensation.component G T) := by
    simpa using hST
  rw [← Finset.mul_prod_erase _ _ hSmem, ← Finset.mul_prod_erase _ _ hSmem]
  change _ < ((G.maskSub A).diversityExportVector S ^ G.mult T q S *
    ∏ U ∈ (Finset.univ.filter (fun U => U ∉ Condensation.component G T)).erase S,
      (G.maskSub A).diversityExportVector U ^ G.mult T q U)⁻¹
  have hrest : ∏ U ∈ (Finset.univ.filter (fun U => U ∉ Condensation.component G T)).erase S,
      (G.maskSub A).diversityExportVector U ^ G.mult T q U =
      ∏ U ∈ (Finset.univ.filter (fun U => U ∉ Condensation.component G T)).erase S,
        G.diversityExportVector U ^ G.mult T q U := by
    refine Finset.prod_congr rfl fun U hU => ?_
    rw [Finset.mem_erase, Finset.mem_filter] at hU
    by_cases hm : G.mult T q U = 0
    · rw [hm, pow_zero, pow_zero]
    · rw [G.diversityExportVector_maskSub_of_not_reach hG hterm p₀ hAS hAother U
        (hother U hU.1 hU.2.2 hm)]
  rw [hrest, hfS', one_pow, one_mul, hfS]
  have hX : 0 < ∏ U ∈ (Finset.univ.filter (fun U => U ∉ Condensation.component G T)).erase S,
      G.diversityExportVector U ^ G.mult T q U :=
    Finset.prod_pos fun U _ => pow_pos (G.diversityExportVector_pos U) _
  have hpow : 1 < ((G.n S : ℕ) : ℝ) ^ G.mult T q S :=
    one_lt_pow₀ (by exact_mod_cast hn) hqS
  apply inv_strictAnti₀ hX
  exact lt_mul_of_one_lt_left hX hpow

end Skeleton

end PricedGrammars

end TerminalMask
