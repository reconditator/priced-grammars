/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.Skeleton.GrammarIso
public import PricedGrammars.Skeleton.RefSetWithCost
public import PricedGrammars.StructureChange.Factoring
import PricedGrammars.Charge.PreconditionAdmissible
import PricedGrammars.DerivationLaw.BranchingProcess.CutDrawnPiece
import PricedGrammars.DerivationLaw.Collision.DiversityLadderRows
import PricedGrammars.Diversity.DiversityExitBalancing
import PricedGrammars.Diversity.DiversityFieldBounds
import PricedGrammars.Diversity.DiversityLocality
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.Pricing.PricedOutputCharacterization
import PricedGrammars.Pricing.ReachAgreementSolve
import PricedGrammars.StructureChange.AddedProductions

/-!
# The Diversity base across agreements, relabellings and preconditioning

The Diversity base of a skeleton (its export vector, charge, solved charges, solved charges
through productions and rows) is read from the sub-skeleton reachable from each rule. This file
packages that locality at the base and applies it twice: relabelling the productions of each rule by
bijections preserving the multiplicities changes no value of the base, whatever the surcharge
fields; and the base of the skeleton preconditioned at a start is the restriction of the base to the
rules reachable from it.

## Main results

* `Skeleton.ReachAgreement.diversityBase_transport` — across an agreement of two productive
  skeletons, the Diversity export vector, charge, solved charges, solved
  charges through productions and rows of the Diversity bases agree at corresponding reachable rules
  and productions.
* `Skeleton.exportMap_withCost`, `Skeleton.diversityExportVectorAt_withCost` — the export map, at a
  positive export vector and a share vector, and the Diversity export vector at a share vector do
  not read the surcharge field.
* `Skeleton.diversityBase_relabel` — relabelling the productions of every rule by
  multiplicity-preserving bijections changes no value of the Diversity base; the Diversity export
  vector is unique.
* `Skeleton.diversityBase_precondition` — the Diversity base of the preconditioned
  skeleton is the restriction of the Diversity base.
* `Skeleton.diversityBase_safePricing` — on a productive skeleton the
  Diversity charge lies in `(0, 1]` with a positive floor and is admissible at every
  preconditioned start; the base rows are proper, strictly positive and subcritical, have equal
  contributions within every rule, and are the only proper subcritical rows that do.
* `Skeleton.Factoring.graph_diversityBase_rows_div_of_isExit` — factoring a stay of a
  rule through a fresh rule keeps the ratio of any two of its exits at the Diversity base.

## Modeling decisions

* **Surcharges are not read.** An agreement carries the surcharge field; a relabelling allows
  arbitrary surcharges. The relabelled skeleton is first given the surcharges of the original
  (`Skeleton.withCost`), which the Diversity pricing does not read, and the agreement is
  taken with that copy.
* **Derivation diversities through the ledger.** The derivation law is indexed by the skeleton,
  so the diversity is compared through its ledger
  (`BatchCollision.derivationDiversity_eq_diversity`), which reads only the mean matrix and the
  rule entropies.
* **The preconditioning agreement is another module's.** That a skeleton agrees with its
  preconditioning at a start from every rule reachable from the start is
  `Skeleton.preconditionAgreement` of `PreconditionAdmissible`, used here.

## Scope

Productive skeletons throughout (both skeletons, for an agreement). The relabelling
keeps the type of rules and every rule; the preconditioning statement reads only rules reachable
from the start.

## Tags

Diversity base, locality, relabelling, preconditioning, agreement
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace ReachAgreement

variable {V : Type*} [Fintype V] [DecidableEq V] {V' : Type*} [Fintype V'] [DecidableEq V']
  {G : Skeleton V} {G' : Skeleton V'} {R₀ : V} {R₀' : V'}

/-- **The Diversity bases agree across an agreement**: at corresponding reachable rules and
productions of two productive skeletons, the export vectors, charges, solved
charges, solved charges through productions and rows of the Diversity bases agree. -/
theorem diversityBase_transport (a : G.ReachAgreement G' R₀ R₀') (hG : G.Productive)
    (hG' : G'.Productive)
    (T : {S : V // G.Reach R₀ S}) :
    G'.diversityExportVector (a.ruleEquiv T).1 = G.diversityExportVector T.1 ∧
    (∀ p : G.Production T.1,
      G'.diversityCharge (a.ruleEquiv T).1 (a.productionEquiv T p) = G.diversityCharge T.1 p) ∧
    G'.diversityBase.solvedCharge (a.ruleEquiv T).1 = G.diversityBase.solvedCharge T.1 ∧
    (∀ p : G.Production T.1,
      G'.diversityBase.prodSolvedCharge (a.ruleEquiv T).1 (a.productionEquiv T p) =
        G.diversityBase.prodSolvedCharge T.1 p) ∧
    ∀ p : G.Production T.1,
      G'.diversityBase.rows (a.ruleEquiv T).1 (a.productionEquiv T p) = G.diversityBase.rows T.1 p
          := by
  have hm := G.isShareVector_equalShares
  have hm' := G'.isShareVector_equalShares
  have hmm : ∀ (S : {S : V // G.Reach R₀ S}) (p : G.Production S.1),
      G'.equalShares (a.ruleEquiv S).1 (a.productionEquiv S p) = G.equalShares S.1 p :=
    fun _ _ => rfl
  have hF : ∀ S : {S : V // G.Reach R₀ S},
      G'.diversityExportVector (a.ruleEquiv S).1 = G.diversityExportVector S.1 :=
    fun S => a.diversityExportVectorAt_transport hG hG' hm hm' hmm S
  have hpos : ∀ S, 0 < G.diversityExportVector S := G.diversityExportVector_pos
  have hpos' : ∀ S, 0 < G'.diversityExportVector S := G'.diversityExportVector_pos
  have hrows : ∀ p : G.Production T.1,
      G'.diversityBase.rows (a.ruleEquiv T).1 (a.productionEquiv T p) = G.diversityBase.rows T.1 p
          :=
    fun p => a.diversityRows_transport hG hG' hpos hpos' hF hm.1 hm'.1 hmm T p
  have hW : G'.diversityBase.solvedCharge (a.ruleEquiv T).1
      = G.diversityBase.solvedCharge T.1 :=
    ((a.restrict T.2 _ rfl).cut).nonnegFixedPoint_eq (γ := Condensation.charge G
        G.diversityExportVector)
      (m := G.equalShares) (γ' := Condensation.charge G' G'.diversityExportVector) (m'
          := G'.equalShares)
      (fun S _ q => Condensation.charge_pos G _ hpos S q) (fun S _ q => hm.1 S q)
      (fun S hS q => a.charge_transport hF
        ⟨S, CountFlow.UsedReaches.trans T.2 (Condensation.reach_of_reach_cutGraph G hS)⟩ q)
      (fun S hS q => hmm
        ⟨S, CountFlow.UsedReaches.trans T.2 (Condensation.reach_of_reach_cutGraph G hS)⟩ q)
      (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpos hm.1).1
      (G'.diversityChargedLfp_isNonnegFixedPoint_and_pos hG' hpos' hm'.1).1 T.1
      CountFlow.UsedReaches.refl
  refine ⟨hF T, fun p => a.diversityChargeAt_transport hG hG' hm hm' hmm T p, hW,
    fun p => ?_, hrows⟩
  have hn : (G'.n (a.ruleEquiv T).1 : ℝ) = G.n T.1 := by
    unfold Skeleton.n
    exact_mod_cast (Fintype.card_congr (a.productionEquiv T)).symm
  have hr := hrows p
  have hw := G.diversityProdCharge_pos hG hpos hm.1 T.1 p
  have hw' := G'.diversityProdCharge_pos hG' hpos' hm'.1 _ (a.productionEquiv T p)
  have hWp :=
      (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpos hm.1).2 T.1
  have hnp : (0 : ℝ) < G.n T.1 := by
    exact_mod_cast G.n_pos T.1
  simp only [diversityBase_rows, diversityBase_prodSolvedCharge, diversityRows_apply] at hr ⊢
  simp only [diversityBase_solvedCharge] at hW
  rw [hW, hn] at hr
  change 1 * _ / (_ * _) = 1 * _ / (_ * _) at hr
  rw [div_eq_div_iff (by positivity) (by positivity)] at hr
  have : G.diversityChargedLfp G.diversityExportVector G.equalShares T.1 * (G.n T.1 : ℝ) *
      (G'.diversityProdCharge G'.diversityExportVector G'.equalShares (a.ruleEquiv T).1
        (a.productionEquiv T p)
            - G.diversityProdCharge G.diversityExportVector G.equalShares T.1 p) = 0 := by
    linear_combination -hr
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (by positivity)
  · linarith

end ReachAgreement

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The surcharge field is not read -/

/-- **The export map does not read the surcharge field**: at a positive export vector and a share
vector on a productive skeleton, the export map of the skeleton with any other nonnegative
surcharges is the export map of the skeleton. -/
theorem exportMap_withCost (G : Skeleton V) (hG : G.Productive)
    (κ : ∀ R, G.Production R → ℝ) (hκ : ∀ R p, 0 ≤ κ R p) {pool : V → ℝ} (hpool : ∀ S, 0 < pool S)
    {m : G.ProdFun} (hm : G.IsShareVector m) :
    (Skeleton.withCost G κ hκ).exportMap m pool = G.exportMap m pool := by
  obtain ⟨hP, -, hS, -⟩ := G.diversityRows_isProperLaw_and_summable hG hpool hm
  funext R
  change (Skeleton.withCost G κ hκ).derivationDiversity
      ((Skeleton.withCost G κ hκ).diversityRows pool m) R =
    G.derivationDiversity (G.diversityRows pool m) R
  exact (BatchCollision.derivationDiversity_eq_diversity (G := Skeleton.withCost G κ hκ)
    (Q := G.diversityRows pool m) hP hS R).trans
      (BatchCollision.derivationDiversity_eq_diversity hP hS R).symm

/-- **The Diversity export vector at a share vector does not read the surcharge field.** Here `G` is
productive and the surcharge `κ` is nonnegative. -/
theorem diversityExportVectorAt_withCost (G : Skeleton V) (hG : G.Productive)
    (κ : ∀ R, G.Production R → ℝ) (hκ : ∀ R p, 0 ≤ κ R p) {m : G.ProdFun} (hm : G.IsShareVector m) :
    (Skeleton.withCost G κ hκ).diversityExportVectorAt m = G.diversityExportVectorAt m := by
  have key : ∀ k, (Skeleton.withCost G κ hκ).exportIter m 1 k = G.exportIter m 1 k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (congrArg (fun x => (Skeleton.withCost G κ hκ).exportMap m x) ih).trans
        (G.exportMap_withCost hG κ hκ (G.exportIter_pos m 1 (fun _ => one_pos) k) hm)
  exact key _

/-! ### Relabelling the productions -/

/-- **Relabelling the productions changes no value of the Diversity base.** For a productive
skeleton `G` and a skeleton `G'` on the same rules whose productions at every rule correspond to
those of `G` through a bijection preserving the multiplicities (the surcharge fields are arbitrary),
the Diversity export vector of `G` at equal shares is unique, and the export vectors, charges,
solved charges, solved charges through productions and rows of the two Diversity bases agree. -/
theorem diversityBase_relabel (G G' : Skeleton V) (hG : G.Productive)
    (e : ∀ R, G.Production R ≃ G'.Production R)
    (he : ∀ R (p : G.Production R) S, G'.mult R (e R p) S = G.mult R p S) :
    (∃! pool : V → ℝ, G.IsDiversityExportVector G.equalShares pool) ∧
    G'.diversityExportVector = G.diversityExportVector ∧
    (∀ R (p : G.Production R), G'.diversityCharge R (e R p) = G.diversityCharge R p) ∧
    G'.diversityBase.solvedCharge = G.diversityBase.solvedCharge ∧
    (∀ R (p : G.Production R),
        G'.diversityBase.prodSolvedCharge R (e R p) = G.diversityBase.prodSolvedCharge R p) ∧
    ∀ R (p : G.Production R), G'.diversityBase.rows R (e R p) = G.diversityBase.rows R p := by
  -- `G'` with the surcharges of `G`, carried along `e`
  set G'' := Skeleton.withCost G' (fun R q => G.cost R ((e R).symm q))
    (fun R q => G.cost_nonneg R _) with hG''
  have hG' : G'.Productive := fun R =>
    ((G.addProductions_monotone G' (fun R => (e R).toEmbedding) he).1 R (hG R))
  have hG''p : G''.Productive := fun R =>
    ((G.addProductions_monotone G'' (fun R => (e R).toEmbedding) he).1 R (hG R))
  let iso : ∀ R : V, G.SkeletonIso G'' R R := fun _ =>
    { ruleEquiv := Equiv.refl V
      ruleEquiv_start := rfl
      productionEquiv := e
      mult_eq := he
      cost_eq := fun R p => by
        change G.cost R ((e R).symm (e R p)) = G.cost R p
        rw [Equiv.symm_apply_apply] }
  have hbase := fun R => ((iso R).toReachAgreement R).diversityBase_transport hG hG''p
    (G.reachRoot R)
  have hF'' : G''.diversityExportVector = G'.diversityExportVector :=
    G'.diversityExportVectorAt_withCost hG' _ _ G'.isShareVector_equalShares
  have hfield : G'.diversityExportVector = G.diversityExportVector := by
    funext R
    rw [← (hbase R).1, hF'']
    rfl
  refine ⟨G.existsUnique_isDiversityExportVector G.equalShares, hfield, fun R p => ?_, ?_,
    fun R p => ?_, fun R p => ?_⟩
  · have h := (hbase R).2.1 p
    change Condensation.charge G'' G''.diversityExportVector R (e R p) = _ at h
    rw [hF''] at h
    exact h
  · funext R
    rw [← (hbase R).2.2.1]
    simp only [diversityBase_solvedCharge]
    rw [hF'']
    rfl
  · rw [← (hbase R).2.2.2.1 p]
    simp only [diversityBase_prodSolvedCharge]
    rw [hF'']
    rfl
  · rw [← (hbase R).2.2.2.2 p]
    simp only [diversityBase_rows]
    rw [hF'']
    rfl

/-! ### Preconditioning -/

/-- **The Diversity base of the preconditioned skeleton is the restriction of the Diversity base**:
at every rule reachable from the start, the export vectors, charges, solved charges and rows agree.
Here `G` is productive. -/
theorem diversityBase_precondition (G : Skeleton V) (hG : G.Productive)
    (s : V) (R : {R : V // R ∈ G.reachSet s}) :
    (G.precondition s).diversityExportVector R = G.diversityExportVector R.1 ∧
    (∀ p : (G.precondition s).Production R,
      (G.precondition s).diversityCharge R p = G.diversityCharge R.1 p) ∧
    (G.precondition s).diversityBase.solvedCharge R = G.diversityBase.solvedCharge R.1 ∧
    ∀ p : (G.precondition s).Production R,
      (G.precondition s).diversityBase.rows R p = G.diversityBase.rows R.1 p := by
  have h := (G.preconditionAgreement s R).diversityBase_transport hG
    (G.productive_precondition s fun R _ => hG R)
    (G.reachRoot R.1)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-! ### The Diversity base as a safe, canonical pricing -/

/-- **The Diversity base is admissible, safely priced and canonical.** On a productive skeleton: the
Diversity charge lies in `(0, 1]` with a positive least value, and the skeleton at it is an
admissible grammar at every start where it is preconditioned; the rows are proper, strictly positive
and subcritical, the solved charges satisfy `Γ̄ = d + M_C Γ̄` on every component `C`, with `d` the
charge per node and `M_C` the block on `C` of the mean matrix of the rows; the radius of `M_C` is at
most `1 − min_C d / max_C Γ̄`; the triple `(Γ̄, Γ̄(·), 𝟙)` of the solved charges at the rules, those
through the productions and the equal shares is share-accounted on the cut skeleton; the solved
charge of a rule is the expected charge over the piece of a derivation under the rows. The rows `Q`
have equal contributions `Q(p)·Γ̄^γ_Q(p)` within every rule, where `Γ̄^γ_Q(p)` is the production
charge at the expected charge of `Q` on the cut skeleton, and they are the only proper subcritical
assignment that does. -/
theorem diversityBase_safePricing (G : Skeleton V) (hG : G.Productive) :
    (∀ R (p : G.Production R), 0 < G.diversityCharge R p ∧ G.diversityCharge R p ≤ 1) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ R (p : G.Production R), c ≤ G.diversityCharge R p) ∧
    (∀ s : V, G.IsPreconditioned s → G.IsAdmissibleGrammar s G.diversityCharge) ∧
    G.IsProperLaw G.diversityBase.rows ∧ G.IsPositiveLaw G.diversityBase.rows ∧
    G.IsSubcriticalLaw G.diversityBase.rows ∧
    (∀ R, G.diversityBase.solvedCharge R =
      G.diversityChargePerNode G.diversityExportVector G.equalShares R +
        ∑ S ∈ Condensation.component G R,
          G.diversityMean G.diversityExportVector G.equalShares R S * G.diversityBase.solvedCharge
              S) ∧
    (∀ R, Matrix.componentRadius (G.diversityMean G.diversityExportVector G.equalShares)
        (Condensation.component G
        R) ≤
        1 - (Condensation.component G R).inf' ⟨R, Condensation.mem_component_self G R⟩
              (G.diversityChargePerNode G.diversityExportVector G.equalShares) /
            (Condensation.component G R).sup' ⟨R, Condensation.mem_component_self G R⟩
              G.diversityBase.solvedCharge) ∧
    (Condensation.cutGraph G).IsShareAccounted
        G.diversityBase.solvedCharge G.diversityBase.prodSolvedCharge
      G.equalShares ∧
    (∀ hP : G.IsProperLaw G.diversityBase.rows, ∀ R,
      G.diversityBase.solvedCharge R =
        ∫ τ, Skeleton.Derivation.pathStat (G := Condensation.cutGraph G)
          G.diversityCharge (G.piece τ) ∂G.derivationMeasure G.diversityBase.rows hP R) ∧
    (∀ R (p p' : G.Production R),
      G.diversityBase.rows R p *
          (Condensation.cutGraph G).prodChargeAtExpected G.diversityCharge
              G.diversityBase.rows R p =
        G.diversityBase.rows R p' *
          (Condensation.cutGraph G).prodChargeAtExpected G.diversityCharge
              G.diversityBase.rows R p') ∧
    ∀ Q : G.ProdFun, G.IsProperLaw Q → G.IsSubcriticalLaw Q →
      (∀ R (p p' : G.Production R),
        Q R p * (Condensation.cutGraph G).prodChargeAtExpected G.diversityCharge Q R p =
          Q R p' * (Condensation.cutGraph G).prodChargeAtExpected G.diversityCharge Q R p') →
      Q = G.diversityBase.rows := by
  have hpos : ∀ S, 0 < G.diversityExportVector S := G.diversityExportVector_pos
  have hm := G.isShareVector_equalShares
  obtain ⟨-, -, -, hW, -, -, hP, hPpos, heq, -, hrad, hadm, -, hsub, -, -⟩ :=
    G.diversityPricing_certificate hG G.diversityExportVector hpos G.equalShares hm
  have hcharge : ∀ R (p : G.Production R), 0 < G.diversityCharge R p := G.diversityCharge_pos
  let cp : G.CutPricing := G.diversityCutPricing G.diversityExportVector G.equalShares hpos hm hW
  have hiff := PricedOutputCharacterization.equalContribution_iff_eq_output cp rfl
  refine ⟨fun R p => ⟨hcharge R p, G.diversityCharge_le_one hG R p⟩,
    IsPositiveCharge.exists_floor hcharge,
    fun s hs => ⟨hs, hG, IsPositiveCharge.isActiveCharge hcharge s⟩, hP, hPpos, hsub, heq,
    fun R => (hrad R).1, hadm,
    fun _ R => (CutDrawnPiece.integral_pathStat_piece_eq cp R).symm,
    ((hiff cp.output).2 rfl).2.2, fun Q hQ hQs hQe => (hiff Q).1 ⟨hQ,
      (G.isSubcriticalLaw_cutGraph_iff hQ.1).2 hQs, hQe⟩⟩

/-! ### Factoring a stay through a fresh rule -/

namespace Factoring

variable {G : Skeleton V} (f : G.Factoring)

omit [DecidableEq V] in
/-- **Away from the factored rule the factored skeleton agrees with `G`**: from a rule that does
not reach the factored rule, the rules reachable in `G` and their copies in the factored skeleton
correspond, with the same productions, multiplicities and surcharges. -/
noncomputable def agreementOfNotReach (S : V) (hS : ¬ G.Reach S f.rule) :
    G.ReachAgreement f.graph S (some S) where
  ruleEquiv := Equiv.ofBijective (fun T => ⟨some T.1, f.reach_graph_some T.2⟩)
    ⟨fun T T' h => Subtype.ext (Option.some_injective _ (congrArg Subtype.val h)), fun X => by
      obtain ⟨T, hT, hX⟩ := f.exists_reach_of_reach_graph hS X.2
      exact ⟨⟨T, hT⟩, Subtype.ext hX.symm⟩⟩
  ruleEquiv_root := rfl
  productionEquiv _ := Equiv.refl _
  mult_eq T p U := f.graph_mult_some_some_of_not
    (fun h => hS ((show T.1 = f.rule from congrArg Sigma.fst h) ▸ T.2)) U.1
  cost_eq _ _ := rfl

/-- **Splitting a stay keeps the exit ratios of its rule**: for a factoring of a stay of `R` on a
productive skeleton, two exits of `R` stand in the same ratio at the Diversity base
of the factored skeleton as at the Diversity base of `G`. -/
theorem graph_diversityBase_rows_div_of_isExit (hG : G.Productive)
    (hstay : f.IsOnStay) {e e' : G.Production f.rule} (he : Condensation.IsExit G f.rule e)
    (he' : Condensation.IsExit G f.rule e') :
    f.graph.diversityBase.rows (some f.rule) (f.oldProduction e) /
        f.graph.diversityBase.rows (some f.rule) (f.oldProduction e') =
      G.diversityBase.rows f.rule e / G.diversityBase.rows f.rule e' := by
  have hfG := f.graph_productive hG
  have hnf : ∀ q, Condensation.IsExit G f.rule q → ¬ f.IsFactored f.rule q := by
    intro q hq h
    have hq' : q = f.prod := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact hq (hq' ▸ hstay)
  have hbelow : ∀ q, Condensation.IsExit G f.rule q → ∀ S, G.mult f.rule q S ≠ 0 →
      ¬ G.Reach S f.rule := by
    intro q hq S hS hR
    refine hq ⟨S, (Condensation.mem_component_iff G _ S).2 ?_, hS⟩
    rcases (G.reach_iff_eq_or_reach).1 hR with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨Condensation.reach_of_mult_ne_zero G q hS, h⟩
  have hexit : ∀ q, Condensation.IsExit G f.rule q →
      Condensation.IsExit f.graph (some f.rule) (f.oldProduction q) := by
    rintro q hq ⟨X, hX, hm⟩
    cases X with
    | none => exact hm (f.graph_mult_some_none_of_not (hnf q hq))
    | some S =>
      rw [f.graph_mult_some_some_of_not (hnf q hq)] at hm
      rcases (Condensation.mem_component_iff _ _ _).1 hX with h | ⟨_, h2⟩
      · exact hq ⟨S, Option.some_injective _ h ▸ Condensation.mem_component_self G _, hm⟩
      · obtain ⟨T, hT, hTX⟩ := f.exists_reach_of_reach_graph (hbelow q hq S hm)
          ((f.graph.reach_iff_eq_or_reach).2 (Or.inr h2))
        exact hbelow q hq S hm (Option.some_injective _ hTX ▸ hT)
  have hprod : ∀ q, Condensation.IsExit G f.rule q →
      ∏ X, f.graph.derivationDiversity f.graph.diversityBase.rows X ^
          f.graph.mult (some f.rule) (f.oldProduction q) X =
        ∏ S, G.derivationDiversity G.diversityBase.rows S ^ G.mult f.rule q S := by
    intro q hq
    rw [derivationDiversity_diversityBase_rows, derivationDiversity_diversityBase_rows,
      Fintype.prod_option, f.graph_mult_some_none_of_not (hnf q hq), pow_zero, one_mul]
    refine Finset.prod_congr rfl fun S _ => ?_
    rw [f.graph_mult_some_some_of_not (hnf q hq)]
    by_cases hS : G.mult f.rule q S = 0
    · rw [hS, pow_zero, pow_zero]
    · exact congrArg (fun x => x ^ G.mult f.rule q S)
        ((f.agreementOfNotReach S (hbelow q hq S hS)).diversityBase_transport hG hfG
          (G.reachRoot S)).1
  rw [Skeleton.diversityBase_rows_div_of_isExit f.graph hfG (hexit e he)
      (hexit e' he'), Skeleton.diversityBase_rows_div_of_isExit G hG he he',
    hprod e he, hprod e' he']

end Factoring

end Skeleton

end PricedGrammars
