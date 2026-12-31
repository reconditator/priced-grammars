/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.ForcedSupport
public import PricedGrammars.Witness.PooledEfficiencyWitness
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# Witness: a forced law of Laps that is not uniform within every size at a base that is

On the one-rule grammar `A → ⟨A⟩⟨A⟩ | ε` (`BranchingDivergence.treeSkeleton`) every derivation of
size `2k + 1` applies the branching production `k` times and the terminating one `k + 1` times, so
every proper, subcritical law of the grammar gives all derivations of one size the same mass: it is
uniform within every size. The rule is an exit rule of its cyclic component. At the setting with
minimum `3`, width `1` and the switch off, the forced law of every such law that is strictly
positive charges exactly the derivations with three forced stays along one path from the root
(`Laps.DecoratedSkeleton.forcedLaw_singleton_pos_iff`). Of the two derivations of size `7`

* `PooledGapWitness.bushyTree`: the root branches and both of its children branch (two forced
  stays along every path), and
* `PooledGapWitness.chainTree`: the root, its first child and that child's first child branch
  (three forced stays along one path),

the forced law gives the first mass `0` and the second positive mass. So the forced law is not
uniform within every size, although its base is.

## Main definitions

* `LapsForcedSizeUniformWitness.setting` — minimum `3`, width `1`, switch off.
* `LapsForcedSizeUniformWitness.stayRow` — the row giving the branching production
  `p = (3 − √5)/4` (`BranchingDivergence.stayOutput`) and the terminating one `1 − p`.

## Main results

* `LapsForcedSizeUniformWitness.derivationMeasure_singleton_eq_of_nodeCount_eq` — every proper,
  subcritical law of the grammar is uniform within every size.
* `LapsForcedSizeUniformWitness.witness_forcedLaw_not_sizeUniform` — for every proper, strictly
  positive, subcritical law: its derivation law is uniform within every size, while the forced law
  at `setting` gives `bushyTree` mass `0` and `chainTree` positive mass, both of size `7`; so the
  forced law is not uniform within every size.
* `LapsForcedSizeUniformWitness.exists_witness_forcedLaw_not_sizeUniform` — such a law exists
  (`stayRow` is proper, strictly positive and subcritical).

## Modeling decisions

* **The grammar and the derivations.** The skeleton is `BranchingDivergence.treeSkeleton`
  (production `true` branches, `false` terminates); the two derivations of size `7` are
  `PooledGapWitness.bushyTree` and `PooledGapWitness.chainTree`.
* **The forced law.** The forced law is `Laps.DecoratedSkeleton.forcedLaw`, the image under
  forgetting the labels of the draw law of the decorated skeleton's rows; its zero and positive
  masses are read through its support (`Laps.DecoratedSkeleton.forcedLaw_singleton_eq_zero_iff`,
  `Laps.DecoratedSkeleton.forcedLaw_singleton_pos_iff`), never computed decoration by decoration.
* **Uniform within every size, inline.** As in `PricedGrammars.Sweep.Ramp.RampStageSizeUniform`,
  the property is `nodeCount τ = nodeCount τ' → Q{τ} = Q{τ'}` on point masses.
* **The base.** The witness holds at every proper, strictly positive, subcritical law of the
  grammar; `stayRow` shows the class is not empty. No probability is edited: the base is a law of
  the grammar and the forced law is named by its rows.

## Scope

One grammar and one setting. Nothing here says which settings the search of Laps selects at which
stage, so the statement is about a forced law (a member of the family the stage law of Laps is
chosen from), not about a particular stage of a particular run. The forced masses on the support
are not computed; only the zero mass of `bushyTree` and the positive mass of `chainTree` are read.

## Tags

witness, Laps, forced law, uniform within every size, flat law
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace LapsForcedSizeUniformWitness

open Skeleton Condensation Laps BranchingDivergence DerivationLaw PooledGapWitness

/-- **The setting**: minimum `3` and width `1` on the one cyclic component, switch off. -/
def setting : DecoratedSkeleton treeSkeleton :=
  ⟨fun _ => 3, fun _ => 1, fun _ => Nat.one_pos, false⟩

/-- **The row `(p, 1 − p)`** at `p = (3 − √5)/4`: the branching production gets `p`. -/
noncomputable def stayRow : treeSkeleton.ProdFun :=
  fun _ (b : Bool) => if b = true then stayOutput else 1 - stayOutput

/-! ### The component -/

theorem mem_component (R S : Unit) : S ∈ component treeSkeleton R := by
  cases R; cases S; exact mem_component_self _ _

theorem not_isAcyclicComponent : ¬ IsAcyclicComponent treeSkeleton () :=
  fun h => h.2 ⟨true, by simp⟩

theorem hasExit : HasExit treeSkeleton () :=
  ⟨false, fun ⟨_, _, hS⟩ => hS rfl⟩

theorem entryMin_eq : setting.entryMin () = 3 := by
  unfold DecoratedSkeleton.entryMin
  rw [dif_neg not_isAcyclicComponent]
  rfl

/-! ### Forced stays along a path -/

theorem maxForcedStays_leafTree : maxForcedStays leafTree = 0 := by
  rw [maxForcedStays.eq_def]
  exact Finset.sup_eq_bot_iff _ _ |>.2 fun o _ => absurd o.2.2 (by simp [treeSkeleton])

theorem maxForcedStays_doubleTree (a b : treeSkeleton.Derivation ()) :
    maxForcedStays (doubleTree a b) = max (maxForcedStays a) (maxForcedStays b) + 1 := by
  classical
  have hE : (if HasExit treeSkeleton () then 1 else 0) = 1 := if_pos hasExit
  apply le_antisymm
  · rw [maxForcedStays.eq_def]
    refine Finset.sup_le fun o _ => ?_
    rw [if_pos (mem_component _ _), hE]
    obtain ⟨S, i⟩ := o
    cases S
    change maxForcedStays (if (i : ℕ) = 0 then a else b) + 1 ≤ _
    split_ifs <;> omega
  · have h0 := le_maxForcedStays_node (G := treeSkeleton) (R := ()) true
      (fun _ i => if (i : ℕ) = 0 then a else b) (o := ⟨(), ⟨0, by decide⟩⟩) (mem_component _ _)
    have h1 := le_maxForcedStays_node (G := treeSkeleton) (R := ()) true
      (fun _ i => if (i : ℕ) = 0 then a else b) (o := ⟨(), ⟨1, by decide⟩⟩) (mem_component _ _)
    rw [hE] at h0 h1
    change maxForcedStays a + 1 ≤ maxForcedStays (doubleTree a b) at h0
    change maxForcedStays b + 1 ≤ maxForcedStays (doubleTree a b) at h1
    omega

theorem maxForcedStays_bushyTree : maxForcedStays bushyTree = 2 := by
  simp [bushyTree, maxForcedStays_doubleTree, maxForcedStays_leafTree]

theorem maxForcedStays_chainTree : maxForcedStays chainTree = 3 := by
  simp [chainTree, maxForcedStays_doubleTree, maxForcedStays_leafTree]

/-- Every entry meets its minimum: the grammar has one rule, so no child is an entry. -/
theorem entriesMeet : ∀ {R : Unit} (τ : treeSkeleton.Derivation R), setting.EntriesMeet τ
  | R, .node _ ch => fun o => ⟨fun h => absurd (mem_component R o.1) h, entriesMeet (ch o.1 o.2)⟩

theorem mem_forcedSupport_iff' (τ : treeSkeleton.Derivation ()) :
    τ ∈ setting.forcedSupport () ↔ 3 ≤ maxForcedStays τ := by
  rw [DecoratedSkeleton.mem_forcedSupport_iff, entryMin_eq]
  exact ⟨fun h => h.2.1 not_isAcyclicComponent,
    fun h => ⟨entriesMeet τ, fun _ => h, fun h' => absurd h' (by decide)⟩⟩

theorem bushyTree_not_mem : bushyTree ∉ setting.forcedSupport () := by
  rw [mem_forcedSupport_iff', maxForcedStays_bushyTree]
  omega

theorem chainTree_mem : chainTree ∈ setting.forcedSupport () := by
  rw [mem_forcedSupport_iff', maxForcedStays_chainTree]

/-! ### Sizes -/

theorem nodeCount_leafTree : nodeCount leafTree = 1 := by
  unfold leafTree
  erw [nodeCount_node_sum]
  simp [treeSkeleton]

theorem nodeCount_bushyTree : nodeCount bushyTree = 7 := by
  simp [bushyTree, nodeCount_doubleTree, nodeCount_leafTree]

theorem nodeCount_chainTree : nodeCount chainTree = 7 := by
  simp [chainTree, nodeCount_doubleTree, nodeCount_leafTree]

/-! ### Every law is uniform within every size -/

/-- **The likelihood reads only the size**: a derivation of size `2k + 1` has likelihood
`Q(true)^k · Q(false)^(k+1)`. -/
theorem exists_nodeCount_prob (Q : treeSkeleton.ProdFun) :
    ∀ {R : Unit} (τ : treeSkeleton.Derivation R),
      ∃ k : ℕ, nodeCount τ = 2 * k + 1 ∧ τ.prob Q = Q () true ^ k * Q () false ^ (k + 1)
  | R, .node p ch => by
    have ih : ∀ S i, ∃ k : ℕ, nodeCount (ch S i) = 2 * k + 1 ∧
        (ch S i).prob Q = Q () true ^ k * Q () false ^ (k + 1) :=
      fun S i => exists_nodeCount_prob Q (ch S i)
    cases R
    cases p with
    | false =>
      refine ⟨0, ?_, ?_⟩
      · erw [nodeCount_node_sum]
        simp [treeSkeleton]
      · erw [Derivation.prob_node]
        rw [Fintype.prod_sigma, Fintype.prod_unique]
        change Q () false * ∏ i : Fin 0, (ch () i).prob Q = _
        simp
    | true =>
      obtain ⟨a, ha, hpa⟩ := ih () (0 : Fin 2)
      obtain ⟨b, hb, hpb⟩ := ih () (1 : Fin 2)
      refine ⟨a + b + 1, ?_, ?_⟩
      · erw [nodeCount_node_sum]
        rw [Fintype.sum_unique]
        change 1 + ∑ i : Fin 2, nodeCount (ch () i) = _
        rw [Fin.sum_univ_two, ha, hb]
        ring
      · erw [Derivation.prob_node]
        rw [Fintype.prod_sigma, Fintype.prod_unique]
        change Q () true * ∏ i : Fin 2, (ch () i).prob Q = _
        rw [Fin.prod_univ_two, hpa, hpb]
        ring

/-- **Every proper, subcritical law of the grammar is uniform within every size.** -/
theorem derivationMeasure_singleton_eq_of_nodeCount_eq {Q : treeSkeleton.ProdFun}
    (hQ : treeSkeleton.IsProperLaw Q) (hsub : treeSkeleton.IsSubcriticalLaw Q)
    (τ τ' : treeSkeleton.Derivation ()) (h : nodeCount τ = nodeCount τ') :
    treeSkeleton.derivationMeasure Q hQ () {τ} = treeSkeleton.derivationMeasure Q hQ () {τ'} := by
  rw [RootConditioning.derivationMeasure_singleton _ hQ hsub,
    RootConditioning.derivationMeasure_singleton _ hQ hsub]
  obtain ⟨k, hk, hpk⟩ := exists_nodeCount_prob Q τ
  obtain ⟨k', hk', hpk'⟩ := exists_nodeCount_prob Q τ'
  have : k = k' := by omega
  rw [hpk, hpk', this]

/-! ### The witness -/

/-- **A forced law of Laps that is not uniform within every size, at a base that is.** For every
proper, strictly positive, subcritical law `Q` of `A → ⟨A⟩⟨A⟩ | ε`: its derivation law gives any
two derivations of the same size the same mass; the forced law at minimum `3`, width `1`, switch
off gives `bushyTree` (size `7`) mass `0` and `chainTree` (size `7`) positive mass; so the forced
law is not uniform within every size. -/
theorem witness_forcedLaw_not_sizeUniform {Q : treeSkeleton.ProdFun}
    (hQ : treeSkeleton.IsProperLaw Q) (hpos : treeSkeleton.IsPositiveLaw Q)
    (hsub : treeSkeleton.IsSubcriticalLaw Q) :
    (∀ τ τ' : treeSkeleton.Derivation (), nodeCount τ = nodeCount τ' →
      treeSkeleton.derivationMeasure Q hQ () {τ} =
        treeSkeleton.derivationMeasure Q hQ () {τ'}) ∧
    nodeCount bushyTree = nodeCount chainTree ∧ setting.forcedLaw Q hQ () {bushyTree} = 0 ∧
    0 < setting.forcedLaw Q hQ () {chainTree} ∧
    ¬ ∀ τ τ' : treeSkeleton.Derivation (), nodeCount τ = nodeCount τ' →
      setting.forcedLaw Q hQ () {τ} = setting.forcedLaw Q hQ () {τ'} := by
  have h0 : setting.forcedLaw Q hQ () {bushyTree} = 0 :=
    (DecoratedSkeleton.forcedLaw_singleton_eq_zero_iff hQ hpos hsub _).2 bushyTree_not_mem
  have h1 : 0 < setting.forcedLaw Q hQ () {chainTree} :=
    (DecoratedSkeleton.forcedLaw_singleton_pos_iff hQ hpos hsub _).2 chainTree_mem
  have hn : nodeCount bushyTree = nodeCount chainTree := by
    rw [nodeCount_bushyTree, nodeCount_chainTree]
  refine ⟨derivationMeasure_singleton_eq_of_nodeCount_eq hQ hsub, hn, h0, h1, fun h => ?_⟩
  rw [h bushyTree chainTree hn] at h0
  exact h1.ne' h0

/-! ### The class of bases is not empty -/

theorem isPositiveLaw_stayRow : treeSkeleton.IsPositiveLaw stayRow := by
  have hb := stayOutput_bounds
  intro _ (p : Bool)
  change 0 < if p = true then stayOutput else 1 - stayOutput
  split_ifs <;> linarith

theorem isProperLaw_stayRow : treeSkeleton.IsProperLaw stayRow := by
  refine ⟨fun R p => (isPositiveLaw_stayRow R p).le, fun _ => ?_⟩
  change ∑ p : Bool, (if p = true then stayOutput else 1 - stayOutput) = 1
  simp

theorem isSubcriticalLaw_stayRow : treeSkeleton.IsSubcriticalLaw stayRow := by
  have hb := stayOutput_bounds
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt (fun R p => (isPositiveLaw_stayRow R p).le)
    (d := fun _ => 1) (fun _ => one_pos) fun R => ?_
  cases R
  rw [Matrix.mulVec, dotProduct, Fintype.sum_unique, meanMatrix_apply]
  change (∑ p : Bool, (if p = true then stayOutput else 1 - stayOutput) *
    ((if p then 2 else 0 : ℕ) : ℝ)) * 1 < 1
  simp
  linarith

/-- **The witness is inhabited**: some proper, strictly positive, subcritical law of the grammar
has a derivation law uniform within every size and a forced law at `setting` that is not. -/
theorem exists_witness_forcedLaw_not_sizeUniform :
    ∃ (Q : treeSkeleton.ProdFun) (hQ : treeSkeleton.IsProperLaw Q),
      treeSkeleton.IsPositiveLaw Q ∧ treeSkeleton.IsSubcriticalLaw Q ∧
      (∀ τ τ' : treeSkeleton.Derivation (), nodeCount τ = nodeCount τ' →
        treeSkeleton.derivationMeasure Q hQ () {τ} =
          treeSkeleton.derivationMeasure Q hQ () {τ'}) ∧
      ¬ ∀ τ τ' : treeSkeleton.Derivation (), nodeCount τ = nodeCount τ' →
        setting.forcedLaw Q hQ () {τ} = setting.forcedLaw Q hQ () {τ'} :=
  let h := witness_forcedLaw_not_sizeUniform isProperLaw_stayRow isPositiveLaw_stayRow
    isSubcriticalLaw_stayRow
  ⟨stayRow, isProperLaw_stayRow, isPositiveLaw_stayRow, isSubcriticalLaw_stayRow, h.1,
    h.2.2.2.2⟩

end LapsForcedSizeUniformWitness

end PricedGrammars
