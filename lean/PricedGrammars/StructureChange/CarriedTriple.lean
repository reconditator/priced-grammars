/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Solver.ResolveChange
public import PricedGrammars.StructureChange.BlockLift
public import PricedGrammars.StructureChange.Merge
public import PricedGrammars.StructureChange.ReplicatingAnnotation

/-!
# Structure changes and the triple they carry

When the skeleton of an admissible grammar `G` with start `s` is changed into a grammar `G'`
with start `s'` (a duplication of rules, an annotation of rules by values, a merge of rules, a
lift of blocks), the change does not carry probability rows across. It carries a *triple*:
a *tree map* sending derivations of `G` to derivations of `G'` (which carries a corpus), a
*charge* on `G'`, and *shares* on `G'`; together with a *warm start* for a state of
`G'`, read off a state of `G` at the rule each new rule comes from. The pricing of `G'`
is then re-solved from that start at the carried charge and shares, and its probabilities are
outputs of that pricing, never inputs.

This file names the triple, the charge carried along a coarsening, the tied share lift and the tied
state along a coarsening (the shares of every fine production tied to its image's, and a state
carried along forgetting; on a duplication or an annotation, the refined shares and the matched
values), the change along a coarsening onto the old grammar, and the lift of blocks as a change.

## Main definitions

* `StructureChange G s G' s'` — a grammar change (the `GrammarChange`, an origin map
  on rules) together with a charge and shares on `G'`, a tree map from derivations of `G` at
  `s` to derivations of `G'` at `s'`, and the start values at new rules.
* `StructureChange.warmStart`, `StructureChange.carriedCorpus`,
  `StructureChange.chargedLfp` — the warm start at an old state, the
  carried corpus, and the from-zero solve of the changed grammar.
* `GrammarCoarsening.Coarsening.carriedCharge` — the charge carried onto a fine grammar along
  a coarsening: every production carries the charge of the production it comes from.
* `GrammarCoarsening.Coarsening.tiedState` — the tied state of a state: a
  fine rule reads the state's value at its image.
* `GrammarCoarsening.Coarsening.tiedShareLift` — the tied share lift
  `m'(p') = m(p) · n'(R') / (n(R) · |fiber of p at R'|)`, `p` the image of `p'`.
* `StructureChange.ofCoarsening` — the change onto a fine grammar that covers the old one
  along a coarsening, at a supplied tree map and supplied shares.
* `StructureChange.liftChange` — a lift of blocks: the lifted-block charge over a data charge,
  at supplied shares and a supplied parse.

## Main results

Definitional computations only: `StructureChange.tiedShareLift_eraseCoarsening` (along the
value-erasing coarsening the tied share lift, the annotation's refined shares, is
`m(p) · n'(R) / (n(R) · q(p))`, `q(p)` the number of value tuples on `p`), and the evaluation lemmas
of the
definitions above.

## Modeling decisions

* **Pricing coordinates only.** A change carries a charge, shares and a state. The tied
  share lift and the tied state are operations on shares and states; no
  probability row is copied, mixed or edited. Probabilities of `G'` are read from its own pricing
  output.
* **Charges are separate production functions.** The `cost` field of a grammar is never read;
  the charge of `G'` is a field of the change, at any real value.
* **Orientation of coarsenings.** A duplication or annotation `G ⇝ G'` comes with the coarsening
  `G' → G` that forgets copies or values (`SplitGrammar.refineCoarsening`,
  `ReplicatingAnnotation.eraseCoarsening`); a merge `G ⇝ H` is a `Merge G s H`, whose
  coarsening goes `G → H`. The inherited charge is the pullback (`Coarsening.pullProdFun`)
  in the first case and the descended charge (`Coarsening.descendCharge`) in the second,
  guarded by consistency (`Coarsening.ChargeConsistent`).
* **A component-supplied family re-bases.** `carriedCharge` is for a data charge. A family that
  reads the pricing below is not carried: it prices the changed skeleton through its own charge on
  it.
* **Shares and tree maps are supplied.** `StructureChange.ofCoarsening` and
  `StructureChange.liftChange` take the shares of the changed grammar as an argument (the
  plug-in estimate when a corpus is in hand, a default otherwise) and take the tree map (for a
  lift, a parse) as an argument; no tree map is constructed here.
* **The warm start** is the `GrammarChange.carriedState`: the old state's value at the
  origin of a rule, and the change's start value at a new rule. A change along a coarsening and a
  lift have no new rule; their start values are `0` and never read.
* **Unpruned skeletons.** `G'` is the raw result of the skeleton operation; copies receiving no
  occurrence stay in it. Admissibility of `G'` is not read here.
* **A corpus is a family** `𝒟 : ι → G.Derivation s`, unweighted, as in `Merge`.

## Junk values

* `tiedShareLift` has no junk value: a production `p'` of `R'` witnesses `n(R') ≥ 1`, its image
  witnesses `n(R) ≥ 1`, and `p'` lies in its own fiber.
* `chargedLfp` inherits the junk value of `Skeleton.chargedLfp` (`0`
  where the iterates are unbounded).

## Scope

Objects and definitional lemmas only. Nothing here proves that the tied state of a fixed
point is the fixed point of the changed grammar, that a cut-preserving duplication carries the
Diversity base, that a tree map is injective or bijective onto its image, that a change passes the
gate, that the tied share lift is a share vector, or that the carried corpus has
any codelength gain. No merge is packaged as a `StructureChange` here; the descended charge's
positivity on a merged grammar and token-faithfulness of a merge are not addressed.

## Tags

structure change, carried triple, tied share lift, duplication, annotation, merge, lift, warm start
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

open GrammarCoarsening

/-! ### Carried charge, tied share lift and tied state along a coarsening -/

namespace GrammarCoarsening.Coarsening

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V} {G' : Skeleton V'}

/-- The **charge carried** onto the fine grammar of a coarsening from a charge `γ` of the coarse
grammar: every production of the fine grammar carries the charge of the production it comes from
(the pullback of `γ`). -/
noncomputable def carriedCharge (c : Coarsening G' G) (γ : G.ProdFun) : G'.ProdFun :=
  c.pullProdFun γ

/-- The carried charge is the pullback. -/
@[simp]
theorem carriedCharge_eq_pullProdFun (c : Coarsening G' G) (γ : G.ProdFun) :
    c.carriedCharge γ = c.pullProdFun γ := rfl

/-- The **tied state** of a state `Γ` along a coarsening: a fine rule reads the
value of `Γ` at its image. -/
def tiedState (c : Coarsening G' G) (Γ : V → ℝ) : V' → ℝ :=
  fun R' => Γ (c.vmap R')

/-- Evaluating the tied state of a state. -/
@[simp]
theorem tiedState_apply (c : Coarsening G' G) (Γ : V → ℝ) (R' : V') :
    c.tiedState Γ R' = Γ (c.vmap R') := rfl

/-- The **tied share lift** of shares `m` along a coarsening: a fine production `p'` of `R'`,
with image `p` at `R`, takes `m(p) · n'(R') / (n(R) · k)`, `k` the number of productions of
`R'` with image `p`. The shares of the image are spread evenly over its fiber and rescaled from
the production count of `R` to that of `R'`. No junk value: `p'` witnesses that both counts and
the fiber are nonzero. -/
noncomputable def tiedShareLift (c : Coarsening G' G) (m : G.ProdFun) : G'.ProdFun :=
  fun R' p' => m (c.vmap R') (c.emap R' p') * (G'.n R' : ℝ) /
    ((G.n (c.vmap R') : ℝ) * (Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} : ℝ))

/-- Evaluating the tied share lift. -/
theorem tiedShareLift_apply (c : Coarsening G' G) (m : G.ProdFun) (R' : V') (p' : G'.Production R')
    :
    c.tiedShareLift m R' p' = m (c.vmap R') (c.emap R' p') * (G'.n R' : ℝ) /
      ((G.n (c.vmap R') : ℝ) * (Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} : ℝ))
          :=
  rfl

end GrammarCoarsening.Coarsening

/-! ### The structure change -/

variable {V V' : Type*} [Fintype V] [Fintype V']

/-- A **structure change** from a grammar `G` with start `s` to a grammar `G'` with start `s'`:
an origin map on rules (the `GrammarChange`), together with the carried triple — a tree
map from derivations of `G` at `s` to derivations of `G'` at `s'`, a charge and shares on
`G'` — and the start values of the re-solve at the rules with no origin. -/
structure StructureChange (G : Skeleton V) (s : V) (G' : Skeleton V') (s' : V')
    extends GrammarChange G G' where
  /-- The charge carried onto the changed grammar. -/
  charge : G'.ProdFun
  /-- The shares carried onto the changed grammar. -/
  shares : G'.ProdFun
  /-- The tree map: every derivation of `G` at `s` is sent to a derivation of `G'` at `s'`. -/
  treeMap : G.Derivation s → G'.Derivation s'
  /-- The start value of the re-solve at a rule with no origin. -/
  newRuleStart : V' → ℝ

namespace StructureChange

variable {G : Skeleton V} {s : V} {G' : Skeleton V'} {s' : V'}

/-- The **warm start** of the re-solve from an old state `x`: the old state's value at the
origin of each rule, and the change's start value at a rule with no origin. -/
def warmStart (chg : StructureChange G s G' s') (x : V → ℝ) : V' → ℝ :=
  chg.carriedState x chg.newRuleStart

/-- The **carried corpus**: every entry replaced by its image under the tree map. -/
def carriedCorpus {ι : Type*} (chg : StructureChange G s G' s') (𝒟 : ι → G.Derivation s) :
    ι → G'.Derivation s' :=
  fun i => chg.treeMap (𝒟 i)

/-- Evaluating the carried corpus. -/
@[simp]
theorem carriedCorpus_apply {ι : Type*} (chg : StructureChange G s G' s')
    (𝒟 : ι → G.Derivation s) (i : ι) : chg.carriedCorpus 𝒟 i = chg.treeMap (𝒟 i) := rfl

/-- The **from-zero solve** of the changed grammar at the carried charge and shares. Inherits the
junk value of `Skeleton.chargedLfp`: `0` at a rule whose iterates are unbounded. -/
noncomputable def chargedLfp (chg : StructureChange G s G' s') : V' → ℝ :=
  G'.chargedLfp chg.charge chg.shares

/-! ### Changes along a coarsening onto the old grammar -/

/-- The **change along a coarsening** `c : G' → G` from `G` onto the fine grammar `G'`: every fine
rule comes from its image, every fine production carries the charge under `γ` of the production it
comes from, the shares are the supplied `shares`, and the tree map is `tree`. There is no new rule;
the start value `0` is never read. -/
noncomputable def ofCoarsening (c : Coarsening G' G) (s' : V')
    (tree : G.Derivation s → G'.Derivation s') (γ : G.ProdFun)
    (shares : G'.ProdFun) : StructureChange G s G' s' where
  origin := fun R' => some (c.vmap R')
  charge := c.carriedCharge γ
  shares := shares
  treeMap := tree
  newRuleStart := 0

section OfCoarsening

variable (c : Coarsening G' G) (tree : G.Derivation s → G'.Derivation s')
  (γ : G.ProdFun) (shares : G'.ProdFun)

/-- The charge of a change along a coarsening is the carried charge. -/
@[simp]
theorem ofCoarsening_charge :
    (ofCoarsening c s' tree γ shares).charge = c.carriedCharge γ := rfl

/-- The shares of a change along a coarsening are the supplied shares. -/
@[simp]
theorem ofCoarsening_shares : (ofCoarsening c s' tree γ shares).shares = shares := rfl

/-- The tree map of a change along a coarsening is the given one. -/
@[simp]
theorem ofCoarsening_treeMap : (ofCoarsening c s' tree γ shares).treeMap = tree := rfl

end OfCoarsening

end StructureChange

/-! ### The refined shares of an annotation -/

namespace StructureChange

open ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- The refined share of an annotation (the tied share lift of shares `m` along the value-erasing
coarsening) at a replicated production `⟨p, c⟩` of the copy `⟨R, j⟩` is
`m(p) · n'(R) / (n(R) · q(p))`, with `q(p) = ∏ S, |Φ S| ^ mult R p S` the number of value tuples on
`p` and `n(R)`, `n'(R)` the production counts of the rule `R` and of the copy. -/
theorem tiedShareLift_eraseCoarsening (Φ : V → Type) [∀ R, Fintype (Φ R)]
    [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (m : G.ProdFun) (R : V) (j : Φ R)
    (p : G.Production R) (c : ValueTuple G Φ p) :
    (eraseCoarsening G Φ).tiedShareLift m ⟨R, j⟩ ⟨p, c⟩ =
      m R p * ((replicateGraph G Φ).n ⟨R, j⟩ : ℝ) /
        ((G.n R : ℝ) * ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p S : ℕ) : ℝ)) := by
  change m R p * _ / (_ * (Nat.card {q : (replicateGraph G Φ).Production ⟨R, j⟩ // q.1 = p} : ℝ))
      = _
  rw [← card_productionFiber G Φ j p]
  rfl

end StructureChange

/-! ### Lifts -/

namespace StructureChange

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- The **lift** of a block set `ℬ` over a data charge `γ`, with a parse `parse` of the
derivations of `G`: the change onto the lifted skeleton with the same start, every rule its own
origin, the lifted-block charge over `γ`, the supplied `shares` (the plug-in estimate when a
corpus is in hand), and the parse as tree map. There is no new rule; the start value `0` is
never read. -/
noncomputable def liftChange (ℬ : BlockLift.BlockSet G) (γ : G.ProdFun)
    (shares : (BlockLift.liftGraph G ℬ).ProdFun)
    (parse : G.Derivation s → (BlockLift.liftGraph G ℬ).Derivation s) :
    StructureChange G s (BlockLift.liftGraph G ℬ) s where
  origin := some
  charge := BlockLift.liftCharge G ℬ γ
  shares := shares
  treeMap := parse
  newRuleStart := 0

/-- The charge of a lift is the lifted-block charge. -/
@[simp]
theorem liftChange_charge (ℬ : BlockLift.BlockSet G) (γ : G.ProdFun)
    (shares : (BlockLift.liftGraph G ℬ).ProdFun)
    (parse : G.Derivation s → (BlockLift.liftGraph G ℬ).Derivation s) :
    (liftChange ℬ γ shares parse).charge = BlockLift.liftCharge G ℬ γ := rfl

/-- The shares of a lift are the supplied shares. -/
@[simp]
theorem liftChange_shares (ℬ : BlockLift.BlockSet G) (γ : G.ProdFun)
    (shares : (BlockLift.liftGraph G ℬ).ProdFun)
    (parse : G.Derivation s → (BlockLift.liftGraph G ℬ).Derivation s) :
    (liftChange ℬ γ shares parse).shares = shares := rfl

end StructureChange

end PricedGrammars
