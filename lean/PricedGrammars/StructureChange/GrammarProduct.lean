/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ProductionCharge
public import PricedGrammars.DerivationLaw.BranchingProcess.TiltOperator
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.ResolveChange
public import PricedGrammars.StructureChange.KeptPresentation
import PricedGrammars.StructureChange.ConstrainedForget

/-!
# The product of two grammars along a synchronisation

Two grammars `G₁` and `G₂` are run in lock-step. A *synchronisation* says, for every pair of
productions `(p₁, p₂)`, whether they may fire together and, if so, how the references of `p₁`
are matched with those of `p₂` (a bijection of references). The *pair graph* has the pairs of rules
as its rules and every pair of productions as a production; at a paired pair `(p₁, p₂)` the child at
a reference `j` of `p₁` is the pair of `p₁`'s child there and `p₂`'s child at the matched reference.
The *paired family* keeps the paired pairs, and the *product* is the restriction of the pair graph
along the paired family at the start pair `(s₁, s₂)` (`Skeleton.restrictToKept`).

A derivation of the product is a pair of derivations of the factors with the same shape under the
synchronisation (`Synchronization.synced_forget` and `Synchronization.exists_forget_eq_of_synced`,
in another module). The two projections are coarsenings onto the factors. Reading a derivation of
the product through both projections, the probability of the pair product rows `P₁ · P₂` is the
product of the two factor probabilities; conditioning an independent pair of draws on being
synchronised gives the *product of experts*, whose rows are the tilted rows of `P₁ · P₂` at the
agreement probability `Z`.

## Main definitions

* `Skeleton.ChildRef` — the references of a production.
* `Skeleton.Synchronization` — for each pair of productions an optional bijection of their
  references; `Synchronization.pairRef` — the bijection of a paired pair.
* `Synchronization.pairGraph`, `Synchronization.pairedKept` — the pair graph on all pairs of rules
  and every pair of productions, its surcharge `1 + cost₁ + cost₂`, and the paired family.
* `Synchronization.IsProductRefused`, `product`, `productStart` — the refusal predicate (the start
  pair derives nothing within the paired family), and at an unrefused start pair the restriction
  of the pair graph along the paired family there and its start.
* `Synchronization.fstCoarsening`, `sndCoarsening` — the two projections, as coarsenings.
* `Skeleton.Derivation.Synced` — two derivations with the same shape under a
  synchronisation.
* `Synchronization.diag` — the identity synchronisation of a grammar with itself.
* `Synchronization.pairRows`, `productProdFun` — the product of two production functions on pairs
  of productions, read on the product.
* `Synchronization.agreement` — the agreement probability `Z`, the limit from zero of the tilt
  operator of the pair rows (its least nonnegative fixed point for nonnegative sub-stochastic factor
  rows).
* `Synchronization.expertRows`, `expertShares` — the product-of-experts rows (a target law) and
  the share vector that installs them (the chart's read-off of them).
* `Synchronization.productChange` — the product as a change from the first factor: every rule
  is new.

## Main results

* `Synchronization.stepCharge_pairGraph` — the step charge of a pair of productions in the pair
  graph is the sum of its factors' step charges.
* `Synchronization.sum_pairGraph_mult`, `sum_pairGraph_mult_snd` — a pair of productions has as
  many references in the pair graph as its first production, and a paired one as its second.
* `Synchronization.isProductRefused_iff_pair` — with no hypothesis on the factors, the product is
  refused exactly when the start pair does not derive in a skeleton whose productions are the
  paired pairs of productions alone.
* `Synchronization.prob_productProdFun_pairRows` — the probability of a derivation of the product
  under the pair rows is the product of the probabilities of its two projections.
* `Synchronization.sum_pairRows_le_one` — the pair rows of two sub-stochastic rows (the second
  nonnegative) are sub-stochastic on the pair graph.
* `Synchronization.agreement_nonneg`, `agreement_le_one` — `0 ≤ Z ≤ 1` for nonnegative
  sub-stochastic factor rows.
* `Synchronization.diag_refEquiv_self`, `isSome_diag_refEquiv_iff` — the identity
  synchronisation matches a production with itself only, by the identity of references.

## Modeling decisions

* A synchronisation carries an `Option` of a reference bijection per production pair: a SET of
  pairs, each carrying ONE bijection. "Same number of references" is automatic from the bijection.
  Tokens are not modelled.
* The pair graph has every pair of productions; the paired family, not the productions, selects
  the pairs that fire together. A pair the synchronisation does not pair sends every reference of
  `p₁` to the pair of the rule there and `R₂`, a filler: no production of the product is such a
  pair.
* The multiplicity of a pair of productions at a pair of rules `T` is the number of references `j`
  of `p₁` whose pair of children is `T` (the card of a fiber); its references are those of `p₁`
  (`refFst`), and the second factor's references are reached through the bijection of a paired pair.
* The pair surcharge is `1 + cost(p₁) + cost(p₂)`, so the step charge `1 + cost` adds.
* The product, its rules and its start are formed only at an unrefused start pair: they take the
  proof `¬ IsProductRefused`, and so does everything read on the product. Every rule of the product
  keeps a production (the field `Skeleton.nonempty`), and the projections are coarsenings with no
  further hypothesis.
* Pricing coordinates. The product-of-experts rows `expertRows` are a DEFINITION naming a target
  law: the law of an independent pair of draws, conditioned on being synchronised. They are never
  installed as rows; the installed object is the share vector `expertShares`, the chart's
  read-off of them at a charge of the caller's choosing.
* The product is not a structure change with a derivation map from the first factor (its
  derivation map is the pair of projections, pointing the other way); as a change from `G₁` it
  is a `GrammarChange` whose every rule is new.

## Scope

Definitions and the small lemmas that certify them. Not proved here: that the two projections
together are a bijection onto the synchronised pairs; that refusal is equivalent to the absence
of a synchronised pair; the positivity of `Z`, the properness, positivity and subcriticality of
the product-of-experts rows and their expected-size bound; the pricing of the self-product along
the identity; the reinstating inverse.

## Tags

product of grammars, synchronisation, product of experts, agreement probability, coarsening
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

open GrammarCoarsening

namespace Skeleton

/-- **The references of a production** `p` of `R`: pairs of a rule `S` and an index below the
number of references of `p` to `S`. -/
abbrev ChildRef {V : Type} [Fintype V] (G : Skeleton V) {R : V} (p : G.Production R) : Type
    :=
  Σ S : V, Fin (G.mult R p S)

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]

/-- **A synchronisation** of two grammars: for each production `p₁` of `G₁` and `p₂` of `G₂`,
either `none` (the two never fire together) or `some σ`, a bijection `σ` from the references
of `p₁` onto those of `p₂`. At most one bijection is carried per pair of productions. -/
structure Synchronization (G₁ : Skeleton V₁) (G₂ : Skeleton V₂) where
  /-- The reference bijection carried by a pair of productions, `none` when they are not paired. -/
  refEquiv : ∀ {R₁ : V₁} {R₂ : V₂} (p₁ : G₁.Production R₁) (p₂ : G₂.Production R₂),
    Option (G₁.ChildRef p₁ ≃ G₂.ChildRef p₂)

namespace Synchronization

variable {G₁ : Skeleton V₁} {G₂ : Skeleton V₂} (sy : Synchronization G₁ G₂)

/-- **The reference bijection of a paired pair of productions**: the bijection the synchronisation
carries for `(p₁, p₂)`, given that it pairs them. -/
def pairRef {R : V₁ × V₂} (x : G₁.Production R.1 × G₂.Production R.2)
    (h : (sy.refEquiv x.1 x.2).isSome) : G₁.ChildRef x.1 ≃ G₂.ChildRef x.2 :=
  (sy.refEquiv x.1 x.2).get h

/-- At a paired pair, the rule a reference of `p₁` is sent to (whatever the default) is the rule at
the matched reference of `p₂`. -/
theorem elim_refEquiv_eq_pairRef {R : V₁ × V₂} (x : G₁.Production R.1 × G₂.Production R.2)
    (h : (sy.refEquiv x.1 x.2).isSome) (d : V₂) (j : G₁.ChildRef x.1) :
    (sy.refEquiv x.1 x.2).elim d (fun σ => (σ j).1) = (sy.pairRef x h j).1 := by
  unfold pairRef
  revert h
  generalize sy.refEquiv x.1 x.2 = o
  intro h
  cases o with
  | none => cases h
  | some σ => rfl

variable [DecidableEq V₁] [DecidableEq V₂]

/-- **The pair graph**: at a pair of rules `(R₁, R₂)` every pair `(p₁, p₂)` of productions; a pair
the synchronisation pairs sends a reference of `p₁` to the pair of the rule there and the rule at
the matched reference of `p₂`, a pair it does not pair sends it to the pair of the rule there and
`R₂` (a filler no derivation along the paired family `pairedKept` reads); the surcharge is
`1 + cost(p₁) + cost(p₂)`. Every pair of rules with a production on each side keeps one. -/
noncomputable def pairGraph : Skeleton (V₁ × V₂) where
  Production R := G₁.Production R.1 × G₂.Production R.2
  eFin R := by
    letI := G₁.eFin R.1
    letI := G₂.eFin R.2
    infer_instance
  nonempty _ := inferInstance
  mult R x T := Fintype.card {j : G₁.ChildRef x.1 //
    (j.1, (sy.refEquiv x.1 x.2).elim R.2 fun σ => (σ j).1) = T}
  cost R x := 1 + G₁.cost R.1 x.1 + G₂.cost R.2 x.2
  cost_nonneg R x := by
    have := G₁.cost_nonneg R.1 x.1
    have := G₂.cost_nonneg R.2 x.2
    linarith

/-- **The paired family**: at a pair of rules, the pairs of productions the synchronisation
pairs; the kept family of the product. -/
noncomputable def pairedKept (R : V₁ × V₂) : Finset (sy.pairGraph.Production R) :=
  letI := sy.pairGraph.eFin R
  Finset.univ.filter fun x => (sy.refEquiv x.1 x.2).isSome

/-- Membership in the paired family. -/
theorem mem_pairedKept {R : V₁ × V₂} (x : sy.pairGraph.Production R) :
    x ∈ sy.pairedKept R ↔ (sy.refEquiv x.1 x.2).isSome := by
  simp [pairedKept]

/-- **The step charge adds**: the step charge of a pair of productions in the pair graph is the
sum of the step charges of its two productions. -/
theorem stepCharge_pairGraph (R : V₁ × V₂) (x : sy.pairGraph.Production R) :
    sy.pairGraph.stepCharge R x = G₁.stepCharge R.1 x.1 + G₂.stepCharge R.2 x.2 := by
  simp only [stepCharge, pairGraph]
  ring

/-- **The references of a pair of productions** in the pair graph, as those of its first production:
the references of `p₁` are in bijection with the references of the pair. -/
noncomputable def refFst {R : V₁ × V₂} (x : sy.pairGraph.Production R) :
    G₁.ChildRef x.1 ≃ Σ T : V₁ × V₂, Fin (sy.pairGraph.mult R x T) :=
  fiberFinEquiv fun j : G₁.ChildRef x.1 => (j.1, (sy.refEquiv x.1 x.2).elim R.2 fun σ => (σ j).1)

/-- **A pair of productions has as many references in the pair graph as its first production.** -/
theorem sum_pairGraph_mult (R : V₁ × V₂) (x : sy.pairGraph.Production R) :
    ∑ T, sy.pairGraph.mult R x T = ∑ S, G₁.mult R.1 x.1 S := by
  have h := Fintype.card_congr (sy.refFst x)
  simp only [Fintype.card_sigma, Fintype.card_fin] at h
  exact h.symm

/-- **A paired pair of productions has as many references in the pair graph as its second
production.** -/
theorem sum_pairGraph_mult_snd (R : V₁ × V₂) (x : sy.pairGraph.Production R)
    (hx : x ∈ sy.pairedKept R) :
    ∑ T, sy.pairGraph.mult R x T = ∑ S, G₂.mult R.2 x.2 S := by
  have h := Fintype.card_congr (sy.pairRef x ((sy.mem_pairedKept x).1 hx))
  simp only [Fintype.card_sigma, Fintype.card_fin] at h
  rw [sy.sum_pairGraph_mult, h]

/-- **The pair rows** of two production functions: a pair of productions is valued at the product
of the values of its two productions. -/
def pairRows (f₁ : G₁.ProdFun) (f₂ : G₂.ProdFun) : sy.pairGraph.ProdFun :=
  fun R x => f₁ R.1 x.1 * f₂ R.2 x.2

/-- Unfolding the pair rows. -/
@[simp]
theorem pairRows_apply (f₁ : G₁.ProdFun) (f₂ : G₂.ProdFun) (R : V₁ × V₂)
    (x : sy.pairGraph.Production R) : sy.pairRows f₁ f₂ R x = f₁ R.1 x.1 * f₂ R.2 x.2 :=
  rfl

/-- **The pair rows of two sub-stochastic rows, the second nonnegative, are sub-stochastic**: summed
over every pair of productions of `(R₁, R₂)`, they are the product of the two row sums. -/
theorem sum_pairRows_le_one {f₁ : G₁.ProdFun} {f₂ : G₂.ProdFun} (h₂ : ∀ R p, 0 ≤ f₂ R p)
    (hs₁ : ∀ R, ∑ p, f₁ R p ≤ 1) (hs₂ : ∀ R, ∑ p, f₂ R p ≤ 1) (R : V₁ × V₂) :
    ∑ x : sy.pairGraph.Production R, sy.pairRows f₁ f₂ R x ≤ 1 := by
  calc ∑ x : sy.pairGraph.Production R, sy.pairRows f₁ f₂ R x
      = ∑ y : G₁.Production R.1 × G₂.Production R.2, f₁ R.1 y.1 * f₂ R.2 y.2 := rfl
    _ = (∑ p, f₁ R.1 p) * ∑ q, f₂ R.2 q := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ ≤ 1 * 1 := mul_le_mul (hs₁ _) (hs₂ _) (Finset.sum_nonneg fun _ _ => h₂ _ _) zero_le_one
    _ = 1 := one_mul 1

variable (s₁ : V₁) (s₂ : V₂)

/-- **The product is refused** when the start pair derives nothing within the paired family of
the pair graph. -/
def IsProductRefused : Prop :=
  ¬ sy.pairGraph.IsMaskProductive sy.pairedKept (s₁, s₂)

/-- **The two ways of saying the product is formed**: it is not refused at `(s₁, s₂)` exactly when
the start pair derives within the paired family of the pair graph. -/
theorem not_isProductRefused_iff :
    ¬ sy.IsProductRefused s₁ s₂ ↔ sy.pairGraph.IsMaskProductive sy.pairedKept (s₁, s₂) :=
  not_not

/-- **Refusal read on a skeleton of the paired pairs alone**: for every skeleton `H` on the pairs
of rules whose productions are the paired pairs of productions of the pair graph, with their
references and surcharges (a presentation of `H` by the pair graph along the paired family), the
product is refused exactly when the start pair does not derive in `H`. No hypothesis on the
factors. -/
theorem isProductRefused_iff_pair {H : Skeleton (V₁ × V₂)}
    (e : KeptPresentation H sy.pairGraph sy.pairedKept) :
    sy.IsProductRefused s₁ s₂ ↔ ¬ H.IsProductive (s₁, s₂) :=
  not_congr e.isProductive_iff.symm

variable (hr : ¬ sy.IsProductRefused s₁ s₂)

/-- **The rules of the product**, at an unrefused start pair: the pairs of rules reached from the
start pair along paired pairs of productions all of whose child pairs derive within the paired
family. -/
abbrev ProductRule : Type :=
  {R : V₁ × V₂ // R ∈ sy.pairGraph.keptReachSet sy.pairedKept (s₁, s₂)
    ((sy.not_isProductRefused_iff s₁ s₂).mp hr)}

/-- **The product of two grammars along a synchronisation**, at an unrefused start pair: the
restriction of the pair graph along the paired family at the start pair `(s₁, s₂)`. -/
noncomputable def product : Skeleton (sy.ProductRule s₁ s₂ hr) :=
  sy.pairGraph.restrictToKept sy.pairedKept (s₁, s₂)
    ((sy.not_isProductRefused_iff s₁ s₂).mp hr)

/-- **The start of the product**, the start pair. Here the product is not refused at the start pair
`(s₁, s₂)`. -/
noncomputable def productStart : sy.ProductRule s₁ s₂ hr :=
  sy.pairGraph.keptStart sy.pairedKept (s₁, s₂)
    ((sy.not_isProductRefused_iff s₁ s₂).mp hr)

/-- The start of the product is the start pair. Here the product is not refused at the start pair
`(s₁, s₂)`. -/
@[simp]
theorem productStart_val : (sy.productStart s₁ s₂ hr).1 = (s₁, s₂) :=
  rfl

/-- A production of the product is a pair of productions the synchronisation pairs. Here the product
is not refused at the start pair `(s₁, s₂)`. -/
theorem isSome_of_product (x : sy.ProductRule s₁ s₂ hr) (e : (sy.product s₁ s₂ hr).Production x) :
    (sy.refEquiv e.1.1 e.1.2).isSome :=
  (sy.mem_pairedKept e.1).1 ((sy.pairGraph.mem_keptProductiveMask sy.pairedKept).1 e.2).1

/-- **A production function of the pair graph, read on the product.** Here the product is not
refused at the start pair `(s₁, s₂)`. -/
noncomputable def productProdFun (f : sy.pairGraph.ProdFun) : (sy.product s₁ s₂ hr).ProdFun :=
  sy.pairGraph.keptProdFun sy.pairedKept (s₁, s₂)
    ((sy.not_isProductRefused_iff s₁ s₂).mp hr) f

/-- Unfolding a production function read on the product. Here the product is not refused at the
start pair `(s₁, s₂)`. -/
@[simp]
theorem productProdFun_apply (f : sy.pairGraph.ProdFun) (x : sy.ProductRule s₁ s₂ hr)
    (e : (sy.product s₁ s₂ hr).Production x) : sy.productProdFun s₁ s₂ hr f x e = f x.1 e.1 :=
  rfl

/-- The child pair of a production of the product is a rule of the product. Here the product is not
refused at the start pair `(s₁, s₂)`. -/
theorem mem_keptReachSet_of_product_mult (x : sy.ProductRule s₁ s₂ hr)
    (e : (sy.product s₁ s₂ hr).Production x) (y : V₁ × V₂)
    (i : Fin (sy.pairGraph.mult x.1 e.1 y)) :
    y ∈ sy.pairGraph.keptReachSet sy.pairedKept (s₁, s₂)
      ((sy.not_isProductRefused_iff s₁ s₂).mp hr) :=
  (sy.pairGraph.mem_keptReachSet _ _).2
    (((sy.pairGraph.mem_keptReachSet _ _).1 x.2).step e.1 e.2
    (Nat.pos_iff_ne_zero.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)))

/-- **The references of a production of the product**, as those of its first production. Here the
product is not refused at the start pair `(s₁, s₂)`. -/
noncomputable def productRef (x : sy.ProductRule s₁ s₂ hr)
    (e : (sy.product s₁ s₂ hr).Production x) :
    G₁.ChildRef e.1.1 ≃
      Σ S' : sy.ProductRule s₁ s₂ hr, Fin ((sy.product s₁ s₂ hr).mult x e S') :=
  (sy.refFst e.1).trans
    (Equiv.sigmaSubtypeEquivOfSubset
      (fun y => Fin (sy.pairGraph.mult x.1 e.1 y))
      (· ∈ sy.pairGraph.keptReachSet sy.pairedKept (s₁, s₂)
        ((sy.not_isProductRefused_iff s₁ s₂).mp hr))
      (fun y i => sy.mem_keptReachSet_of_product_mult s₁ s₂ hr x e y i)).symm

/-- **The first projection**, a coarsening of the product onto `G₁`: a pair of rules goes to its
first rule, a pair production to its first production, and the references are those of the first
production. Here the product is not refused at the start pair `(s₁, s₂)`. -/
noncomputable def fstCoarsening : Coarsening (sy.product s₁ s₂ hr) G₁ where
  vmap x := x.1.1
  emap _ e := e.1.1
  ref x e := sy.productRef s₁ s₂ hr x e
  ref_fst _ _ _ := rfl

/-- **The second projection**, a coarsening of the product onto `G₂`: a pair of rules goes to its
second rule, a pair production to its second production, and the references of the second production
are matched with those of the pair through the reference bijection. Here the product is not refused
at the start pair `(s₁, s₂)`. -/
noncomputable def sndCoarsening : Coarsening (sy.product s₁ s₂ hr) G₂ where
  vmap x := x.1.2
  emap _ e := e.1.2
  ref x e := (sy.pairRef e.1 (sy.isSome_of_product s₁ s₂ hr x e)).symm.trans
    (sy.productRef s₁ s₂ hr x e)
  ref_fst x e y := by
    change (sy.refEquiv e.1.1 e.1.2).elim x.1.2 (fun σ => (σ _).1) = y.1
    rw [sy.elim_refEquiv_eq_pairRef e.1 (sy.isSome_of_product s₁ s₂ hr x e),
      Equiv.apply_symm_apply]

/-- The first projection on rules. Here the product is not refused at the start pair `(s₁, s₂)`. -/
@[simp]
theorem fstCoarsening_vmap (x : sy.ProductRule s₁ s₂ hr) :
    (sy.fstCoarsening s₁ s₂ hr).vmap x = x.1.1 :=
  rfl

/-- The first projection on productions. Here the product is not refused at the start pair
`(s₁, s₂)`. -/
@[simp]
theorem fstCoarsening_emap (x : sy.ProductRule s₁ s₂ hr)
    (e : (sy.product s₁ s₂ hr).Production x) : (sy.fstCoarsening s₁ s₂ hr).emap x e = e.1.1 :=
  rfl

/-- The second projection on rules. Here the product is not refused at the start pair `(s₁, s₂)`. -/
@[simp]
theorem sndCoarsening_vmap (x : sy.ProductRule s₁ s₂ hr) :
    (sy.sndCoarsening s₁ s₂ hr).vmap x = x.1.2 :=
  rfl

/-- The second projection on productions. Here the product is not refused at the start pair
`(s₁, s₂)`. -/
@[simp]
theorem sndCoarsening_emap (x : sy.ProductRule s₁ s₂ hr)
    (e : (sy.product s₁ s₂ hr).Production x) : (sy.sndCoarsening s₁ s₂ hr).emap x e = e.1.2 :=
  rfl

/-- **The probability under the pair rows factors through the projections**: a derivation of the
product has, under the pair rows of `f₁` and `f₂`, the product of the probability of its first
projection under `f₁` and of its second projection under `f₂`. Here the product is not refused at
the start pair `(s₁, s₂)`. -/
theorem prob_productProdFun_pairRows (f₁ : G₁.ProdFun)
    (f₂ : G₂.ProdFun) (x : sy.ProductRule s₁ s₂ hr) (τ : (sy.product s₁ s₂ hr).Derivation x) :
    τ.prob (sy.productProdFun s₁ s₂ hr (sy.pairRows f₁ f₂))
      = ((sy.fstCoarsening s₁ s₂ hr).forget x τ).prob f₁
        * ((sy.sndCoarsening s₁ s₂ hr).forget x τ).prob f₂ := by
  simp only [Derivation.prob, Coarsening.uses_forget, Multiset.map_map, ← Multiset.prod_map_mul]
  rfl

/-- **The agreement probability** `Z` of two production functions `P₁`, `P₂`: the limit from zero
(`tiltStar`) of the tilt operator, at size variable `1`, of the pair rows on the product. For
nonnegative sub-stochastic `P₁`, `P₂` it is the least nonnegative solution of
`Z(R) = Σ_{(p₁,p₂)} P₁(p₁)·P₂(p₂)·Π_j Z(child_j)` (`Skeleton.tiltOp_tiltStar`,
`Skeleton.tiltStar_least`). For proper laws `P₁`, `P₂` it is the probability that independent draws
from the two rules of a pair are synchronised (`Synchronization.agreement_eq_tsum_synced`). JUNK
VALUE: `0` where the iterates are unbounded above. Here the product is not refused at the start pair
`(s₁, s₂)`. -/
noncomputable def agreement (P₁ : G₁.ProdFun) (P₂ : G₂.ProdFun) : sy.ProductRule s₁ s₂ hr → ℝ :=
  (sy.product s₁ s₂ hr).tiltStar (sy.productProdFun s₁ s₂ hr (sy.pairRows P₁ P₂)) 1

/-- The tilt operator, at size variable `1`, of the pair rows of nonnegative sub-stochastic factor
rows maps the constant `1` to a function at most `1`. Here the product is not refused at the start
pair `(s₁, s₂)`.
-/
theorem tiltOp_pairRows_one_le_one {P₁ : G₁.ProdFun} {P₂ : G₂.ProdFun}
    (h₁ : ∀ R p, 0 ≤ P₁ R p) (h₂ : ∀ R p, 0 ≤ P₂ R p)
    (hs₁ : ∀ R, ∑ p, P₁ R p ≤ 1) (hs₂ : ∀ R, ∑ p, P₂ R p ≤ 1) (x : sy.ProductRule s₁ s₂ hr) :
    (sy.product s₁ s₂ hr).tiltOp (sy.productProdFun s₁ s₂ hr (sy.pairRows P₁ P₂)) 1 1 x ≤ 1 := by
  unfold tiltOp
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, productProdFun_apply]
  classical
  set A := sy.pairGraph.keptProductiveMask sy.pairedKept x.1
  calc ∑ e : (sy.product s₁ s₂ hr).Production x, sy.pairRows P₁ P₂ x.1 e.1
      = ∑ e : {y // y ∈ A}, sy.pairRows P₁ P₂ x.1 e.1 := rfl
    _ ≤ ∑ y : sy.pairGraph.Production x.1, sy.pairRows P₁ P₂ x.1 y := by
        rw [show (∑ e : {y // y ∈ A}, sy.pairRows P₁ P₂ x.1 e.1)
            = ∑ y ∈ A, sy.pairRows P₁ P₂ x.1 y from Finset.sum_coe_sort A _]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun y _ _ => mul_nonneg (h₁ _ _) (h₂ _ _))
    _ ≤ 1 := sy.sum_pairRows_le_one h₂ hs₁ hs₂ x.1

/-- **The agreement probability is nonnegative** for nonnegative sub-stochastic factor rows. Here
the product is not refused at the start pair `(s₁, s₂)`. -/
theorem agreement_nonneg {P₁ : G₁.ProdFun} {P₂ : G₂.ProdFun}
    (h₁ : ∀ R p, 0 ≤ P₁ R p) (h₂ : ∀ R p, 0 ≤ P₂ R p)
    (hs₁ : ∀ R, ∑ p, P₁ R p ≤ 1) (hs₂ : ∀ R, ∑ p, P₂ R p ≤ 1) (x : sy.ProductRule s₁ s₂ hr) :
    0 ≤ sy.agreement s₁ s₂ hr P₁ P₂ x :=
  (sy.product s₁ s₂ hr).tiltStar_nonneg (fun _ _ => mul_nonneg (h₁ _ _) (h₂ _ _)) zero_le_one
    (b := 1) (fun _ => zero_le_one) (sy.tiltOp_pairRows_one_le_one s₁ s₂ hr h₁ h₂ hs₁ hs₂) x

/-- **The agreement probability is at most one** for nonnegative sub-stochastic factor rows. Here
the product is not refused at the start pair `(s₁, s₂)`. -/
theorem agreement_le_one {P₁ : G₁.ProdFun} {P₂ : G₂.ProdFun}
    (h₁ : ∀ R p, 0 ≤ P₁ R p) (h₂ : ∀ R p, 0 ≤ P₂ R p)
    (hs₁ : ∀ R, ∑ p, P₁ R p ≤ 1) (hs₂ : ∀ R, ∑ p, P₂ R p ≤ 1) (x : sy.ProductRule s₁ s₂ hr) :
    sy.agreement s₁ s₂ hr P₁ P₂ x ≤ 1 :=
  (sy.product s₁ s₂ hr).tiltStar_le (fun _ _ => mul_nonneg (h₁ _ _) (h₂ _ _)) zero_le_one
    (b := 1) (fun _ => zero_le_one) (sy.tiltOp_pairRows_one_le_one s₁ s₂ hr h₁ h₂ hs₁ hs₂) x

/-- **The product-of-experts rows** of two laws `P₁`, `P₂`: the tilted pair rows
`P₁(p₁|R₁)·P₂(p₂|R₂)·Π_j Z(child_j) / Z(R₁, R₂)` at the agreement probability `Z`. They name a
TARGET law — an independent pair of draws conditioned on being synchronised — and are never
installed as rows: the installed object is the share vector `expertShares`, the chart's read-off of
them. JUNK: a rule with `Z = 0` has all rows `0` (division by zero). Here the product is not refused
at the start pair `(s₁, s₂)`. -/
noncomputable def expertRows (P₁ : G₁.ProdFun) (P₂ : G₂.ProdFun) : (sy.product s₁ s₂ hr).ProdFun :=
  (sy.product s₁ s₂ hr).tiltProb (sy.productProdFun s₁ s₂ hr (sy.pairRows P₁ P₂)) 1
    (sy.agreement s₁ s₂ hr P₁ P₂)

/-- **The share vector installing the product of experts** at a charge `γ'` on the product: the
chart's read-off of the product-of-experts rows. This, not the rows, is what is installed. Here the
product is not refused at the start pair `(s₁, s₂)`. -/
noncomputable def expertShares (γ' : (sy.product s₁ s₂ hr).ProdFun) (P₁ : G₁.ProdFun)
    (P₂ : G₂.ProdFun) : (sy.product s₁ s₂ hr).ProdFun :=
  (sy.product s₁ s₂ hr).chartInv γ' (sy.expertRows s₁ s₂ hr P₁ P₂)

/-- **The product as a change from the first factor**: every rule of the product is new (no rule of
the product carries a rule of `G₁`). Here the product is not refused at the start pair `(s₁, s₂)`.
-/
def productChange : GrammarChange G₁ (sy.product s₁ s₂ hr) :=
  ⟨fun _ => none⟩

end Synchronization

/-- **Two derivations synchronised**: two nodes whose productions are paired by the
synchronisation, with the child at each reference `j` of the first synchronised with the child at
the matched reference of the second. -/
def Derivation.Synced {G₁ : Skeleton V₁} {G₂ : Skeleton V₂}
    (sy : Synchronization G₁ G₂) :
    ∀ {R₁ : V₁} {R₂ : V₂}, G₁.Derivation R₁ → G₂.Derivation R₂ → Prop
  | _, _, .node p₁ ch₁, .node p₂ ch₂ =>
      ∃ h : (sy.refEquiv p₁ p₂).isSome,
        ∀ j : G₁.ChildRef p₁,
          Derivation.Synced sy (ch₁ j.1 j.2)
            (ch₂ ((sy.refEquiv p₁ p₂).get h j).1 ((sy.refEquiv p₁ p₂).get h j).2)

/-- **The identity synchronisation** of a grammar with itself: a production is paired with itself
only, by the identity of its references. -/
noncomputable def Synchronization.diag {V : Type} [Fintype V] (G : Skeleton V) :
    Synchronization G G where
  refEquiv := fun {R₁ R₂} p₁ p₂ => by
    classical
    exact if h : (⟨R₁, p₁⟩ : Prods G) = ⟨R₂, p₂⟩ then
      some (Equiv.cast (congrArg (fun x : Prods G => Σ S : V, Fin (G.mult x.1 x.2 S)) h))
    else none

/-- The identity synchronisation pairs a production with itself by the identity of references. -/
@[simp]
theorem Synchronization.diag_refEquiv_self {V : Type} [Fintype V] (G : Skeleton V) {R : V}
    (p : G.Production R) : (Synchronization.diag G).refEquiv p p = some (Equiv.refl _) := by
  simp [Synchronization.diag]

/-- The identity synchronisation pairs two productions exactly when they are equal. -/
theorem Synchronization.isSome_diag_refEquiv_iff {V : Type} [Fintype V] (G : Skeleton V)
    {R₁ R₂ : V} (p₁ : G.Production R₁) (p₂ : G.Production R₂) :
    ((Synchronization.diag G).refEquiv p₁ p₂).isSome ↔ (⟨R₁, p₁⟩ : Prods G) = ⟨R₂, p₂⟩ := by
  classical
  simp only [Synchronization.diag]
  split_ifs with h <;> simp [h]

end Skeleton

end PricedGrammars
