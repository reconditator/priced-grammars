/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.GenFun
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ManyToOne
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.MarkArraySlots

/-!
# The law of the derivation tree of a proper law

A proper law `Q` on a countable skeleton is read as a marked branching process
(`MarkedGaltonWatson`): the types are the rules, the mark drawn at a node of rule `R` is a
production of `R`, drawn from the row `Q(·|R)`, and the children of the node are the references of
the production. All draws live on one probability space, the production array (a production
of every rule at every Ulam–Harris address, all independent); the derivation from a rule `R`,
finished or not, is the tree read from the array from `R`. This module builds that law and shows
that on its finite trees it is the law of the finished derivations: the tree from `R` is a given
finished derivation `τ` with probability the derivation mass of `τ`, the finite trees are exactly
the finished derivations, and so the probability that the tree is finite is the finishing
probability and the probability of height at most `n` is the height mass. It then reads the
grammar's objects of the infinite trees as events and expectations of the same law: the avoidance
vector, the local extinction probability, local survival, strong local survival, the hub floor, the
generation means, the expected charge (discounted or not), the expected size and the finite-leaf
mass. Every proper law on every countable skeleton is covered; the readings of the infinite events
assume countably many rules (`[Countable V]`), and no other hypothesis on the rules, the productions
or the references is made.

## Main definitions

* `PricedGrammars.CountableSkeleton.ProductionSpace.instMeasurableSpaceProduction` — the discrete
  σ-algebra on the productions of a rule (a scoped instance).
* `PricedGrammars.CountableSkeleton.ProperLaw.productionMeasure` — the row of a proper law at a
  rule as a probability measure on its productions.
* `PricedGrammars.CountableSkeleton.ProperLaw.productionArrayLaw` — the law of the production
  array.
* `PricedGrammars.CountableSkeleton.ProperLaw.treeLaw` — the law of the derivation tree from a
  rule, finished or not: the image of the production array under the tree map from the rule.
* `PricedGrammars.CountableSkeleton.Derivation.toTree` — a finished derivation read as a tree on
  addresses.
* `PricedGrammars.CountableSkeleton.finishedDerivation` — the finished derivation the tree from a
  rule is, `none` when the tree is infinite.

## Main results

* `PricedGrammars.CountableSkeleton.productionArrayLaw_tree_eq_toTree` — the tree from `R` is the
  finished derivation `τ` with probability `derivMass Q.rows τ`; any proper law.
* `PricedGrammars.CountableSkeleton.ProperLaw.treeLaw_singleton_toTree` — the same as a point
  mass of the law of the derivation tree, under countably many rules (`[Countable V]`).
* `PricedGrammars.CountableSkeleton.extinct_eq_iUnion_tree_eq_toTree` — the tree from `R` is finite
  exactly when it is a finished derivation; no law involved.
* `PricedGrammars.CountableSkeleton.productionArrayLaw_exists_tree_eq_toTree`,
  `PricedGrammars.CountableSkeleton.lintegral_finishedDerivation` — the pushforward form: the
  probability that the tree is a finished derivation in a set `D` is the mass of `D`, and the
  expectation of `F` of the finished derivation (zero on infinite trees) is
  `Σ_τ derivMass τ · F τ`, for every `F ≥ 0`; any proper law.
* `PricedGrammars.CountableSkeleton.productionArrayLaw_extinct` — the tree from `R` is finite with
  probability `extinctionVector Q.rows R`; any proper law.
* `PricedGrammars.CountableSkeleton.productionArrayLaw_generation_eq_empty` — generation `n` of the
  tree from `R` is empty with probability `heightMass Q.rows n R`; any proper law.
* `PricedGrammars.CountableSkeleton.weightedGenFun_mult_one`,
  `PricedGrammars.CountableSkeleton.weightedGenFun_mult_ite`,
  `PricedGrammars.CountableSkeleton.meanMatrix_offspringLaw_mult` — the tree system, the avoidance
  map and the mean matrix of the production array are the grammar's `T_Q`, avoidance map and
  `M_Q`; any proper law.
* `PricedGrammars.CountableSkeleton.productionArrayLaw_avoidsFrom_zero`,
  `PricedGrammars.CountableSkeleton.productionArrayLaw_avoidsFrom` — the tree never meets `A` with
  probability `avoidanceVector Q.rows A R`, and meets it at no generation from `n` on with
  probability `T_Q^n(avoidanceVector)(R)`; `[Countable V]`.
* `PricedGrammars.CountableSkeleton.productionArrayLaw_locallyExtinct`,
  `PricedGrammars.CountableSkeleton.productionArrayLaw_finite_setOf_isNode_mem` — `A` is met at
  finitely many depths, equivalently at finitely many nodes, with probability
  `localExtinctionProb Q.rows A R`; and
  `PricedGrammars.CountableSkeleton.productionArrayLaw_locallyExtinct_diff_extinct_add` —
  `P(survival, A met at finitely many depths) + q(R) = q(R, A)`; `[Countable V]`.
* `PricedGrammars.CountableSkeleton.hasLocalSurvival_iff`,
  `PricedGrammars.CountableSkeleton.hasStrongLocalSurvival_iff`,
  `PricedGrammars.CountableSkeleton.hasHubFloor_iff` — local survival, strong local survival and
  the hub floor as statements about events; `[Countable V]`.
* `PricedGrammars.CountableSkeleton.lintegral_generationVector_mult` — the expected generations are
  the powers of `M_Q`, in `[0, ∞]`; `[Countable V]`.
* `PricedGrammars.CountableSkeleton.lintegral_tsum_sum_generation_charge`,
  `PricedGrammars.CountableSkeleton.lintegral_tsum_inv_pow_mul_sum_generation_charge`,
  `PricedGrammars.CountableSkeleton.lintegral_tsum_card_generation` — the expected charge, the
  discounted expected charge and the expected size are the expected total charge (each node at
  depth `n` discounted by `𝔰^{-(n+1)}` in the second) and the expected number of nodes of the
  tree, finite or not, for every proper law, finishing or not; `[Countable V]`.
* `PricedGrammars.CountableSkeleton.productionArrayLaw_toKilledRegion_finite` — on the killed
  region at `V₀`, finitely many nodes reference a rule of `V₀` with probability
  `finiteLeafMass Q.rows V₀ R`; `[Countable V]`.
* `PricedGrammars.CountableSkeleton.ProperLaw.ae_rows_ne_zero` — under countably many rules,
  almost surely every production read in the production array has positive probability.

## Modeling decisions

* **One space for every start rule.** The law of the production array does not depend on a start
  rule; the start is a parameter of the tree map (`MarkedGaltonWatson.tree G.mult R`), so events of
  the derivations from different rules are sets of one sample space and the law of the derivation
  tree from `R` is a pushforward. Events of the derivation from `R` are stated on samples
  (`MarkedGaltonWatson.Extinct G.mult R`, …); the tree law reads them as laws of trees.
* **The σ-algebra on productions** is discrete and is a scoped instance
  (`open scoped PricedGrammars.CountableSkeleton.ProductionSpace`), never a global one; a skeleton
  has countably many productions at a rule, so the discrete σ-algebra is the one a row as a
  probability mass function induces.
* **The law is read, not installed.** The rows of `Q` enter only as the laws of the draws; the
  derivation mass of a finished derivation and the finishing probabilities are recovered as
  probabilities of events of this law. Nothing edits a row.
* **Finished derivations as trees.** `Derivation.toTree` records the rule and the production at
  every node of a finished derivation, a node at the slot `(S, i)` below a node applying `p`
  existing when `i < c_p(S)`; the tree from `R` of a sample equals `τ.toTree` exactly when the
  productions drawn at the nodes of `τ` are those of `τ`.
* The product over the references of an offspring vector is read through
  `MarkedGaltonWatson.prod_slots_eq_prod_support`.
* **Height.** `heightMass` counts height in nodes (a single node has height one), so "height at
  most `n`" is "generation `n` is empty", and `heightMass Q.rows n R = T_Q^n(0)(R)` is read at
  generation `n`, with no shift of index.
* **Countably many rules for the infinite events.** The events of infinitely many generations
  (avoidance, local extinction, the sums over all generations) are measurable through the fibres
  of the generations, which needs countably many rules; the readings that carry `[Countable V]`
  use it for that alone.
* **Events, not subtractions.** Where a grammar object is a truncated difference, the reading is
  stated as a sum (`P(survive, finitely many visits) + q = q(R, A)`) or through a complement
  event.

## Scope

* The readings of infinite events assume countably many rules; the finite-tree statements do not.
* The finite-leaf mass is read on the killed region's own tree (nodes whose production references
  `V₀`); identifying that tree with the piece of the derivation cut at `V₀`, the row mass and the
  open blocks as events are not stated here.
* The point-mass form on the tree space assumes countably many rules (the tree of a finished
  derivation is then an event of the tree space); the sample form does not.

## Tags

derivation tree, branching process, proper law, finished derivation, derivation mass, finishing
probabilities, Galton–Watson tree, countable skeleton
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ProductionSpace

/-- The **discrete σ-algebra on the productions of a rule**: every set of productions is an
event. -/
scoped instance instMeasurableSpaceProduction {V : Type*} (G : CountableSkeleton V) (R : V) :
    MeasurableSpace (G.Production R) := ⊤

/-- The productions of a rule carry the discrete σ-algebra. -/
scoped instance instDiscreteMeasurableSpaceProduction {V : Type*} (G : CountableSkeleton V)
    (R : V) : DiscreteMeasurableSpace (G.Production R) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

end ProductionSpace

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

/-- The references of a production is a measurable function of the production. -/
theorem measurableChildren_mult : MeasurableChildren G.mult := fun _ _ => Measurable.of_discrete

namespace ProperLaw

/-- The **row of a proper law at a rule as a measure** on the productions of the rule. -/
def productionMeasure (Q : G.ProperLaw) (R : V) : Measure (G.Production R) :=
  (Q.productionLaw R).toMeasure

/-- The row of a proper law at a rule is a probability measure. -/
instance isProbabilityMeasure_productionMeasure (Q : G.ProperLaw) (R : V) :
    IsProbabilityMeasure (Q.productionMeasure R) :=
  PMF.toMeasure.isProbabilityMeasure _

theorem productionMeasure_singleton (Q : G.ProperLaw) (R : V) (p : G.Production R) :
    Q.productionMeasure R {p} = Q.rows R p := by
  rw [productionMeasure, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete),
    rows_apply]

/-- The **law of the production array** of a proper law: an independent production of every rule
at every address, the production of `R` drawn from the row of `R`. The derivation from a rule `R`
is the tree read from the array from `R` (`MarkedGaltonWatson.tree`); one array serves every start
rule. -/
abbrev productionArrayLaw (Q : G.ProperLaw) : Measure (Sample G.Production) :=
  markArrayLaw Q.productionMeasure

/-- **The law of the derivation tree from `R`**, finished or not: the law of the tree of rules
and productions read from the production array from `R`. -/
def treeLaw (Q : G.ProperLaw) (R : V) : Measure (Address V → Option (Σ R, G.Production R)) :=
  MarkedGaltonWatson.treeLaw G.mult Q.productionMeasure R

end ProperLaw

/-! ### A finished derivation as a tree on addresses -/

namespace Derivation

/-- **A finished derivation read as a tree on addresses**: the rule and the production at every
node, `none` at the addresses that are not nodes. -/
def toTree : ∀ {R : V}, G.Derivation R → Address V → Option (Σ R, G.Production R)
  | R, .node p _, [] => some ⟨R, p⟩
  | _, .node p ch, (S, i) :: u => if h : i < G.mult _ p S then toTree (ch S ⟨i, h⟩) u else none

@[simp] theorem toTree_nil {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).toTree [] = some ⟨R, p⟩ := rfl

theorem toTree_cons {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
    (S : V) (i : ℕ) (u : Address V) :
    (Derivation.node p ch).toTree ((S, i) :: u) =
      if h : i < G.mult R p S then (ch S ⟨i, h⟩).toTree u else none := rfl

/-- A finished derivation is determined by its tree. -/
theorem toTree_injective {R : V} : Function.Injective (toTree (G := G) (R := R)) := by
  intro τ τ' h
  induction τ with
  | @node R p ch ih =>
    obtain ⟨p', ch'⟩ := τ'
    have hp : p = p' := by
      have h0 := congrFun h []
      simp only [toTree_nil, Option.some.injEq, Sigma.mk.inj_iff, true_and] at h0
      exact eq_of_heq h0
    subst hp
    congr 1
    funext S i
    refine ih S i ?_
    funext u
    have h1 := congrFun h ((S, i.1) :: u)
    simpa [toTree_cons, i.2] using h1

/-- A finished derivation has no node at depth `height` or more. -/
theorem toTree_eq_none_of_height_le {R : V} (τ : G.Derivation R) {u : Address V}
    (hu : τ.height ≤ u.length) : τ.toTree u = none := by
  induction τ generalizing u with
  | @node R p ch ih =>
    rcases u with _ | ⟨⟨S, i⟩, u⟩
    · have h1 := (Derivation.node p ch).one_le_height
      rw [List.length_nil] at hu
      omega
    · rw [toTree_cons]
      split_ifs with h
      · refine ih S ⟨i, h⟩ ?_
        rw [height_node, List.length_cons] at hu
        have hS : S ∈ (G.mult R p).support := Finsupp.mem_support_iff.2 (by omega)
        have := Finset.le_sup (f := fun S => Finset.univ.sup fun i => (ch S i).height) hS
        have := Finset.le_sup (f := fun i => (ch S i).height) (Finset.mem_univ ⟨i, h⟩)
        omega
      · rfl

/-- A finished derivation has a node at every depth below its height. -/
theorem exists_toTree_isSome {R : V} (τ : G.Derivation R) {n : ℕ} (hn : n < τ.height) :
    ∃ u : Address V, u.length = n ∧ (τ.toTree u).isSome := by
  induction τ generalizing n with
  | @node R p ch ih =>
    rcases n with _ | n
    · exact ⟨[], rfl, rfl⟩
    · rw [height_node, Nat.add_lt_add_iff_right, Finset.lt_sup_iff] at hn
      obtain ⟨S, -, hS⟩ := hn
      rw [Finset.lt_sup_iff] at hS
      obtain ⟨i, -, hi⟩ := hS
      obtain ⟨u, hu, hs⟩ := ih S i hi
      refine ⟨(S, i.1) :: u, by simp [hu], ?_⟩
      simpa [toTree_cons, i.2] using hs

end Derivation

/-! ### The finished derivations as events -/

/-- **The first step of a finished derivation**: the tree from `R` is the derivation `node p ch` iff
the root draws `p` and the subtree at every reference `(S, i)` of `p` is `ch S i`. -/
theorem tree_eq_toTree_node_iff {R : V} {ω : Sample G.Production} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    tree G.mult R ω = (Derivation.node p ch).toTree ↔
      ω [] R = p ∧
        ∀ S (i : Fin (G.mult R p S)), tree G.mult S (shift [(S, i.1)] ω) = (ch S i).toTree := by
  constructor
  · intro h
    have h0 := congrFun h []
    rw [tree_nil, Derivation.toTree_nil] at h0
    simp only [Option.some.injEq, Sigma.mk.inj_iff, true_and] at h0
    have hp := eq_of_heq h0
    refine ⟨hp, fun S i => funext fun u => ?_⟩
    have h1 := congrFun h ((S, i.1) :: u)
    rw [tree_cons, Derivation.toTree_cons, hp, if_pos i.2, dif_pos i.2] at h1
    exact h1
  · rintro ⟨hp, hch⟩
    funext u
    rcases u with _ | ⟨⟨S, i⟩, u⟩
    · rw [tree_nil, Derivation.toTree_nil, hp]
    · rw [tree_cons, Derivation.toTree_cons, hp]
      split_ifs with h
      · exact congrFun (hch S ⟨i, h⟩) u
      · rfl

/-- The event "the tree from `R` is `node p ch`" through the root split: the root draws `p`, and
at every reference of `p` the subtree sample lies in the event of the child. -/
theorem setOf_tree_eq_toTree_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    {ω : Sample G.Production | tree G.mult R ω = (Derivation.node p ch).toTree} =
      rootSplit ⁻¹' ({x : ∀ R, G.Production R | x R = p} ×ˢ
        (↑(slots (G.mult R p)) : Set (V × ℕ)).pi fun s =>
          if h : s.2 < G.mult R p s.1 then
            {ω | tree G.mult s.1 ω = (ch s.1 ⟨s.2, h⟩).toTree} else Set.univ) := by
  ext ω
  simp only [Set.mem_ofPred_eq, tree_eq_toTree_node_iff, Set.mem_preimage, rootSplit_apply,
    Set.mem_prod, Set.mem_pi, Finset.mem_coe, mem_slots]
  refine and_congr_right fun _ => ⟨fun h s hs => ?_, fun h S i => ?_⟩
  · rw [dif_pos hs]
    exact h s.1 ⟨s.2, hs⟩
  · simpa [i.2] using h (S, i.1) i.2

/-- The event "the tree from `R` is the finished derivation `τ`" is measurable. -/
theorem measurableSet_tree_eq_toTree {R : V} (τ : G.Derivation R) :
    MeasurableSet {ω : Sample G.Production | tree G.mult R ω = τ.toTree} := by
  induction τ with
  | @node R p ch ih =>
    rw [setOf_tree_eq_toTree_node]
    refine rootSplit.measurable (MeasurableSet.prod ?_ (MeasurableSet.pi (Set.to_countable _)
      fun s _ => ?_))
    · exact measurable_pi_apply R (MeasurableSet.of_discrete (s := {p}))
    · split_ifs with h
      · exact ih s.1 ⟨s.2, h⟩
      · exact MeasurableSet.univ

/-- **The probability of a finished derivation is its mass**: under the production array of a
proper law, the tree from `R` is the finished derivation `τ` with probability `derivMass τ`, the
product of the rows at its nodes. -/
theorem productionArrayLaw_tree_eq_toTree (Q : G.ProperLaw) {R : V} (τ : G.Derivation R) :
    Q.productionArrayLaw {ω | tree G.mult R ω = τ.toTree} = G.derivMass Q.rows τ := by
  induction τ with
  | @node R p ch ih =>
    have hm := measurableSet_tree_eq_toTree (Derivation.node p ch)
    rw [setOf_tree_eq_toTree_node] at hm ⊢
    rw [ProperLaw.productionArrayLaw, (measurePreserving_rootSplit _).measure_preimage
      (rootSplit.measurableSet_preimage.1 hm).nullMeasurableSet, Measure.prod_prod,
      Measure.infinitePi_pi _ fun s _ => ?_, derivMass_node]
    · congr 1
      · rw [show {x : ∀ R, G.Production R | x R = p} = Function.eval R ⁻¹' {p} from rfl,
          (measurePreserving_eval_infinitePi _ R).measure_preimage
            (MeasurableSet.of_discrete).nullMeasurableSet, ProperLaw.productionMeasure_singleton]
      · rw [prod_slots_eq_prod_support]
        refine Finset.prod_congr rfl fun S _ => Finset.prod_congr rfl fun i _ => ?_
        rw [dif_pos i.2]
        exact ih S i
    · split_ifs with h
      · exact measurableSet_tree_eq_toTree _
      · exact MeasurableSet.univ

/-- Where the tree from `R` is the finished derivation `τ`, being a node is being a node of `τ`. -/
theorem isNode_iff_of_tree_eq_toTree {R : V} {ω : Sample G.Production} {τ : G.Derivation R}
    (h : tree G.mult R ω = τ.toTree) (u : Address V) :
    IsNode G.mult R ω u ↔ (τ.toTree u).isSome := by
  rw [← isSome_tree, h]

/-- Where the tree from `R` is the finished derivation `τ`, generation `n` is empty exactly when
`τ` has height at most `n`. -/
theorem generation_eq_empty_iff_height_le {R : V} {ω : Sample G.Production} {τ : G.Derivation R}
    (h : tree G.mult R ω = τ.toTree) (n : ℕ) :
    generation G.mult n R ω = ∅ ↔ τ.height ≤ n := by
  constructor
  · intro hn
    by_contra hlt
    obtain ⟨u, hu, hs⟩ := τ.exists_toTree_isSome (not_le.1 hlt)
    have : u ∈ generation G.mult n R ω :=
      mem_generation.2 ⟨hu, (isNode_iff_of_tree_eq_toTree h u).2 hs⟩
    simp [hn] at this
  · intro hn
    refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
    obtain ⟨hl, hnode⟩ := mem_generation.1 hu
    have := (isNode_iff_of_tree_eq_toTree h u).1 hnode
    rw [τ.toTree_eq_none_of_height_le (hl ▸ hn)] at this
    exact Bool.false_ne_true this

/-- A tree that is a finished derivation is finite. -/
theorem mem_extinct_of_tree_eq_toTree {R : V} {ω : Sample G.Production} {τ : G.Derivation R}
    (h : tree G.mult R ω = τ.toTree) : ω ∈ Extinct G.mult R :=
  ⟨τ.height, (generation_eq_empty_iff_height_le h _).2 le_rfl⟩

/-- A tree with an empty generation is a finished derivation. -/
theorem exists_tree_eq_toTree_of_generation_eq_empty {N : ℕ} :
    ∀ {R : V} {ω : Sample G.Production}, generation G.mult N R ω = ∅ →
      ∃ τ : G.Derivation R, tree G.mult R ω = τ.toTree := by
  induction N with
  | zero =>
    intro R ω h
    simp at h
  | succ N ih =>
    intro R ω h
    have hc : ∀ S (i : Fin (G.mult R (ω [] R) S)),
        generation G.mult N S (shift [(S, i.1)] ω) = ∅ := by
      intro S i
      refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
      have : (S, i.1) :: v ∈ generation G.mult (N + 1) R ω := by
        rw [mem_generation] at hv ⊢
        exact ⟨by simp [hv.1], (isNode_cons _ _ _ _ _).2 ⟨i.2, hv.2⟩⟩
      simp [h] at this
    choose τ hτ using fun S i => ih (hc S i)
    exact ⟨.node (ω [] R) τ, (tree_eq_toTree_node_iff _ _).2 ⟨rfl, hτ⟩⟩

/-- **The finite trees are the finished derivations**: the tree from `R` is finite exactly when
it is a finished derivation from `R`. -/
theorem extinct_eq_iUnion_tree_eq_toTree (R : V) :
    (Extinct G.mult R : Set (Sample G.Production)) =
      ⋃ τ : G.Derivation R, {ω | tree G.mult R ω = τ.toTree} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨N, hN⟩
    exact exists_tree_eq_toTree_of_generation_eq_empty hN
  · rintro ⟨τ, h⟩
    exact mem_extinct_of_tree_eq_toTree h

/-- **The probability that the tree is a finished derivation in a set `D`** is, under the production
array of a proper law, the derivation mass of `D`, for every set `D` of finished derivations from
`R`. -/
theorem productionArrayLaw_exists_tree_eq_toTree (Q : G.ProperLaw) (R : V)
    (D : Set (G.Derivation R)) :
    Q.productionArrayLaw {ω | ∃ τ ∈ D, tree G.mult R ω = τ.toTree} =
      ∑' τ, D.indicator (G.derivMass Q.rows) τ := by
  have hset : {ω : Sample G.Production | ∃ τ ∈ D, tree G.mult R ω = τ.toTree} =
      ⋃ τ ∈ D, {ω | tree G.mult R ω = τ.toTree} := by
    ext ω
    simp
  rw [hset, measure_biUnion D.to_countable
    (fun τ _ τ' _ hne => Set.disjoint_left.2 fun ω h h' =>
      hne (Derivation.toTree_injective (h.symm.trans h')))
    fun τ _ => measurableSet_tree_eq_toTree τ, tsum_subtype D fun τ =>
      Q.productionArrayLaw {ω | tree G.mult R ω = τ.toTree}]
  simp only [productionArrayLaw_tree_eq_toTree]

/-- **The probability that the tree is finite is the finishing probability**: under the production
array of a proper law, the tree from `R` is finite with probability `extinctionVector Q.rows R`. -/
theorem productionArrayLaw_extinct (Q : G.ProperLaw) (R : V) :
    Q.productionArrayLaw (Extinct G.mult R) = G.extinctionVector Q.rows R := by
  have h := productionArrayLaw_exists_tree_eq_toTree Q R Set.univ
  simp only [Set.mem_univ, true_and, Set.indicator_univ] at h
  rw [extinct_eq_iUnion_tree_eq_toTree, ← tsum_derivMass, ← h]
  congr 1
  ext ω
  simp

/-- **The probability of height at most `n` is the height mass**: under the production array of a
proper law, generation `n` of the tree from `R` is empty with probability `heightMass Q.rows n R`,
which is `T_Q^n(0)(R)` (`CountableSkeleton.heightMass_eq_iterate`). -/
theorem productionArrayLaw_generation_eq_empty (Q : G.ProperLaw) (n : ℕ) (R : V) :
    Q.productionArrayLaw {ω | generation G.mult n R ω = ∅} = G.heightMass Q.rows n R := by
  have hset : {ω : Sample G.Production | generation G.mult n R ω = ∅} =
      {ω | ∃ τ ∈ {τ : G.Derivation R | τ.height ≤ n}, tree G.mult R ω = τ.toTree} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨τ, hτ⟩ := exists_tree_eq_toTree_of_generation_eq_empty h
      exact ⟨τ, (generation_eq_empty_iff_height_le hτ n).1 h, hτ⟩
    · rintro ⟨τ, hτn, hτ⟩
      exact (generation_eq_empty_iff_height_le hτ n).2 hτn
  rw [hset, productionArrayLaw_exists_tree_eq_toTree, heightMass]
  congr 1
  ext τ
  simp [Set.indicator_apply]

open Classical in
/-- **The finished derivation of a sample** from `R`: the derivation the tree from `R` is, when the
tree is finite, and `none` when it is infinite. -/
def finishedDerivation (R : V) (ω : Sample G.Production) : Option (G.Derivation R) :=
  if h : ∃ τ : G.Derivation R, tree G.mult R ω = τ.toTree then some h.choose else none

theorem finishedDerivation_eq_some_iff {R : V} {ω : Sample G.Production}
    {τ : G.Derivation R} : finishedDerivation R ω = some τ ↔ tree G.mult R ω = τ.toTree := by
  unfold finishedDerivation
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun h' => h' ▸ h.choose_spec, fun h' =>
      Derivation.toTree_injective (h.choose_spec.symm.trans h')⟩
  · exact ⟨fun h' => by simp at h', fun h' => absurd ⟨τ, h'⟩ h⟩

theorem finishedDerivation_eq_none_iff {R : V} {ω : Sample G.Production} :
    finishedDerivation R ω = none ↔ ω ∉ Extinct G.mult R := by
  rw [extinct_eq_iUnion_tree_eq_toTree]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
  unfold finishedDerivation
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    exact h
  · simpa using h

/-- **The law of the finished derivation is the derivation mass** (the pushforward form): for every
`F ≥ 0` on the finished derivations from `R`, under the production array of a proper law, the
expectation of `F` of the finished derivation, read as `0` on the infinite trees, is
`Σ_τ derivMass τ · F τ`. Every quantity built on the derivation masses is thereby a reading of the
law of the derivation tree on its finite trees. -/
theorem lintegral_finishedDerivation (Q : G.ProperLaw) (R : V) (F : G.Derivation R → ℝ≥0∞) :
    ∫⁻ ω, (finishedDerivation R ω).elim 0 F ∂Q.productionArrayLaw =
      ∑' τ, G.derivMass Q.rows τ * F τ := by
  have hpt : ∀ ω, (finishedDerivation R ω).elim 0 F =
      ∑' τ, {ω : Sample G.Production | tree G.mult R ω = τ.toTree}.indicator
        (fun _ => F τ) ω := by
    intro ω
    cases hω : finishedDerivation R ω with
    | none =>
      refine (ENNReal.tsum_eq_zero.2 fun τ => Set.indicator_of_notMem (fun h => ?_) _).symm
      have h' := finishedDerivation_eq_some_iff.2 h
      rw [hω] at h'
      simp at h'
    | some τ₀ =>
      have h₀ := finishedDerivation_eq_some_iff.1 hω
      rw [tsum_eq_single τ₀ fun τ hτ => Set.indicator_of_notMem (fun h => hτ
        (Derivation.toTree_injective (h.symm.trans h₀).symm).symm) _,
        Set.indicator_of_mem (show ω ∈ {ω | tree G.mult R ω = τ₀.toTree} from h₀)]
      rfl
  simp_rw [hpt]
  rw [lintegral_tsum fun τ =>
    (measurable_const.indicator (measurableSet_tree_eq_toTree τ)).aemeasurable]
  refine tsum_congr fun τ => ?_
  rw [lintegral_indicator_const (measurableSet_tree_eq_toTree τ), productionArrayLaw_tree_eq_toTree,
    mul_comm]

/-! ### The law of the derivation tree at a finished derivation -/

/-- Every set of labelled nodes `⟨R, p⟩` is an event. -/
theorem measurableSet_sigmaProduction (s : Set (Σ R, G.Production R)) : MeasurableSet s :=
  MeasurableSpace.measurableSet_iInf.2 fun a =>
    show MeasurableSet (Sigma.mk a ⁻¹' s) from MeasurableSet.of_discrete

/-- With countably many rules, the tree of a finished derivation is an event of the tree space. -/
theorem measurableSet_singleton_toTree [Countable V] {R : V} (τ : G.Derivation R) :
    MeasurableSet ({τ.toTree} : Set (Address V → Option (Σ R, G.Production R))) := by
  have h : ({τ.toTree} : Set (Address V → Option (Σ R, G.Production R))) =
      ⋂ u, (fun t => t u) ⁻¹' {τ.toTree u} := by
    ext t
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
    exact funext_iff
  rw [h]
  exact MeasurableSet.iInter fun u =>
    measurable_pi_apply u (measurableSet_sigmaProduction (some ⁻¹' {τ.toTree u}))

/-- **The law of the derivation tree gives a finished derivation its mass**: with countably many
rules, the law of the derivation tree of a proper law from `R` puts mass `derivMass τ` on the tree
of every finished derivation `τ` from `R`. -/
theorem ProperLaw.treeLaw_singleton_toTree [Countable V] (Q : G.ProperLaw) {R : V}
    (τ : G.Derivation R) : Q.treeLaw R {τ.toTree} = G.derivMass Q.rows τ := by
  rw [ProperLaw.treeLaw, MarkedGaltonWatson.treeLaw,
    Measure.map_apply (measurable_tree measurableChildren_mult R)
      (measurableSet_singleton_toTree τ)]
  exact productionArrayLaw_tree_eq_toTree Q τ

/-! ### The tree system, the avoidance map and the mean matrix at the grammar's data -/

/-- An expectation under the row of a proper law is the row-weighted sum. -/
theorem ProperLaw.lintegral_productionMeasure (Q : G.ProperLaw) (R : V)
    (f : G.Production R → ℝ≥0∞) : ∫⁻ x, f x ∂Q.productionMeasure R = ∑' p, Q.rows R p * f p := by
  have := G.countable R
  rw [lintegral_countable']
  refine tsum_congr fun p => ?_
  rw [ProperLaw.productionMeasure_singleton, mul_comm]

/-- **The weighted tree system of the production array is the grammar's tree system** at the row
function `Q(p|R)·w(R, p)`, for a proper law `Q`. -/
theorem weightedGenFun_mult (Q : G.ProperLaw) (w : ∀ R, G.Production R → ℝ≥0∞) :
    weightedGenFun G.mult Q.productionMeasure w =
      G.generatingMap fun R p => Q.rows R p * w R p := by
  ext s R
  rw [weightedGenFun_apply, ProperLaw.lintegral_productionMeasure, generatingMap_apply]
  exact tsum_congr fun p => (mul_assoc _ _ _).symm

/-- **The tree system of the production array is the grammar's tree system** `T_Q`, for a proper law
`Q`. -/
theorem weightedGenFun_mult_one (Q : G.ProperLaw) :
    weightedGenFun G.mult Q.productionMeasure 1 = G.generatingMap Q.rows := by
  rw [weightedGenFun_mult]
  simp only [Pi.one_apply, mul_one]

open Classical in
/-- **The avoidance tree system of the production array is the grammar's avoidance map**, for a
proper law `Q` and a set `A` of rules. -/
theorem weightedGenFun_mult_ite (Q : G.ProperLaw) (A : Set V) :
    weightedGenFun G.mult Q.productionMeasure (fun R _ => if R ∈ A then 0 else 1) =
      G.avoidanceMap Q.rows A := by
  ext s R
  rw [weightedGenFun_ite_apply, avoidanceMap_apply, weightedGenFun_mult_one]

/-- **The mean matrix of the production array is the grammar's mean matrix** `M_Q`, for a proper law
`Q`. -/
theorem meanMatrix_offspringLaw_mult (Q : G.ProperLaw) :
    MultitypeGaltonWatson.meanKernel (offspringLaw G.mult Q.productionMeasure) =
      G.meanMatrix Q.rows := by
  funext R S
  exact (meanKernel_offspringLaw_apply _ measurableChildren_mult R S).trans
    ((ProperLaw.lintegral_productionMeasure Q R _).trans (meanMatrix_apply Q.rows R S).symm)

/-- The expectation of a charge under the row of a proper law is the charge per node. -/
theorem ProperLaw.lintegral_productionMeasure_charge (Q : G.ProperLaw)
    (γ : ∀ R, G.Production R → ℝ≥0) :
    (fun S => ∫⁻ x, (γ S x : ℝ≥0∞) ∂Q.productionMeasure S) = G.chargePerNode γ Q.rows := by
  funext S
  rw [ProperLaw.lintegral_productionMeasure, chargePerNode_apply]

/-! ### Avoidance and local extinction as events -/

open Classical in
/-- **The avoidance vector is the probability of never meeting `A`**: under the production array
of a proper law, the tree from `R` has no node of a rule of `A` (the root included) with
probability `avoidanceVector Q.rows A R`. -/
theorem productionArrayLaw_avoidsFrom_zero [Countable V] (Q : G.ProperLaw) (A : Set V) (R : V) :
    Q.productionArrayLaw (AvoidsFrom G.mult A 0 R) = G.avoidanceVector Q.rows A R := by
  rw [ProperLaw.productionArrayLaw,
    measure_avoidsFrom_zero Q.productionMeasure measurableChildren_mult A R,
    weightedGenFun_mult_ite, avoidanceVector, iInf_apply]

/-- **The iterates of the tree system from the avoidance vector**: the tree from `R` has no node
of a rule of `A` at the generations from `n` on with probability `T_Q^n(avoidanceVector)(R)`. -/
theorem productionArrayLaw_avoidsFrom [Countable V] (Q : G.ProperLaw) (A : Set V) (n : ℕ)
    (R : V) :
    Q.productionArrayLaw (AvoidsFrom G.mult A n R) =
      (G.generatingMap Q.rows)^[n] (G.avoidanceVector Q.rows A) R := by
  rw [ProperLaw.productionArrayLaw,
    measure_avoidsFrom Q.productionMeasure measurableChildren_mult A n R,
    weightedGenFun_mult_one, show (fun S => markArrayLaw Q.productionMeasure
      (AvoidsFrom G.mult A 0 S)) = G.avoidanceVector Q.rows A from
      funext fun S => productionArrayLaw_avoidsFrom_zero Q A S]

/-- **The local extinction probability is the probability of meeting `A` at finitely many
depths**: under the production array of a proper law, rules of `A` occur at finitely many
depths of the tree from `R` with probability `localExtinctionProb Q.rows A R`. -/
theorem productionArrayLaw_locallyExtinct [Countable V] (Q : G.ProperLaw) (A : Set V) (R : V) :
    Q.productionArrayLaw (LocallyExtinct G.mult A R) = G.localExtinctionProb Q.rows A R := by
  rw [ProperLaw.productionArrayLaw,
    measure_locallyExtinct Q.productionMeasure measurableChildren_mult A R,
    weightedGenFun_mult_one, localExtinctionProb, show (fun S => markArrayLaw Q.productionMeasure
      (AvoidsFrom G.mult A 0 S)) = G.avoidanceVector Q.rows A from
      funext fun S => productionArrayLaw_avoidsFrom_zero Q A S]

/-- **The local extinction probability counted in nodes**: under the production array of a proper
law, rules of `A` label finitely many nodes of the tree from `R` with probability
`localExtinctionProb Q.rows A R` (each production having finitely many references, the same event as
finitely many generations). -/
theorem productionArrayLaw_finite_setOf_isNode_mem [Countable V] (Q : G.ProperLaw) (A : Set V)
    (R : V) :
    Q.productionArrayLaw {ω | {u : Address V | IsNode G.mult R ω u ∧ typeAt R u ∈ A}.Finite} =
      G.localExtinctionProb Q.rows A R := by
  rw [← productionArrayLaw_locallyExtinct]
  congr 1
  ext ω
  exact mem_locallyExtinct_iff_finite.symm

/-- **Finishing and finitely many visits differ by the surviving trees that visit `A` finitely
often**: `P(the tree survives and meets A at finitely many depths) + q(R) = q(R, A)`, under the
production array of a proper law. -/
theorem productionArrayLaw_locallyExtinct_diff_extinct_add [Countable V] (Q : G.ProperLaw)
    (A : Set V) (R : V) :
    Q.productionArrayLaw (LocallyExtinct G.mult A R \ Extinct G.mult R) +
        G.extinctionVector Q.rows R = G.localExtinctionProb Q.rows A R := by
  rw [← productionArrayLaw_extinct Q R, ← productionArrayLaw_locallyExtinct Q A R]
  have h := measure_sdiff_add_inter (μ := Q.productionArrayLaw) (LocallyExtinct G.mult A R)
    (measurableSet_extinct measurableChildren_mult R)
  rwa [Set.inter_eq_right.2 (extinct_subset_locallyExtinct A R)] at h

/-- **Local survival as an event**: `CountableSkeleton.HasLocalSurvival` at `o` holds exactly when,
from some rule, the rule `o` labels nodes at infinitely many depths with positive probability. Here
the probability is that of the production array of a proper law. -/
theorem hasLocalSurvival_iff [Countable V] (Q : G.ProperLaw) (o : V) :
    G.HasLocalSurvival Q.rows o ↔
      ∃ R, 0 < Q.productionArrayLaw (LocallyExtinct G.mult {o} R)ᶜ := by
  refine exists_congr fun R => ?_
  rw [prob_compl_eq_one_sub (measurableSet_locallyExtinct measurableChildren_mult _ R),
    tsub_pos_iff_lt, productionArrayLaw_locallyExtinct]

/-- **Strong local survival as an event**: `CountableSkeleton.HasStrongLocalSurvival` holds exactly
when, for every finite nonempty set `A` of rules and every rule `R`, the tree from `R` almost surely
either finishes or meets `A` at infinitely many depths. Here the probability is that of the
production array of a proper law. -/
theorem hasStrongLocalSurvival_iff [Countable V] (Q : G.ProperLaw) :
    G.HasStrongLocalSurvival Q.rows ↔
      ∀ A : Set V, A.Finite → A.Nonempty → ∀ R,
        Q.productionArrayLaw (LocallyExtinct G.mult A R \ Extinct G.mult R) = 0 := by
  refine forall_congr' fun A => imp_congr_right fun _ => imp_congr_right fun _ =>
    forall_congr' fun R => ?_
  rw [← productionArrayLaw_locallyExtinct_diff_extinct_add Q A R]
  constructor
  · intro h
    have hne : G.extinctionVector Q.rows R ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (extinctionVector_le_one Q R)
    exact (ENNReal.add_left_inj hne).1 (h.trans (zero_add _).symm)
  · intro h
    rw [h, zero_add]

/-- **A hub floor as an event**: `CountableSkeleton.HasHubFloor` holds exactly when some rule `o`
and some `c > 0` have, from every rule `R`, a node of rule `o` in the tree from `R` with probability
at least `c`. Here the probability is that of the production array of a proper law. -/
theorem hasHubFloor_iff [Countable V] (Q : G.ProperLaw) :
    G.HasHubFloor Q.rows ↔
      ∃ o : V, ∃ c : ℝ≥0∞, 0 < c ∧
        ∀ R, c ≤ Q.productionArrayLaw (AvoidsFrom G.mult {o} 0 R)ᶜ := by
  refine exists_congr fun o => exists_congr fun c => and_congr_right fun _ =>
    forall_congr' fun R => ?_
  have h1 : G.avoidanceVector Q.rows {o} R ≤ 1 := avoidanceVector_le_one Q.rows {o} R
  rw [prob_compl_eq_one_sub (measurableSet_avoidsFrom measurableChildren_mult _ _ R),
    productionArrayLaw_avoidsFrom_zero,
    ENNReal.le_sub_iff_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top h1) h1]

/-! ### Means and expected charges as expectations over the tree -/

/-- **The generation means are the powers of the mean matrix**: the expected number of nodes of rule
`S` at depth `n` of the tree from `R` is `(M_Q^n)(R, S)`, in `[0, ∞]`. Here the tree is that of a
proper law `Q`. -/
theorem lintegral_generationVector_mult [Countable V] (Q : G.ProperLaw) (n : ℕ) (R S : V) :
    ∫⁻ ω, (generationVector G.mult n R ω S : ℝ≥0∞) ∂Q.productionArrayLaw =
      (G.meanMatrix Q.rows ^ n) R S := by
  rw [ProperLaw.productionArrayLaw,
    lintegral_generationVector Q.productionMeasure measurableChildren_mult n R S,
    meanMatrix_offspringLaw_mult]

/-- **The expected charge is the expected total charge over the tree**: for every charge `γ`, the
expectation of the sum of `γ` over the nodes of the tree from `R`, generation by generation, is the
expected charge `Γ̄^γ_Q(R)`, finite or not; no finishing hypothesis. Here `Q` is a proper law. -/
theorem lintegral_tsum_sum_generation_charge [Countable V] (Q : G.ProperLaw)
    (γ : ∀ R, G.Production R → ℝ≥0) (R : V) :
    ∫⁻ ω, ∑' n, ∑ u ∈ generation G.mult n R ω, (γ (typeAt R u) (markAt R ω u) : ℝ≥0∞)
        ∂Q.productionArrayLaw =
      G.expectedCharge γ Q.rows R := by
  rw [ProperLaw.productionArrayLaw,
    lintegral_tsum_sum_generation Q.productionMeasure measurableChildren_mult
      (f := fun S x => (γ S x : ℝ≥0∞)) (fun _ => Measurable.of_discrete) R,
    meanMatrix_offspringLaw_mult, ProperLaw.lintegral_productionMeasure_charge, expectedCharge]

/-- **The discounted expected charge is the expected discounted total charge over the tree**: a node
at depth `n` counted with the factor `𝔰^{-(n+1)}`; no finishing hypothesis. Here `Q` is a proper
law. -/
theorem lintegral_tsum_inv_pow_mul_sum_generation_charge [Countable V] (Q : G.ProperLaw)
    (γ : ∀ R, G.Production R → ℝ≥0) (s : ℝ≥0∞) (R : V) :
    ∫⁻ ω, ∑' n, s⁻¹ ^ (n + 1) *
        ∑ u ∈ generation G.mult n R ω, (γ (typeAt R u) (markAt R ω u) : ℝ≥0∞)
        ∂Q.productionArrayLaw =
      G.discountedExpectedCharge γ Q.rows s R := by
  rw [ProperLaw.productionArrayLaw,
    lintegral_tsum_pow_mul_sum_generation Q.productionMeasure measurableChildren_mult
      (f := fun S x => (γ S x : ℝ≥0∞)) (fun _ => Measurable.of_discrete) s⁻¹ R,
    meanMatrix_offspringLaw_mult, ProperLaw.lintegral_productionMeasure_charge,
    discountedExpectedCharge]

/-- **The expected size is the expected number of nodes of the tree**, finite or not. Here the tree
is that of a proper law. -/
theorem lintegral_tsum_card_generation [Countable V] (Q : G.ProperLaw) (R : V) :
    ∫⁻ ω, ∑' n, ((generation G.mult n R ω).card : ℝ≥0∞) ∂Q.productionArrayLaw =
      G.expectedSize Q.rows R := by
  have h := lintegral_tsum_sum_generation Q.productionMeasure measurableChildren_mult
    (f := fun _ _ => (1 : ℝ≥0∞)) (fun _ => measurable_const) R
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, lintegral_const, measure_univ] at h
  rw [ProperLaw.productionArrayLaw, h, meanMatrix_offspringLaw_mult, expectedSize]
  rfl

/-! ### The finite-leaf mass as a probability on the killed region -/

open Classical in
/-- **The finite-leaf mass is the probability of finitely many core-rule references**: on the killed
region at `V₀`, the nodes of the tree from `R` whose production references a rule of `V₀` are
finitely many with probability `finiteLeafMass Q.rows V₀ R`. Here `Q` is a proper law. -/
theorem productionArrayLaw_toKilledRegion_finite [Countable V] (Q : G.ProperLaw) (V₀ : Set V)
    (R : V) :
    (Q.toKilledRegion V₀).productionArrayLaw {ω | {u : Address V |
        IsNode (G.killedRegion V₀).mult R ω u ∧
          ((G.mult (typeAt R u) (markAt R ω u)).filter (· ∈ V₀)).degree ≠ 0}.Finite} =
      G.finiteLeafMass Q.rows V₀ R := by
  rw [ProperLaw.productionArrayLaw, ← iSup_iInf_iterate_weightedGenFun_pow
    (Q.toKilledRegion V₀).productionMeasure measurableChildren_mult
    (a := fun T p => ((G.mult T p).filter (· ∈ V₀)).degree) (fun _ => Measurable.of_discrete) R,
    finiteLeafMass]
  refine iSup_congr fun t => iInf_congr fun n => ?_
  rw [weightedGenFun_mult, ProperLaw.toKilledRegion_rows]

/-- **Almost surely every production read has positive probability**: under the production array
of a proper law on a skeleton with countably many rules, no address carries, for any rule, a
production of probability zero. -/
theorem ProperLaw.ae_rows_ne_zero {W : Type*} {G : CountableSkeleton W}
    [Countable W] (Q : G.ProperLaw) :
    ∀ᵐ ω ∂Q.productionArrayLaw, ∀ u R, Q.rows R (ω u R) ≠ 0 := by
  have h := ae_forall_notMem Q.productionMeasure (N := fun R => {p | Q.rows R p = 0})
    (fun _ => MeasurableSet.of_discrete) fun R => by
      rw [ProperLaw.productionMeasure, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete,
        Set.disjoint_left]
      intro p hp hp0
      exact hp hp0
  filter_upwards [h] with ω h u R
  exact h u R

end CountableSkeleton

end PricedGrammars
