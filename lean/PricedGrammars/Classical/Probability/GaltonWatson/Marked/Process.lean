/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
public import PricedGrammars.Classical.InformationTheory.CountableKraft
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import PricedGrammars.Classical.MeasureTheory.SigmaMeasurable
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum

/-!
# The marked branching process on trees

A branching process with types `V` (any type), marks `P R` in a measurable space for every type
`R`, mark laws `μ R` (probability measures), and a children map `c R : P R → V →₀ ℕ`: a node of
type `R` draws a mark `x` with law `μ R` and has `c R x S` children of type `S`. The process is
built on the canonical sample space of marks at Ulam–Harris addresses: a sample `ω` gives a mark
`ω u R` of every type at every address `u` (a list of slots `(S, i)` read from the root), all
independent under `markArrayLaw μ`. The tree from a root of type `R₀` is read from the sample:
the node at `u` has the type `typeAt R₀ u` of its last slot and the mark `ω u (typeAt R₀ u)`.
One probability space serves every root type. The module establishes the tree's combinatorics
(generations, first-step and generation-`m` recursions, extinction and local extinction through
the subtrees), its measurability, and the independence structure of the sample along any
prefix-free set of addresses, of which the root split, the generation-`m` split and the split at
a node are instances.

## Main definitions

* `MarkedGaltonWatson.Address`, `MarkedGaltonWatson.Sample` — addresses and the sample space.
* `MarkedGaltonWatson.markArrayLaw` — the law of the sample: all entries independent, the type-`R`
  entry with law `μ R`.
* `MarkedGaltonWatson.typeAt`, `MarkedGaltonWatson.markAt`, `MarkedGaltonWatson.shift` — the type
  and the mark of the node at an address, and the subtree sample below an address.
* `MarkedGaltonWatson.slots` — the child slots `(S, i)`, `i < f S`, of an offspring vector.
* `MarkedGaltonWatson.IsNode`, `MarkedGaltonWatson.generation`,
  `MarkedGaltonWatson.generationVector` — the nodes, the generations and the generation vectors
  of the tree from a root of type `R₀`.
* `MarkedGaltonWatson.Extinct`, `MarkedGaltonWatson.LocallyExtinct`,
  `MarkedGaltonWatson.AvoidsFrom` — some generation is empty; from some generation on no node
  has its type in a set `A`; from generation `n` on no node has its type in `A`.
* `MarkedGaltonWatson.marksAt`, `MarkedGaltonWatson.filtration` — the σ-algebra of the marks at a
  set of addresses; the filtration by depth (time `n` knows the marks at depth `< n`).
* `MarkedGaltonWatson.IsPrefixFree`, `MarkedGaltonWatson.descendants`,
  `MarkedGaltonWatson.outside`, `MarkedGaltonWatson.marksOutside`,
  `MarkedGaltonWatson.subtreeSamples`, `MarkedGaltonWatson.prefixFreeSplit`,
  `MarkedGaltonWatson.generationSplit`, `MarkedGaltonWatson.rootSplit` — the split of a sample
  along a prefix-free set of addresses, at depth `m` and at the root.
* `MarkedGaltonWatson.MeasurableChildren` — the children counts are measurable in the mark.
* `MarkedGaltonWatson.tree`, `MarkedGaltonWatson.treeLaw` — the labelled tree (type and mark at
  every node, `none` elsewhere) and its law.

## Main results

No hypothesis on the type set or the children map unless stated; the laws `μ R` are probability
measures throughout.

* `MarkedGaltonWatson.isNode_append`, `MarkedGaltonWatson.mem_generation_add`,
  `MarkedGaltonWatson.prod_generation_add`, `MarkedGaltonWatson.prod_generation_succ`,
  `MarkedGaltonWatson.generationVector_add`, `MarkedGaltonWatson.generationVector_succ` — the
  tree below a node is the tree of the subtree sample there: generation `m + n` is generation `n`
  of the subtrees at generation `m`, and the first-step recursion through the root's slots.
* `MarkedGaltonWatson.mem_extinct_iff_finite`, `MarkedGaltonWatson.mem_locallyExtinct_iff_finite`
  — extinction is finiteness of the tree, local extinction at `A` is finiteness of the set of
  nodes of type in `A`; `MarkedGaltonWatson.mem_extinct_iff_shift`,
  `MarkedGaltonWatson.mem_locallyExtinct_iff_shift` (and `_slots`) — both hold iff they hold in the
  subtree at every node of generation `m`.
* `MarkedGaltonWatson.locallyExtinct_eq_iUnion_avoidsFrom`,
  `MarkedGaltonWatson.mem_avoidsFrom_iff_shift` — local extinction is avoidance from some
  generation on; avoidance from generation `m` is avoidance in every subtree at generation `m`.
* `MarkedGaltonWatson.prod_slots`, `MarkedGaltonWatson.sum_slots`,
  `MarkedGaltonWatson.prod_generation_succ_eq_prod_shift` — products and sums over the child
  slots are products of powers and sums of multiples of the children counts.
* `MarkedGaltonWatson.iSup_filtration` — the filtration by depth generates the σ-algebra of the
  sample.
* `MarkedGaltonWatson.measurableSet_isNode` (under `MeasurableChildren c`),
  `MarkedGaltonWatson.measurableSet_generation_eq`,
  `MarkedGaltonWatson.measurableSet_generationVector_eq`,
  `MarkedGaltonWatson.measurableSet_extinct`,
  `MarkedGaltonWatson.measurableSet_locallyExtinct`, `MarkedGaltonWatson.measurableSet_avoidsFrom`
  (under `MeasurableChildren c` and `Countable V`)
  — being a node at depth `n`, generation `n` and the generation vector are known at time `n`, in
  fibre form; extinction, local extinction and avoidance are events;
  `MarkedGaltonWatson.measurableSet_isNode_strictPrefixes` — being a node is decided by the marks
  at the strict prefixes of the address.
* `MarkedGaltonWatson.measurePreserving_prefixFreeSplit`,
  `MarkedGaltonWatson.lintegral_marksOutside_subtreeSamples`,
  `MarkedGaltonWatson.lintegral_marksOutside_subtreeSamples_eq`,
  `MarkedGaltonWatson.integral_marksOutside_subtreeSamples` — **the split along a prefix-free set
  `L`**: the marks outside the subtrees rooted in `L` and the subtree samples at `L` are
  independent, the latter independent copies of the sample; the integral identities hold for
  every measurable `F ≥ 0` of both (and every integrable real `F`).
* `MarkedGaltonWatson.indep_marksAt`, `MarkedGaltonWatson.indep_marksAt_outside_subtreeSamples`,
  `MarkedGaltonWatson.iIndepFun_subtreeSamples`, `MarkedGaltonWatson.measurePreserving_shift` —
  the same as independence of σ-algebras and of maps, the subtree sample at any address having
  the law of the sample.
* `MarkedGaltonWatson.measurePreserving_rootSplit`, `MarkedGaltonWatson.lintegral_rootSplit` —
  **the root split**: the root's marks and the subtree samples at the slots `(S, i)` are
  independent, the latter independent copies of the sample.
* `MarkedGaltonWatson.measurePreserving_generationSplit`,
  `MarkedGaltonWatson.indep_filtration_subtreeSamples`,
  `MarkedGaltonWatson.lintegral_mul_comp_generation_subtreeSamples`,
  `MarkedGaltonWatson.lintegral_mul_prod_generation_shift` (under `MeasurableChildren c` and
  `Countable V` for the last two) — **the generation-`m` split**: the marks at depth `< m` are
  independent of the subtree samples at depth `m`; over the random set of generation-`m` nodes,
  `𝔼[g · F(generation m, subtree samples)] = 𝔼[g · 𝔼'[F(generation m, independent copies)]]` for
  `g` known at time `m`, and the product form `𝔼[g · ∏_{u ∈ gen m} f u (shift u ω)] =
  𝔼[g · ∏_{u ∈ gen m} 𝔼[f u]]`; `MarkedGaltonWatson.lintegral_mul_prod_slots` is its root form.
* `MarkedGaltonWatson.indep_marksAt_outside_shift` — the split at a fixed node.
* `MarkedGaltonWatson.tree_cons`, `MarkedGaltonWatson.tree_append`,
  `MarkedGaltonWatson.measurable_tree` (under `MeasurableChildren c`) — the first-step recursion of
  the labelled tree, its form below a node, and its measurability.
* `MarkedGaltonWatson.sum_slots_eq_tsum`, `MarkedGaltonWatson.prod_slots_eq_prod_support`,
  `MarkedGaltonWatson.sum_slots_eq_sum_support`,
  `MarkedGaltonWatson.typeAt_eq_getLast`, `MarkedGaltonWatson.typeAt_take_succ`,
  `MarkedGaltonWatson.isNode_iff_of_forall_isNode` — sums and products over the child slots, the
  type of a node read from its last slot and of an ancestor from the address, and two children
  maps that agree on the tree of one have the same nodes.
* `MarkedGaltonWatson.measurable_prod_generation`, `MarkedGaltonWatson.measurable_sum_generation`,
  `MarkedGaltonWatson.measurable_sum_range_sum_generation`,
  `MarkedGaltonWatson.measurable_sum_generation_div`,
  `MarkedGaltonWatson.measurableSet_forall_mem_generation`,
  `MarkedGaltonWatson.measurableSet_forall_generation_Ico` (under `MeasurableChildren c` and
  `Countable V`) — products, sums and properties over the generations are measurable, the ones
  over generations `< m` known at time `m`; `MarkedGaltonWatson.avoidsFrom_mono`,
  `MarkedGaltonWatson.sum_range_sum_generation`,
  `MarkedGaltonWatson.finite_setOf_isNode_ne_zero_iff` — avoidance from generation `n` grows with
  `n`, and a count over the nodes is finite iff its partial sums over the generations are bounded;
  `MarkedGaltonWatson.lintegral_sum_slots` — the root split in sum form over the root's child
  slots; `MarkedGaltonWatson.toReal_measure_avoids_mem_Icc` — the avoidance probability lies in
  `[0, 1]`.
* `MarkedGaltonWatson.generationVector_eq_zero_iff` — a generation is empty exactly when its
  generation vector is zero.

## Modeling decisions

* Marks are elements of arbitrary measurable spaces `P R`, so a mark may carry more than the
  offspring vector (a label, a chosen child); the children counts are read through `c`. Every
  node draws a finite number of children (`V →₀ ℕ`); the mark laws are arbitrary probability
  measures, with no moment hypothesis.
* The sample holds a mark of every type at every address; at an address only the mark of the
  node's own type is read, so one law serves every root type and the type at an address is a
  function of the address alone (`typeAt`). Types, marks and subtree samples at addresses that
  are not nodes are read but carry no meaning; statements about the tree read them under
  `IsNode`.
* Addresses are lists of slots `(S, i)` head first; the subtree sample below `u` is
  `fun v => ω (u ++ v)`.
* No σ-algebra is put on `V →₀ ℕ` or on finite sets of addresses: random generations and
  generation vectors are measurable in fibre form, `{ω | generation c n R₀ ω = t}`, which with
  countably many types is all that integration over them needs.
* The labelled tree takes values in `Option (Σ R, P R)` with the σ-algebra adjoining the point
  `none` (`MarkedGaltonWatson.instMeasurableSpaceOption`, a scoped instance: Mathlib has no
  σ-algebra on `Option`).
* The filtration is generated by the marks at depth `< n`, which is larger than the natural
  filtration of the generation vectors.
* A *mark* is the random datum drawn at a node (Neveu's marked trees); it has nothing to do with
  a node singled out in a tree, which this module does not use.
* `MarkedGaltonWatson.rootSplit` is the bijection `ω ↦ (ω [], fun s => shift [s] ω)` written
  directly; its measure preservation is derived from the split along the addresses of length
  one.

## Scope

* No generating-function identity, no Markov property as a conditional expectation, no zero-one
  law and no limit theorem is proved here; the splits are the independence statements they rest
  on.
* The splits are along deterministic prefix-free sets; the generation-`m` split over the random
  set of generation-`m` nodes is stated through the deterministic split at depth `m`. Splits
  along random stopping lines are not stated.
* Fibre measurability of generations, generation vectors, extinction and local extinction
  assumes countably many types; the splits themselves hold for every type set.
* The generation vectors of `MultitypeGaltonWatson.generationVector` (finitely many types) are not
  identified in law, in this module, with the ones here.

## References

* J. Neveu, *Arbres et processus de Galton–Watson*, Ann. Inst. H. Poincaré Probab. Statist. 22
  (1986).
* P. Jagers, *General branching processes as Markov fields*, Stochastic Process. Appl. 32 (1989).
* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963.

## Tags

branching process, Galton–Watson tree, Ulam–Harris tree, marked tree, branching property,
multitype, countably many types
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace MarkedGaltonWatson

universe u v

variable {V : Type u} {P : V → Type v}

/-- An **address** in the Ulam–Harris tree over the types `V`: the list of slots `(S, i)` (the
`i`-th child of type `S`) read from the root, head first. -/
abbrev Address (V : Type u) := List (V × ℕ)

/-- The **sample space** of the marked branching process: a mark of every type at every address;
at an address only the mark of the node's own type is read. -/
abbrev Sample (P : V → Type v) := Address V → ∀ R, P R

/-- The **type of the node at an address**, in the tree from a root of type `R₀`: the type of the
last slot of the address, and `R₀` at the root. -/
def typeAt (R₀ : V) : Address V → V
  | [] => R₀
  | (S, _) :: u => typeAt S u

/-- The **subtree sample** below the address `u`: the sample read from `u` on. -/
def shift (u : Address V) (ω : Sample P) : Sample P := fun v => ω (u ++ v)

/-- The **mark of the node at `u`**, in the tree from a root of type `R₀`. -/
def markAt (R₀ : V) (ω : Sample P) (u : Address V) : P (typeAt R₀ u) := ω u (typeAt R₀ u)

theorem finite_setOf_slot (f : V →₀ ℕ) : {s : V × ℕ | s.2 < f s.1}.Finite := by
  refine ((f.support.finite_toSet).prod (Set.finite_Iio (f.support.sup f))).subset ?_
  rintro ⟨S, i⟩ (h : i < f S)
  have hS : S ∈ f.support := Finsupp.mem_support_iff.2 (by omega)
  exact ⟨hS, lt_of_lt_of_le h (Finset.le_sup (f := f) hS)⟩

/-- The **child slots** `(S, i)`, `i < f S`, of an offspring vector `f : V →₀ ℕ`. -/
def slots (f : V →₀ ℕ) : Finset (V × ℕ) := (finite_setOf_slot f).toFinset

@[simp] theorem mem_slots {f : V →₀ ℕ} {s : V × ℕ} : s ∈ slots f ↔ s.2 < f s.1 := by
  simp [slots]

/-- A product over the child slots of an offspring vector is a product of powers. -/
@[to_additive /-- A sum over the child slots of an offspring vector is a sum of multiples. -/]
theorem prod_slots {M : Type*} [CommMonoid M] (f : V →₀ ℕ) (g : V → M) :
    ∏ x ∈ slots f, g x.1 = f.prod fun S k => g S ^ k := by
  rw [Finsupp.prod, show (∏ S ∈ f.support, g S ^ f S) = ∏ S ∈ f.support, ∏ _i ∈ range (f S), g S
    from Finset.prod_congr rfl fun S _ => by rw [prod_const, card_range], Finset.prod_sigma']
  refine Finset.prod_nbij' (fun x => ⟨x.1, x.2⟩) (fun y => (y.1, y.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx' := mem_slots.1 hx
    simp only [Finset.mem_sigma, Finsupp.mem_support_iff, Finset.mem_range]
    exact ⟨by omega, hx'⟩
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    exact mem_slots.2 hy.2
  · intro x _
    rfl
  · intro y _
    rfl
  · intro x _
    rfl

@[simp] theorem typeAt_nil (R₀ : V) : typeAt R₀ [] = R₀ := rfl

@[simp] theorem typeAt_cons (R₀ S : V) (i : ℕ) (u : Address V) :
    typeAt R₀ ((S, i) :: u) = typeAt S u := rfl

theorem typeAt_append (R₀ : V) (u v : Address V) :
    typeAt R₀ (u ++ v) = typeAt (typeAt R₀ u) v := by
  induction u generalizing R₀ with
  | nil => rfl
  | cons s u ih => exact ih s.1

@[simp] theorem shift_apply (u : Address V) (ω : Sample P) (v : Address V) :
    shift u ω v = ω (u ++ v) := rfl

@[simp] theorem shift_nil (ω : Sample P) : shift [] ω = ω := rfl

@[simp] theorem shift_shift (u v : Address V) (ω : Sample P) :
    shift v (shift u ω) = shift (u ++ v) ω := by
  funext w
  simp [List.append_assoc]

variable (c : ∀ R, P R → V →₀ ℕ)

/-- `u` is a **node** of the tree from a root of type `R₀`: every slot `(S, i)` of `u` is a child
slot of the offspring vector `c` of the mark at the node before it. -/
def IsNode : V → Sample P → Address V → Prop
  | _, _, [] => True
  | R₀, ω, (S, i) :: u => i < c R₀ (ω [] R₀) S ∧ IsNode S (shift [(S, i)] ω) u

variable {c}

@[simp] theorem isNode_nil (R₀ : V) (ω : Sample P) : IsNode c R₀ ω [] := trivial

@[simp] theorem isNode_cons (R₀ S : V) (i : ℕ) (ω : Sample P) (u : Address V) :
    IsNode c R₀ ω ((S, i) :: u) ↔ i < c R₀ (ω [] R₀) S ∧ IsNode c S (shift [(S, i)] ω) u :=
  Iff.rfl

/-- A path splits at any address: `u ++ v` is a node iff `u` is a node and `v` is a node of the
subtree at `u`. -/
theorem isNode_append (R₀ : V) (ω : Sample P) (u v : Address V) :
    IsNode c R₀ ω (u ++ v) ↔ IsNode c R₀ ω u ∧ IsNode c (typeAt R₀ u) (shift u ω) v := by
  induction u generalizing R₀ ω with
  | nil => simp
  | cons s u ih =>
    obtain ⟨S, i⟩ := s
    rw [List.cons_append, isNode_cons, ih, isNode_cons, typeAt_cons, shift_shift]
    exact and_assoc.symm

theorem isNode_of_isNode_append {R₀ : V} {ω : Sample P} {u v : Address V}
    (h : IsNode c R₀ ω (u ++ v)) : IsNode c R₀ ω u :=
  ((isNode_append R₀ ω u v).1 h).1

theorem finite_setOf_isNode_length (n : ℕ) (R₀ : V) (ω : Sample P) :
    {u : Address V | u.length = n ∧ IsNode c R₀ ω u}.Finite := by
  induction n generalizing R₀ ω with
  | zero =>
    refine (Set.finite_singleton []).subset ?_
    rintro u ⟨hu, -⟩
    exact List.length_eq_zero_iff.1 hu
  | succ n ih =>
    refine ((slots (c R₀ (ω [] R₀))).finite_toSet.biUnion fun s _ =>
      (ih s.1 (shift [s] ω)).image (s :: ·)).subset ?_
    rintro (_ | ⟨⟨S, i⟩, u⟩) ⟨hu, hn⟩
    · simp at hu
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hu
      rw [isNode_cons] at hn
      exact Set.mem_biUnion (x := (S, i)) (by simpa using hn.1) ⟨u, ⟨hu, hn.2⟩, rfl⟩

variable (c)

/-- **Generation `n`** of the tree from a root of type `R₀`: its nodes at depth `n`. -/
def generation (n : ℕ) (R₀ : V) (ω : Sample P) : Finset (Address V) :=
  (finite_setOf_isNode_length (c := c) n R₀ ω).toFinset

/-- The **generation vector**: `generationVector c n R₀ ω S` is the number of type-`S` nodes of
generation `n` of the tree from a root of type `R₀`. -/
def generationVector (n : ℕ) (R₀ : V) (ω : Sample P) : V →₀ ℕ :=
  ∑ u ∈ generation c n R₀ ω, Finsupp.single (typeAt R₀ u) 1

/-- **Extinction**: some generation of the tree from `R₀` is empty. -/
def Extinct (R₀ : V) : Set (Sample P) := {ω | ∃ n, generation c n R₀ ω = ∅}

/-- **Local extinction** at a set `A` of types: from some generation on, no node of the tree
from `R₀` has its type in `A`. -/
def LocallyExtinct (A : Set V) (R₀ : V) : Set (Sample P) :=
  {ω | ∃ n, ∀ m, n ≤ m → ∀ u ∈ generation c m R₀ ω, typeAt R₀ u ∉ A}

variable {c}

@[simp] theorem mem_generation {n : ℕ} {R₀ : V} {ω : Sample P} {u : Address V} :
    u ∈ generation c n R₀ ω ↔ u.length = n ∧ IsNode c R₀ ω u := by
  simp [generation]

theorem length_of_mem_generation {n : ℕ} {R₀ : V} {ω : Sample P} {u : Address V}
    (h : u ∈ generation c n R₀ ω) : u.length = n :=
  (mem_generation.1 h).1

@[simp] theorem generation_zero (R₀ : V) (ω : Sample P) : generation c 0 R₀ ω = {[]} := by
  ext u
  simp only [mem_generation, List.length_eq_zero_iff, Finset.mem_singleton]
  exact ⟨fun h => h.1, fun h => ⟨h, h ▸ trivial⟩⟩

/-- A node of generation `m + n` is a node `u` of generation `m` followed by a node of
generation `n` of the subtree at `u`. -/
theorem mem_generation_add {m n : ℕ} {R₀ : V} {ω : Sample P} {w : Address V} :
    w ∈ generation c (m + n) R₀ ω ↔ ∃ u ∈ generation c m R₀ ω,
      ∃ v ∈ generation c n (typeAt R₀ u) (shift u ω), w = u ++ v := by
  simp only [mem_generation]
  constructor
  · rintro ⟨hw, hn⟩
    refine ⟨w.take m, ⟨by simp [hw], ?_⟩, w.drop m, ⟨by simp [hw], ?_⟩,
      (List.take_append_drop _ _).symm⟩
    · exact isNode_of_isNode_append (v := w.drop m) (by rwa [List.take_append_drop])
    · rw [← List.take_append_drop m w, isNode_append] at hn
      exact hn.2
  · rintro ⟨u, ⟨hu, hun⟩, v, ⟨hv, hvn⟩, rfl⟩
    exact ⟨by simp [hu, hv], (isNode_append _ _ _ _).2 ⟨hun, hvn⟩⟩

/-- **Products over generation `m + n`**: a product over generation `m + n` of the tree from `R₀` is
the product, over the nodes `u` of generation `m`, of the products over generation `n` of the
subtree at `u`. -/
@[to_additive /-- **Sums over generation `m + n`**: a sum over generation `m + n` of the tree from
`R₀` is the sum, over the nodes `u` of generation `m`, of the sums over generation `n` of the
subtree at `u`. -/]
theorem prod_generation_add {M : Type*} [CommMonoid M] (m n : ℕ) (R₀ : V) (ω : Sample P)
    (F : Address V → M) :
    ∏ w ∈ generation c (m + n) R₀ ω, F w =
      ∏ u ∈ generation c m R₀ ω, ∏ v ∈ generation c n (typeAt R₀ u) (shift u ω), F (u ++ v) := by
  rw [Finset.prod_sigma' (generation c m R₀ ω) (fun u => generation c n (typeAt R₀ u) (shift u ω))
    fun u v => F (u ++ v)]
  refine Finset.prod_nbij' (fun w => ⟨w.take m, w.drop m⟩) (fun x => x.1 ++ x.2) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_generation_add.1 hw
    have hl := length_of_mem_generation hu
    simp only [Finset.mem_sigma]
    rw [List.take_left' hl, List.drop_left' hl]
    exact ⟨hu, hv⟩
  · intro x hx
    rw [Finset.mem_sigma] at hx
    exact mem_generation_add.2 ⟨x.1, hx.1, x.2, hx.2, rfl⟩
  · intro w _
    simp
  · intro x hx
    rw [Finset.mem_sigma] at hx
    have hl := length_of_mem_generation hx.1
    rw [List.take_left' hl, List.drop_left' hl]
  · intro w _
    simp

/-- Generation `1` is the set of the root's child slots. -/
theorem mem_generation_one {R₀ : V} {ω : Sample P} {u : Address V} :
    u ∈ generation c 1 R₀ ω ↔ ∃ s ∈ slots (c R₀ (ω [] R₀)), u = [s] := by
  rw [mem_generation]
  constructor
  · rintro ⟨hu, hn⟩
    obtain ⟨⟨S, i⟩, rfl⟩ := List.length_eq_one_iff.1 hu
    exact ⟨(S, i), by simpa using hn.1, rfl⟩
  · rintro ⟨⟨S, i⟩, hs, rfl⟩
    exact ⟨rfl, by simpa using hs⟩

/-- A product over generation `1` is a product over the root's child slots. -/
@[to_additive sum_generation_one
  /-- A sum over generation `1` is a sum over the root's child slots. -/]
theorem prod_generation_one {M : Type*} [CommMonoid M] (R₀ : V) (ω : Sample P)
    (F : Address V → M) :
    ∏ u ∈ generation c 1 R₀ ω, F u = ∏ s ∈ slots (c R₀ (ω [] R₀)), F [s] := by
  refine (Finset.prod_nbij' (fun s => [s]) (fun u => u.headD (R₀, 0)) ?_ ?_ ?_ ?_ ?_).symm
  · intro s hs
    exact mem_generation_one.2 ⟨s, hs, rfl⟩
  · intro u hu
    obtain ⟨s, hs, rfl⟩ := mem_generation_one.1 hu
    exact hs
  · intro s _
    rfl
  · intro u hu
    obtain ⟨s, hs, rfl⟩ := mem_generation_one.1 hu
    rfl
  · intro s _
    rfl

/-- **The first-step recursion of the generations**: a product over generation `n + 1` of the
tree from `R₀` is a product over the root's child slots `s` of the products over generation `n`
of the subtree at `s`. -/
@[to_additive /-- **The first-step recursion of the generations** in sum form. -/]
theorem prod_generation_succ {M : Type*} [CommMonoid M] (n : ℕ) (R₀ : V) (ω : Sample P)
    (F : Address V → M) :
    ∏ w ∈ generation c (n + 1) R₀ ω, F w =
      ∏ s ∈ slots (c R₀ (ω [] R₀)), ∏ v ∈ generation c n s.1 (shift [s] ω), F (s :: v) := by
  rw [Nat.add_comm, prod_generation_add, prod_generation_one]
  rfl

/-- Generation `n + 1` read through generation `n`: the product over generation `n + 1` of
`s` of the types is the product over generation `n` of the products of powers of `s` over the
children of each node. -/
theorem prod_generation_succ_eq_prod_shift {M : Type*} [CommMonoid M] (s : V → M) (n : ℕ)
    (R₀ : V) (ω : Sample P) :
    ∏ w ∈ generation c (n + 1) R₀ ω, s (typeAt R₀ w) =
      ∏ u ∈ generation c n R₀ ω, (c (typeAt R₀ u) (shift u ω [] (typeAt R₀ u))).prod
        fun S k => s S ^ k := by
  rw [prod_generation_add]
  refine Finset.prod_congr rfl fun u _ => ?_
  simp only [typeAt_append]
  rw [prod_generation_one, ← prod_slots]
  rfl

/-- **The generation vector at generation `m + n`** is the sum over the nodes `u` of generation
`m` of the generation vectors at generation `n` of the subtrees at `u`. -/
theorem generationVector_add (m n : ℕ) (R₀ : V) (ω : Sample P) :
    generationVector c (m + n) R₀ ω =
      ∑ u ∈ generation c m R₀ ω, generationVector c n (typeAt R₀ u) (shift u ω) := by
  simp only [generationVector, sum_generation_add, typeAt_append]

/-- **The first-step recursion of the generation vector**. -/
theorem generationVector_succ (n : ℕ) (R₀ : V) (ω : Sample P) :
    generationVector c (n + 1) R₀ ω =
      ∑ s ∈ slots (c R₀ (ω [] R₀)), generationVector c n s.1 (shift [s] ω) := by
  rw [Nat.add_comm, generationVector_add, sum_generation_one]
  rfl

@[simp] theorem generationVector_zero (R₀ : V) (ω : Sample P) :
    generationVector c 0 R₀ ω = Finsupp.single R₀ 1 := by
  simp [generationVector]

/-- An empty generation stays empty. -/
theorem generation_eq_empty_of_le {m n : ℕ} (hmn : m ≤ n) {R₀ : V} {ω : Sample P}
    (h : generation c m R₀ ω = ∅) : generation c n R₀ ω = ∅ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
  obtain ⟨u, hu, -⟩ := mem_generation_add.1 hw
  simp [h] at hu

theorem take_mem_generation {n : ℕ} {R₀ : V} {ω : Sample P} {u : Address V}
    (hu : IsNode c R₀ ω u) (hn : n ≤ u.length) : u.take n ∈ generation c n R₀ ω := by
  refine mem_generation.2 ⟨by simp [hn], ?_⟩
  exact isNode_of_isNode_append (v := u.drop n) (by rwa [List.take_append_drop])

/-- When generation `N` of the tree is empty, every node of the tree lies in a generation below `N`.
-/
theorem setOf_isNode_subset_iUnion_generation {N : ℕ} {R₀ : V} {ω : Sample P}
    (h : generation c N R₀ ω = ∅) :
    {u : Address V | IsNode c R₀ ω u} ⊆ ⋃ k ∈ Finset.range N, (generation c k R₀ ω : Set _) := by
  intro u hu
  by_cases hl : u.length < N
  · exact Set.mem_biUnion (Finset.mem_range.2 hl) (mem_generation.2 ⟨rfl, hu⟩)
  · have := take_mem_generation (c := c) hu (not_lt.1 hl)
    simp [h] at this

/-- **Extinction is finiteness of the tree**: some generation is empty iff the tree has finitely
many nodes. -/
theorem mem_extinct_iff_finite {R₀ : V} {ω : Sample P} :
    ω ∈ Extinct c R₀ ↔ {u : Address V | IsNode c R₀ ω u}.Finite := by
  constructor
  · rintro ⟨N, hN⟩
    exact ((Finset.range N).finite_toSet.biUnion fun k _ =>
      (generation c k R₀ ω).finite_toSet).subset (setOf_isNode_subset_iUnion_generation hN)
  · intro hfin
    refine ⟨hfin.toFinset.sup List.length + 1, Finset.eq_empty_of_forall_notMem fun u hu => ?_⟩
    obtain ⟨hl, hn⟩ := mem_generation.1 hu
    have := Finset.le_sup (f := List.length) (hfin.mem_toFinset.2 hn)
    omega

theorem exists_generation_eq_empty_of_forall {m : ℕ} {R₀ : V} {ω : Sample P}
    (h : ∀ u ∈ generation c m R₀ ω, ∃ N, generation c N (typeAt R₀ u) (shift u ω) = ∅) :
    ∃ N, ∀ u ∈ generation c m R₀ ω, generation c N (typeAt R₀ u) (shift u ω) = ∅ := by
  choose! N hN using h
  exact ⟨(generation c m R₀ ω).sup N, fun u hu =>
    generation_eq_empty_of_le (Finset.le_sup hu) (hN u hu)⟩

/-- **Extinction through the subtrees at generation `m`**: the tree from `R₀` is extinct iff
the subtree at every node of generation `m` is extinct. -/
theorem mem_extinct_iff_shift (m : ℕ) {R₀ : V} {ω : Sample P} :
    ω ∈ Extinct c R₀ ↔ ∀ u ∈ generation c m R₀ ω, shift u ω ∈ Extinct c (typeAt R₀ u) := by
  constructor
  · rintro ⟨N, hN⟩ u hu
    refine ⟨N, Finset.eq_empty_of_forall_notMem fun v hv => ?_⟩
    have hw := mem_generation_add.2 ⟨u, hu, v, hv, rfl⟩
    rw [generation_eq_empty_of_le (Nat.le_add_left N m) hN] at hw
    simp at hw
  · intro h
    obtain ⟨N, hN⟩ := exists_generation_eq_empty_of_forall h
    refine ⟨m + N, Finset.eq_empty_of_forall_notMem fun w hw => ?_⟩
    obtain ⟨u, hu, v, hv, -⟩ := mem_generation_add.1 hw
    simp [hN u hu] at hv

/-- **The first-step recursion of extinction**: the tree from `R₀` is extinct iff the subtree at
every child slot of the root is extinct. -/
theorem mem_extinct_iff_slots {R₀ : V} {ω : Sample P} :
    ω ∈ Extinct c R₀ ↔ ∀ s ∈ slots (c R₀ (ω [] R₀)), shift [s] ω ∈ Extinct c s.1 := by
  rw [mem_extinct_iff_shift 1]
  constructor
  · intro h s hs
    exact h [s] (mem_generation_one.2 ⟨s, hs, rfl⟩)
  · intro h u hu
    obtain ⟨s, hs, rfl⟩ := mem_generation_one.1 hu
    exact h s hs

/-- **Local extinction is finiteness**: types of `A` occur at finitely many generations iff
finitely many nodes have their type in `A`. -/
theorem mem_locallyExtinct_iff_finite {A : Set V} {R₀ : V} {ω : Sample P} :
    ω ∈ LocallyExtinct c A R₀ ↔
      {u : Address V | IsNode c R₀ ω u ∧ typeAt R₀ u ∈ A}.Finite := by
  constructor
  · rintro ⟨N, hN⟩
    refine ((Finset.range N).finite_toSet.biUnion fun k _ =>
      (generation c k R₀ ω).finite_toSet).subset fun u hu => ?_
    by_cases hl : u.length < N
    · exact Set.mem_biUnion (Finset.mem_range.2 hl) (mem_generation.2 ⟨rfl, hu.1⟩)
    · exact absurd hu.2 (hN u.length (not_lt.1 hl) u (mem_generation.2 ⟨rfl, hu.1⟩))
  · intro hfin
    refine ⟨hfin.toFinset.sup List.length + 1, fun k hk u hu hA => ?_⟩
    obtain ⟨hl, hn⟩ := mem_generation.1 hu
    have := Finset.le_sup (f := List.length) (hfin.mem_toFinset.2 ⟨hn, hA⟩)
    omega

/-- **Local extinction through the subtrees at generation `m`**: types of `A` occur at finitely
many generations of the tree from `R₀` iff they do in the subtree at every node of generation
`m`. -/
theorem mem_locallyExtinct_iff_shift (m : ℕ) {A : Set V} {R₀ : V} {ω : Sample P} :
    ω ∈ LocallyExtinct c A R₀ ↔
      ∀ u ∈ generation c m R₀ ω, shift u ω ∈ LocallyExtinct c A (typeAt R₀ u) := by
  constructor
  · rintro ⟨N, hN⟩ u hu
    refine ⟨N, fun k hk v hv => ?_⟩
    have hw := mem_generation_add.2 ⟨u, hu, v, hv, rfl⟩
    rw [← typeAt_append]
    exact hN (m + k) (by omega) _ hw
  · intro h
    choose! N hN using h
    refine ⟨m + (generation c m R₀ ω).sup N, fun k hk w hw => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right _ _) hk)
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_generation_add.1 hw
    rw [typeAt_append]
    exact hN u hu j (le_trans (Finset.le_sup hu) (by omega)) v hv

/-- **The first-step recursion of local extinction**. -/
theorem mem_locallyExtinct_iff_slots {A : Set V} {R₀ : V} {ω : Sample P} :
    ω ∈ LocallyExtinct c A R₀ ↔
      ∀ s ∈ slots (c R₀ (ω [] R₀)), shift [s] ω ∈ LocallyExtinct c A s.1 := by
  rw [mem_locallyExtinct_iff_shift 1]
  constructor
  · intro h s hs
    exact h [s] (mem_generation_one.2 ⟨s, hs, rfl⟩)
  · intro h u hu
    obtain ⟨s, hs, rfl⟩ := mem_generation_one.1 hu
    exact h s hs

theorem extinct_subset_locallyExtinct (A : Set V) (R₀ : V) :
    Extinct c R₀ ⊆ (LocallyExtinct c A R₀ : Set (Sample P)) := fun _ ⟨N, hN⟩ =>
  ⟨N, fun _ hk u hu => by simp [generation_eq_empty_of_le hk hN] at hu⟩

variable (c) in
/-- **Avoidance from generation `n`** of a set `A` of types: no node of generation `≥ n` of the
tree from `R₀` has its type in `A` (at `n = 0`, no node at all). -/
def AvoidsFrom (A : Set V) (n : ℕ) (R₀ : V) : Set (Sample P) :=
  {ω | ∀ m, n ≤ m → ∀ u ∈ generation c m R₀ ω, typeAt R₀ u ∉ A}

/-- Local extinction is avoidance from some generation on. -/
theorem locallyExtinct_eq_iUnion_avoidsFrom (A : Set V) (R₀ : V) :
    (LocallyExtinct c A R₀ : Set (Sample P)) = ⋃ n, AvoidsFrom c A n R₀ := by
  ext ω
  simp [LocallyExtinct, AvoidsFrom]

/-- **Avoidance from generation `m`** holds iff the subtree at every node of generation `m`
avoids `A` altogether. -/
theorem mem_avoidsFrom_iff_shift {A : Set V} {m : ℕ} {R₀ : V} {ω : Sample P} :
    ω ∈ AvoidsFrom c A m R₀ ↔
      ∀ u ∈ generation c m R₀ ω, shift u ω ∈ AvoidsFrom c A 0 (typeAt R₀ u) := by
  constructor
  · intro h u hu j _ v hv
    rw [← typeAt_append]
    exact h (m + j) (Nat.le_add_right m j) _ (mem_generation_add.2 ⟨u, hu, v, hv, rfl⟩)
  · intro h k hk w hw
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_generation_add.1 hw
    rw [typeAt_append]
    exact h u hu j (Nat.zero_le j) v hv

/-! ### The law of the sample and the σ-algebras of marks -/

section Law

variable [∀ R, MeasurableSpace (P R)]

/-- The **law of the sample**: all entries independent, the type-`R` entry at every address with
law `μ R`. -/
def markArrayLaw (μ : ∀ R, Measure (P R)) : Measure (Sample P) :=
  Measure.infinitePi fun _ : Address V => Measure.infinitePi μ

/-- The σ-algebra of the **marks at the addresses of `S`**. -/
@[instance_reducible] def marksAt (S : Set (Address V)) : MeasurableSpace (Sample P) :=
  ⨆ u ∈ S, MeasurableSpace.comap (fun ω : Sample P => ω u) inferInstance

theorem marksAt_le (S : Set (Address V)) : marksAt (P := P) S ≤ MeasurableSpace.pi :=
  iSup₂_le fun u _ => (measurable_pi_apply u).comap_le

theorem marksAt_mono {S T : Set (Address V)} (h : S ⊆ T) : marksAt (P := P) S ≤ marksAt T :=
  biSup_mono fun _ hu => h hu

theorem measurable_apply_marksAt {S : Set (Address V)} {u : Address V} (hu : u ∈ S) :
    Measurable[marksAt S] fun ω : Sample P => ω u :=
  measurable_iff_comap_le.2 (le_iSup₂ (f := fun u (_ : u ∈ S) =>
    MeasurableSpace.comap (fun ω : Sample P => ω u) inferInstance) u hu)

theorem marksAt_univ : marksAt (P := P) Set.univ = MeasurableSpace.pi := by
  refine le_antisymm (marksAt_le _) ?_
  exact iSup_le fun u => (measurable_apply_marksAt (Set.mem_univ u)).comap_le

/-- The **filtration by depth**: time `n` knows the marks at the addresses of length `< n`. -/
def filtration : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (Sample P)) where
  seq n := marksAt {u | u.length < n}
  mono' _ _ h := marksAt_mono fun _ hu => lt_of_lt_of_le hu h
  le' _ := marksAt_le _

theorem filtration_apply (n : ℕ) : filtration (P := P) n = marksAt {u | u.length < n} := rfl

/-- The filtration by depth generates the σ-algebra of the sample. -/
theorem iSup_filtration : ⨆ n, filtration (P := P) n = MeasurableSpace.pi := by
  refine le_antisymm (iSup_le fun n => filtration.le n) (le_trans (marksAt_univ (P := P)).ge ?_)
  exact iSup₂_le fun u _ => le_trans
    ((measurable_apply_marksAt (S := {w : Address V | w.length < u.length + 1})
      (Nat.lt_succ_self _)).comap_le) (le_iSup (fun n => filtration (P := P) n) (u.length + 1))

theorem measurable_shift (u : Address V) : Measurable (shift (P := P) u) :=
  measurable_pi_lambda _ fun v => measurable_pi_apply (u ++ v)

variable (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

/-- The law of the sample is a probability measure. -/
instance isProbabilityMeasure_markArrayLaw : IsProbabilityMeasure (markArrayLaw μ) := by
  unfold markArrayLaw; infer_instance

/-- The marks at distinct addresses are independent. -/
theorem iIndep_comap_apply :
    iIndep (fun u : Address V => MeasurableSpace.comap (fun ω : Sample P => ω u) inferInstance)
      (markArrayLaw μ) :=
  (iIndepFun_iff_iIndep _ _ _).1 (iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id)

/-- **The marks at disjoint sets of addresses are independent.** -/
theorem indep_marksAt {S T : Set (Address V)} (h : Disjoint S T) :
    Indep (marksAt S) (marksAt T) (markArrayLaw μ) :=
  indep_iSup_of_disjoint (fun u => (measurable_pi_apply u).comap_le) (iIndep_comap_apply μ) h

/-- **The subtree sample at any address has the law of the sample.** -/
theorem measurePreserving_shift (u : Address V) :
    MeasurePreserving (shift u) (markArrayLaw μ) (markArrayLaw μ) :=
  ⟨measurable_shift u, Measure.map_infinitePi_infinitePi_of_inj (f := fun v => u ++ v)
    fun _ _ h => List.append_cancel_left h⟩

end Law

/-! ### The split along a prefix-free set of addresses -/

/-- A set `L` of addresses is **prefix-free** (a line): no address of `L` is a strict prefix of
another. It is `InformationTheory.IsPrefixFree` on the words `Address V = List (V × ℕ)`. -/
def IsPrefixFree (L : Set (Address V)) : Prop :=
  InformationTheory.IsPrefixFree L

/-- The **descendants** of a set `L` of addresses: the addresses with a prefix in `L`
(`L` included). -/
def descendants (L : Set (Address V)) : Set (Address V) := {w | ∃ u ∈ L, u <+: w}

/-- The addresses **outside** the subtrees rooted in `L`: those with no prefix in `L`. -/
def outside (L : Set (Address V)) : Set (Address V) := (descendants L)ᶜ

theorem mem_outside {L : Set (Address V)} {w : Address V} :
    w ∈ outside L ↔ ∀ u ∈ L, ¬ u <+: w := by
  simp [outside, descendants]

theorem IsPrefixFree.eq_of_prefix {L : Set (Address V)} (hL : IsPrefixFree L) {u u' w : Address V}
    (hu : u ∈ L) (hu' : u' ∈ L) (h : u <+: w) (h' : u' <+: w) : u = u' := by
  rcases List.prefix_or_prefix_of_prefix h h' with h1 | h1
  · exact hL hu hu' h1
  · exact (hL hu' hu h1).symm

/-- Along a prefix-free set, an address below `L` splits uniquely as `u ++ v` with `u ∈ L`. -/
theorem IsPrefixFree.injective_append {L : Set (Address V)} (hL : IsPrefixFree L) :
    Function.Injective fun p : L × Address V => p.1.1 ++ p.2 := by
  rintro ⟨⟨u, hu⟩, v⟩ ⟨⟨u', hu'⟩, v'⟩ h
  simp only at h
  obtain rfl : u = u' := hL.eq_of_prefix hu hu' (List.prefix_append u v)
    (h ▸ List.prefix_append u' v')
  obtain rfl := List.append_cancel_left h
  rfl

theorem isPrefixFree_singleton (u : Address V) : IsPrefixFree ({u} : Set (Address V)) := by
  rintro _ rfl _ rfl _
  rfl

theorem isPrefixFree_setOf_length_eq (m : ℕ) :
    IsPrefixFree {u : Address V | u.length = m} := fun _ hu _ hu' h =>
  h.eq_of_length (hu.trans hu'.symm)

theorem outside_setOf_length_eq (m : ℕ) :
    outside {u : Address V | u.length = m} = {w | w.length < m} := by
  ext w
  simp only [mem_outside, Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra hw
    exact h (w.take m) (by simp; omega) (List.take_prefix m w)
  · intro hw u hu hp
    have := hp.length_le
    omega

/-- The **marks outside the subtrees rooted in `L`**. -/
def marksOutside (L : Set (Address V)) (ω : Sample P) : outside L → ∀ R, P R :=
  fun w => ω w.1

/-- The **subtree samples at the addresses of `L`**. -/
def subtreeSamples (L : Set (Address V)) (ω : Sample P) : L → Sample P := fun u => shift u.1 ω

section Split

variable [∀ R, MeasurableSpace (P R)] (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]
  {L : Set (Address V)}

theorem measurable_marksOutside_marksAt (L : Set (Address V)) :
    Measurable[marksAt (outside L)] (marksOutside (P := P) L) :=
  @measurable_pi_lambda _ _ _ (marksAt (outside L)) _ _ fun w => measurable_apply_marksAt w.2

theorem measurable_marksOutside (L : Set (Address V)) : Measurable (marksOutside (P := P) L) :=
  (measurable_marksOutside_marksAt L).mono (marksAt_le _) le_rfl

theorem measurable_subtreeSamples_marksAt (L : Set (Address V)) :
    Measurable[marksAt (descendants L)] (subtreeSamples (P := P) L) :=
  @measurable_pi_lambda _ _ _ (marksAt (descendants L)) _ _ fun u =>
    @measurable_pi_lambda _ _ _ (marksAt (descendants L)) _ _ fun _ =>
      measurable_apply_marksAt ⟨u.1, u.2, List.prefix_append _ _⟩

theorem measurable_subtreeSamples (L : Set (Address V)) :
    Measurable (subtreeSamples (P := P) L) :=
  (measurable_subtreeSamples_marksAt L).mono (marksAt_le _) le_rfl

/-- The marks outside the subtrees rooted in `L` are independent of the subtree samples at `L`;
no hypothesis on `L`. -/
theorem indep_marksAt_outside_subtreeSamples (L : Set (Address V)) :
    Indep (marksAt (outside L))
      (MeasurableSpace.comap (subtreeSamples (P := P) L) MeasurableSpace.pi) (markArrayLaw μ) :=
  indep_of_indep_of_le_right (indep_marksAt μ disjoint_compl_left)
    (measurable_subtreeSamples_marksAt L).comap_le

theorem indepFun_marksOutside_subtreeSamples (L : Set (Address V)) :
    IndepFun (marksOutside (P := P) L) (subtreeSamples L) (markArrayLaw μ) :=
  (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left
    (indep_marksAt_outside_subtreeSamples μ L) (measurable_marksOutside_marksAt L).comap_le)

/-- The marks outside the subtrees rooted in `L` generate the σ-algebra of the marks there. -/
theorem comap_marksOutside (L : Set (Address V)) :
    MeasurableSpace.comap (marksOutside (P := P) L) MeasurableSpace.pi = marksAt (outside L) := by
  refine le_antisymm (measurable_marksOutside_marksAt L).comap_le (iSup₂_le fun w hw => ?_)
  rw [show (fun ω : Sample P => ω w) = (fun x : outside L → ∀ R, P R => x ⟨w, hw⟩) ∘
    marksOutside L from rfl, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

/-- The marks outside the subtrees rooted in `L` are independent, with the laws `μ`. -/
theorem map_marksOutside (L : Set (Address V)) :
    (markArrayLaw μ).map (marksOutside L) =
      Measure.infinitePi fun _ : outside L => Measure.infinitePi μ :=
  Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective

/-- **The subtree samples along a prefix-free set are independent copies of the sample.** -/
theorem map_subtreeSamples (hL : IsPrefixFree L) :
    (markArrayLaw μ).map (subtreeSamples L) =
      Measure.infinitePi fun _ : L => markArrayLaw μ := by
  have h : subtreeSamples (P := P) L = (MeasurableEquiv.curry L (Address V) (∀ R, P R)) ∘
      fun ω p => ω (p.1.1 ++ p.2) := rfl
  rw [h, ← Measure.map_map (f := fun (ω : Sample P) (p : L × Address V) => ω (p.1.1 ++ p.2))
    (MeasurableEquiv.measurable _) (measurable_pi_lambda _ fun p => measurable_pi_apply _)]
  unfold markArrayLaw
  rw [Measure.map_infinitePi_infinitePi_of_inj hL.injective_append]
  exact Measure.infinitePi_map_curry (fun _ _ => Measure.infinitePi μ)

/-- **The subtree samples along a prefix-free set are independent** under the law of the sample,
whose mark laws are probability laws. -/
theorem iIndepFun_subtreeSamples (hL : IsPrefixFree L) :
    iIndepFun (fun (u : L) (ω : Sample P) => shift u.1 ω) (markArrayLaw μ) := by
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun (u : L) (ω : Sample P) => shift u.1 ω) fun u => measurable_shift u.1).2 ?_
  simp_rw [(measurePreserving_shift μ _).map_eq]
  exact map_subtreeSamples μ hL

/-- **The split along a prefix-free set `L`**: the marks outside the subtrees rooted in `L` and
the subtree samples at `L` are independent, the former with the laws `μ`, the latter
independent copies of the sample. -/
theorem measurePreserving_marksOutside_subtreeSamples (hL : IsPrefixFree L) :
    MeasurePreserving (fun ω => (marksOutside L ω, subtreeSamples L ω)) (markArrayLaw μ)
      ((Measure.infinitePi fun _ : outside L => Measure.infinitePi μ).prod
        (Measure.infinitePi fun _ : L => markArrayLaw μ)) := by
  refine ⟨(measurable_marksOutside L).prodMk (measurable_subtreeSamples L), ?_⟩
  rw [(indepFun_marksOutside_subtreeSamples μ L).map_prod_eq_prod_map_map
    (measurable_marksOutside L).aemeasurable (measurable_subtreeSamples L).aemeasurable,
    map_marksOutside, map_subtreeSamples μ hL]

/-- **The split along a prefix-free set, integral form**: for every measurable `F ≥ 0` of the marks
outside the subtrees rooted in `L` and of the subtree samples at `L`, the integral of `F` is its
iterated integral over the marks outside, with the laws `μ`, and over independent copies of the
sample, one for every address of `L`. -/
theorem lintegral_marksOutside_subtreeSamples (hL : IsPrefixFree L)
    {F : (outside L → ∀ R, P R) → (L → Sample P) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω, F (marksOutside L ω) (subtreeSamples L ω) ∂markArrayLaw μ =
      ∫⁻ x, ∫⁻ η, F x η ∂Measure.infinitePi (fun _ : L => markArrayLaw μ)
        ∂Measure.infinitePi (fun _ : outside L => Measure.infinitePi μ) := by
  have h := lintegral_prod (μ := Measure.infinitePi fun _ : outside L => Measure.infinitePi μ)
    (ν := Measure.infinitePi fun _ : L => markArrayLaw μ) (Function.uncurry F) hF.aemeasurable
  simp only [Function.uncurry_apply_pair] at h
  rw [← h]
  exact (measurePreserving_marksOutside_subtreeSamples μ hL).lintegral_comp hF

/-- **The split along a prefix-free set, freezing form**: for every measurable `F ≥ 0`, the
subtree samples at `L` may be replaced by those of an independent copy of the sample. -/
theorem lintegral_marksOutside_subtreeSamples_eq (hL : IsPrefixFree L)
    {F : (outside L → ∀ R, P R) → (L → Sample P) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω, F (marksOutside L ω) (subtreeSamples L ω) ∂markArrayLaw μ =
      ∫⁻ ω, ∫⁻ ω', F (marksOutside L ω) (subtreeSamples L ω') ∂markArrayLaw μ
        ∂markArrayLaw μ := by
  have hG : Measurable fun x => ∫⁻ η, F x η ∂Measure.infinitePi (fun _ : L => markArrayLaw μ) :=
    hF.lintegral_prod_right'
  have h1 : ∀ x, ∫⁻ ω', F x (subtreeSamples L ω') ∂markArrayLaw μ =
      ∫⁻ η, F x η ∂Measure.infinitePi (fun _ : L => markArrayLaw μ) := fun x => by
    rw [← map_subtreeSamples μ hL, lintegral_map (f := fun η => F x η)
      (hF.comp measurable_prodMk_left)
      (measurable_subtreeSamples L)]
  simp_rw [h1]
  rw [lintegral_marksOutside_subtreeSamples μ hL hF, ← map_marksOutside μ L,
    lintegral_map hG (measurable_marksOutside L)]

/-- **The split along a prefix-free set, real form**: for every `F` integrable for the product of
the law of the marks outside `L` and independent copies of the sample, the integral of `F` over the
sample is its iterated integral over the two. -/
theorem integral_marksOutside_subtreeSamples (hL : IsPrefixFree L) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (outside L → ∀ R, P R) → (L → Sample P) → E}
    (hF : Integrable (Function.uncurry F)
      ((Measure.infinitePi fun _ : outside L => Measure.infinitePi μ).prod
        (Measure.infinitePi fun _ : L => markArrayLaw μ))) :
    ∫ ω, F (marksOutside L ω) (subtreeSamples L ω) ∂markArrayLaw μ =
      ∫ x, ∫ η, F x η ∂Measure.infinitePi (fun _ : L => markArrayLaw μ)
        ∂Measure.infinitePi (fun _ : outside L => Measure.infinitePi μ) := by
  have h := integral_prod (Function.uncurry F) hF
  simp only [Function.uncurry_apply_pair] at h
  rw [← h, ← (measurePreserving_marksOutside_subtreeSamples μ hL).map_eq,
    integral_map ((measurable_marksOutside L).prodMk (measurable_subtreeSamples L)).aemeasurable
      (by rw [(measurePreserving_marksOutside_subtreeSamples μ hL).map_eq]
          exact hF.aestronglyMeasurable)]
  rfl

end Split

section SplitEquiv

variable [∀ R, MeasurableSpace (P R)] {L : Set (Address V)}

open Classical in
/-- **The split along a prefix-free set `L`** as a measurable equivalence: a sample is the pair of
its marks outside the subtrees rooted in `L` and its subtree samples at `L`. -/
def prefixFreeSplit (hL : IsPrefixFree L) :
    Sample P ≃ᵐ (outside L → ∀ R, P R) × (L → Sample P) where
  toFun ω := (marksOutside L ω, subtreeSamples L ω)
  invFun p w :=
    if h : ∃ u ∈ L, u <+: w then p.2 ⟨h.choose, h.choose_spec.1⟩ (w.drop h.choose.length)
    else p.1 ⟨w, mem_outside.2 fun u hu hp => h ⟨u, hu, hp⟩⟩
  left_inv ω := by
    funext w
    simp only
    split_ifs with h
    · simp only [subtreeSamples, shift_apply]
      rw [List.prefix_iff_eq_append.1 h.choose_spec.2]
    · rfl
  right_inv p := by
    obtain ⟨x, η⟩ := p
    refine Prod.ext (funext fun w => ?_) (funext fun u => funext fun v => ?_)
    · have h : ¬ ∃ u ∈ L, u <+: w.1 := fun ⟨u, hu, hp⟩ => mem_outside.1 w.2 u hu hp
      simp [marksOutside, h]
    · have h : ∃ u' ∈ L, u' <+: u.1 ++ v := ⟨u.1, u.2, List.prefix_append _ _⟩
      simp only [subtreeSamples, shift_apply, dif_pos h]
      have key : ∀ (a : Address V) (ha : a ∈ L), a = u.1 →
          η ⟨a, ha⟩ ((u.1 ++ v).drop a.length) = η u v := by
        rintro a ha rfl
        simp
      exact key _ _ (hL.eq_of_prefix h.choose_spec.1 u.2 h.choose_spec.2 (List.prefix_append _ _))
  measurable_toFun := (measurable_marksOutside L).prodMk (measurable_subtreeSamples L)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun w => ?_
    by_cases h : ∃ u ∈ L, u <+: w
    · simp only [Equiv.coe_fn_symm_mk, dif_pos h]
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
    · simp only [Equiv.coe_fn_symm_mk, dif_neg h]
      exact (measurable_pi_apply _).comp measurable_fst

@[simp] theorem prefixFreeSplit_apply (hL : IsPrefixFree L) (ω : Sample P) :
    prefixFreeSplit hL ω = (marksOutside L ω, subtreeSamples L ω) := rfl

/-- **The split along a prefix-free set is measure-preserving**: it carries the law of the sample
to the product of the law of the marks outside the subtrees rooted in `L` and independent copies
of the sample, one for every address of `L`. -/
theorem measurePreserving_prefixFreeSplit (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]
    (hL : IsPrefixFree L) :
    MeasurePreserving (prefixFreeSplit hL) (markArrayLaw μ)
      ((Measure.infinitePi fun _ : outside L => Measure.infinitePi μ).prod
        (Measure.infinitePi fun _ : L => markArrayLaw μ)) :=
  measurePreserving_marksOutside_subtreeSamples μ hL


/-- **The generation-`m` split** as a measurable equivalence: the split along the addresses of
length `m` — a sample is the pair of its marks at depth `< m` (the addresses outside the
subtrees at depth `m`, `outside_setOf_length_eq`) and its subtree samples at depth `m`. -/
def generationSplit (m : ℕ) :
    Sample P ≃ᵐ (outside {u : Address V | u.length = m} → ∀ R, P R) ×
      ({u : Address V | u.length = m} → Sample P) :=
  prefixFreeSplit (isPrefixFree_setOf_length_eq m)

/-- **The generation-`m` split is measure-preserving**: the marks at depth `< m` and the subtree
samples at depth `m` are independent, the latter independent copies of the sample. -/
theorem measurePreserving_generationSplit (μ : ∀ R, Measure (P R))
    [∀ R, IsProbabilityMeasure (μ R)] (m : ℕ) :
    MeasurePreserving (generationSplit m) (markArrayLaw μ)
      ((Measure.infinitePi fun _ : outside {u : Address V | u.length = m} =>
        Measure.infinitePi μ).prod
        (Measure.infinitePi fun _ : {u : Address V | u.length = m} => markArrayLaw μ)) :=
  measurePreserving_prefixFreeSplit μ (isPrefixFree_setOf_length_eq m)

/-- **The root split** as a measurable equivalence: a sample is the pair of the marks at the root
and the subtree samples at the slots `(S, i)` below it. -/
def rootSplit : Sample P ≃ᵐ (∀ R, P R) × (V × ℕ → Sample P) where
  toFun ω := (ω [], fun s => shift [s] ω)
  invFun p u := match u with
    | [] => p.1
    | s :: v => p.2 s v
  left_inv ω := by
    funext u
    cases u <;> rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_pi_apply _).prodMk (measurable_pi_lambda _ fun s => measurable_shift [s])
  measurable_invFun := by
    refine measurable_pi_lambda _ fun u => ?_
    cases u with
    | nil => exact measurable_fst
    | cons s v => exact (measurable_pi_apply v).comp ((measurable_pi_apply s).comp measurable_snd)

@[simp] theorem rootSplit_apply (ω : Sample P) :
    rootSplit ω = (ω [], fun s => shift [s] ω) := rfl

theorem nil_mem_outside_setOf_length_eq_one : [] ∈ outside {u : Address V | u.length = 1} := by
  rw [outside_setOf_length_eq]
  simp

/-- **The root split is measure-preserving**: the marks at the root and the subtree samples at
the root's slots are independent, the former with the laws `μ`, the latter independent copies of
the sample. -/
theorem measurePreserving_rootSplit (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)] :
    MeasurePreserving (rootSplit (P := P)) (markArrayLaw μ)
      ((Measure.infinitePi μ).prod (Measure.infinitePi fun _ : V × ℕ => markArrayLaw μ)) := by
  have h1 : MeasurePreserving
      (fun x : outside {u : Address V | u.length = 1} → ∀ R, P R =>
        x ⟨[], nil_mem_outside_setOf_length_eq_one⟩)
      (Measure.infinitePi fun _ => Measure.infinitePi μ) (Measure.infinitePi μ) :=
    measurePreserving_eval_infinitePi _ _
  have h2 : MeasurePreserving
      (fun (η : {u : Address V | u.length = 1} → Sample P) (s : V × ℕ) =>
        η ⟨[s], List.length_singleton (a := s)⟩)
      (Measure.infinitePi fun _ => markArrayLaw μ)
      (Measure.infinitePi fun _ : V × ℕ => markArrayLaw μ) :=
    ⟨measurable_pi_lambda _ fun _ => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj (f := fun s : V × ℕ =>
        (⟨[s], List.length_singleton⟩ : {u : Address V | u.length = 1}))
        fun _ _ h => List.singleton_inj.1 (congrArg Subtype.val h)⟩
  exact (h1.prod h2).comp (measurePreserving_prefixFreeSplit μ
    (isPrefixFree_setOf_length_eq 1))

/-- **The root split, integral form**: for every measurable `F ≥ 0` of the marks at the root and of
the subtree samples at the root's slots, the integral of `F` is its iterated integral over the
marks, with the laws `μ`, and over independent copies of the sample. -/
theorem lintegral_rootSplit (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]
    {F : (∀ R, P R) → (V × ℕ → Sample P) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω, F (ω []) (fun s => shift [s] ω) ∂markArrayLaw μ =
      ∫⁻ x, ∫⁻ η, F x η ∂Measure.infinitePi (fun _ : V × ℕ => markArrayLaw μ)
        ∂Measure.infinitePi μ := by
  have h := lintegral_prod (μ := Measure.infinitePi μ)
    (ν := Measure.infinitePi fun _ : V × ℕ => markArrayLaw μ) (Function.uncurry F)
    hF.aemeasurable
  simp only [Function.uncurry_apply_pair] at h
  rw [← h]
  exact (measurePreserving_rootSplit μ).lintegral_comp hF

end SplitEquiv

/-! ### Measurability of the tree read from a sample -/

section Measurability

variable [∀ R, MeasurableSpace (P R)]

/-- The subtree sample at `u` reads at depth `< n` what the sample reads at depth
`< u.length + n`. -/
theorem comap_shift_filtration_le (u : Address V) (n : ℕ) :
    (filtration (P := P) n).comap (shift u) ≤ filtration (u.length + n) := by
  simp only [filtration_apply, marksAt, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun v hv => ?_
  refine le_iSup₂_of_le (f := fun w (_ : w ∈ {w : Address V | w.length < u.length + n}) =>
    MeasurableSpace.comap (fun ω : Sample P => ω w) inferInstance) (u ++ v) ?_ le_rfl
  simp only [Set.mem_ofPred_eq, List.length_append] at hv ⊢
  omega

/-- The mark of the node at `u` is known at time `u.length + 1`. -/
theorem measurable_markAt (R₀ : V) (u : Address V) :
    Measurable[filtration (u.length + 1)] fun ω : Sample P => markAt R₀ ω u :=
  (measurable_pi_apply _).comp (measurable_apply_marksAt (S := {w : Address V | w.length <
    u.length + 1}) (Nat.lt_succ_self _))

/-- The children counts of a type-`R` mark are measurable functions of the mark. -/
def MeasurableChildren (c : ∀ R, P R → V →₀ ℕ) : Prop := ∀ R S, Measurable fun x => c R x S

/-- With countably many types, every function of the offspring vector of a mark has measurable
fibres. -/
theorem MeasurableChildren.measurableSet_eq [Countable V] (hc : MeasurableChildren c) (R : V)
    {β : Type*} (G : (V →₀ ℕ) → β) (b : β) : MeasurableSet {x : P R | G (c R x) = b} := by
  have h : {x : P R | G (c R x) = b} = ⋃ f ∈ {f : V →₀ ℕ | G f = b}, ⋂ S, {x | c R x S = f S} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    exact ⟨fun h => ⟨c R x, h, fun _ => rfl⟩, fun ⟨f, hf, hx⟩ => (Finsupp.ext hx) ▸ hf⟩
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun f _ =>
    MeasurableSet.iInter fun S => hc R S (measurableSet_singleton _)

/-- **Being a node is known before the node's depth**: `{u is a node}` is measurable for the
marks at depth `< u.length`. -/
theorem measurableSet_isNode (hc : MeasurableChildren c) (R₀ : V) (u : Address V) :
    MeasurableSet[filtration u.length] {ω : Sample P | IsNode c R₀ ω u} := by
  induction u generalizing R₀ with
  | nil => simp
  | cons s u ih =>
    obtain ⟨S, i⟩ := s
    have h : {ω : Sample P | IsNode c R₀ ω ((S, i) :: u)} =
        {ω | i < c R₀ (ω [] R₀) S} ∩ shift [(S, i)] ⁻¹' {ω | IsNode c S ω u} := by
      ext ω; simp
    rw [h, List.length_cons, Nat.add_comm]
    refine MeasurableSet.inter ?_ (comap_shift_filtration_le [(S, i)] u.length _ ⟨_, ih S, rfl⟩)
    have hm : Measurable[filtration (1 + u.length)] fun ω : Sample P => c R₀ (ω [] R₀) S :=
      (hc R₀ S).comp ((measurable_pi_apply R₀).comp (measurable_apply_marksAt
        (S := {w : Address V | w.length < 1 + u.length}) (by simp)))
    exact hm (MeasurableSet.of_discrete (s := {n | i < n}))

theorem measurableSet_mem_generation (hc : MeasurableChildren c) (n : ℕ) (R₀ : V)
    (u : Address V) :
    MeasurableSet[filtration n] {ω : Sample P | u ∈ generation c n R₀ ω} := by
  by_cases hl : u.length = n
  · simp only [mem_generation, hl, true_and]
    exact hl ▸ measurableSet_isNode hc R₀ u
  · simp [mem_generation, hl]

/-- **Generation `n` is known at time `n`**, in fibre form: every event `{generation n = t}` is
measurable for the marks at depth `< n`. -/
theorem measurableSet_generation_eq [Countable V] (hc : MeasurableChildren c) (n : ℕ) (R₀ : V)
    (t : Finset (Address V)) :
    MeasurableSet[filtration n] {ω : Sample P | generation c n R₀ ω = t} := by
  have h : {ω : Sample P | generation c n R₀ ω = t} =
      ⋂ u, {ω | u ∈ generation c n R₀ ω ↔ u ∈ t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff]
  rw [h]
  refine MeasurableSet.iInter fun u => ?_
  by_cases hu : u ∈ t
  · convert measurableSet_mem_generation hc n R₀ u using 1
    ext ω
    simp [hu]
  · convert (measurableSet_mem_generation hc n R₀ u).compl using 1
    ext ω
    simp [hu]

/-- Every function of generation `n` has its fibres known at time `n`. -/
theorem measurableSet_comp_generation_eq [Countable V] (hc : MeasurableChildren c) (n : ℕ)
    (R₀ : V) {β : Type*} (G : Finset (Address V) → β) (b : β) :
    MeasurableSet[filtration n] {ω : Sample P | G (generation c n R₀ ω) = b} := by
  have h : {ω : Sample P | G (generation c n R₀ ω) = b} =
      ⋃ t ∈ {t | G t = b}, {ω | generation c n R₀ ω = t} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun t _ => measurableSet_generation_eq hc n R₀ t

/-- **The generation vector is known at time `n`**, in fibre form. -/
theorem measurableSet_generationVector_eq [Countable V] (hc : MeasurableChildren c) (n : ℕ)
    (R₀ : V) (z : V →₀ ℕ) :
    MeasurableSet[filtration n] {ω : Sample P | generationVector c n R₀ ω = z} :=
  measurableSet_comp_generation_eq hc n R₀
    (fun t => ∑ u ∈ t, Finsupp.single (typeAt R₀ u) 1) z

/-- **Extinction is an event**, for countably many types and measurable children counts. -/
theorem measurableSet_extinct [Countable V] (hc : MeasurableChildren c) (R₀ : V) :
    MeasurableSet (Extinct c R₀ : Set (Sample P)) := by
  have h : (Extinct c R₀ : Set (Sample P)) = ⋃ n, {ω | generation c n R₀ ω = ∅} := by
    ext ω; simp [Extinct]
  rw [h]
  exact MeasurableSet.iUnion fun n => filtration.le n _ (measurableSet_generation_eq hc n R₀ ∅)

/-- **Local extinction at `A` is an event**, for countably many types and measurable children
counts. -/
theorem measurableSet_locallyExtinct [Countable V] (hc : MeasurableChildren c) (A : Set V)
    (R₀ : V) : MeasurableSet (LocallyExtinct c A R₀ : Set (Sample P)) := by
  have h : (LocallyExtinct c A R₀ : Set (Sample P)) = ⋃ n, ⋂ m, ⋂ (_ : n ≤ m), ⋂ u,
      {ω | u ∈ generation c m R₀ ω → typeAt R₀ u ∉ A} := by
    ext ω; simp [LocallyExtinct]
  rw [h]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun m => MeasurableSet.iInter
    fun _ => MeasurableSet.iInter fun u => ?_
  have hm := filtration.le m _ (measurableSet_mem_generation hc m R₀ u)
  by_cases hA : typeAt R₀ u ∈ A
  · convert hm.compl using 1
    ext ω
    simp [hA]
  · simp [hA]

/-- The subtree sample at `v` reads at the addresses of `X` what the sample reads at the
addresses `v ++ w`, `w ∈ X`. -/
theorem comap_shift_marksAt_le (v : Address V) (X : Set (Address V)) :
    (marksAt (P := P) X).comap (shift v) ≤ marksAt ((v ++ ·) '' X) := by
  simp only [marksAt, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun w hw => ?_
  exact le_iSup₂_of_le (f := fun w' (_ : w' ∈ (v ++ ·) '' X) =>
    MeasurableSpace.comap (fun ω : Sample P => ω w') inferInstance) (v ++ w) ⟨w, hw, rfl⟩ le_rfl

/-- **Being a node is decided by the marks at the strict prefixes of the address.** -/
theorem measurableSet_isNode_strictPrefixes (hc : MeasurableChildren c) (R₀ : V)
    (u : Address V) :
    MeasurableSet[marksAt {w | w <+: u ∧ w ≠ u}] {ω : Sample P | IsNode c R₀ ω u} := by
  induction u generalizing R₀ with
  | nil => simp
  | cons s u ih =>
    obtain ⟨S, i⟩ := s
    have h : {ω : Sample P | IsNode c R₀ ω ((S, i) :: u)} =
        {ω | i < c R₀ (ω [] R₀) S} ∩ shift [(S, i)] ⁻¹' {ω | IsNode c S ω u} := by
      ext ω; simp
    rw [h]
    refine MeasurableSet.inter ?_ ?_
    · have hm : Measurable[marksAt {w | w <+: (S, i) :: u ∧ w ≠ (S, i) :: u}]
          fun ω : Sample P => c R₀ (ω [] R₀) S :=
        (hc R₀ S).comp ((measurable_pi_apply R₀).comp (measurable_apply_marksAt
          ⟨List.nil_prefix, List.cons_ne_nil _ _ |>.symm⟩))
      exact hm (MeasurableSet.of_discrete (s := {n | i < n}))
    · refine marksAt_mono ?_ _ (comap_shift_marksAt_le [(S, i)] _ _ ⟨_, ih S, rfl⟩)
      rintro _ ⟨w, ⟨hw, hne⟩, rfl⟩
      exact ⟨List.prefix_cons_inj _ |>.2 hw, fun h => hne (List.cons_injective h)⟩

/-- **Avoidance of `A` from generation `n` is an event**, for countably many types and measurable
children counts. -/
theorem measurableSet_avoidsFrom [Countable V] (hc : MeasurableChildren c) (A : Set V) (n : ℕ)
    (R₀ : V) : MeasurableSet (AvoidsFrom c A n R₀ : Set (Sample P)) := by
  rw [show (AvoidsFrom c A n R₀ : Set (Sample P)) = ⋂ k, ⋂ (_ : n ≤ k), ⋂ w,
      {ω | w ∈ generation c k R₀ ω → typeAt R₀ w ∉ A} by ext; simp [AvoidsFrom]]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun w => ?_
  have hm := filtration.le k _ (measurableSet_mem_generation hc k R₀ w)
  by_cases hA : typeAt R₀ w ∈ A
  · convert hm.compl using 1
    ext; simp [hA]
  · simp [hA]

end Measurability

/-! ### The split at generation `m` -/

section GenerationSplit

variable [∀ R, MeasurableSpace (P R)] (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

theorem filtration_eq_marksAt_outside (m : ℕ) :
    filtration (P := P) m = marksAt (outside {u : Address V | u.length = m}) := by
  rw [filtration_apply, outside_setOf_length_eq]

/-- **The generation-`m` split, independence form**: the marks at depth `< m` are independent of
the subtree samples at the addresses of depth `m`, which are independent copies of the sample
(`iIndepFun_subtreeSamples`, `measurePreserving_shift`). -/
theorem indep_filtration_subtreeSamples (m : ℕ) :
    Indep (filtration m)
      (MeasurableSpace.comap (subtreeSamples (P := P) {u : Address V | u.length = m})
        MeasurableSpace.pi) (markArrayLaw μ) := by
  rw [filtration_eq_marksAt_outside]
  exact indep_marksAt_outside_subtreeSamples μ _

/-- **The generation-`m` split over the random set of generation-`m` nodes**: for `g ≥ 0`
known at time `m` and every family `F t` of measurable functions of the subtree samples at depth
`m`, indexed by the possible values `t` of generation `m`, the subtree samples may be replaced by
those of an independent copy of the sample. -/
theorem lintegral_mul_comp_generation_subtreeSamples [Countable V] (hc : MeasurableChildren c)
    (m : ℕ) (R₀ : V) {g : Sample P → ℝ≥0∞} (hg : Measurable[filtration m] g)
    {F : Finset (Address V) → ({u : Address V | u.length = m} → Sample P) → ℝ≥0∞}
    (hF : ∀ t, Measurable (F t)) :
    ∫⁻ ω, g ω * F (generation c m R₀ ω) (subtreeSamples {u | u.length = m} ω) ∂markArrayLaw μ =
      ∫⁻ ω, g ω * ∫⁻ ω', F (generation c m R₀ ω) (subtreeSamples {u | u.length = m} ω')
        ∂markArrayLaw μ ∂markArrayLaw μ :=
  lintegral_mul_comp_eq_of_indep (filtration.le m) (measurable_subtreeSamples _)
    (indep_filtration_subtreeSamples μ m) (measurableSet_generation_eq hc m R₀) hg hF

/-- **The generation-`m` split in product form**: for `g ≥ 0` known at time `m` and
measurable `f u ≥ 0`, the expectation of `g · ∏_{u ∈ generation m} f u (subtree sample at u)` is
that of `g · ∏_{u ∈ generation m} 𝔼[f u]`. -/
theorem lintegral_mul_prod_generation_shift [Countable V] (hc : MeasurableChildren c) (m : ℕ)
    (R₀ : V) {g : Sample P → ℝ≥0∞} (hg : Measurable[filtration m] g)
    {f : Address V → Sample P → ℝ≥0∞} (hf : ∀ u, Measurable (f u)) :
    ∫⁻ ω, g ω * ∏ u ∈ generation c m R₀ ω, f u (shift u ω) ∂markArrayLaw μ =
      ∫⁻ ω, g ω * ∏ u ∈ generation c m R₀ ω, ∫⁻ ω', f u ω' ∂markArrayLaw μ
        ∂markArrayLaw μ := by
  classical
  have e : ∀ (G : Address V → ℝ≥0∞) ω,
      ∏ u ∈ (generation c m R₀ ω).subtype (· ∈ {u : Address V | u.length = m}), G u.1 =
        ∏ u ∈ generation c m R₀ ω, G u := fun G ω =>
    Finset.prod_subtype_of_mem G fun _ hu => length_of_mem_generation hu
  have key := lintegral_mul_prod_finset_eq_of_indep (filtration.le m)
    (X := fun (u : {u : Address V | u.length = m}) (ω : Sample P) => shift u.1 ω)
    (fun u => measurable_shift u.1) (iIndepFun_subtreeSamples μ (isPrefixFree_setOf_length_eq m))
    (indep_filtration_subtreeSamples μ m)
    (S := fun ω => (generation c m R₀ ω).subtype (· ∈ {u : Address V | u.length = m}))
    (fun t => measurableSet_comp_generation_eq hc m R₀ _ t) hg
    (f := fun u => f u.1) (fun u => hf u.1) (c := fun u => ∫⁻ ω', f u.1 ω' ∂markArrayLaw μ)
    (fun u => (measurePreserving_shift μ u.1).lintegral_comp (hf u.1))
  calc ∫⁻ ω, g ω * ∏ u ∈ generation c m R₀ ω, f u (shift u ω) ∂markArrayLaw μ
      = ∫⁻ ω, g ω * ∏ u ∈ (generation c m R₀ ω).subtype (· ∈ {u : Address V | u.length = m}),
          f u.1 (shift u.1 ω) ∂markArrayLaw μ :=
        lintegral_congr fun ω => by rw [e (fun u => f u (shift u ω)) ω]
    _ = _ := key
    _ = _ := lintegral_congr fun ω => by rw [e (fun u => ∫⁻ ω', f u ω' ∂markArrayLaw μ) ω]

/-- **The root split in product form over the root's child slots**: for measurable `g ≥ 0` of
the root's mark and `f s ≥ 0` of the subtree sample at the slot `s`,
`𝔼[g(root mark) · ∏_{s ∈ slots} f s (shift [s] ω)]` is
`∫ g x · ∏_{s ∈ slots (c R₀ x)} 𝔼[f s] dμ_{R₀}`. -/
theorem lintegral_mul_prod_slots [Countable V] (hc : MeasurableChildren c) (R₀ : V)
    {g : P R₀ → ℝ≥0∞} (hg : Measurable g) {f : V × ℕ → Sample P → ℝ≥0∞}
    (hf : ∀ s, Measurable (f s)) :
    ∫⁻ ω, g (ω [] R₀) * ∏ s ∈ slots (c R₀ (ω [] R₀)), f s (shift [s] ω) ∂markArrayLaw μ =
      ∫⁻ x, g x * ∏ s ∈ slots (c R₀ x), ∫⁻ ω, f s ω ∂markArrayLaw μ ∂μ R₀ := by
  have hg' : Measurable[filtration 1] fun ω : Sample P => g (ω [] R₀) :=
    hg.comp ((measurable_pi_apply R₀).comp
      (measurable_apply_marksAt (S := {w : Address V | w.length < 1}) (by simp)))
  have h := lintegral_mul_prod_generation_shift μ hc 1 R₀ hg'
    (f := fun u => f (u.headD (R₀, 0))) fun u => hf _
  simp only [prod_generation_one, List.headD_cons] at h
  rw [h]
  have hroot : MeasurePreserving (fun ω : Sample P => ω [] R₀) (markArrayLaw μ) (μ R₀) :=
    (measurePreserving_eval_infinitePi μ R₀).comp (measurePreserving_eval_infinitePi _ [])
  have hm : Measurable fun x => g x * ∏ s ∈ slots (c R₀ x), ∫⁻ ω, f s ω ∂markArrayLaw μ :=
    hg.mul (measurable_apply_of_measurableSet_eq measurable_id
      (hc.measurableSet_eq R₀ (fun f => slots f))
      (F := fun t (_ : P R₀) => ∏ s ∈ t, ∫⁻ ω, f s ω ∂markArrayLaw μ) fun _ => measurable_const)
  exact hroot.lintegral_comp hm

end GenerationSplit

/-- **The split at a fixed node**: the marks outside the subtree at `u` are independent of the
subtree sample at `u`, which has the law of the sample (`measurePreserving_shift`). -/
theorem indep_marksAt_outside_shift [∀ R, MeasurableSpace (P R)] (μ : ∀ R, Measure (P R))
    [∀ R, IsProbabilityMeasure (μ R)] (u : Address V) :
    Indep (marksAt (outside {u})) (MeasurableSpace.comap (shift (P := P) u) MeasurableSpace.pi)
      (markArrayLaw μ) :=
  indep_of_indep_of_le_right (indep_marksAt μ disjoint_compl_left)
    ((measurable_pi_apply (⟨u, rfl⟩ : ({u} : Set (Address V)))).comp
      (measurable_subtreeSamples_marksAt (P := P) {u})).comap_le

/-! ### The labelled tree -/

/-- The σ-algebra on `Option α` adjoining the point `none` to `α`: a set is measurable when its
trace on `α` (its preimage under `some`) is. -/
scoped instance instMeasurableSpaceOption {α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Option α) :=
  MeasurableSpace.map some ‹_›

theorem measurable_some {α : Type*} [MeasurableSpace α] : Measurable (some : α → Option α) :=
  fun _ hs => hs

theorem measurableSet_none {α : Type*} [MeasurableSpace α] :
    MeasurableSet ({none} : Set (Option α)) := by
  change MeasurableSet (some ⁻¹' ({none} : Set (Option α)))
  convert MeasurableSet.empty
  ext
  simp

variable (c) in
open Classical in
/-- **The labelled tree** from a root of type `R₀`: at every address, the type and the mark of
the node there, and `none` where the address is not a node. -/
def tree (R₀ : V) (ω : Sample P) : Address V → Option (Σ R, P R) :=
  fun u => if IsNode c R₀ ω u then some ⟨typeAt R₀ u, markAt R₀ ω u⟩ else none

theorem tree_of_isNode {R₀ : V} {ω : Sample P} {u : Address V} (h : IsNode c R₀ ω u) :
    tree c R₀ ω u = some ⟨typeAt R₀ u, markAt R₀ ω u⟩ := by
  simp [tree, h]

theorem tree_of_not_isNode {R₀ : V} {ω : Sample P} {u : Address V} (h : ¬ IsNode c R₀ ω u) :
    tree c R₀ ω u = none := by
  simp [tree, h]

/-- The labelled tree records exactly the nodes. -/
theorem isSome_tree {R₀ : V} {ω : Sample P} {u : Address V} :
    (tree c R₀ ω u).isSome ↔ IsNode c R₀ ω u := by
  by_cases h : IsNode c R₀ ω u <;> simp [tree, h]

@[simp] theorem tree_nil (R₀ : V) (ω : Sample P) : tree c R₀ ω [] = some ⟨R₀, ω [] R₀⟩ :=
  tree_of_isNode trivial

/-- **The first-step recursion of the labelled tree**: below the root, the tree at the slot
`(S, i)` is the labelled tree of the subtree sample at `(S, i)` when `(S, i)` is a child slot of
the root, and empty otherwise. -/
theorem tree_cons (R₀ S : V) (i : ℕ) (ω : Sample P) (u : Address V) :
    tree c R₀ ω ((S, i) :: u) =
      if i < c R₀ (ω [] R₀) S then tree c S (shift [(S, i)] ω) u else none := by
  by_cases h : i < c R₀ (ω [] R₀) S
  · by_cases hn : IsNode c S (shift [(S, i)] ω) u
    · rw [if_pos h, tree_of_isNode ((isNode_cons _ _ _ _ _).2 ⟨h, hn⟩), tree_of_isNode hn]
      rfl
    · rw [if_pos h, tree_of_not_isNode hn,
        tree_of_not_isNode fun h' => hn ((isNode_cons _ _ _ _ _).1 h').2]
  · rw [if_neg h, tree_of_not_isNode fun h' => h ((isNode_cons _ _ _ _ _).1 h').1]

/-- **The labelled tree below a node** is the labelled tree of the subtree sample there. -/
theorem tree_append {R₀ : V} {ω : Sample P} {u : Address V} (hu : IsNode c R₀ ω u)
    (v : Address V) : tree c R₀ ω (u ++ v) = tree c (typeAt R₀ u) (shift u ω) v := by
  by_cases hv : IsNode c (typeAt R₀ u) (shift u ω) v
  · rw [tree_of_isNode ((isNode_append _ _ _ _).2 ⟨hu, hv⟩), tree_of_isNode hv]
    simp only [markAt, shift_apply]
    rw [typeAt_append]
  · rw [tree_of_not_isNode hv, tree_of_not_isNode fun h => hv ((isNode_append _ _ _ _).1 h).2]

/-- Extinction read on the labelled tree: finitely many addresses carry a node. -/
theorem mem_extinct_iff_finite_tree {R₀ : V} {ω : Sample P} :
    ω ∈ Extinct c R₀ ↔ {u : Address V | (tree c R₀ ω u).isSome}.Finite := by
  simp only [isSome_tree]
  exact mem_extinct_iff_finite

section TreeLaw

variable [∀ R, MeasurableSpace (P R)]

/-- **The labelled tree is measurable** when the children counts are. -/
theorem measurable_tree (hc : MeasurableChildren c) (R₀ : V) :
    Measurable (tree (P := P) c R₀) := by
  classical
  refine measurable_pi_lambda _ fun u => ?_
  have hm : Measurable fun ω : Sample P =>
      (some ⟨typeAt R₀ u, markAt R₀ ω u⟩ : Option (Σ R, P R)) :=
    measurable_some.comp ((measurable_sigmaMk _).comp
      ((measurable_markAt R₀ u).mono (filtration.le _) le_rfl))
  exact Measurable.ite (filtration.le _ _ (measurableSet_isNode hc R₀ u)) hm measurable_const

/-- **The law of the labelled tree** from a root of type `R₀`: the image of the law of the
sample under the labelled-tree map. -/
def treeLaw (c : ∀ R, P R → V →₀ ℕ) (μ : ∀ R, Measure (P R)) (R₀ : V) :
    Measure (Address V → Option (Σ R, P R)) :=
  (markArrayLaw μ).map (tree c R₀)

theorem isProbabilityMeasure_treeLaw (hc : MeasurableChildren c) (μ : ∀ R, Measure (P R))
    [∀ R, IsProbabilityMeasure (μ R)] (R₀ : V) : IsProbabilityMeasure (treeLaw c μ R₀) :=
  Measure.isProbabilityMeasure_map (measurable_tree hc R₀).aemeasurable

end TreeLaw

end MarkedGaltonWatson

/-! ### Slots, types and node sets -/

namespace MarkedGaltonWatson

universe u v

variable {V : Type u} {P : V → Type v}

/-- A sum over the child slots of `f` of a function of the slot's type, in `[0, ∞]`, as a sum
over the types. -/
theorem sum_slots_eq_tsum (f : V →₀ ℕ) (g : V → ℝ≥0∞) :
    ∑ s ∈ slots f, g s.1 = ∑' S, (f S : ℝ≥0∞) * g S := by
  rw [sum_slots, Finsupp.sum, tsum_eq_sum (s := f.support) fun S hS => by
    simp [Finsupp.notMem_support_iff.1 hS]]
  simp [nsmul_eq_mul]

/-- A product over the child slots `(S, i)`, `i < f S`, of an offspring vector is the product
over its support and over `Fin (f S)`. -/
theorem prod_slots_eq_prod_support {M : Type*} [CommMonoid M] (f : V →₀ ℕ) (g : V × ℕ → M) :
    ∏ s ∈ slots f, g s = ∏ S ∈ f.support, ∏ i : Fin (f S), g (S, i) := by
  rw [Finset.prod_sigma']
  refine (Finset.prod_bij (fun x _ => (x.1, x.2.1)) ?_ ?_ ?_ ?_).symm
  · rintro ⟨S, i⟩ -
    simp [i.2]
  · rintro ⟨S, i⟩ - ⟨S', i'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [Fin.ext h2]
  · rintro ⟨S, i⟩ hs
    rw [mem_slots] at hs
    exact ⟨⟨S, ⟨i, hs⟩⟩, Finset.mem_sigma.2 ⟨Finsupp.mem_support_iff.2 (Nat.zero_lt_of_lt hs).ne',
      Finset.mem_univ _⟩, rfl⟩
  · intros
    rfl

/-- A sum over the child slots of an offspring vector is a sum over its support and over the
occurrences of each type. -/
theorem sum_slots_eq_sum_support {M : Type*} [AddCommMonoid M] (f : V →₀ ℕ) (g : V × ℕ → M) :
    ∑ s ∈ slots f, g s = ∑ S ∈ f.support, ∑ i : Fin (f S), g (S, i) :=
  Multiplicative.toAdd.injective (prod_slots_eq_prod_support (M := Multiplicative M) f
    fun s => Multiplicative.ofAdd (g s))

/-- The type of a node other than the root is the type of its last slot. -/
theorem typeAt_eq_getLast (R₀ : V) {u : Address V} (hu : u ≠ []) :
    typeAt R₀ u = (u.getLast hu).1 := by
  induction u generalizing R₀ with
  | nil => exact absurd rfl hu
  | cons s u ih =>
    obtain ⟨S, i⟩ := s
    rcases u with _ | ⟨t, u⟩
    · rfl
    · rw [typeAt_cons, ih S (List.cons_ne_nil t u), List.getLast_cons (List.cons_ne_nil t u)]

/-- The type of the ancestor at depth `j + 1` of a node is the type of the node's `j`-th slot. -/
theorem typeAt_take_succ (R₀ : V) {u : Address V} {j : ℕ} (hj : j < u.length) :
    typeAt R₀ (u.take (j + 1)) = u[j].1 := by
  induction u generalizing R₀ j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons s u ih =>
    obtain ⟨S, i⟩ := s
    rcases j with _ | j
    · rfl
    · rw [List.take_succ_cons, typeAt_cons, ih S (by simpa using hj)]
      rfl

/-- **Two children maps with the same tree**: if `c` and `c'` agree at the mark of every node of
the tree of `c'` from `T`, the two trees from `T` have the same nodes. -/
theorem isNode_iff_of_forall_isNode {c c' : ∀ R, P R → V →₀ ℕ} {T : V} {ω : Sample P}
    (h : ∀ v, IsNode c' T ω v →
      c (typeAt T v) (ω v (typeAt T v)) = c' (typeAt T v) (ω v (typeAt T v)))
    (v : Address V) : IsNode c T ω v ↔ IsNode c' T ω v := by
  induction v generalizing T ω with
  | nil => simp
  | cons s v ih =>
    obtain ⟨S, i⟩ := s
    have h0 : c T (ω [] T) = c' T (ω [] T) := h [] trivial
    rw [isNode_cons, isNode_cons, h0]
    exact and_congr_right fun hi => ih fun v' hv' => h ((S, i) :: v') ⟨hi, hv'⟩

/-! ### Products, sums and events over the generations -/

section Generations

variable [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}

/-- **Products over a generation are measurable**: for countably many types, measurable children
counts and measurable factors `h u`, the product of `h u` over the nodes `u` of generation `n` is a
measurable function of the sample. -/
@[to_additive /-- **Sums over a generation are measurable**: for countably many types, measurable
children counts and measurable terms `h u`, the sum of `h u` over the nodes `u` of generation `n` is
a measurable function of the sample. -/]
theorem measurable_prod_generation {M : Type*} [CommMonoid M] [MeasurableSpace M]
    [MeasurableMul₂ M] [Countable V] (hc : MeasurableChildren c) (n : ℕ) (R₀ : V)
    {h : Address V → Sample P → M} (hh : ∀ u, Measurable (h u)) :
    Measurable fun ω => ∏ u ∈ generation c n R₀ ω, h u ω :=
  measurable_apply_of_measurableSet_eq measurable_id
    (fun t => filtration.le n _ (measurableSet_generation_eq hc n R₀ t))
    (F := fun t ω => ∏ u ∈ t, h u ω) fun t => Finset.measurable_prod t fun u _ => hh u

omit [∀ R, MeasurableSpace (P R)] in
/-- Avoidance from generation `n` grows with `n`. -/
theorem avoidsFrom_mono (A : Set V) (R₀ : V) :
    Monotone fun n => (AvoidsFrom c A n R₀ : Set (Sample P)) :=
  fun _ _ hnm _ hω m hm => hω m (le_trans hnm hm)

/-- Every property of all nodes of generation `m` is an event. -/
theorem measurableSet_forall_mem_generation [Countable V] (hc : MeasurableChildren c) (m : ℕ)
    (R₀ : V) (p : Address V → Prop) :
    MeasurableSet {ω : Sample P | ∀ u ∈ generation c m R₀ ω, p u} := by
  have h : {ω : Sample P | ∀ u ∈ generation c m R₀ ω, p u} =
      ⋂ u, {ω | u ∈ generation c m R₀ ω → p u} := by
    ext ω; simp
  rw [h]
  refine MeasurableSet.iInter fun u => ?_
  have hm := filtration.le m _ (measurableSet_mem_generation hc m R₀ u)
  by_cases hp : p u
  · simp [hp]
  · convert hm.compl using 1
    ext ω
    simp [hp]

omit [∀ R, MeasurableSpace (P R)] in
/-- A sum over the generations `< n` is a sum over the nodes of depth `< n`. -/
theorem sum_range_sum_generation {M : Type*} [AddCommMonoid M] (n : ℕ) (R₀ : V) (ω : Sample P)
    (F : Address V → M) [DecidableEq (Address V)] :
    ∑ m ∈ range n, ∑ u ∈ generation c m R₀ ω, F u =
      ∑ u ∈ (range n).biUnion fun m => generation c m R₀ ω, F u := by
  refine (Finset.sum_biUnion fun m _ k _ hmk => Finset.disjoint_left.2 fun u hm hk => hmk ?_).symm
  rw [← length_of_mem_generation hm, ← length_of_mem_generation hk]

omit [∀ R, MeasurableSpace (P R)] in
/-- **Finitely many nodes carry a nonzero count** iff the partial sums of the count over the
generations are bounded. -/
theorem finite_setOf_isNode_ne_zero_iff (a : ∀ R, P R → ℕ) (R₀ : V) (ω : Sample P) :
    {u : Address V | IsNode c R₀ ω u ∧ a (typeAt R₀ u) (markAt R₀ ω u) ≠ 0}.Finite ↔
      ∃ N, ∀ n, ∑ m ∈ range n, ∑ u ∈ generation c m R₀ ω,
        a (typeAt R₀ u) (markAt R₀ ω u) ≤ N := by
  classical
  have hmem : ∀ n u, u ∈ (range n).biUnion (fun m => generation c m R₀ ω) ↔
      IsNode c R₀ ω u ∧ u.length < n := fun n u => by
    simp only [mem_biUnion, mem_range, mem_generation]
    exact ⟨fun ⟨m, hm, hl, hn⟩ => ⟨hn, hl ▸ hm⟩, fun ⟨hn, hl⟩ => ⟨_, hl, rfl, hn⟩⟩
  simp_rw [sum_range_sum_generation]
  constructor
  · intro hT
    refine ⟨∑ u ∈ hT.toFinset, a (typeAt R₀ u) (markAt R₀ ω u), fun n => ?_⟩
    rw [← Finset.sum_filter_ne_zero]
    refine Finset.sum_le_sum_of_subset fun u hu => ?_
    rw [mem_filter, hmem] at hu
    exact hT.mem_toFinset.2 ⟨hu.1.1, hu.2⟩
  · rintro ⟨N, hN⟩
    by_contra hT
    obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hT (N + 1)
    set n := F.sup List.length + 1
    have hsub : F ⊆ ((range n).biUnion fun m => generation c m R₀ ω) := fun u hu => (hmem n u).2
      ⟨(hF hu).1, Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hu)⟩
    have h1 : N + 1 ≤ ∑ u ∈ F, a (typeAt R₀ u) (markAt R₀ ω u) := by
      rw [← hcard, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun u hu => Nat.one_le_iff_ne_zero.2 (hF hu).2
    have h2 := (Finset.sum_le_sum_of_subset hsub).trans (hN n)
    omega

/-- The count over the generations `< n` is measurable. -/
theorem measurable_sum_range_sum_generation [Countable V] (hc : MeasurableChildren c)
    {a : ∀ R, P R → ℕ} (ha : ∀ R, Measurable (a R)) (n : ℕ) (R₀ : V) :
    Measurable fun ω : Sample P => ∑ m ∈ range n, ∑ u ∈ generation c m R₀ ω,
      a (typeAt R₀ u) (markAt R₀ ω u) :=
  Finset.measurable_sum _ fun m _ => measurable_sum_generation hc m R₀ fun u =>
    (ha _).comp ((measurable_markAt R₀ u).mono (filtration.le _) le_rfl)

/-- The event that no node of generation in `[n, m)` has its type in `A` is known at time `m`. -/
theorem measurableSet_forall_generation_Ico [Countable V] (hc : MeasurableChildren c)
    (A : Set V) (R₀ : V) (n m : ℕ) :
    MeasurableSet[filtration m]
      {ω : Sample P | ∀ k, n ≤ k → k < m → ∀ w ∈ generation c k R₀ ω, typeAt R₀ w ∉ A} := by
  rw [show {ω : Sample P | ∀ k, n ≤ k → k < m → ∀ w ∈ generation c k R₀ ω, typeAt R₀ w ∉ A} =
      ⋂ k, ⋂ (_ : n ≤ k), ⋂ (_ : k < m), ⋂ w,
        {ω | w ∈ generation c k R₀ ω → typeAt R₀ w ∉ A} by ext; simp]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun hk => MeasurableSet.iInter fun w => ?_
  have hm := filtration.mono hk.le _ (measurableSet_mem_generation hc k R₀ w)
  by_cases hA : typeAt R₀ w ∈ A
  · convert hm.compl using 1
    ext; simp [hA]
  · simp [hA]

section Eigen

variable {v : V → ℝ≥0∞} {ρ : ℝ≥0∞}

/-- The sum of `v` over generation `n` divided by `ρ ^ n` is known at time `n`. -/
theorem measurable_sum_generation_div [Countable V] (hc : MeasurableChildren c) (n : ℕ)
    (R₀ : V) :
    Measurable[filtration n] fun ω : Sample P =>
      (∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n :=
  measurable_apply_of_measurableSet_eq (Z := fun _ : Sample P => ()) measurable_const
    (measurableSet_generation_eq hc n R₀)
    (F := fun t (_ : Unit) => (∑ u ∈ t, v (typeAt R₀ u)) / ρ ^ n) fun _ => measurable_const

end Eigen

variable (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

/-- **The root split in sum form over the root's child slots**: for jointly measurable `H σ ≥ 0`
of the root's mark and of a sample, the subtree samples at the slots may be replaced by
independent copies of the sample. -/
theorem lintegral_sum_slots [Countable V] (hc : MeasurableChildren c) (R₀ : V)
    {H : V × ℕ → P R₀ → Sample P → ℝ≥0∞} (hH : ∀ σ, Measurable (Function.uncurry (H σ))) :
    ∫⁻ ω, ∑ σ ∈ slots (c R₀ (ω [] R₀)), H σ (ω [] R₀) (shift [σ] ω) ∂markArrayLaw μ =
      ∫⁻ x, ∑ σ ∈ slots (c R₀ x), ∫⁻ ω, H σ x ω ∂markArrayLaw μ ∂μ R₀ := by
  have hF : Measurable (Function.uncurry fun (y : ∀ R, P R) (η : V × ℕ → Sample P) =>
      ∑ σ ∈ slots (c R₀ (y R₀)), H σ (y R₀) (η σ)) :=
    measurable_apply_of_measurableSet_eq measurable_id
      (T := fun p : (∀ R, P R) × (V × ℕ → Sample P) => slots (c R₀ (p.1 R₀)))
      (fun t => ((measurable_pi_apply R₀).comp measurable_fst) (hc.measurableSet_eq R₀ slots t))
      (F := fun t p => ∑ σ ∈ t, H σ (p.1 R₀) (p.2 σ))
      fun t => Finset.measurable_sum t fun σ _ => (hH σ).comp
        (((measurable_pi_apply R₀).comp measurable_fst).prodMk
          ((measurable_pi_apply σ).comp measurable_snd))
  rw [lintegral_rootSplit μ (F := fun y η => ∑ σ ∈ slots (c R₀ (y R₀)), H σ (y R₀) (η σ)) hF]
  have hinner : ∀ y : ∀ R, P R, ∫⁻ η, ∑ σ ∈ slots (c R₀ (y R₀)), H σ (y R₀) (η σ)
      ∂Measure.infinitePi (fun _ : V × ℕ => markArrayLaw μ) =
        ∑ σ ∈ slots (c R₀ (y R₀)), ∫⁻ ω, H σ (y R₀) ω ∂markArrayLaw μ := fun y => by
    rw [lintegral_finsetSum (f := fun σ (η : V × ℕ → Sample P) => H σ (y R₀) (η σ)) _
      fun σ _ => (hH σ).comp (measurable_const.prodMk (measurable_pi_apply σ))]
    exact Finset.sum_congr rfl fun σ _ =>
      (measurePreserving_eval_infinitePi (fun _ => markArrayLaw μ) σ).lintegral_comp
        ((hH σ).comp measurable_prodMk_left)
  simp_rw [hinner]
  have hG : Measurable fun x : P R₀ => ∑ σ ∈ slots (c R₀ x), ∫⁻ ω, H σ x ω ∂markArrayLaw μ :=
    measurable_apply_of_measurableSet_eq measurable_id (hc.measurableSet_eq R₀ slots)
      (F := fun t x => ∑ σ ∈ t, ∫⁻ ω, H σ x ω ∂markArrayLaw μ)
      fun t => Finset.measurable_sum t fun σ _ => (hH σ).lintegral_prod_right'
  exact (measurePreserving_eval_infinitePi μ R₀).lintegral_comp hG

/-- **The avoidance probability lies in `[0, 1]`**: the probability that no node of the tree from
`S` has its type in `A`, read in `ℝ`, is between `0` and `1`. -/
theorem toReal_measure_avoids_mem_Icc (A : Set V) (S : V) :
    0 ≤ (markArrayLaw μ (AvoidsFrom c A 0 S)).toReal ∧
      (markArrayLaw μ (AvoidsFrom c A 0 S)).toReal ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact prob_le_one)⟩

end Generations

end MarkedGaltonWatson

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} {c : ∀ R, P R → V →₀ ℕ}

/-- **An empty generation is a zero generation vector**: generation `n` of the tree from `R₀`
is empty exactly when its generation vector is zero. -/
theorem generationVector_eq_zero_iff (n : ℕ) (R₀ : V) (ω : Sample P) :
    generationVector c n R₀ ω = 0 ↔ generation c n R₀ ω = ∅ := by
  refine ⟨fun h => ?_, fun h => by rw [generationVector, h, Finset.sum_empty]⟩
  by_contra hne
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have h1 := congrArg (fun f : V →₀ ℕ => f (typeAt R₀ u)) h
  simp only [generationVector, Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply,
    Finset.sum_eq_zero_iff] at h1
  simpa using h1 u hu

end MarkedGaltonWatson
