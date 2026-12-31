/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.Merge
public import PricedGrammars.StructureChange.SplitGrammar

/-!
# Duplicating one rule by a copy-aware occurrence assignment

An *occurrence* is a pair (production, reference). *Duplicating* a rule `A` by a finite
nonempty copy set `F` replaces `A` by copies `A_j`, `j ∈ F`, each carrying `A`'s production
list, and relabels every occurrence of `A`. Two kinds of occurrence are relabelled
differently, and this difference is the whole content of the file:

* an occurrence of `A` in a production of **another** rule goes to the copy an assignment
  `featOut` names — a function of the occurrence alone;
* an occurrence of `A` in one of **`A`'s own** productions, read in the copy `A_j`, goes to
  the copy `featSelf` names — a function of the occurrence **and of the copy it is read in**,
  that is, a map from copies to copies. The identity map makes every copy reference itself.

No production count changes: a copy carries `A`'s productions, and multiplicities toward the
rules other than `A` are untouched. A *split* is the special case in which the self-assignment
does not read the copy, so the whole assignment is a feature of the parent occurrence.
`SplitGrammar.splitGraph` is copy-constant by construction and therefore cannot express the
copy-aware case (its reference labelling reads the base rule of a copy, not the copy).

Forgetting copies is the arrow back onto the original grammar. It is a coarsening with
identity production maps, and this file packages it as a `Merge` and proves it is a
bisimulation merge: the inverse of a duplication is the merge of its copies.

## Main definitions

* `Skeleton.forgetCopies` — the map from the duplicated rule alphabet
  `SplitGrammar.SplitRule V A F = {v // v ≠ A} ⊕ F` back to `V` (the library's
  `SplitGrammar.splitBase`).
* `Skeleton.dupFeat` — the copy an occurrence of `A` is sent to, read in a given rule of
  the duplicated alphabet: `featOut` in a production of another rule, `featSelf … j` in a
  production of the copy `A_j`.
* `Skeleton.dupLab` — the rule of the duplicated alphabet a reference is relabelled to:
  a reference to `A` goes to the copy `dupFeat` names, every other reference keeps its own rule.
* `Skeleton.duplicate` — **the duplicated grammar**: a copy carries `A`'s production
  list and its costs, and a production's multiplicity at a rule of the new alphabet counts the
  references `dupLab` sends there.
* `Skeleton.dupStart` — the start of the duplicated grammar (`A ≠ s`, so the start is
  not copied).
* `Skeleton.IsSplit` — the self-assignment does not read the copy.
* `Skeleton.split` — the duplication of `A` by an occurrence feature, the special case
  that `IsSplit` names.
* `Skeleton.duplicationCoarsening`, `Skeleton.duplicationMerge` — forgetting
  copies, as a `GrammarCoarsening.Coarsening` and as a `Merge`.

## Main results

* `duplicate_n`, `duplicate_cost` — **the production list is preserved**: a rule of the
  duplicated alphabet has the production count and the costs of the rule it forgets to.
* `split_eq_splitGraph` — the split of a rule by an occurrence feature is
  `SplitGrammar.splitGraph`.
* `duplicate_mult_inl` — **the multiplicity toward a rule other than `A` is unchanged**.
* `duplicate_mult_inr` — the multiplicity toward the copy `k` counts the references to `A` that the
  assignment sends to `k`; `duplicate_mult_inr_of_inr` reads it off `featSelf` in a production
  of a copy.
* `sum_duplicate_mult_copies` — **the multiplicities toward all copies sum to the original
  multiplicity toward `A`**.
* `duplicate_mult_inr_eq` — when no production of `A` references `A`, any two copies of `A` have
  the same multiplicities at every production and every rule of the new alphabet.
* `duplicationMerge_isBisimulation` — **forgetting copies is a bisimulation merge**;
  `duplicationMerge_toCoarsening` — its coarsening is the forgetting arrow.

## Modeling decisions

* **The carrier is the library's split carrier.** `SplitGrammar.SplitRule V A F =
  {v : V // v ≠ A} ⊕ F` and `SplitGrammar.splitBase` are reused unchanged, so the duplicated
  grammar of this file and the split grammar of `SplitGrammar` live on the same rule alphabet
  with the same forgetting map.
* **Assignments are carried on all references, read where they matter.** `featOut` is a function on
  every reference of every production, read only at the references to `A` and only in
  productions of rules other than `A`; `featSelf` is a function on the references of `A`'s own
  productions. This follows the convention of `SplitGrammar` and removes a transport along an
  equality of rules from every statement.
* **Why `SplitGrammar.refineGraph` is not reused.** It reads its reference labelling at the *base*
  rule of a fine rule, so a copy `A_j` and a copy `A_{j'}` relabel the same reference of the same
  production of `A` identically. The copy-aware assignment is exactly the labelling that is
  allowed to differ between them, so `dupLab` is indexed by the fine rule.
* **No charge, no shares, no probabilities.** A duplication is a skeleton operation. The costs
  are inherited production by production; nothing here charges the new grammar, lifts a share
  vector or reads a law.
* **The start.** The duplicated rule is required to differ from the start only where the start
  is needed — in `dupStart` and in the merge, whose start fiber must be a singleton.

## Junk values

* `dupFeat` and `dupLab` are total: at a reference whose rule is not `A` the value of `featOut` or
  `featSelf` is computed and discarded, and `dupLab` returns the reference's own rule.
* `duplicate` follows `SplitGrammar.refineGraph`'s convention that a multiplicity is a
  cardinality of a fiber of the labelling, so a rule of the new alphabet that no reference is sent
  to has multiplicity `0` there, with no case split.

## Scope

Objects, definitional lemmas and multiplicity counts, together with the bisimulation property of
the forgetting merge. Nothing here proves that the duplicated grammar is admissible, productive or
preconditioned, that the duplication is cut-preserving, that the tree map is a bijection, that
solved charges, shares, charges or pricings transport across the forgetting merge, or that a
bisimulation merge with singleton fibres off one component is a duplication (that direction needs
the merged grammar's production maps as data and is not built here). No multiplicity statement
specific to a split (`IsSplit`, `split`) is proved beyond its identity with
`SplitGrammar.splitGraph`.

## Tags

duplication, split, copy, occurrence assignment, bisimulation merge, forgetting copies
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening SplitGrammar

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Forgetting copies -/

/-- **Forgetting copies**: a rule of the duplicated alphabet other than a copy is itself, and
every copy of `A` forgets to `A`. This is the library's `SplitGrammar.splitBase`, named here for
the statements that read it as the inverse of a duplication. -/
def forgetCopies (A : V) (F : Type*) : SplitRule V A F → V := splitBase A F

omit [Fintype V] [DecidableEq V] in
/-- An uncopied rule forgets to itself. -/
@[simp] theorem forgetCopies_inl (A : V) (F : Type*) (v : {v : V // v ≠ A}) :
    forgetCopies A F (Sum.inl v) = v.1 := rfl

omit [Fintype V] [DecidableEq V] in
/-- Every copy forgets to the duplicated rule. -/
@[simp] theorem forgetCopies_inr (A : V) (F : Type*) (j : F) :
    forgetCopies A F (Sum.inr j : SplitRule V A F) = A := rfl

omit [Fintype V] [DecidableEq V] in
/-- Forgetting copies is surjective as soon as there is a copy. -/
theorem forgetCopies_surjective (A : V) {F : Type*} [Nonempty F] :
    Function.Surjective (forgetCopies A F) := fun R => by
  by_cases h : R = A
  · exact ⟨Sum.inr (Classical.arbitrary F), h.symm⟩
  · exact ⟨Sum.inl ⟨R, h⟩, rfl⟩

/-! ### The copy-aware occurrence assignment -/

variable {G : Skeleton V}

/-- **The copy an occurrence of the duplicated rule is sent to**, read in a rule `R'` of the
duplicated alphabet: in a production of another rule it is the value of `featOut` at the
occurrence; in a production of the copy `A_j` it is the value of `featSelf` at the occurrence
and at `j`. -/
def dupFeat (G : Skeleton V) (A : V) {F : Type*}
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) :
    ∀ (R' : SplitRule V A F) (p : G.Production (forgetCopies A F R')),
      (Σ S : V, Fin (G.mult (forgetCopies A F R') p S)) → F
  | Sum.inl R, p, x => featOut R.1 p x
  | Sum.inr j, p, x => featSelf p x j

omit [DecidableEq V] in
/-- In a production of a rule other than the duplicated one, the assignment is `featOut`. -/
@[simp] theorem dupFeat_inl (G : Skeleton V) (A : V) {F : Type*}
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (R : {v : V // v ≠ A}) (p : G.Production R.1) (x : Σ S : V, Fin (G.mult R.1 p S)) :
    dupFeat G A featOut featSelf (Sum.inl R) p x = featOut R.1 p x := rfl

omit [DecidableEq V] in
/-- In a production read in the copy `A_j`, the assignment is `featSelf` at `j`. -/
@[simp] theorem dupFeat_inr (G : Skeleton V) (A : V) {F : Type*}
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (j : F) (p : G.Production A) (x : Σ S : V, Fin (G.mult A p S)) :
    dupFeat G A featOut featSelf (Sum.inr j) p x = featSelf p x j := rfl

/-- **The relabelling of a reference** by a duplication: a reference to the duplicated
rule goes to the copy the assignment names, and every other reference keeps its own rule. -/
def dupLab (G : Skeleton V) (A : V) {F : Type*}
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (R' : SplitRule V A F) (p : G.Production (forgetCopies A F R'))
    (x : Σ S : V, Fin (G.mult (forgetCopies A F R') p S)) : SplitRule V A F :=
  if h : x.1 = A then Sum.inr (dupFeat G A featOut featSelf R' p x) else Sum.inl ⟨x.1, h⟩

/-- The relabelling of a reference, unfolded. -/
theorem dupLab_apply (G : Skeleton V) (A : V) {F : Type*}
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (R' : SplitRule V A F) (p : G.Production (forgetCopies A F R'))
    (x : Σ S : V, Fin (G.mult (forgetCopies A F R') p S)) :
    dupLab G A featOut featSelf R' p x
      = if h : x.1 = A then Sum.inr (dupFeat G A featOut featSelf R' p x)
        else Sum.inl ⟨x.1, h⟩ := rfl

/-- **The relabelling respects rules**: a reference is relabelled to a rule of the duplicated
alphabet lying over the reference's own rule. -/
theorem forgetCopies_dupLab (G : Skeleton V) (A : V) {F : Type*}
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (R' : SplitRule V A F) (p : G.Production (forgetCopies A F R'))
    (x : Σ S : V, Fin (G.mult (forgetCopies A F R') p S)) :
    forgetCopies A F (dupLab G A featOut featSelf R' p x) = x.1 := by
  rw [dupLab_apply]
  by_cases h : x.1 = A
  · rw [dif_pos h, forgetCopies_inr, h]
  · rw [dif_neg h, forgetCopies_inl]

/-! ### The duplicated grammar -/

/-- **The duplicated grammar.** The rule `A` is replaced by one copy per element of `F`; each
copy carries `A`'s production list and its costs, and a production's multiplicity at a rule of
the new alphabet counts the references the relabelling sends there. -/
noncomputable def duplicate (G : Skeleton V) (A : V) (F : Type*) [Fintype F]
    [DecidableEq F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) :
    Skeleton (SplitRule V A F) where
  Production := fun R' => G.Production (forgetCopies A F R')
  eFin := fun R' => G.eFin (forgetCopies A F R')
  nonempty := fun _ => inferInstance
  mult := fun R' p S' =>
    Fintype.card {x : Σ S : V, Fin (G.mult (forgetCopies A F R') p S) //
      dupLab G A featOut featSelf R' p x = S'}
  cost := fun R' p => G.cost (forgetCopies A F R') p
  cost_nonneg := fun R' p => G.cost_nonneg (forgetCopies A F R') p

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- **The production count is preserved under forgetting copies**: no production count
changes. -/
@[simp] theorem duplicate_n (G : Skeleton V) (A : V)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (R' : SplitRule V A F) :
    (duplicate G A F featOut featSelf).n R' = G.n (forgetCopies A F R') := rfl

/-- **Costs are inherited**: a production of a copy costs what it costs in the original. -/
@[simp] theorem duplicate_cost (G : Skeleton V) (A : V)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (R' : SplitRule V A F) (p : G.Production (forgetCopies A F R')) :
    (duplicate G A F featOut featSelf).cost R' p = G.cost (forgetCopies A F R') p := rfl

/-- **The multiplicity toward a rule other than the duplicated one is unchanged.** -/
theorem duplicate_mult_inl (G : Skeleton V) (A : V)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (R' : SplitRule V A F) (p : G.Production (forgetCopies A F R')) (S : {v : V // v ≠ A}) :
    (duplicate G A F featOut featSelf).mult R' p (Sum.inl S)
      = G.mult (forgetCopies A F R') p S.1 := by
  have hcard : (duplicate G A F featOut featSelf).mult R' p (Sum.inl S)
      = Fintype.card {x : Σ T : V, Fin (G.mult (forgetCopies A F R') p T) // x.1 = S.1} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    rw [dupLab_apply]
    by_cases h : x.1 = A
    · rw [dif_pos h]
      exact ⟨fun hx => absurd hx (by simp), fun hx => absurd (hx ▸ h) S.2⟩
    · rw [dif_neg h]
      exact ⟨fun hx => congrArg Subtype.val (Sum.inl.inj hx),
        fun hx => congrArg Sum.inl (Subtype.ext hx)⟩
  rw [hcard, card_refAt]

/-- **The multiplicity toward a copy counts the occurrences of the duplicated rule the
assignment sends to that copy.** -/
theorem duplicate_mult_inr (G : Skeleton V) (A : V)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (R' : SplitRule V A F) (p : G.Production (forgetCopies A F R')) (k : F) :
    (duplicate G A F featOut featSelf).mult R' p (Sum.inr k)
      = Fintype.card {x : Σ S : V, Fin (G.mult (forgetCopies A F R') p S) //
          x.1 = A ∧ dupFeat G A featOut featSelf R' p x = k} := by
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  rw [dupLab_apply]
  by_cases h : x.1 = A
  · rw [dif_pos h]
    exact ⟨fun hx => ⟨h, Sum.inr.inj hx⟩, fun hx => congrArg Sum.inr hx.2⟩
  · rw [dif_neg h]
    exact ⟨fun hx => absurd hx (by simp), fun hx => absurd hx.1 h⟩

/-- **An occurrence of the duplicated rule in one of its own productions, read in the copy `A_j`,
goes to the copy `featSelf … j` names**: the multiplicity of a production of `A_j` toward the copy
`A_k` is the number of occurrences of `A` that `featSelf` at `j` sends to `k`. -/
theorem duplicate_mult_inr_of_inr (G : Skeleton V) (A : V)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (j : F) (p : G.Production A) (k : F) :
    (duplicate G A F featOut featSelf).mult (Sum.inr j) p (Sum.inr k)
      = Fintype.card {x : Σ S : V, Fin (G.mult A p S) // x.1 = A ∧ featSelf p x j = k} :=
  duplicate_mult_inr G A featOut featSelf (Sum.inr j) p k

/-- **The multiplicities toward all copies sum to the original multiplicity toward the
duplicated rule**: a duplication redistributes the occurrences of `A` among the copies and
creates none. -/
theorem sum_duplicate_mult_copies (G : Skeleton V) (A : V)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (R' : SplitRule V A F) (p : G.Production (forgetCopies A F R')) :
    ∑ k : F, (duplicate G A F featOut featSelf).mult R' p (Sum.inr k)
      = G.mult (forgetCopies A F R') p A := by
  classical
  set T := Σ S : V, Fin (G.mult (forgetCopies A F R') p S) with hT
  set L : T → F := fun x => dupFeat G A featOut featSelf R' p x with hL
  have hstep : ∀ k : F, (duplicate G A F featOut featSelf).mult R' p (Sum.inr k)
      = (((Finset.univ : Finset T).filter fun x => x.1 = A).filter fun x => L x = k).card := by
    intro k
    rw [duplicate_mult_inr G A featOut featSelf R' p k, Fintype.card_subtype,
      Finset.filter_filter]
  rw [Finset.sum_congr rfl fun k _ => hstep k,
    ← Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_univ (L x),
    ← Fintype.card_subtype]
  exact card_refAt G p A

/-! ### The start of a duplicated grammar -/

/-- **The start of the duplicated grammar.** The duplicated rule differs from the start, so the
start is not copied and keeps its own name. -/
def dupStart (A : V) (F : Type*) {s : V} (hs : s ≠ A) : SplitRule V A F := Sum.inl ⟨s, hs⟩

omit [Fintype V] [DecidableEq V] in
/-- The start of the duplicated grammar forgets to the start. Here the duplicated rule is not the
start. -/
@[simp] theorem forgetCopies_dupStart (A : V) (F : Type*) {s : V} (hs : s ≠ A) :
    forgetCopies A F (dupStart A F hs) = s := rfl

omit [Fintype V] [DecidableEq V] in
/-- **Only the start lies over the start**: the fiber of the forgetting map over the start is a
singleton. Here the duplicated rule is not the start. -/
theorem dupStart_fiber (A : V) (F : Type*) {s : V} (hs : s ≠ A) (R' : SplitRule V A F)
    (h : forgetCopies A F R' = forgetCopies A F (dupStart A F hs)) : R' = dupStart A F hs := by
  cases R' with
  | inl v => exact congrArg Sum.inl (Subtype.ext h)
  | inr j => exact absurd h.symm hs

/-! ### Splits: the assignment that does not read the copy -/

/-- **A duplication is a split** when its self-assignment does not read the copy the occurrence
is being read in — that is, when the whole occurrence assignment is a feature of the parent
production. -/
def IsSplit (A : V) {F : Type*}
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) : Prop :=
  ∀ (p : G.Production A) (x : Σ S : V, Fin (G.mult A p S)) (j k : F), featSelf p x j = featSelf p x
      k

/-- **The split of a rule by an occurrence feature**: the duplication whose assignment, in the
copies' own productions as well as elsewhere, reads the occurrence alone. -/
noncomputable def split (G : Skeleton V) (A : V) (F : Type*) [Fintype F] [DecidableEq F]
    (feat : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F) :
    Skeleton (SplitRule V A F) :=
  duplicate G A F feat fun p x _ => feat A p x

/-- **The split is the split grammar**: the duplication of `A` by an occurrence feature is the
refinement of `G` by the feature's reference labelling, `SplitGrammar.splitGraph`, on the same
rules, with the same productions, multiplicities and costs. -/
theorem split_eq_splitGraph (G : Skeleton V) (A : V) (F : Type*) [Fintype F] [DecidableEq F]
    (feat : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F) :
    G.split A F feat = splitGraph G A feat := by
  unfold split duplicate splitGraph refineGraph
  congr 1
  funext R' p S'
  rcases R' with R | j <;> exact Fintype.card_congr (Equiv.refl _)

/-! ### Forgetting copies is a bisimulation merge -/

/-- **The arrow that forgets the copies**, as a coarsening: its rule map is
`forgetCopies`, its production maps are identities (a copy's productions *are* the duplicated
rule's), and its reference bijection is the fiber presentation of the relabelling. -/
noncomputable def duplicationCoarsening (G : Skeleton V) (A : V) (F : Type*) [Fintype F]
    [DecidableEq F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) :
    Coarsening (duplicate G A F featOut featSelf) G where
  vmap := forgetCopies A F
  emap := fun _ p => p
  ref := fun R' p => fiberFinEquiv (dupLab G A featOut featSelf R' p)
  ref_fst := fun R' p x => forgetCopies_dupLab G A featOut featSelf R' p x

/-- The forgetting arrow's rule map is `forgetCopies`. -/
@[simp] theorem duplicationCoarsening_vmap (G : Skeleton V) (A : V)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (R' : SplitRule V A F) :
    (duplicationCoarsening G A F featOut featSelf).vmap R' = forgetCopies A F R' := rfl

/-- The forgetting arrow acts as the identity on productions. -/
@[simp] theorem duplicationCoarsening_emap (G : Skeleton V) (A : V)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (R' : SplitRule V A F) (p : (duplicate G A F featOut featSelf).Production R') :
    (duplicationCoarsening G A F featOut featSelf).emap R' p = p := rfl

/-- **Forgetting copies, as a merge** (`Merge`) of the duplicated grammar onto the original: the
rule map is onto, only the start lies over the start, and every production of the original is the
image of a production of the duplicated grammar. Here the duplicated rule is not the start. -/
noncomputable def duplicationMerge (G : Skeleton V) (A : V) (F : Type*) [Fintype F]
    [DecidableEq F] [Nonempty F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    {s : V} (hs : s ≠ A) :
    Merge (duplicate G A F featOut featSelf) (dupStart A F hs) G where
  toCoarsening := duplicationCoarsening G A F featOut featSelf
  vmap_surjective := forgetCopies_surjective A
  start_fiber := fun R' h => dupStart_fiber A F hs R' h
  emap_onto := fun R q => by
    by_cases h : R = A
    · subst h
      exact ⟨Sum.inr (Classical.arbitrary F), q, rfl⟩
    · exact ⟨Sum.inl ⟨R, h⟩, q, rfl⟩

/-- **Forgetting the copies of a duplication is a bisimulation merge**: every production map is a
bijection, because a copy carries exactly the duplicated rule's production list. This is the inverse
of a duplication, in the sense of `Merge`. Here the duplicated rule is not the start. -/
theorem duplicationMerge_isBisimulation (G : Skeleton V) (A : V) (F : Type*) [Fintype F]
    [DecidableEq F] [Nonempty F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    {s : V} (hs : s ≠ A) :
    (duplicationMerge G A F featOut featSelf hs).IsBisimulation :=
  fun _ => Function.bijective_id

/-- **The duplication merge's coarsening is the forgetting arrow.** Here the duplicated rule is not
the start. -/
theorem duplicationMerge_toCoarsening {V : Type*} [Fintype V] [DecidableEq V] {F : Type*}
    [Fintype F] [DecidableEq F] [Nonempty F] (G : PricedGrammars.Skeleton V)
    {s : V} (A : V) (hs : s ≠ A)
    (featOut : (R : V) → (p : G.Production R) → (S : V) × Fin (G.mult R p S) → F)
    (featSelf : (p : G.Production A) → (S : V) × Fin (G.mult A p S) → F → F) :
    (G.duplicationMerge A F featOut featSelf hs).toCoarsening =
      G.duplicationCoarsening A F featOut featSelf :=
  rfl

/-- **Copies of a rule that does not reference itself have the same multiplicities.** A copy's
references to another rule are the rule's own, and it has none to any copy. -/
theorem duplicate_mult_inr_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {F : Type*} [Fintype F] [DecidableEq F] (A : V)
    (featOut : (R : V) → (p : G.Production R) → (S : V) × Fin (G.mult R p S) → F)
    (featSelf : (p : G.Production A) → (S : V) × Fin (G.mult A p S) → F → F)
    (hA : ∀ (p : G.Production A), G.mult A p A = (0 : ℕ)) (j k : F) (p : G.Production A)
    (y : PricedGrammars.SplitGrammar.SplitRule V A F) : (G.duplicate A F featOut
    featSelf).mult (Sum.inr j) p y = (G.duplicate A F featOut featSelf).mult (Sum.inr k) p y := by
  rcases y with S | i
  · exact (duplicate_mult_inl G A featOut featSelf (Sum.inr j) p S).trans
      (duplicate_mult_inl G A featOut featSelf (Sum.inr k) p S).symm
  · have h0 : ∀ l : F, (duplicate G A F featOut featSelf).mult (Sum.inr l) p (Sum.inr i) = 0 :=
      fun l => (Finset.sum_eq_zero_iff.mp
        ((sum_duplicate_mult_copies G A featOut featSelf (Sum.inr l) p).trans (hA p)))
        i (Finset.mem_univ i)
    rw [h0, h0]

end Skeleton

end PricedGrammars
