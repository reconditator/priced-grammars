/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarIso
public import PricedGrammars.StructureChange.GrammarOps

/-!
# Records that make a deletion of skeleton reversible

A skeleton operation that deletes something is undone by putting the deleted thing back, and the
thing can only be put back if the operation wrote it down. This file supplies the records and the
inverse skeleton operations for the four deletions the operations perform — a mask (or
kept set) deletes productions, a restriction deletes rules together with productions, a fresh
start and the summands under it are deleted wholesale, a composition deletes the substituted
rule — and proves, for each, that the inverse applied to the changed skeleton returns the
skeleton one started from.

An inverse is a skeleton operation, not itself one of the operations: reinstating a recorded
production list and deleting a fresh start are not masks, restrictions, unions or compositions.
Since the pricing is a function of the skeleton, the charge and the shares, returning the skeleton
is the whole of the round trip; no solved charge, share or probability is read anywhere in this
file.

## Main definitions

* `ChangeRecord.DeletedProductions`, `ChangeRecord.unmask` — the productions a kept set deleted
  at each rule, with their reference multisets and costs, and the skeleton with them put back.
* `ChangeRecord.maskRecord` — the record a kept set `A` on `G` writes: at each rule, the
  productions outside `A`.
* `ChangeRecord.RuleRecord`, `ChangeRecord.reinstateRules` — the rules a deletion removed, with
  their production lists and the references into them, and the skeleton with those rules put back
  beside the survivors.
* `ChangeRecord.RestrictionRecord`, `ChangeRecord.reinstate`, `ChangeRecord.restrictionRecord` —
  the record of a restriction to the productive part (deleted rules and deleted productions), the
  inverse, and the record the restriction of `G` at a productive start writes.
* `ChangeRecord.deleteStart`, `ChangeRecord.sigmaSummand`, `ChangeRecord.unionSummand` — deleting
  a fresh start rule, keeping one summand of a disjoint sum, and both at once.
* `ChangeRecord.CompositionRecord`, `ChangeRecord.cutAt`, `ChangeRecord.compositionRecord` — the
  substituted rule's production list with the redirected references, cutting at the substituted
  rule, and the record a composition writes.
* `ChangeRecord.restoredRule`, `ChangeRecord.restoredComposeRule` — the rules of a skeleton whose
  deleted rules have been put back, read as the rules of the original.

## Main results

* `ChangeRecord.unmaskMaskIso`, `ChangeRecord.unmask_maskSub_cost` — **unmasking the kept set of
  `G` by its own record returns `G`**: an isomorphism (the rules unchanged, the productions of a
  rule matched by "kept, then deleted", multiplicities equal through the match) whose production
  bijections also preserve the traversal-cost surcharge.
* `ChangeRecord.reinstateRestrictionIso`, `ChangeRecord.reinstate_restriction_cost` — **the
  restriction to the productive part at a productive start, with its deleted rules and deleted
  productions put back, is `G`**, in the same sense.
* `ChangeRecord.deleteStart_addStart` — **deleting a fresh start returns the skeleton it was
  added to**, as an equality of skeletons.
* `ChangeRecord.unionSummandIso`, `ChangeRecord.unionSummand_unionGraph_cost` — **deleting a
  union's fresh start and its other summands returns the summand kept**.
* `ChangeRecord.cutAtComposeIso`, `ChangeRecord.cutAt_composeGraph_cost` — **cutting a
  composition at the substituted rule and reinstating the recorded production list returns the
  grammar substituted into**.
* `ChangeRecord.unmask_maskSub_n`, `ChangeRecord.reinstate_restriction_n`,
  `ChangeRecord.unionSummand_unionGraph_n`, `ChangeRecord.cutAt_composeGraph_n` — each round trip
  restores the production count of every rule.

## Modeling decisions

* **A record is exactly what the inverse needs.** `DeletedProductions` carries a deleted
  production's reference multiset and its cost and nothing else; `RuleRecord` carries a deleted
  rule's production list (nonempty, as a rule of a skeleton is: the field `nonempty`), the
  references of those productions, and the references of the surviving productions into the
  deleted rules. Neither carries a charge, a share, a solved
  charge or a probability: the pricing is re-solved from the returned skeleton.
* **Sum types rather than casts.** Putting deleted productions back gives a rule the production
  type `kept ⊕ deleted`, and putting deleted rules back gives the rule type `surviving ⊕ deleted`.
  A round trip is therefore stated through an explicit equivalence of rule types and, at each
  rule, an explicit equivalence of production types — never through a transport of a type
  equality.
* **Two stages, in order.** The restriction to the productive part, formed at a productive start,
  deletes the productions referencing a non-productive rule and the rules not reached from the
  start along the kept productions, so its inverse reinstates the rules first and the productions
  second; the record has one field for each stage, and the production field is indexed by the
  rules of the intermediate skeleton. A deleted rule is recorded with its whole production list
  in the rule field, and the production field is empty at it: the deleted productions it records
  are those of the surviving rules.
* **The references a composition redirected.** A composition sends every reference to the deleted
  rule to the start of the grammar substituted in. The record keeps the original counts, so the
  inverse restores the references without reading the composed skeleton's start.

## Junk values

* `deleteStart`, `sigmaSummand` and `leftSummand` read only the part of the skeleton they keep;
  at a skeleton that is not of the shape they invert they are still total, and simply forget
  everything outside that part.
* A record whose fields do not describe an actual deletion still yields a skeleton; the round-trip
  statements are about the records the operations write, which is where the fields are fixed.

## Scope

Skeletons only. Nothing here proves that a reinstated skeleton is admissible, productive,
preconditioned or has any charge or pricing property; that the round trip carries a charge, shares
or a law; that the inverses commute with one another; or that a duplication, lift, annotation,
constraint or depth limit is inverted (those inverses are a bisimulation merge, a deletion of a
lifted production and a forgetting of values, which are not built here). The union round trip
returns one summand of a union, not a statement about the other summands' pricings.

## Tags

skeleton, mask, restriction, union, composition, record, inverse, round trip
-/

@[expose] public section

namespace PricedGrammars

namespace ChangeRecord

/-! ### Reinstating deleted productions -/

/-- **The productions a deletion removed at each rule**, with their reference multisets and
their traversal-cost surcharges: the data an inverse needs in order to put them back. -/
structure DeletedProductions (U : Type) [Fintype U] where
  /-- The productions deleted at a rule. -/
  Del : U → Type
  /-- Only finitely many productions are deleted at a rule. -/
  delFin : ∀ R, Fintype (Del R)
  /-- The reference multiset of a deleted production. -/
  delMult : ∀ R, Del R → U → ℕ
  /-- The traversal-cost surcharge of a deleted production. -/
  delCost : ∀ R, Del R → ℝ
  /-- Surcharges are nonnegative, as a skeleton requires. -/
  delCost_nonneg : ∀ R d, 0 ≤ delCost R d

variable {U : Type} [Fintype U]

/-- **Unmasking**: the skeleton `H` with the recorded productions put back, so that a rule's
productions are those `H` has followed by those the record carries. -/
def unmask (H : Skeleton U) (r : DeletedProductions U) : Skeleton U where
  Production R := H.Production R ⊕ r.Del R
  eFin R := letI := H.eFin R; letI := r.delFin R; inferInstance
  nonempty _ := inferInstance
  mult R p S := Sum.elim (fun q => H.mult R q S) (fun d => r.delMult R d S) p
  cost R p := Sum.elim (fun q => H.cost R q) (fun d => r.delCost R d) p
  cost_nonneg R p := by
    cases p with
    | inl q => exact H.cost_nonneg R q
    | inr d => exact r.delCost_nonneg R d

/-- A kept production of an unmasked skeleton has the multiplicities it had. -/
@[simp]
theorem unmask_mult_inl (H : Skeleton U) (r : DeletedProductions U) (R : U)
    (q : H.Production R) (S : U) : (unmask H r).mult R (Sum.inl q) S = H.mult R q S := rfl

/-- A reinstated production has the multiplicities the record carries. -/
@[simp]
theorem unmask_mult_inr (H : Skeleton U) (r : DeletedProductions U) (R : U)
    (d : r.Del R) (S : U) : (unmask H r).mult R (Sum.inr d) S = r.delMult R d S := rfl

/-- A kept production of an unmasked skeleton has the surcharge it had. -/
@[simp]
theorem unmask_cost_inl (H : Skeleton U) (r : DeletedProductions U) (R : U)
    (q : H.Production R) : (unmask H r).cost R (Sum.inl q) = H.cost R q := rfl

/-- A reinstated production has the surcharge the record carries. -/
@[simp]
theorem unmask_cost_inr (H : Skeleton U) (r : DeletedProductions U) (R : U)
    (d : r.Del R) : (unmask H r).cost R (Sum.inr d) = r.delCost R d := rfl

/-! ### The record of a kept set, and its round trip -/

variable {V : Type} [Fintype V]

/-- **The record a kept set writes**: at each rule, the productions of `G` the kept set `A` leaves
out, with the reference multisets and the surcharges they carry in `G`. -/
noncomputable def maskRecord (G : Skeleton V) (A : ∀ R, Finset (G.Production R)) :
    DeletedProductions V where
  Del R := {p : G.Production R // p ∉ A R}
  delFin R := Fintype.ofInjective (fun d : {p : G.Production R // p ∉ A R} => d.1)
      Subtype.val_injective
  delMult R d S := G.mult R d.1 S
  delCost R d := G.cost R d.1
  delCost_nonneg R d := G.cost_nonneg R d.1

/-- **The productions of `G` at a rule, read as kept then deleted**: the equivalence through which
the round trip of a kept set is stated. -/
noncomputable def unmaskEquiv (G : Skeleton V) (A : G.KeptSet) (R : V) :
    (unmask (G.maskSub A) (maskRecord G A)).Production R ≃ G.Production R :=
  letI : DecidablePred (· ∈ A R) := Classical.decPred _
  Equiv.sumCompl (· ∈ A R)

/-- A kept production is itself. -/
@[simp]
theorem unmaskEquiv_inl (G : Skeleton V) (A : G.KeptSet) (R : V)
    (q : (G.maskSub A).Production R) : unmaskEquiv G A R (Sum.inl q) = q.1 := rfl

/-- A reinstated production is the production the kept set left out. -/
@[simp]
theorem unmaskEquiv_inr (G : Skeleton V) (A : G.KeptSet) (R : V)
    (d : (maskRecord G A).Del R) : unmaskEquiv G A R (Sum.inr d) = d.1 := rfl

/-- **Multiplicities survive the round trip of a kept set**: an unmasked production has the
reference multiset of the production of `G` it is. -/
theorem unmask_maskSub_mult (G : Skeleton V) (A : G.KeptSet) (R : V)
    (p : (unmask (G.maskSub A) (maskRecord G A)).Production R) (S : V) :
    (unmask (G.maskSub A) (maskRecord G A)).mult R p S = G.mult R (unmaskEquiv G A R p) S := by
  cases p <;> rfl

/-- **Surcharges survive the round trip of a kept set.** -/
theorem unmask_maskSub_cost (G : Skeleton V) (A : G.KeptSet) (R : V)
    (p : (unmask (G.maskSub A) (maskRecord G A)).Production R) :
    (unmask (G.maskSub A) (maskRecord G A)).cost R p = G.cost R (unmaskEquiv G A R p) := by
  cases p <;> rfl

/-- **Production counts survive the round trip of a kept set.** -/
theorem unmask_maskSub_n (G : Skeleton V) (A : G.KeptSet) (R : V) :
    (unmask (G.maskSub A) (maskRecord G A)).n R = G.n R :=
  Fintype.card_congr (unmaskEquiv G A R)

/-- **Unmasking the kept subgraph of `G` by the kept set's own record returns `G`**: the rules are
unchanged, the productions of a rule are the kept ones followed by the deleted ones, and
multiplicities agree through that bijection. -/
noncomputable def unmaskMaskIso (G : Skeleton V) (A : G.KeptSet) :
    GrammarIso.Iso (unmask (G.maskSub A) (maskRecord G A)) G where
  vmap := Equiv.refl V
  emap := unmaskEquiv G A
  mult_eq R p S := (unmask_maskSub_mult G A R p S).symm

/-! ### Reinstating deleted rules -/

/-- **The rules a deletion removed**, with their production lists — each production's
reference multiset split into its references to surviving rules and to deleted ones, and its
surcharge — together with the references of the surviving productions into the deleted rules.
This is the data an inverse needs in order to put the rules back. -/
structure RuleRecord (H : Skeleton U) (D : Type) [Fintype D] where
  /-- The productions of a deleted rule. -/
  Production : D → Type
  /-- A deleted rule has finitely many productions. -/
  productionFin : ∀ R, Fintype (Production R)
  /-- A deleted rule has a production. -/
  nonempty : ∀ R, Nonempty (Production R)
  /-- How often a production of a deleted rule references a surviving rule. -/
  multKept : ∀ R, Production R → U → ℕ
  /-- How often a production of a deleted rule references a deleted rule. -/
  multDel : ∀ R, Production R → D → ℕ
  /-- The traversal-cost surcharge of a production of a deleted rule. -/
  cost : ∀ R, Production R → ℝ
  /-- Surcharges are nonnegative, as a skeleton requires. -/
  cost_nonneg : ∀ R p, 0 ≤ cost R p
  /-- How often a surviving production references a deleted rule. -/
  out : ∀ R : U, H.Production R → D → ℕ

attribute [instance] RuleRecord.nonempty

/-- **Reinstating deleted rules**: the skeleton whose rules are those of `H` followed by the
deleted ones, with the recorded production lists and the recorded references restored. -/
def reinstateRules (H : Skeleton U) {D : Type} [Fintype D] (r : RuleRecord H D) :
    Skeleton (U ⊕ D) where
  Production
    | .inl R => H.Production R
    | .inr R => r.Production R
  eFin
    | .inl R => H.eFin R
    | .inr R => r.productionFin R
  nonempty := fun R => by cases R <;> infer_instance
  mult
    | .inl R, p, .inl S => H.mult R p S
    | .inl R, p, .inr S => r.out R p S
    | .inr R, p, .inl S => r.multKept R p S
    | .inr R, p, .inr S => r.multDel R p S
  cost
    | .inl R, p => H.cost R p
    | .inr R, p => r.cost R p
  cost_nonneg
    | .inl R, p => H.cost_nonneg R p
    | .inr R, p => r.cost_nonneg R p

/-! ### The record of a restriction to the productive part, and its round trip -/

/-- **Everything the inverse of a restriction needs**: the rules it deleted with their production
lists, and the productions it deleted at the surviving and the deleted rules alike. -/
structure RestrictionRecord (H : Skeleton U) (D : Type) [Fintype D] where
  /-- The rules the restriction deleted, with their production lists. -/
  rules : RuleRecord H D
  /-- The productions the restriction deleted, at every rule of the skeleton with the deleted
  rules put back. -/
  prods : DeletedProductions (U ⊕ D)

/-- **Reinstating a restriction**: put the deleted rules back, then the deleted productions. -/
def reinstate (H : Skeleton U) {D : Type} [Fintype D] (r : RestrictionRecord H D) :
    Skeleton (U ⊕ D) :=
  unmask (reinstateRules H r.rules) r.prods

variable [DecidableEq V]

/-- **The rules of the restriction with its deleted rules put back, read as the rules of `G`**: the
surviving rules are those reachable from the productive start `s` along kept productions, the
deleted ones are the rest. -/
noncomputable def restoredRule (G : Skeleton V) (s : V) (hs : G.IsProductive s) :
    {R : V // R ∈ G.productiveReachSet s hs} ⊕
      {R : V // R ∉ G.productiveReachSet s hs} ≃ V :=
  Equiv.sumCompl _

/-- A surviving rule is itself. Here the start `s` is productive. -/
@[simp]
theorem restoredRule_inl (G : Skeleton V) (s : V) (hs : G.IsProductive s)
    (R : {R : V // R ∈ G.productiveReachSet s hs}) :
    restoredRule G s hs (Sum.inl R) = R.1 := rfl

/-- A reinstated rule is the rule the restriction deleted. Here the start `s` is productive. -/
@[simp]
theorem restoredRule_inr (G : Skeleton V) (s : V) (hs : G.IsProductive s)
    (R : {R : V // R ∉ G.productiveReachSet s hs}) :
    restoredRule G s hs (Sum.inr R) = R.1 := rfl

/-- **The record the restriction to the productive part at a productive start `s` writes**: the
rules it deleted, each with its whole production list, the references of the surviving
productions into them, and, at every surviving rule, the productions the productive kept set left
out (none at a deleted rule, whose whole list is already recorded). -/
noncomputable def restrictionRecord (G : Skeleton V) (s : V) (hs : G.IsProductive s) :
    RestrictionRecord (G.restrictToProductive s hs)
      {R : V // R ∉ G.productiveReachSet s hs} where
  rules :=
    { Production := fun R => G.Production R.1
      productionFin := fun R => G.eFin R.1
      nonempty := fun _ => inferInstance
      multKept := fun R p S => G.mult R.1 p S.1
      multDel := fun R p S => G.mult R.1 p S.1
      cost := fun R p => G.cost R.1 p
      cost_nonneg := fun R p => G.cost_nonneg R.1 p
      out := fun R p S => G.mult R.1 p.1 S.1 }
  prods :=
    { Del := fun
        | .inl R => {q : G.Production R.1 // q ∉ G.productiveMask R.1}
        | .inr _ => PEmpty
      delFin := fun
        | .inl R => Fintype.ofInjective
            (fun d : {q : G.Production R.1 // q ∉ G.productiveMask R.1} => d.1)
            Subtype.val_injective
        | .inr _ => inferInstanceAs (Fintype PEmpty)
      delMult := fun
        | .inl R, d, y => G.mult R.1 d.1 (restoredRule G s hs y)
        | .inr _, d, _ => nomatch d
      delCost := fun
        | .inl R, d => G.cost R.1 d.1
        | .inr _, d => nomatch d
      delCost_nonneg := fun
        | .inl R, d => G.cost_nonneg R.1 d.1
        | .inr _, d => nomatch d }

/-- **The productions of `G` at a rule, read through the restriction's record**, at every rule of
the reinstated restriction: at a surviving rule the kept productions followed by the deleted ones,
at a deleted rule the whole recorded list. The equivalence through which the restriction's round
trip is stated. Here the start `s` is productive. -/
noncomputable def reinstateRestrictionEquiv (G : Skeleton V) (s : V) (hs : G.IsProductive s)
    (x : {R : V // R ∈ G.productiveReachSet s hs} ⊕
      {R : V // R ∉ G.productiveReachSet s hs}) :
    (reinstate (G.restrictToProductive s hs) (restrictionRecord G s hs)).Production x ≃
      G.Production (restoredRule G s hs x) :=
  match x with
  | .inl R =>
      letI : DecidablePred (· ∈ G.productiveMask R.1) := Classical.decPred _
      Equiv.sumCompl (· ∈ G.productiveMask R.1)
  | .inr _ => @Equiv.sumEmpty _ _ (inferInstanceAs (IsEmpty PEmpty))

/-- **Multiplicities survive the round trip of a restriction.** Here the restriction is the one to
the productive part, at a productive start `s`. -/
theorem reinstate_restriction_mult (G : Skeleton V) (s : V) (hs : G.IsProductive s)
    (x y : {R : V // R ∈ G.productiveReachSet s hs} ⊕
      {R : V // R ∉ G.productiveReachSet s hs})
    (p : (reinstate (G.restrictToProductive s hs) (restrictionRecord G s hs)).Production x) :
    (reinstate (G.restrictToProductive s hs) (restrictionRecord G s hs)).mult x p y =
      G.mult (restoredRule G s hs x) (reinstateRestrictionEquiv G s hs x p)
        (restoredRule G s hs y) := by
  rcases x with x | x <;> rcases y with y | y <;> rcases p with p | p
  all_goals first | rfl | exact PEmpty.elim p

/-- **Surcharges survive the round trip of a restriction.** Here the restriction is the one to the
productive part, at a productive start `s`. -/
theorem reinstate_restriction_cost (G : Skeleton V) (s : V) (hs : G.IsProductive s)
    (x : {R : V // R ∈ G.productiveReachSet s hs} ⊕
      {R : V // R ∉ G.productiveReachSet s hs})
    (p : (reinstate (G.restrictToProductive s hs) (restrictionRecord G s hs)).Production x) :
    (reinstate (G.restrictToProductive s hs) (restrictionRecord G s hs)).cost x p =
      G.cost (restoredRule G s hs x) (reinstateRestrictionEquiv G s hs x p) := by
  rcases x with x | x <;> rcases p with p | p
  all_goals first | rfl | exact PEmpty.elim p

/-- **Production counts survive the round trip of a restriction.** Here the restriction is the one
to the productive part, at a productive start `s`. -/
theorem reinstate_restriction_n (G : Skeleton V) (s : V) (hs : G.IsProductive s)
    (x : {R : V // R ∈ G.productiveReachSet s hs} ⊕
      {R : V // R ∉ G.productiveReachSet s hs}) :
    (reinstate (G.restrictToProductive s hs) (restrictionRecord G s hs)).n x =
      G.n (restoredRule G s hs x) :=
  Fintype.card_congr (reinstateRestrictionEquiv G s hs x)

/-- **The restriction to the productive part at a productive start `s`, with its deleted rules and
its deleted productions put back by its own record, is `G`**: the rules are the surviving rules
followed by the deleted ones, the productions of a rule are the kept ones followed by the deleted
ones, and multiplicities agree through those bijections. -/
noncomputable def reinstateRestrictionIso (G : Skeleton V) (s : V) (hs : G.IsProductive s) :
    GrammarIso.Iso (reinstate (G.restrictToProductive s hs) (restrictionRecord G s hs)) G where
  vmap := restoredRule G s hs
  emap := reinstateRestrictionEquiv G s hs
  mult_eq x p y := (reinstate_restriction_mult G s hs x y p).symm

/-! ### Deleting a fresh start rule and the other summands -/

/-- **Deleting a fresh start rule**: the skeleton on the old rules alone, which keep their
productions, their multiplicities among themselves and their surcharges. -/
def deleteStart (H : Skeleton (Option V)) : Skeleton V where
  Production R := H.Production (some R)
  eFin R := H.eFin (some R)
  nonempty _ := inferInstance
  mult R p S := H.mult (some R) p (some S)
  cost R p := H.cost (some R) p
  cost_nonneg R p := H.cost_nonneg (some R) p

/-- **Deleting a fresh start rule returns the skeleton it was added to.** -/
theorem deleteStart_addStart (G : Skeleton V) {ι : Type} [Fintype ι] [Nonempty ι]
    (target : ι → V) :
    deleteStart (G.addStart target) = G := rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → Type} [∀ i, Fintype (W i)]

/-- **Deleting the other summands**: the summand `i` of a disjoint sum, whose rules keep their
productions, their multiplicities inside the summand and their surcharges. -/
def sigmaSummand (H : Skeleton (Σ i, W i)) (i : ι) : Skeleton (W i) where
  Production R := H.Production ⟨i, R⟩
  eFin R := H.eFin ⟨i, R⟩
  nonempty _ := inferInstance
  mult R p S := H.mult ⟨i, R⟩ p ⟨i, S⟩
  cost R p := H.cost ⟨i, R⟩ p
  cost_nonneg R p := H.cost_nonneg ⟨i, R⟩ p

/-- **Deleting a union's fresh start and its other summands**: the summand `i` of the skeleton
under the fresh start. -/
def unionSummand (H : Skeleton (Option (Σ i, W i))) (i : ι) : Skeleton (W i) :=
  sigmaSummand (deleteStart H) i

variable [∀ i, DecidableEq (W i)]

/-- The summand kept has the productions it had. -/
theorem unionSummand_unionGraph_production [Nonempty ι] (G : ∀ i, Skeleton (W i))
    (s : ∀ i, W i) (i : ι) (R : W i) :
    (unionSummand (Skeleton.unionGraph G s) i).Production R = (G i).Production R := rfl

/-- **Multiplicities survive the round trip of a union.** -/
theorem unionSummand_unionGraph_mult [Nonempty ι] (G : ∀ i, Skeleton (W i))
    (s : ∀ i, W i) (i : ι) (R : W i) (p : (G i).Production R) (S : W i) :
    (unionSummand (Skeleton.unionGraph G s) i).mult R p S = (G i).mult R p S :=
  Skeleton.sigmaGraph_mult_self G i R p S

/-- **Surcharges survive the round trip of a union.** -/
theorem unionSummand_unionGraph_cost [Nonempty ι] (G : ∀ i, Skeleton (W i))
    (s : ∀ i, W i) (i : ι) (R : W i) (p : (G i).Production R) :
    (unionSummand (Skeleton.unionGraph G s) i).cost R p = (G i).cost R p := rfl

/-- **Production counts survive the round trip of a union.** -/
theorem unionSummand_unionGraph_n [Nonempty ι] (G : ∀ i, Skeleton (W i))
    (s : ∀ i, W i) (i : ι) (R : W i) :
    (unionSummand (Skeleton.unionGraph G s) i).n R = (G i).n R := rfl

/-- **Deleting a union's fresh start and its other summands returns the summand kept**: the rules
and the productions are unchanged, and multiplicities agree. -/
def unionSummandIso [Nonempty ι] (G : ∀ i, Skeleton (W i)) (s : ∀ i, W i) (i : ι) :
    GrammarIso.Iso (unionSummand (Skeleton.unionGraph G s) i) (G i) where
  vmap := Equiv.refl (W i)
  emap := fun _ => Equiv.refl _
  mult_eq R p S := (unionSummand_unionGraph_mult G s i R p S).symm

/-! ### The record of a composition, and its round trip -/

/-- **Deleting the grammar substituted in**: the part of a two-summand skeleton carried by the
left rules, which keep their productions, their multiplicities among themselves and their
surcharges. -/
def leftSummand {A B : Type} [Fintype A] [Fintype B] (H : Skeleton (A ⊕ B)) :
    Skeleton A where
  Production R := H.Production (.inl R)
  eFin R := H.eFin (.inl R)
  nonempty _ := inferInstance
  mult R p S := H.mult (.inl R) p (.inl S)
  cost R p := H.cost (.inl R) p
  cost_nonneg R p := H.cost_nonneg (.inl R) p

/-- **Everything the inverse of a composition needs**: the substituted rule's production list with
its reference multisets and surcharges, and the references the composition redirected, recorded
as the references of the surviving productions into the deleted rule. -/
abbrev CompositionRecord {A B : Type} [Fintype A] [Fintype B] (H : Skeleton (A ⊕ B))
    (D : Type) [Fintype D] : Type 1 :=
  RuleRecord (leftSummand H) D

/-- **Cutting at the substituted rule**: delete the grammar substituted in, then put the deleted
rule back with its recorded production list and the recorded references. -/
def cutAt {A B : Type} [Fintype A] [Fintype B] (H : Skeleton (A ⊕ B)) {D : Type}
    [Fintype D] (r : CompositionRecord H D) : Skeleton (A ⊕ D) :=
  reinstateRules (leftSummand H) r

/-- **The rules of a cut composition, read as the rules of the grammar substituted into**: the
rules other than the substituted one, then the substituted one. -/
def restoredComposeRule {A : Type} [DecidableEq A] (X : A) :
    {R : A // R ≠ X} ⊕ {R : A // ¬ (R ≠ X)} ≃ A :=
  Equiv.sumCompl _

/-- A rule other than the substituted one is itself. -/
@[simp]
theorem restoredComposeRule_inl {A : Type} [DecidableEq A] (X : A) (R : {R : A // R ≠ X}) :
    restoredComposeRule X (Sum.inl R) = R.1 := rfl

/-- The reinstated rule is the rule the composition deleted. -/
@[simp]
theorem restoredComposeRule_inr {A : Type} [DecidableEq A] (X : A) (R : {R : A // ¬ (R ≠ X)}) :
    restoredComposeRule X (Sum.inr R) = R.1 := rfl

variable {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

/-- **The record the composition `G₁[X := s₂]` writes**: the production list of the deleted rule `X`
with its reference multisets and surcharges, and the references into `X` that the composition
redirected to `s₂`. Here `G₁` is the grammar substituted into, and `s₂` is a rule of the grammar
`G₂` substituted in. -/
def compositionRecord (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂) :
    CompositionRecord (Skeleton.composeGraph G₁ X G₂ s₂) {R : V₁ // ¬ (R ≠ X)} where
  Production R := G₁.Production R.1
  productionFin R := G₁.eFin R.1
  nonempty _ := inferInstance
  multKept R p S := G₁.mult R.1 p S.1
  multDel R p S := G₁.mult R.1 p S.1
  cost R p := G₁.cost R.1 p
  cost_nonneg R p := G₁.cost_nonneg R.1 p
  out R p S := G₁.mult R.1 p S.1

/-- **The productions of a cut composition, read as the productions of the grammar `G₁` substituted
into**: at every rule they are unchanged, the substituted rule's being the recorded list. -/
def cutAtComposeEquiv (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)
    (x : {R : V₁ // R ≠ X} ⊕ {R : V₁ // ¬ (R ≠ X)}) :
    (cutAt (Skeleton.composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).Production x ≃
      G₁.Production (restoredComposeRule X x) :=
  match x with
  | .inl _ => Equiv.refl _
  | .inr _ => Equiv.refl _

/-- **Multiplicities survive the round trip of a composition**, the references the composition
redirected included. -/
theorem cutAt_composeGraph_mult (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂)
    (s₂ : V₂) (x y : {R : V₁ // R ≠ X} ⊕ {R : V₁ // ¬ (R ≠ X)})
    (p : (cutAt (Skeleton.composeGraph G₁ X G₂ s₂)
      (compositionRecord G₁ X G₂ s₂)).Production x) :
    (cutAt (Skeleton.composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).mult x p y =
      G₁.mult (restoredComposeRule X x) (cutAtComposeEquiv G₁ X G₂ s₂ x p)
        (restoredComposeRule X y) := by
  cases x <;> cases y <;> rfl

/-- **Surcharges survive the round trip of a composition.** -/
theorem cutAt_composeGraph_cost (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂)
    (s₂ : V₂) (x : {R : V₁ // R ≠ X} ⊕ {R : V₁ // ¬ (R ≠ X)})
    (p : (cutAt (Skeleton.composeGraph G₁ X G₂ s₂)
      (compositionRecord G₁ X G₂ s₂)).Production x) :
    (cutAt (Skeleton.composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).cost x p =
      G₁.cost (restoredComposeRule X x) (cutAtComposeEquiv G₁ X G₂ s₂ x p) := by
  cases x <;> rfl

/-- **Production counts survive the round trip of a composition.** -/
theorem cutAt_composeGraph_n (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂)
    (s₂ : V₂) (x : {R : V₁ // R ≠ X} ⊕ {R : V₁ // ¬ (R ≠ X)}) :
    (cutAt (Skeleton.composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).n x =
      G₁.n (restoredComposeRule X x) :=
  Fintype.card_congr (cutAtComposeEquiv G₁ X G₂ s₂ x)

/-- **Cutting the composition `G₁[X := s₂]` at the substituted rule and reinstating the recorded
production list returns `G₁`**: the rules are those other than `X` followed by `X`, the productions
of a rule are unchanged, and multiplicities — the redirected references included — agree through
those bijections. Here `G₁` is the grammar substituted into, and `s₂` is a rule of the grammar `G₂`
substituted in. -/
def cutAtComposeIso (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂) :
    GrammarIso.Iso
      (cutAt (Skeleton.composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)) G₁ where
  vmap := restoredComposeRule X
  emap := cutAtComposeEquiv G₁ X G₂ s₂
  mult_eq x p y := (cutAt_composeGraph_mult G₁ X G₂ s₂ x y p).symm

end ChangeRecord

end PricedGrammars
