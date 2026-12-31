/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.SkeletonIsoInverse
public import PricedGrammars.StructureChange.ChangeRecord
public import PricedGrammars.StructureChange.ChangeShares
public import PricedGrammars.StructureChange.KeptRestriction

/-!
# The record of a restriction along a kept family

The restriction along a kept family `K` at a start `s` that derives within `K`
(`Skeleton.restrictToKept`) deletes, in one step, the rules that are not reached from `s` along kept
productive productions and, at every rule, the productions outside the kept productive ones. This
file writes that deletion down as a restriction record (`ChangeRecord.RestrictionRecord`) and proves
that reinstating the record returns the skeleton one started from, start to start, with every
production's multiplicities and surcharge. Beside the record it writes the share record of the
deleted part, and proves that the restriction's keep vector, reinstated from that share record,
returns the shares.

## Main results

* `ChangeRecord.keptRestoredRule` — the rules of the restriction along `K` with its deleted rules
  put back, read as the rules of `G`.
* `ChangeRecord.keptRestrictionRecord` — the record the restriction along `K` at `s` writes: the
  deleted rules with their whole production lists, and at every surviving rule the productions
  outside the kept productive ones.
* `ChangeRecord.maskStepRecord` — the mask's record: the record of the mask as one step
  (`Skeleton.maskStep`, formed when the mask is not refused), which is that restriction record at
  the start the unrefused mask derives within; its undo is the record's reinstatement
  (`ChangeRecord.reinstateKeptRestrictionSkeletonIso` at the same arguments).
* `ChangeRecord.reinstateKeptRestrictionEquiv` — the productions of `G` at a rule, read as kept
  then deleted at a surviving rule and as the recorded list at a deleted one.
* `ChangeRecord.reinstate_keptRestriction_mult`, `ChangeRecord.reinstate_keptRestriction_cost` —
  multiplicities and surcharges agree through those bijections.
* `ChangeRecord.reinstateKeptRestrictionIso`, `ChangeRecord.reinstateKeptRestrictionSkeletonIso` —
  **the restriction along `K` at `s`, with its deleted rules and productions put back by its own
  record, is `G`**, as an isomorphism of grammars and as an isomorphism of skeletons with starts
  (the kept start going to `s`).
* `ChangeRecord.keptRestrictionShareRecord` — the share record the restriction along `K` writes
  at shares `m`: the old rows of the deleted rules, the old share of every production deleted at a
  surviving rule, and at every rule the total old share of the productions it keeps.
* `ChangeRecord.reinstateKeepShares_keptRestrictionShareRecord` — for a share vector `m`, the keep
  vector of the reinstatement reading that share record, at the restriction's keep vector
  (`Skeleton.rescaledKeptShares`), is `m`, read through `keptRestoredRule` and
  `reinstateKeptRestrictionEquiv`.

## Modeling decisions

* **The record has the shape of the restriction to the productive part's.** A deleted rule keeps,
  in the rule record, its whole production list; the production record holds the productions
  deleted at the surviving rules and nothing at a deleted rule, so no rule put back is left
  without productions on `G`. Reinstating puts the rules back, then the productions
  (`ChangeRecord.reinstate`).
* **Sum types rather than casts**: the rules are the surviving ones followed by the deleted ones,
  the productions of a rule the kept ones followed by the deleted ones, matched with `G`'s by
  explicit equivalences.
* **The share record has the shape of the restriction to the productive part's**
  (`ChangeRecord.restrictionShareRecord`): the record holds skeleton data only, the share record
  the shares one started from on what was deleted. No charge, solved charge or probability is read.

## Scope

This module states the record of one restriction along a kept family, its round trip on the
skeleton with the start, and the return of a share vector through the keep vectors of the
restriction and of its reinstatement. The pricing along the isomorphism and the records of other
operations are not stated here.
-/

@[expose] public section

namespace PricedGrammars

namespace ChangeRecord

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The rules of the restriction along `K` with its deleted rules put back, read as the rules of
`G`**: the surviving rules are those reached from the start along kept productive productions, the
deleted ones are the rest. Here the start `s` derives within the kept family `K`. -/
noncomputable def keptRestoredRule (G : Skeleton V) (K : ∀ R, Finset (G.Production R)) (s : V)
    (hs : G.IsMaskProductive K s) :
    {R : V // R ∈ G.keptReachSet K s hs} ⊕ {R : V // R ∉ G.keptReachSet K s hs} ≃ V :=
  Equiv.sumCompl _

/-- Read as a rule of `G` by `keptRestoredRule`, a surviving rule of the restriction along `K` is
itself. Here the start `s` derives within the kept family `K`. -/
@[simp]
theorem keptRestoredRule_inl (G : Skeleton V) (K : ∀ R, Finset (G.Production R)) (s : V)
    (hs : G.IsMaskProductive K s) (R : {R : V // R ∈ G.keptReachSet K s hs}) :
    keptRestoredRule G K s hs (Sum.inl R) = R.1 := rfl

/-- Read as a rule of `G` by `keptRestoredRule`, a reinstated rule is the rule the restriction along
`K` deleted. Here the start `s` derives within the kept family `K`. -/
@[simp]
theorem keptRestoredRule_inr (G : Skeleton V) (K : ∀ R, Finset (G.Production R)) (s : V)
    (hs : G.IsMaskProductive K s) (R : {R : V // R ∉ G.keptReachSet K s hs}) :
    keptRestoredRule G K s hs (Sum.inr R) = R.1 := rfl

/-- **The record the restriction along `K` at a start `s` that derives within `K` writes**: the
rules it deleted, each with its whole production list, the references of the surviving
productions into them, and, at every surviving rule, the productions outside the kept productive
ones (none at a deleted rule, whose whole list is already recorded). -/
noncomputable def keptRestrictionRecord (G : Skeleton V) (K : ∀ R, Finset (G.Production R))
    (s : V) (hs : G.IsMaskProductive K s) :
    RestrictionRecord (G.restrictToKept K s hs) {R : V // R ∉ G.keptReachSet K s hs} where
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
        | .inl R => {q : G.Production R.1 // q ∉ G.keptProductiveMask K R.1}
        | .inr _ => PEmpty
      delFin := fun
        | .inl R => Fintype.ofInjective
            (fun d : {q : G.Production R.1 // q ∉ G.keptProductiveMask K R.1} => d.1)
            Subtype.val_injective
        | .inr _ => inferInstanceAs (Fintype PEmpty)
      delMult := fun
        | .inl R, d, y => G.mult R.1 d.1 (keptRestoredRule G K s hs y)
        | .inr _, d, _ => nomatch d
      delCost := fun
        | .inl R, d => G.cost R.1 d.1
        | .inr _, d => nomatch d
      delCost_nonneg := fun
        | .inl R, d => G.cost_nonneg R.1 d.1
        | .inr _, d => nomatch d }

/-- **The mask's record**: the record the mask as one step (`Skeleton.maskStep`, the restriction
along `K` at `s`, formed when the mask is not refused) writes — the record of the restriction along
`K` at `s`. Its undo is the record's reinstatement: `reinstateKeptRestrictionSkeletonIso` at the
same arguments returns `G` with its start. -/
noncomputable abbrev maskStepRecord (G : Skeleton V) (K : ∀ R, Finset (G.Production R)) (s : V)
    (h : ¬ G.IsMaskRefused K s) :
    RestrictionRecord (G.maskStep K s h)
      {R : V // R ∉ G.keptReachSet K s (G.isMaskProductive_of_not_isMaskRefused K h)} :=
  keptRestrictionRecord G K s (G.isMaskProductive_of_not_isMaskRefused K h)

/-- **The productions of `G` at a rule, read through the record of the restriction along `K`**, at
every rule of the reinstated restriction: at a surviving rule the kept productions followed by the
deleted ones, at a deleted rule the whole recorded list. The equivalence through which its round
trip is stated. Here the start `s` derives within the kept family `K`. -/
noncomputable def reinstateKeptRestrictionEquiv (G : Skeleton V)
    (K : ∀ R, Finset (G.Production R)) (s : V) (hs : G.IsMaskProductive K s)
    (x : {R : V // R ∈ G.keptReachSet K s hs} ⊕ {R : V // R ∉ G.keptReachSet K s hs}) :
    (reinstate (G.restrictToKept K s hs) (keptRestrictionRecord G K s hs)).Production x ≃
      G.Production (keptRestoredRule G K s hs x) :=
  match x with
  | .inl R =>
      letI : DecidablePred (· ∈ G.keptProductiveMask K R.1) := Classical.decPred _
      Equiv.sumCompl (· ∈ G.keptProductiveMask K R.1)
  | .inr _ => @Equiv.sumEmpty _ _ (inferInstanceAs (IsEmpty PEmpty))

/-- **Multiplicities survive the round trip of a restriction along `K`.** Here the start `s` derives
within the kept family `K`. -/
theorem reinstate_keptRestriction_mult (G : Skeleton V) (K : ∀ R, Finset (G.Production R))
    (s : V) (hs : G.IsMaskProductive K s)
    (x y : {R : V // R ∈ G.keptReachSet K s hs} ⊕ {R : V // R ∉ G.keptReachSet K s hs})
    (p : (reinstate (G.restrictToKept K s hs) (keptRestrictionRecord G K s hs)).Production x) :
    (reinstate (G.restrictToKept K s hs) (keptRestrictionRecord G K s hs)).mult x p y =
      G.mult (keptRestoredRule G K s hs x) (reinstateKeptRestrictionEquiv G K s hs x p)
        (keptRestoredRule G K s hs y) := by
  rcases x with x | x <;> rcases y with y | y <;> rcases p with p | p
  all_goals first | rfl | exact PEmpty.elim p

/-- **Surcharges survive the round trip of a restriction along `K`.** Here the start `s` derives
within the kept family `K`. -/
theorem reinstate_keptRestriction_cost (G : Skeleton V) (K : ∀ R, Finset (G.Production R))
    (s : V) (hs : G.IsMaskProductive K s)
    (x : {R : V // R ∈ G.keptReachSet K s hs} ⊕ {R : V // R ∉ G.keptReachSet K s hs})
    (p : (reinstate (G.restrictToKept K s hs) (keptRestrictionRecord G K s hs)).Production x) :
    (reinstate (G.restrictToKept K s hs) (keptRestrictionRecord G K s hs)).cost x p =
      G.cost (keptRestoredRule G K s hs x) (reinstateKeptRestrictionEquiv G K s hs x p) := by
  rcases x with x | x <;> rcases p with p | p
  all_goals first | rfl | exact PEmpty.elim p

/-- **The restriction along `K` at `s`, with its deleted rules and its deleted productions put back
by its own record, is `G`**: the rules are the surviving rules followed by the deleted ones, the
productions of a rule the kept ones followed by the deleted ones, and multiplicities agree through
those bijections. Here the start `s` derives within the kept family `K`. -/
noncomputable def reinstateKeptRestrictionIso (G : Skeleton V)
    (K : ∀ R, Finset (G.Production R)) (s : V) (hs : G.IsMaskProductive K s) :
    GrammarIso.Iso (reinstate (G.restrictToKept K s hs) (keptRestrictionRecord G K s hs)) G where
  vmap := keptRestoredRule G K s hs
  emap := reinstateKeptRestrictionEquiv G K s hs
  mult_eq x p y := (reinstate_keptRestriction_mult G K s hs x y p).symm

/-- **Reinstating the restriction along `K` at `s` returns `G` with its start**: the isomorphism of
skeletons with starts through `keptRestoredRule` and `reinstateKeptRestrictionEquiv`, the kept start
going to `s`, every production keeping its surcharge. Here the start `s` derives within the kept
family `K`. -/
noncomputable def reinstateKeptRestrictionSkeletonIso (G : Skeleton V)
    (K : ∀ R, Finset (G.Production R)) (s : V) (hs : G.IsMaskProductive K s) :
    (reinstate (G.restrictToKept K s hs) (keptRestrictionRecord G K s hs)).SkeletonIso G
      (Sum.inl (G.keptStart K s hs)) s :=
  Skeleton.SkeletonIso.ofIso (reinstateKeptRestrictionIso G K s hs) rfl fun x p =>
    (reinstate_keptRestriction_cost G K s hs x p).symm

/-- **The share record the restriction along `K` at `s` writes** at shares `m`, beside its record
`keptRestrictionRecord`: the old rows of the deleted rules on their whole production lists, the old
share of every production deleted at a surviving rule, and the total old share of the productions a
rule keeps (its kept productive productions at a surviving rule, its whole list at a deleted one).
Here the start `s` derives within the kept family `K`. -/
noncomputable def keptRestrictionShareRecord (G : Skeleton V)
    (K : ∀ R, Finset (G.Production R)) (s : V) (hs : G.IsMaskProductive K s) (m : G.ProdFun) :
    RestrictionShareRecord (keptRestrictionRecord G K s hs) where
  rows R p := m R.1 p
  prods :=
    { deleted := fun
        | .inl R, d => m R.1 d.1
        | .inr _, d => nomatch d
      survivorTotal := fun
        | .inl R => ∑ q : {q : G.Production R.1 // q ∈ G.keptProductiveMask K R.1}, m R.1 q.1
        | .inr R => ∑ q : G.Production R.1, m R.1 q }

/-- **The restriction along `K` and its reinstatement, both at the keep vector, return the
shares**: for a share vector `m` of `G` and a start that derives within `K`, the keep vector of
reinstating the deleted rules and productions from the restriction's record and share record,
applied to the restriction's keep vector `Skeleton.rescaledKeptShares`, gives every production its
share `m`, read through `keptRestoredRule` and `reinstateKeptRestrictionEquiv`. -/
theorem reinstateKeepShares_keptRestrictionShareRecord (G : Skeleton V)
    (K : ∀ R, Finset (G.Production R)) (s : V) (hs : G.IsMaskProductive K s) {m : G.ProdFun}
    (hm : G.IsShareVector m) :
    reinstateKeepShares (G.restrictToKept K s hs) (keptRestrictionRecord G K s hs)
        (keptRestrictionShareRecord G K s hs m) (G.rescaledKeptShares K s hs m) =
      fun x e => m (keptRestoredRule G K s hs x) (reinstateKeptRestrictionEquiv G K s hs x e) := by
  refine unmaskKeepShares_eq_of _ _ _ _ (fun x e => ?_) fun x => ?_
  · rcases x with R | R <;> rcases e with q | d
    · have ht : 0 < ∑ q' : (G.restrictToKept K s hs).Production R, m R.1 q'.1 :=
        Finset.sum_pos (fun q' _ => hm.1 _ q'.1) ⟨q, Finset.mem_univ _⟩
      have hk : (0 : ℝ) < (G.restrictToKept K s hs).n R := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨q⟩
      change (G.restrictToKept K s hs).n R * m R.1 q.1 /
            (∑ q' : (G.restrictToKept K s hs).Production R, m R.1 q'.1) *
          (∑ q' : (G.restrictToKept K s hs).Production R, m R.1 q'.1) /
          ∑ q' : (G.restrictToKept K s hs).Production R,
            (G.restrictToKept K s hs).n R * m R.1 q'.1 /
              (∑ q'' : (G.restrictToKept K s hs).Production R, m R.1 q''.1) =
        m R.1 q.1
      exact mul_sum_div_sum_of_eq_smul (div_pos hk ht).ne' ht.ne'
        (fun j => mul_div_right_comm _ _ _) q
    · rfl
    · have ht : 0 < ∑ q' : G.Production R.1, m R.1 q' :=
        Finset.sum_pos (fun q' _ => hm.1 _ q') ⟨q, Finset.mem_univ _⟩
      change m R.1 q * (∑ q' : G.Production R.1, m R.1 q') /
          ∑ q' : G.Production R.1, m R.1 q' = m R.1 q
      exact mul_sum_div_sum_of_eq_smul one_ne_zero ht.ne' (fun j => (one_mul _).symm) q
    · exact PEmpty.elim d
  · have hn : (unmask (reinstateRules (G.restrictToKept K s hs)
        (keptRestrictionRecord G K s hs).rules) (keptRestrictionRecord G K s hs).prods).n x =
        G.n (keptRestoredRule G K s hs x) :=
      Fintype.card_congr (reinstateKeptRestrictionEquiv G K s hs x)
    rw [hn, ← hm.2 _]
    exact Equiv.sum_comp (reinstateKeptRestrictionEquiv G K s hs x)
      (m (keptRestoredRule G K s hs x))

end ChangeRecord

end PricedGrammars
