/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.ComponentSupplied.LocalFamilyTicket
public import PricedGrammars.StructureChange.RecordedChange
public import PricedGrammars.StructureChange.UnionComposeAdmissibility
import PricedGrammars.ChargedOperator.ChargedLfpComap
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.StructureChange.KeepLawAgreement

/-!
# The composite of two recorded changes at LAW, and the composite of locality data

For recorded changes `G ⇝ G'` and `G' ⇝ G₂` this file builds the composite that offers a law vector:
the second change's law vector taken at the first change's law vector, where both offer one. Its
inverse's law offer chains the two inverses' law offers through the share records, and everything
else (the maps, the records, the inverse, the isomorphism `G ≅ G''`, the gate, the altered rules,
the KEEP offers) is the composite `RecordedChange.comp`. Like it, the composite is formed when the
first change gives a preconditioned `G'` from a preconditioned, productive `G`. A round trip at LAW
that returns the shares on each leg returns them for the composite. Below the rules that reach no
altered rule of the composite, the two legs' agreements chain, and KEEP and LAW of the composite
agree there.

## Main definitions

* `Skeleton.RecordedChange.compLaw` — the composite offering the law vector of the legs.
* `Skeleton.RecordedChange.Locality.TracksOrigin` — the agreements of locality data send a
  rule of `G` to a rule of `G'` that the rule map carries back to it.
* `Skeleton.RecordedChange.Locality.LawPricesBelow` — at a charge on `G'`, every offered law
  vector prices, along the agreements, to the old pricing output.
* `Skeleton.RecordedChange.Locality.compAgree` — the two legs' agreements chained.
* `Skeleton.RecordedChange.Locality.comp` — the locality data of the composite.

## Main results

* `RecordedChange.compLaw_shareRecord` — the composite's share record is `comp`'s pair extended
  by a third component: the second change's share record written at the first change's law
  vector (at equal shares where it offers none).
* `RecordedChange.compLaw_offer_law`, `RecordedChange.compLaw_undoOffer_law` — its law offer is
  the second change's law vector at the first's, its inverse's law offer the chain of the two.
* `RecordedChange.compLaw_roundTrip_law` — if the first change returns `m` in a LAW–LAW round trip
  (handing on `l`) and the second returns `l` in a LAW–LAW round trip, the composite returns `m` in
  a LAW–LAW round trip.
* `RecordedChange.compLaw_roundTrip_law_pricing` — the same, under a naming-invariant family on a
  `G` admissible at the family's charge: the composite returns along the first change's
  `G ≅ G''` the shares `m`, the solved charges and the pricing output at `m`.
* `RecordedChange.Locality.not_reach_altered_of_compLaw` — given locality data of the first change
  that tracks its rule map, a rule of `G` reaching no altered rule of the composite reaches no
  altered rule of the first change, and its image reaches no altered rule of the second.
* `RecordedChange.compLaw_keep_eq_law_off_altered` — under a family satisfying the contract, on an
  admissible `G` and productive `G'` and `G₂` at positive family charges, with the
  intermediate charge the family's charge on `G'`, given both legs' locality data (the first
  tracking its rule map), where the first change offers a keep vector that is a share vector and
  the composite offers a keep vector that is a share vector and a law vector: the two composite
  vectors agree at every production of every rule reached from the image of a rule reaching no
  altered rule of the composite.

## Modeling decisions

* **The share record is a triple.** A round trip of the second change reads its share record
  written at the vector the first change handed on, and KEEP and LAW hand on different vectors, so
  the composite records the first change's share record, the second's written at the first
  change's KEEP vector (as in `comp`), and the second's written at the first change's law vector
  (at equal shares where it offers none; then the composite offers no law vector and the component
  is never read by a law offer).
* **The law offer** at the new charge `γ₂`, the old charge `γ` and the old shares `m` is the second
  change's law vector at `(γ₂, γmid, l)` where `l` is the first change's law vector at
  `(γmid, γ, m)`, and none when either is missing (`Option.bind`). The inverse's law offer reads
  the second change's inverse at its third share-record component, pulls its law vector back along
  the second change's `undo`, and reads the first change's inverse's law offer there. The standing
  hypotheses for the law vector are the first change's at `γmid` and the second's at every share
  vector of `G'`.
* **Composing locality data.** The images compose, and the agreements chain along
  `ReachAgreement.trans`. The second agreement exists below the first image only when that image
  reaches no altered rule of the second change; `Locality.TracksOrigin` (the first agreement sends
  every rule to a rule the rule map carries back to it) supplies this, since a reached altered rule
  of the second change is then carried from a rule of `G` that is an altered rule of the composite.
* **Why locality data alone do not compose at LAW.** `Locality.law_eq` asks for rows `Q` of which
  the law vector is the chart's read-off and which read the old pricing output, at every charge and
  every production function. For the composite the second leg's rows read the first leg's pricing
  output at its law vector, which is the old pricing output only where the first law vector prices
  to it; `Locality.comp` takes that as the hypothesis `Locality.LawPricesBelow`. At the family's
  charges that hypothesis is a consequence of KEEP = LAW on the first leg, and
  `compLaw_keep_eq_law_off_altered` proves the KEEP = LAW conclusion for the composite without it.

## Scope

* `compLaw_roundTrip_law` and `compLaw_roundTrip_law_pricing` need both legs to return in LAW–LAW
  round trips; a composite whose first leg offers no law vector offers none and has no round trip
  at LAW.
* `Locality.comp` needs, beyond the two legs' data and `TracksOrigin`, that the first change offer a
  keep vector at `γmid` at every old charge and shares (KEEP otherwise falls back to equal shares,
  which do not read the old shares) and `LawPricesBelow` at `γmid`. Neither hypothesis is derived
  here from properties of named changes; no named change is given locality data in this module.
* `compLaw_keep_eq_law_off_altered` is stated at the family's charges with `γmid` the family's
  charge on `G'`, and needs the first change's keep vector at those inputs to be offered and a share
  vector; it does not build a `Locality` of the composite.
* The skeleton-level inverse of the composite is `comp`'s: it returns the first change's `G''`
  from the first record; the second inverse is run only inside the inverse's offers.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

namespace RecordedChange

universe u v w v₁ v₂ w₁ w₂

variable {V V' V'' V₂ V₂'' : Type u} [Fintype V] [Fintype V'] [Fintype V''] [Fintype V₂]
  [Fintype V₂'']
variable {G : Skeleton V} {s : V} {G' : Skeleton V'} {s' : V'}
  {G'' : Skeleton V''} {s'' : V''}

/-- **The composite offering the law vector** of recorded changes `G ⇝ G'` and `G' ⇝ G₂`, at an
intermediate charge `γmid` on `G'` and a charge `γmid''` on the second change's return: the
composite `comp` (maps composed, records paired, the first change's KEEP vector handed to the
second, the reversed composite as inverse), whose offer at LAW is the second change's law vector
taken at the first change's, and whose inverse's offer at LAW chains the two inverses' law offers.
Its share record adds the second change's share record written at the first change's law vector, at
equal shares where the first change offers none. Here the first change, from `G` to `G'`, gives a
preconditioned `G'` when `G` is preconditioned and productive. -/
noncomputable def compLaw [DecidableEq V]
    {Rec₁ : Type v₁} {SRec₁ : Type w₁}
    (C₁ : RecordedChange G s G' s' G'' s'' Rec₁ SRec₁)
    {G₂ : Skeleton V₂} {s₂ : V₂} {G₂'' : Skeleton V₂''} {s₂'' : V₂''}
    {Rec₂ : Type v₂} {SRec₂ : Type w₂}
    (C₂ : RecordedChange G' s' G₂ s₂ G₂'' s₂'' Rec₂ SRec₂) (γmid : G'.ProdFun)
    (γmid'' : G₂''.ProdFun)
    (hpre : G.IsPreconditioned s → G.Productive → G'.IsPreconditioned s') :
    RecordedChange G s G₂ s₂ G'' s'' (Rec₁ × Rec₂) (SRec₁ × SRec₂ × SRec₂) :=
  { C₁.comp C₂ γmid γmid'' hpre with
    shareRecord := fun γ m =>
      (C₁.shareRecord γ m, C₂.shareRecord γmid ((C₁.offer γmid γ m).keep.getD G'.equalShares),
        C₂.shareRecord γmid ((C₁.offer γmid γ m).law.getD G'.equalShares))
    offer := fun γ₂ γ m =>
      ⟨(handOn (C₁.offer γmid γ m) .keep).bind fun k => (C₂.offer γ₂ γmid k).keep,
        (C₁.offer γmid γ m).law.bind fun l => (C₂.offer γ₂ γmid l).law⟩
    undoOffer := fun r γ'' γ₂ m₂ =>
      ⟨(handOn (C₂.undoOffer r.2.1 γmid'' γ₂ m₂) .keep).bind fun k =>
          (C₁.undoOffer r.1 γ'' γmid (C₂.undo.pullProdFun k)).keep,
        (C₂.undoOffer r.2.2 γmid'' γ₂ m₂).law.bind fun l =>
          (C₁.undoOffer r.1 γ'' γmid (C₂.undo.pullProdFun l)).law⟩
    keep_safe := (C₁.comp C₂ γmid γmid'' hpre).keep_safe
    LawStanding := fun γ m γ₂ => C₁.LawStanding γ m γmid ∧
      ∀ l, G'.IsShareVector l → C₂.LawStanding γmid l γ₂
    law_safe := fun γ m γ₂ hl hm l₂ hl₂ => by
      have h' : ((C₁.offer γmid γ m).law.bind fun l => (C₂.offer γ₂ γmid l).law) = some l₂ := hl₂
      obtain ⟨l, hl1, hl2⟩ := Option.bind_eq_some_iff.1 h'
      have hl1' : G'.IsShareVector l := C₁.law_safe γ m γmid hl.1 hm l hl1
      exact C₂.law_safe γmid l γ₂ (hl.2 l hl1') hl1' l₂ hl2 }

section CompLaw

variable [DecidableEq V] {Rec₁ : Type v₁} {SRec₁ : Type w₁}
  (C₁ : RecordedChange G s G' s' G'' s'' Rec₁ SRec₁)
  {G₂ : Skeleton V₂} {s₂ : V₂} {G₂'' : Skeleton V₂''} {s₂'' : V₂''}
  {Rec₂ : Type v₂} {SRec₂ : Type w₂}
  (C₂ : RecordedChange G' s' G₂ s₂ G₂'' s₂'' Rec₂ SRec₂) (γmid : G'.ProdFun)
  (γmid'' : G₂''.ProdFun)
  (hpre : G.IsPreconditioned s → G.Productive → G'.IsPreconditioned s')

/-- The share record of the law-offering composite: `comp`'s pair, with the second change's share
record written at the first change's law vector (equal shares where it offers none). Here the first
change, from `G` to `G'`, gives a preconditioned `G'` when `G` is preconditioned and productive. -/
theorem compLaw_shareRecord (γ m : G.ProdFun) :
    (C₁.compLaw C₂ γmid γmid'' hpre).shareRecord γ m =
      (((C₁.comp C₂ γmid γmid'' hpre).shareRecord γ m).1,
        ((C₁.comp C₂ γmid γmid'' hpre).shareRecord γ m).2,
        C₂.shareRecord γmid ((C₁.offer γmid γ m).law.getD G'.equalShares)) :=
  rfl

/-- **The composite's law vector** is the second change's law vector taken at the first change's,
where both offer one. Here the first change, from `G` to `G'`, gives a preconditioned `G'` when `G`
is preconditioned and productive. -/
theorem compLaw_offer_law (γ₂ : G₂.ProdFun) (γ m : G.ProdFun) :
    ((C₁.compLaw C₂ γmid γmid'' hpre).offer γ₂ γ m).law =
      (C₁.offer γmid γ m).law.bind fun l => (C₂.offer γ₂ γmid l).law :=
  rfl

/-- **The composite's inverse at LAW** reads the second inverse's law offer at the third share
record component, pulls it back along the second change's `undo`, and reads the first inverse's law
offer there. Here the first change, from `G` to `G'`, gives a preconditioned `G'` when `G` is
preconditioned and productive. -/
theorem compLaw_undoOffer_law (r : SRec₁ × SRec₂ × SRec₂) (γ'' : G''.ProdFun)
    (γ₂ m₂ : G₂.ProdFun) :
    ((C₁.compLaw C₂ γmid γmid'' hpre).undoOffer r γ'' γ₂ m₂).law =
      (C₂.undoOffer r.2.2 γmid'' γ₂ m₂).law.bind fun l =>
        (C₁.undoOffer r.1 γ'' γmid (C₂.undo.pullProdFun l)).law :=
  rfl

/-- **Composites at LAW.** If the first change returns `m` in a LAW–LAW round trip (handing on `l`)
and the second change returns `l` in a LAW–LAW round trip, then the law-offering composite returns
`m` in a LAW–LAW round trip. Here the first change, from `G` to `G'`, gives a preconditioned `G'`
when `G` is preconditioned and productive. -/
theorem compLaw_roundTrip_law {γ m : G.ProdFun} {γ₂ : G₂.ProdFun} {γ'' : G''.ProdFun}
    {l : G'.ProdFun} (hl : handOn (C₁.offer γmid γ m) .law = some l)
    (h₁ : C₁.RoundTrip .law .law γ m γmid γ'')
    (h₂ : C₂.RoundTrip .law .law γmid l γ₂ γmid'') :
    (C₁.compLaw C₂ γmid γmid'' hpre).RoundTrip .law .law γ m γ₂ γ'' := by
  obtain ⟨l₁, l₁'', hl₁, hl₁'', hpull₁⟩ := h₁
  obtain ⟨l₂, l₂'', hl₂, hl₂'', hpull₂⟩ := h₂
  rw [handOn_law] at hl hl₁ hl₁'' hl₂ hl₂''
  rw [hl] at hl₁
  cases hl₁
  refine ⟨l₂, l₁'', ?_, ?_, hpull₁⟩
  · rw [handOn_law, compLaw_offer_law, hl, Option.bind_some]
    exact hl₂
  · rw [handOn_law, compLaw_undoOffer_law, compLaw_shareRecord]
    simp only
    rw [hl, Option.getD_some, hl₂'', Option.bind_some, hpull₂]
    exact hl₁''

/-- **Composites at LAW return the pricing.** Under every naming-invariant family, on a `G`
admissible at the family's charge: when the first change returns `m` in a LAW–LAW round trip (the
share record written at the family's charge) handing on `l`, and the second returns `l` in a LAW–LAW
round trip, the law-offering composite returns along the first change's `G ≅ G''` the shares `m`,
the solved charges and the pricing output at `m`. Here the first change, from `G` to `G'`, gives a
preconditioned `G'` when `G` is preconditioned and productive. -/
theorem compLaw_roundTrip_law_pricing [DecidableEq V''] (𝓕 : UniformCostFamily.{u})
    (h𝓕 : 𝓕.IsNamingInvariant) (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G))
    {m : G.ProdFun} {γ₂ : G₂.ProdFun} {γ'' : G''.ProdFun} {l : G'.ProdFun}
    (hl : handOn (C₁.offer γmid ((𝓕.family V).charge G) m) .law = some l)
    (h₁ : C₁.RoundTrip .law .law ((𝓕.family V).charge G) m γmid γ'')
    (h₂ : C₂.RoundTrip .law .law γmid l γ₂ γmid'') :
    ∃ k'' : G''.ProdFun,
      (∃ k₂, handOn ((C₁.compLaw C₂ γmid γmid'' hpre).offer γ₂ ((𝓕.family V).charge G) m)
          .law = some k₂ ∧
        handOn ((C₁.compLaw C₂ γmid γmid'' hpre).undoOffer
          ((C₁.compLaw C₂ γmid γmid'' hpre).shareRecord ((𝓕.family V).charge G) m) γ'' γ₂ k₂)
          .law = some k'') ∧
      (∀ (R : V) (p : G.Production R), k'' (C₁.undo.ruleEquiv R) (C₁.undo.productionEquiv R p) = m R
          p) ∧
      (∀ R : V, G''.chargedLfp ((𝓕.family V'').charge G'') k'' (C₁.undo.ruleEquiv R) =
        G.chargedLfp ((𝓕.family V).charge G) m R) ∧
      ∀ (R : V) (p : G.Production R),
        G''.chart ((𝓕.family V'').charge G'') k'' (C₁.undo.ruleEquiv R)
            (C₁.undo.productionEquiv R p) =
          G.chart ((𝓕.family V).charge G) m R p :=
  (C₁.compLaw C₂ γmid γmid'' hpre).roundTrip_pricing 𝓕 h𝓕 hadm
    (C₁.compLaw_roundTrip_law C₂ γmid γmid'' hpre hl h₁ h₂)

end CompLaw

namespace Locality

variable {Rec : Type v} {SRec : Type w}

/-- **Locality data tracking the rule map**: below every rule reaching no altered rule, the
agreement sends each reached rule `S` of `G` to a rule of `G'` that the rule map carries back to
`S`. -/
def TracksOrigin [DecidableEq V'] {C : RecordedChange G s G' s' G'' s'' Rec SRec}
    (L : C.Locality) : Prop :=
  ∀ R hR S (hS : G.Reach R S), C.origin ((L.agree R hR).ruleEquiv ⟨S, hS⟩).1 = some S

/-- **The law vector prices to the old rows below the images**: at the charge `γ'` on `G'`,
every offered law vector, priced at `γ'`, reads along the agreements the old pricing output. -/
def LawPricesBelow [DecidableEq V'] {C : RecordedChange G s G' s' G'' s'' Rec SRec}
    (L : C.Locality) (γ' : G'.ProdFun) : Prop :=
  ∀ (γ m : G.ProdFun) (l : G'.ProdFun), (C.offer γ' γ m).law = some l →
    ∀ R hR S (hS : G.Reach R S) (p : G.Production S),
      G'.chart γ' l ((L.agree R hR).ruleEquiv ⟨S, hS⟩).1 ((L.agree R hR).productionEquiv ⟨S, hS⟩ p)
          =
        G.chart γ m S p

section Comp

variable [DecidableEq V'] [DecidableEq V₂] {Rec₁ : Type v₁} {SRec₁ : Type w₁}
  {C₁ : RecordedChange G s G' s' G'' s'' Rec₁ SRec₁}
  {G₂ : Skeleton V₂} {s₂ : V₂} {G₂'' : Skeleton V₂''} {s₂'' : V₂''}
  {Rec₂ : Type v₂} {SRec₂ : Type w₂}
  {C₂ : RecordedChange G' s' G₂ s₂ G₂'' s₂'' Rec₂ SRec₂}

/-- **The two legs' agreements chained**: below a rule `R` of `G` reaching no altered rule of the
first change, whose image reaches no altered rule of the second, `G` from `R` agrees with `G₂`
from the image of the image. -/
def compAgree (L₁ : C₁.Locality) (L₂ : C₂.Locality) (R : V)
    (h₁ : ∀ A ∈ C₁.altered, ¬ G.Reach R A) (h₂ : ∀ A ∈ C₂.altered, ¬ G'.Reach (L₁.img R) A) :
    G.ReachAgreement G₂ R (L₂.img (L₁.img R)) :=
  (L₁.agree R h₁).trans (L₂.agree (L₁.img R) h₂)

omit [DecidableEq V₂] in
/-- **Rules off the composite's altered rules.** For locality data of the first change tracking
its rule map: a rule of `G` reaching no altered rule of the composite reaches no altered rule of
the first change, and its image reaches no altered rule of the second. -/
theorem not_reach_altered_of_compLaw [DecidableEq V] (L₁ : C₁.Locality) (ho : L₁.TracksOrigin)
    (γmid : G'.ProdFun) (γmid'' : G₂''.ProdFun)
    (hpre : G.IsPreconditioned s → G.Productive → G'.IsPreconditioned s')
    {R : V} (hR : ∀ A ∈ (C₁.compLaw C₂ γmid γmid'' hpre).altered, ¬ G.Reach R A) :
    (∀ A ∈ C₁.altered, ¬ G.Reach R A) ∧ ∀ A ∈ C₂.altered, ¬ G'.Reach (L₁.img R) A := by
  have h₁ : ∀ A ∈ C₁.altered, ¬ G.Reach R A := fun A hA =>
    hR A (Finset.mem_union_left _ hA)
  refine ⟨h₁, fun A' hA' hreach => ?_⟩
  obtain ⟨⟨S, hS⟩, hSeq⟩ := (L₁.agree R h₁).ruleEquiv.surjective ⟨A', hreach⟩
  have horig : C₁.origin A' = some S := by
    have := ho R h₁ S hS
    rw [hSeq] at this
    exact this
  exact hR S (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, A', hA', horig⟩))
    hS

/-- Along the chained agreements, the second change's keep vector taken at the first change's keep
vector reads the old shares. Here the agreements are those below a rule that reaches no altered rule
of the first change and whose image reaches no altered rule of the second. -/
theorem keep_comp (L₁ : C₁.Locality) (L₂ : C₂.Locality) {γmid : G'.ProdFun} {γ₂ : G₂.ProdFun}
    {γ m : G.ProdFun} {k₁ : G'.ProdFun} {k₂ : G₂.ProdFun}
    (hk₁ : (C₁.offer γmid γ m).keep = some k₁) (hk₂ : (C₂.offer γ₂ γmid k₁).keep = some k₂)
    (R : V) (h₁ : ∀ A ∈ C₁.altered, ¬ G.Reach R A)
    (h₂ : ∀ A ∈ C₂.altered, ¬ G'.Reach (L₁.img R) A) (S : V) (hS : G.Reach R S)
    (p : G.Production S) :
    k₂ ((compAgree L₁ L₂ R h₁ h₂).ruleEquiv ⟨S, hS⟩).1
        ((compAgree L₁ L₂ R h₁ h₂).productionEquiv ⟨S, hS⟩ p) = m S p :=
  (L₂.keep_eq γ₂ γmid k₁ k₂ hk₂ (L₁.img R) h₂ _ ((L₁.agree R h₁).ruleEquiv ⟨S, hS⟩).2
    ((L₁.agree R h₁).productionEquiv ⟨S, hS⟩ p)).trans (L₁.keep_eq γmid γ m k₁ hk₁ R h₁ S hS p)

/-- Along the chained agreements, rows of `G₂` that read the pricing output of `G'` at a vector `l₁`
along the second agreement read the old pricing output, when `l₁` prices to it along the first
agreement. Here the agreements are those below a rule that reaches no altered rule of the first
change and whose image reaches no altered rule of the second. -/
theorem rows_comp (L₁ : C₁.Locality) (L₂ : C₂.Locality) {γmid : G'.ProdFun} {γ m : G.ProdFun}
    {l₁ : G'.ProdFun} {Q₂ : G₂.ProdFun}
    (hQ₂ : ∀ R' hR' S' (hS' : G'.Reach R' S') (p' : G'.Production S'),
      Q₂ ((L₂.agree R' hR').ruleEquiv ⟨S', hS'⟩).1 ((L₂.agree R' hR').productionEquiv ⟨S', hS'⟩ p')
          =
        G'.chart γmid l₁ S' p')
    (R : V) (h₁ : ∀ A ∈ C₁.altered, ¬ G.Reach R A)
    (h₂ : ∀ A ∈ C₂.altered, ¬ G'.Reach (L₁.img R) A)
    (hpr : ∀ S (hS : G.Reach R S) (p : G.Production S),
      G'.chart γmid l₁ ((L₁.agree R h₁).ruleEquiv ⟨S, hS⟩).1
          ((L₁.agree R h₁).productionEquiv ⟨S, hS⟩ p) = G.chart γ m S p)
    (S : V) (hS : G.Reach R S) (p : G.Production S) :
    Q₂ ((compAgree L₁ L₂ R h₁ h₂).ruleEquiv ⟨S, hS⟩).1
        ((compAgree L₁ L₂ R h₁ h₂).productionEquiv ⟨S, hS⟩ p) = G.chart γ m S p :=
  (hQ₂ (L₁.img R) h₂ _ ((L₁.agree R h₁).ruleEquiv ⟨S, hS⟩).2
    ((L₁.agree R h₁).productionEquiv ⟨S, hS⟩ p)).trans (hpr S hS p)

/-- **The locality data of the law-offering composite**, from the two legs' data: the images compose
and the agreements chain. It needs the first change's data to track its rule map, the first change
to offer a keep vector at `γmid` at every old charge and shares, and its law vectors at `γmid` to
price to the old rows along its agreements. Here the first change, from `G` to `G'`, gives a
preconditioned `G'` when `G` is preconditioned and productive. -/
noncomputable def comp [DecidableEq V] (L₁ : C₁.Locality) (L₂ : C₂.Locality)
    (ho : L₁.TracksOrigin) (γmid : G'.ProdFun) (γmid'' : G₂''.ProdFun)
    (hpre : G.IsPreconditioned s → G.Productive → G'.IsPreconditioned s')
    (hkeep : ∀ γ m : G.ProdFun, ∃ k, (C₁.offer γmid γ m).keep = some k)
    (hlaw : L₁.LawPricesBelow γmid) :
    (C₁.compLaw C₂ γmid γmid'' hpre).Locality where
  img R := L₂.img (L₁.img R)
  agree R hR := compAgree L₁ L₂ R (not_reach_altered_of_compLaw L₁ ho γmid γmid'' hpre hR).1
    (not_reach_altered_of_compLaw L₁ ho γmid γmid'' hpre hR).2
  keep_eq γ₂ γ m k₂ hk₂ R hR S hS p := by
    obtain ⟨k₁, hk₁⟩ := hkeep γ m
    have h' : ((handOn (C₁.offer γmid γ m) .keep).bind fun k => (C₂.offer γ₂ γmid k).keep) =
        some k₂ := hk₂
    rw [handOn_keep_some _ hk₁, Option.bind_some] at h'
    exact keep_comp L₁ L₂ hk₁ h' R _ _ S hS p
  law_eq γ₂ γ m l₂ hl₂ := by
    have h' : ((C₁.offer γmid γ m).law.bind fun l => (C₂.offer γ₂ γmid l).law) = some l₂ := hl₂
    obtain ⟨l₁, hl₁, hl₂'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨Q₂, hQ₂, hread⟩ := L₂.law_eq γ₂ γmid l₁ l₂ hl₂'
    exact ⟨Q₂, hQ₂, fun R hR S hS p => rows_comp L₁ L₂ hread R _ _ (hlaw γ m l₁ hl₁ R _) S hS p⟩

end Comp

end Locality

/-- **KEEP and LAW of the law-offering composite agree off its altered rules.** Under a family
satisfying the contract, on a `G` admissible at the family's charge and productive `G'` and `G₂` at
positive family charges, the intermediate charge being the family's charge on `G'`, given locality
data of both changes, the first tracking its rule map: where the first change offers a keep vector
that is a share vector, and the composite offers a keep vector that is a share vector and a law
vector (at the family charges and shares `m`), the composite's two vectors agree at every production
of every rule reached from the image of a rule of `G` that reaches no altered rule of the composite.
Here the first change, from `G` to `G'`, gives a preconditioned `G'` when `G` is preconditioned and
productive. -/
theorem compLaw_keep_eq_law_off_altered [DecidableEq V] [DecidableEq V'] [DecidableEq V₂]
    {Rec₁ : Type v₁} {SRec₁ : Type w₁} (C₁ : RecordedChange G s G' s' G'' s'' Rec₁ SRec₁)
    {G₂ : Skeleton V₂} {s₂ : V₂} {G₂'' : Skeleton V₂''} {s₂'' : V₂''}
    {Rec₂ : Type v₂} {SRec₂ : Type w₂} (C₂ : RecordedChange G' s' G₂ s₂ G₂'' s₂'' Rec₂ SRec₂)
    (γmid'' : G₂''.ProdFun)
    (hpre : G.IsPreconditioned s → G.Productive → G'.IsPreconditioned s')
    (L₁ : C₁.Locality) (L₂ : C₂.Locality) (ho : L₁.TracksOrigin)
    (𝓕 : UniformCostFamily.{u}) (hc : 𝓕.SatisfiesContract)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G))
    (hp' : G'.Productive) (hγ' : G'.IsPositiveCharge ((𝓕.family V').charge G'))
    (hp₂ : G₂.Productive)
    (hγ₂ : G₂.IsPositiveCharge ((𝓕.family V₂).charge G₂))
    {m : G.ProdFun} {k₁ : G'.ProdFun} {k₂ l₂ : G₂.ProdFun}
    (hk₁ : (C₁.offer ((𝓕.family V').charge G') ((𝓕.family V).charge G) m).keep = some k₁)
    (hk₁sv : G'.IsShareVector k₁)
    (hk₂ : ((C₁.compLaw C₂ ((𝓕.family V').charge G') γmid'' hpre).offer
      ((𝓕.family V₂).charge G₂) ((𝓕.family V).charge G) m).keep = some k₂)
    (hk₂sv : G₂.IsShareVector k₂)
    (hl₂ : ((C₁.compLaw C₂ ((𝓕.family V').charge G') γmid'' hpre).offer
      ((𝓕.family V₂).charge G₂) ((𝓕.family V).charge G) m).law = some l₂) :
    ∀ R, (∀ A ∈ (C₁.compLaw C₂ ((𝓕.family V').charge G') γmid'' hpre).altered,
        ¬ G.Reach R A) → ∀ T : V₂, G₂.Reach (L₂.img (L₁.img R)) T →
      ∀ e : G₂.Production T, k₂ T e = l₂ T e := by
  intro R hR T hT e
  obtain ⟨h₁, h₂⟩ := Locality.not_reach_altered_of_compLaw L₁ ho _ γmid'' hpre hR
  have hk₂' : (C₂.offer ((𝓕.family V₂).charge G₂) ((𝓕.family V').charge G') k₁).keep =
      some k₂ := by
    have h' : ((handOn (C₁.offer ((𝓕.family V').charge G') ((𝓕.family V).charge G) m)
        .keep).bind fun k =>
          (C₂.offer ((𝓕.family V₂).charge G₂) ((𝓕.family V').charge G') k).keep) =
        some k₂ := hk₂
    rwa [handOn_keep_some _ hk₁, Option.bind_some] at h'
  have hl₂b : ((C₁.offer ((𝓕.family V').charge G') ((𝓕.family V).charge G) m).law.bind
      fun l => (C₂.offer ((𝓕.family V₂).charge G₂) ((𝓕.family V').charge G') l).law) =
        some l₂ := hl₂
  obtain ⟨l₁, hl₁, hl₂'⟩ := Option.bind_eq_some_iff.1 hl₂b
  have hkl₁ := C₁.keep_eq_law_off_altered L₁ 𝓕 hc hadm hp' hγ' hk₁ hk₁sv hl₁ R h₁
  have hpr : ∀ S (hS : G.Reach R S) (p : G.Production S),
      G'.chart ((𝓕.family V').charge G') l₁ ((L₁.agree R h₁).ruleEquiv ⟨S, hS⟩).1
          ((L₁.agree R h₁).productionEquiv ⟨S, hS⟩ p) = G.chart ((𝓕.family V).charge G) m S p :=
    fun S hS p =>
      (chart_congr_on (D := G'.Reach (L₁.img R))
        (fun _ hR' p _ _ hS' => G'.reach_of_reach_of_mult_ne_zero hR' p hS') hkl₁ _
        ((L₁.agree R h₁).ruleEquiv ⟨S, hS⟩).2 _).symm.trans
      ((L₁.agree R h₁).chart_eq
        (fun S hS p => hc.isLocal.charge_eq_of_reach hadm.productive hp'
          (L₁.agree R h₁) hS p)
        (L₁.keep_eq _ _ _ k₁ hk₁ R h₁) S hS p)
  obtain ⟨Q₂, rfl, hread⟩ := L₂.law_eq _ _ l₁ _ hl₂'
  exact (ReachAgreement.lawShares_eq_of_agree (Locality.compAgree L₁ L₂ R h₁ h₂) hp₂ hγ₂
    hk₂sv (γ := (𝓕.family V).charge G) (m := m)
    (fun S hS p => hc.isLocal.charge_eq_of_reach hadm.productive hp₂
      (Locality.compAgree L₁ L₂ R h₁ h₂) hS p)
    (Locality.keep_comp L₁ L₂ hk₁ hk₂' R h₁ h₂)
    (Locality.rows_comp L₁ L₂ hread R h₁ h₂ hpr) T hT e).symm

end RecordedChange

end Skeleton

end PricedGrammars
