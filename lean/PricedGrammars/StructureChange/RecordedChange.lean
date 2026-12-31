/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.Pricing.FamilyBaseReadout
public import PricedGrammars.StructureChange.SharePolicy
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ReachAgreementSolve
import PricedGrammars.Solver.ResolveChangeSolve
import PricedGrammars.StructureChange.KeepLawAgreement
import PricedGrammars.StructureChange.MaskOrphanRecord
import PricedGrammars.StructureChange.SkeletonIsoPricing

/-!
# Recorded changes: one contract for the structure changes and what it guarantees

A structure change turns a skeleton `G` with start `s` into a skeleton `G'` with start `s'`. A
*recorded change* presents such a change with everything needed to price the new skeleton, to
hand on shares to it, to re-solve it from the old solution, and to undo it: its rule map, its
record and the skeleton `G''` its inverse computes from that record (with an isomorphism
`G ≅ G''` start to start), its offer of a keep vector and a law vector, the inverse's offer
reading a share record, its gate, and its altered rules. A recorded change is built only where
its operation is formed; the operation's refusal criterion is its own predicate, stated beside the
operation. Six guarantees are proved once against this contract, for every recorded change at
once; a named change obtains them by being presented as a recorded change.

## Main definitions

* `Skeleton.SkeletonIso.pullProdFun` — a production function of the target of an
  isomorphism of skeletons, read back on its source; `Skeleton.SkeletonIso.pullShareRules` — the
  offers on the target read back on the source the same way.
* `Skeleton.RecordedChange` — the contract of a structure change with a record.
* `Skeleton.RecordedChange.RoundTrip` — a round trip of a recorded change at a pair of
  share policies returning the shares `m`.
* `Skeleton.RecordedChange.Locality` — an image of every rule reaching no altered rule,
  with an agreement of the skeletons below it along which the keep vector reads the old shares and
  the law vector prices to the old rows.
* `Skeleton.RecordedChange.comp` — the composite of two recorded changes: maps composed, records and
  share records paired, the first change's KEEP vector handed to the second, no law vector, and the
  reversed composite as inverse; it is formed when the first change gives a preconditioned `G'` from
  a preconditioned, productive `G`.

## Main results

* `GrammarChange.certifiedWarmStart` — for every skeleton map, at fixed points of `G` (at `(γ, m)`)
  and of `G'` (at a positive charge `γ'` and a share vector `m'`, `G'` productive): every
  unaffected rule's new solved charge is the carried value, and the checked carried state with
  the structural bound as fallback is a supersolution.
* `RecordedChange.offer_safe` — a recorded change of a preconditioned, productive
  `G`, at a positive charge on `G'`, under the change's standing hypotheses and at a share vector
  `m`: every policy that hands on a vector hands on a share vector at which `G'` prices safely;
  KEEP and EQUAL always hand one on; GIVEN hands on exactly the share vectors.
* `RecordedChange.undo_pricing` — under every naming-invariant family on an admissible `G`: the
  charge, the solved charges and the pricing output at equal shares, and the base, return along
  `G ≅ G''`.
* `RecordedChange.roundTrip_pricing` — under every naming-invariant family on an admissible `G`, a
  round trip at any pair of policies, with the share record written at the family's charge,
  returns the shares, the solved charges and the pricing output along `G ≅ G''`.
* `RecordedChange.keep_eq_law_off_altered` — under a family satisfying the contract, on an
  admissible `G` and a productive `G'` at a positive charge, given locality data and a
  keep vector that is a share vector: where both a keep and a law vector are offered, they agree
  at every production of every rule reached from the image of a rule that reaches no altered rule.
* `RecordedChange.warmStart` — from a nonnegative fixed point of `G`, on a productive `G'` at a
  positive charge and a share vector, with nonnegative start values at new rules: unaffected rules
  keep their carried value, every fair iteration from the carried state converges to the new fixed
  point, a carried state that the new fixed point exceeds at a carried rule is not a supersolution,
  and the checked carried state is a supersolution.
* `RecordedChange.comp_roundTrip_keep` — if the first change returns `m` in a KEEP–KEEP round trip
  and the second returns the first's keep vector in a KEEP–KEEP round trip, the composite returns
  `m` in a KEEP–KEEP round trip; the composite's inverse computes the first change's `G''`.
* `Skeleton.SkeletonIso.chart_pullProdFun` — the chart commutes with reading production
  functions through an isomorphism of skeletons with starts; any charge, any shares.
* `Skeleton.SkeletonIso.pullShareRules_isSafe` — safe offers read back through an isomorphism of
  skeletons are safe.

## Modeling decisions

* **Charges and shares are arguments, never fields.** The offer is a function of the new charge,
  the old charge and the old shares; the share record is a function of the old charge and shares.
  A named change supplies these functions; nothing here installs a law: the pricing output is
  always the chart of a charge and a share vector.
* **The inverse is a function of the record.** `inverse` is a skeleton operation on `G'` reading a
  record (a named change supplies it, applied to `G'`); `inverse_spec` ties `G''` to its value at
  the change's own record, and `undo` is the isomorphism `G ≅ G''` carrying multiplicities and the
  surcharge field. The share record is separate data, read by the inverse's offer.
* **Universes and record types.** The rule types live in one universe `u` (the naming-invariant
  families are uniform over a universe). The type of the record and the type of the share record
  are parameters of `RecordedChange`, each in its own universe: a record of deleted productions
  lives one universe above the rule type, its share record need not. A composite's record types
  are the products.
* **A recorded change is a formed change.** The contract has no refusal field: a recorded change is
  given only where its operation is formed, the operation's formation hypothesis being the
  instance's binder. The refusal criterion of each operation is its own predicate on the inputs,
  with its two-way lemma, beside the operation.
* **The gate is read on the result.** `gate` states that the change of a
  preconditioned, productive `G` has a productive `G'`; admissibility of `G'` at a
  charge is a separate hypothesis wherever a statement reads it.
* **Standing hypotheses are change-specific.** `KeepStanding` and `LawStanding` are the
  hypotheses under which a change proves its offered vectors to be share vectors; a statement
  using the safety of the offer takes them as hypotheses.
* **The composite.** Its rule map is the composite of the two (a rule of `G₂` is new when either
  step makes it new, and takes the start value of the step that made it new); its derivation map
  is the composite where both have one; its altered rules are the first's together with the rules
  of `G` that the second's altered rules carry; it hands the
  first change's KEEP vector, read at an intermediate charge `γmid` on `G'`, to the second; it
  offers no law vector, and neither does its inverse's offer; its inverse is the reversed
  composite, which reads the pair of share records and returns the first change's `G''`.

## Scope

* The `inverse` field is typed `Record → Skeleton V'' × V''` and `inverse_spec` names only its
  value: the type does not force the inverse to read `G'`, and the instances for a duplication, an
  annotation, a depth limit and a constraint (in
  `PricedGrammars.StructureChange.RecordedChangeInstances` and
  `PricedGrammars.StructureChange.RecordedChangeInstancesSync`) set it to the constant `(G, s)`. The
  undo claim is proved change by change by named skeleton operations on `G'` (the lift mask, the
  copies' merge, unmasking, deleting the fresh start, re-rooting), not through this field.

* No named change is presented as a recorded change in this module.
* `keep_eq_law_off_altered` holds only where the change supplies `Locality` data; a composite is
  not given such data, and no KEEP = LAW statement is made for composites.
* A composite offers no law vector, so a round trip of a composite at LAW is not covered;
  `comp_roundTrip_keep` is at KEEP only.
* `undo_pricing` and `roundTrip_pricing` require the family to be naming invariant and `G` to be
  admissible at the family's charge.
* `warmStart` and `GrammarChange.certifiedWarmStart` read fixed points supplied as hypotheses;
  convergence of the warm-started iteration needs a nonnegative carried state.
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

/-- **The warm start with a certified start, at a skeleton map.** At a fixed point `Γ` of
`G` and a fixed point `Γ'` of a productive `G'` at a positive charge and a share vector: every
unaffected rule's new solved charge is the value the carried state gives it, and the carried
state checked against the new grammar, with the structural bound as fallback, is a
supersolution. -/
theorem GrammarChange.certifiedWarmStart {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V']
    {G : Skeleton V} {G' : Skeleton V'}
    (chg : GrammarChange G G') {γ m : G.ProdFun} {Γ : V
        → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    {γ' m' : G'.ProdFun} (hγ' : G'.IsPositiveCharge γ') (hm' : G'.IsShareVector m')
    (hp' : G'.Productive) {Γ' : V'
        → ℝ} (hΓ' : G'.IsNonnegFixedPoint γ' m' Γ') (v : V' → ℝ) :
    (∀ R' ∈ chg.unaffectedRules γ m γ' m', Γ' R' = chg.carriedState Γ v R') ∧
    G'.IsSupersolution γ' m' (G'.checkedStart γ' m' (chg.carriedState Γ v)
      (G'.boundStart γ' m' (chg.carriedState Γ v))) := by
  refine ⟨fun R' hR' => ?_, ?_⟩
  · obtain ⟨R, hR, -⟩ := chg.isCarriedRule_of_mem_unaffectedRules hR'
    rw [chg.carriedState_of_origin_eq_some Γ v hR]
    exact (chg.unaffectedRules_resolve hΓ hγ' hm'.1 hΓ').2.1 R' hR' R hR
  · refine G'.isSupersolution_checkedStart _ ?_
    rw [Skeleton.boundStart_eq]
    exact G'.isSupersolution_checkedStart _
      (ChargedSolveBracket.isSupersolution_structuralBound hp' hγ' hm'.1)

namespace Skeleton

universe u v w v₁ v₂ w₁ w₂

/-- KEEP hands on a share vector when the offered keep vector, if any, is one. -/
theorem isShareVector_of_handOn_keep {W : Type*} [Fintype W] {H : Skeleton W}
    {r : ShareRules H} (hr : ∀ x ∈ r.keep, H.IsShareVector x) {k : H.ProdFun}
    (h : handOn r .keep = some k) : H.IsShareVector k := by
  cases hk : r.keep with
  | none =>
    rw [handOn_keep_none r hk, Option.some.injEq] at h
    exact h ▸ isShareVector_equalShares
  | some x =>
    rw [handOn_keep_some r hk, Option.some.injEq] at h
    exact h ▸ hr x hk

/-- **A production function of the target of an isomorphism of skeletons, read back on its
source**: a production of `G` reads the value at its image. -/
def SkeletonIso.pullProdFun {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V}
    {H : Skeleton V'} {s : V} {s' : V'} (e : G.SkeletonIso H s s') (f : H.ProdFun) :
    G.ProdFun :=
  fun R p => f (e.ruleEquiv R) (e.productionEquiv R p)

/-- **The chart commutes with reading through an isomorphism of skeletons**: the pricing output of
the pulled charge and shares is the pulled pricing output. Any charge and any shares. -/
theorem SkeletonIso.chart_pullProdFun {V W : Type*} [Fintype V] [Fintype W]
    {G : Skeleton V} {H : Skeleton W} {s : V} {t : W} (e : G.SkeletonIso H s t)
    (γ m : H.ProdFun) :
    G.chart (e.pullProdFun γ) (e.pullProdFun m) = e.pullProdFun (H.chart γ m) := by
  funext R p
  exact ((e.chargedLfp_chart_eq (fun _ _ => rfl) (fun _ _ => rfl)).2 R p).symm

/-- **Offers read back through an isomorphism of skeletons**: the keep and law vectors offered on
the target, each read back on the source (`SkeletonIso.pullProdFun`). -/
def SkeletonIso.pullShareRules {W W' : Type*} [Fintype W] [Fintype W'] {H : Skeleton W}
    {H' : Skeleton W'} {t : W} {t' : W'} (e : H.SkeletonIso H' t t') (r : ShareRules H') :
    ShareRules H :=
  ⟨r.keep.map e.pullProdFun, r.law.map e.pullProdFun⟩

/-- **Safe offers read back through an isomorphism of skeletons are safe.** -/
theorem SkeletonIso.pullShareRules_isSafe {W W' : Type*} [Fintype W] [Fintype W']
    {H : Skeleton W} {H' : Skeleton W'} {t : W} {t' : W'} (e : H.SkeletonIso H' t t')
    {r : ShareRules H'} (hr : r.IsSafe) : (e.pullShareRules r).IsSafe := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨k₀, hk₀, rfl⟩ := Option.mem_map.1 hk
    exact e.isShareVector_comp (hr.1 k₀ hk₀)
  · obtain ⟨k₀, hk₀, rfl⟩ := Option.mem_map.1 hk
    exact e.isShareVector_comp (hr.2 k₀ hk₀)

variable {V V' V'' V₂ V₂'' : Type u} [Fintype V] [Fintype V'] [Fintype V''] [Fintype V₂]
  [Fintype V₂'']

/-- **A recorded change** `G ⇝ G'` (start `s` to start `s'`), undone to `G''` (start `s''`): a
structure change presented with
* its rule map (`origin`, the rule of `G` each rule of `G'` carries) and the start value of the
  re-solve at each new rule;
* its derivation map, where it has one;
* its record (of type `Record`), the inverse as a skeleton operation reading a record, the
  skeleton `G''` the inverse computes from the change's own record, and an isomorphism `G ≅ G''`
  start to start carrying the multiplicities and the surcharge field;
* its share record (of type `ShareRecord`), written at the old charge and shares;
* its offer on `G'` (keep and law vector, each where it has one), read at the new charge, the old
  charge and the old shares, with the standing hypotheses under which each is a share vector, and
  its inverse's offer on `G''`, which reads a share record;
* its gate: the change of a preconditioned, productive skeleton has a productive result;
* its altered rules, the rules of `G` whose rows it alters. -/
structure RecordedChange (G : Skeleton V) (s : V) (G' : Skeleton V') (s' : V')
    (G'' : Skeleton V'') (s'' : V'') (Record : Type v) (ShareRecord : Type w)
    extends GrammarChange G G' where
  /-- The start value of the re-solve at a rule with no origin. -/
  newRuleStart : V' → ℝ
  /-- The derivation map, where the change has one. -/
  derivMap : Option (G.Derivation s → G'.Derivation s')
  /-- The record the change writes. -/
  record : Record
  /-- The inverse: a skeleton operation (on `G'`) reading a record. -/
  inverse : Record → Skeleton V'' × V''
  /-- `G''` with its start is the inverse applied to the change's own record. -/
  inverse_spec : inverse record = (G'', s'')
  /-- What the inverse returns is `G`, start to start, with every production's data. -/
  undo : G.SkeletonIso G'' s s''
  /-- The share record the change writes at the old charge and the old shares. -/
  shareRecord : G.ProdFun → G.ProdFun → ShareRecord
  /-- The change's offer on `G'` at the new charge, the old charge and the old shares. -/
  offer : G'.ProdFun → G.ProdFun → G.ProdFun → ShareRules G'
  /-- The inverse's offer on `G''`, reading a share record, at the charge on `G''`, the charge on
  `G'` and the shares on `G'`. -/
  undoOffer : ShareRecord → G''.ProdFun → G'.ProdFun → G'.ProdFun → ShareRules G''
  /-- The gate: the change of a preconditioned, productive skeleton has a productive result. -/
  gate : G.IsPreconditioned s → G.Productive → G'.Productive
  /-- The standing hypotheses (at the old charge, the old shares, the new charge) under which the
  offered keep vector is a share vector. -/
  KeepStanding : G.ProdFun → G.ProdFun → G'.ProdFun → Prop
  /-- The offered keep vector is a share vector under its standing hypotheses. -/
  keep_safe : ∀ γ m γ', KeepStanding γ m γ' → G.IsShareVector m →
    ∀ k ∈ (offer γ' γ m).keep, G'.IsShareVector k
  /-- The standing hypotheses under which the offered law vector is a share vector. -/
  LawStanding : G.ProdFun → G.ProdFun → G'.ProdFun → Prop
  /-- The offered law vector is a share vector under its standing hypotheses. -/
  law_safe : ∀ γ m γ', LawStanding γ m γ' → G.IsShareVector m →
    ∀ l ∈ (offer γ' γ m).law, G'.IsShareVector l
  /-- The rules of `G` whose rows the change alters. -/
  altered : Finset V

namespace RecordedChange

variable {G : Skeleton V} {s : V} {G' : Skeleton V'} {s' : V'}
  {G'' : Skeleton V''} {s'' : V''} {Rec : Type v} {SRec : Type w}

/-- **A round trip at a pair of policies returning `m`**: under `π'` the change hands on `k`;
under `π''` the inverse, reading the share record written at `(γ, m)`, hands on `k''` from `k`;
and `k''` read back along `G ≅ G''` is `m`. -/
def RoundTrip (C : RecordedChange G s G' s' G'' s'' Rec SRec) (π' : SharePolicy G')
    (π'' : SharePolicy G'') (γ m : G.ProdFun) (γ' : G'.ProdFun) (γ'' : G''.ProdFun) : Prop :=
  ∃ k k'', handOn (C.offer γ' γ m) π' = some k ∧
    handOn (C.undoOffer (C.shareRecord γ m) γ'' γ' k) π'' = some k'' ∧ C.undo.pullProdFun k'' = m

/-- **Offer safety.** A recorded change of a preconditioned, productive skeleton, at
a positive charge on `G'`, under the change's standing hypotheses at a share vector `m`: every
policy that hands on a vector hands on a share vector of `G'` at which the solved charges are
the fixed point and the pricing output is a proper, strictly positive, subcritical law; KEEP and
EQUAL always hand one on; GIVEN hands on the caller's vector exactly when it is a share vector. -/
theorem offer_safe [DecidableEq V'] (C : RecordedChange G s G' s' G'' s'' Rec SRec)
    (hpre : G.IsPreconditioned s) (hp : G.Productive)
    {γ m : G.ProdFun} {γ' : G'.ProdFun} (hm : G.IsShareVector m)
    (hγ' : G'.IsPositiveCharge γ') (hk : C.KeepStanding γ m γ') (hl : C.LawStanding γ m γ') :
    (∀ (π : SharePolicy G') (m' : G'.ProdFun), handOn (C.offer γ' γ m) π = some m' →
      G'.IsShareVector m' ∧ G'.IsNonnegFixedPoint γ' m' (G'.chargedLfp γ' m') ∧
        G'.IsProperLaw (G'.chart γ' m') ∧ G'.IsPositiveLaw (G'.chart γ' m') ∧
        G'.IsSubcriticalLaw (G'.chart γ' m')) ∧
    (∃ m', handOn (C.offer γ' γ m) .keep = some m') ∧
    (∃ m', handOn (C.offer γ' γ m) .equal = some m') ∧
    (∀ m', G'.IsShareVector m' → handOn (C.offer γ' γ m) (.given m') = some m') ∧
    (∀ m', ¬ G'.IsShareVector m' → handOn (C.offer γ' γ m) (.given m') = none) :=
  handOn_safe (C.gate hpre hp) hγ'
    ⟨C.keep_safe γ m γ' hk hm, C.law_safe γ m γ' hl hm⟩

/-- **The inverse's return.** Under every naming-invariant family, on a `G` admissible at the
family's charge, along the isomorphism `G ≅ G''` onto the skeleton the change's inverse returns: the
charge of every production, the solved charges and the pricing output at equal shares, and the base,
return. -/
theorem undo_pricing [DecidableEq V] [DecidableEq V'']
    (C : RecordedChange G s G' s' G'' s'' Rec SRec) (𝓕 : UniformCostFamily.{u})
    (h𝓕 : 𝓕.IsNamingInvariant) (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    (∀ (R : V) (p : G.Production R), (𝓕.family V'').charge G'' (C.undo.ruleEquiv R)
      (C.undo.productionEquiv R p) = (𝓕.family V).charge G R p) ∧
    (∀ R : V,
        G''.chargedLfp ((𝓕.family V'').charge G'') G''.equalShares (C.undo.ruleEquiv R) =
      G.chargedLfp ((𝓕.family V).charge G) G.equalShares R) ∧
    (∀ (R : V) (p : G.Production R),
      G''.chart ((𝓕.family V'').charge G'') G''.equalShares (C.undo.ruleEquiv R)
          (C.undo.productionEquiv R p) = G.chart ((𝓕.family V).charge G) G.equalShares R p) ∧
    ((∀ R : V, (PricingReadout.familyReadout (𝓕.family V'') G'').solvedCharge (C.undo.ruleEquiv R)
        =
        (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge R) ∧
      ∀ (R : V) (p : G.Production R),
        PricingReadout.familyBaseRows (𝓕.family V'') G'' (C.undo.ruleEquiv R)
            (C.undo.productionEquiv R
            p) =
          PricingReadout.familyBaseRows (𝓕.family V) G R p) :=
  SkeletonIso.familyPricing_transport G G'' s s'' C.undo 𝓕 h𝓕 hadm

/-- **Round trips return the pricing.** Under every naming-invariant family, on a `G` admissible
at the family's charge: a round trip at any pair of policies, with the share record written at the
family's charge and the shares `m`, returns along `G ≅ G''` the shares `m`, the solved charges
and the pricing output at `m`. -/
theorem roundTrip_pricing [DecidableEq V] [DecidableEq V'']
    (C : RecordedChange G s G' s' G'' s'' Rec SRec) {π' : SharePolicy G'}
    {π'' : SharePolicy G''} (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) {m : G.ProdFun}
    {γ' : G'.ProdFun} {γ'' : G''.ProdFun}
    (h : C.RoundTrip π' π'' ((𝓕.family V).charge G) m γ' γ'') :
    ∃ k'' : G''.ProdFun, (∃ k, handOn (C.offer γ' ((𝓕.family V).charge G) m) π' = some k ∧
        handOn (C.undoOffer (C.shareRecord ((𝓕.family V).charge G) m) γ'' γ' k) π'' =
          some k'') ∧
      (∀ (R : V) (p : G.Production R), k'' (C.undo.ruleEquiv R) (C.undo.productionEquiv R p) = m R
          p) ∧
      (∀ R : V, G''.chargedLfp ((𝓕.family V'').charge G'') k'' (C.undo.ruleEquiv R) =
        G.chargedLfp ((𝓕.family V).charge G) m R) ∧
      ∀ (R : V) (p : G.Production R),
        G''.chart ((𝓕.family V'').charge G'') k'' (C.undo.ruleEquiv R) (C.undo.productionEquiv R p)
            =
          G.chart ((𝓕.family V).charge G) m R p := by
  obtain ⟨k, k'', hk, hk'', hpull⟩ := h
  have hm : ∀ (R : V) (p : G.Production R), k'' (C.undo.ruleEquiv R) (C.undo.productionEquiv R p)
      = m R p :=
    fun R p => congrFun (congrFun hpull R) p
  obtain ⟨-, hW, hchart⟩ :=
    SkeletonIso.familyPricing_transport_shares G G'' s s'' C.undo 𝓕 h𝓕 hadm hm
  exact ⟨k'', ⟨k, hk, hk''⟩, hm, hW, hchart⟩

/-- **The locality data of a change**: an image in `G'` of every rule of `G`, and below every rule
that reaches no altered rule an agreement of the skeletons onto the part below its image, along
which every offered keep vector reads the old shares and every offered law vector is the chart's
read-off of rows that read the old pricing output. -/
structure Locality [DecidableEq V'] (C : RecordedChange G s G' s' G'' s'' Rec SRec) where
  /-- The image of a rule. -/
  img : V → V'
  /-- Below a rule that reaches no altered rule, the skeletons agree. -/
  agree : ∀ R : V, (∀ A ∈ C.altered, ¬ G.Reach R A) → G.ReachAgreement G' R (img R)
  /-- Along the agreement every offered keep vector reads the old shares. -/
  keep_eq : ∀ (γ' : G'.ProdFun) (γ m : G.ProdFun) (k : G'.ProdFun), (C.offer γ' γ m).keep = some k →
    ∀ R hR S (hS : G.Reach R S) (p : G.Production S),
      k ((agree R hR).ruleEquiv ⟨S, hS⟩) ((agree R hR).productionEquiv ⟨S, hS⟩ p) = m S p
  /-- Every offered law vector is the chart's read-off of rows that read the old pricing output
  along the agreement. -/
  law_eq : ∀ (γ' : G'.ProdFun) (γ m : G.ProdFun) (l : G'.ProdFun), (C.offer γ' γ m).law = some l →
    ∃ Q' : G'.ProdFun, l = G'.lawShares γ' Q' ∧ ∀ R hR S (hS : G.Reach R S) (p : G.Production S),
      Q' ((agree R hR).ruleEquiv ⟨S, hS⟩) ((agree R hR).productionEquiv ⟨S, hS⟩ p) = G.chart γ m S p

/-- **KEEP and LAW agree off the altered rules.** Under a family satisfying the contract, on a `G`
admissible at the family's charge and a productive `G'` at a positive family charge, given locality
data of a recorded change from `G` to `G'`: where the change offers a keep vector that is a share
vector and a law vector (at the two family charges and shares `m`), the two agree at every
production of every rule reached from the image of a rule that reaches no altered rule. -/
theorem keep_eq_law_off_altered [DecidableEq V] [DecidableEq V']
    (C : RecordedChange G s G' s' G'' s'' Rec SRec) (L : C.Locality)
    (𝓕 : UniformCostFamily.{u}) (hc : 𝓕.SatisfiesContract)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G))
    (hp' : G'.Productive) (hγ' : G'.IsPositiveCharge ((𝓕.family V').charge G'))
    {m : G.ProdFun} {k l : G'.ProdFun}
    (hk : (C.offer ((𝓕.family V').charge G') ((𝓕.family V).charge G) m).keep = some k)
    (hksv : G'.IsShareVector k)
    (hl : (C.offer ((𝓕.family V').charge G') ((𝓕.family V).charge G) m).law = some l) :
    ∀ R (_ : ∀ A ∈ C.altered, ¬ G.Reach R A) (T : V'), G'.Reach (L.img R) T →
      ∀ e : G'.Production T, k T e = l T e := by
  intro R hR T hT e
  obtain ⟨Q', rfl, hQ'⟩ := L.law_eq _ _ _ l hl
  exact (ReachAgreement.lawShares_eq_of_agree (L.agree R hR) hp' hγ' hksv
    (γ := (𝓕.family V).charge G) (m := m)
    (fun S hS p => hc.isLocal.charge_eq_of_reach hadm.productive hp'
      (L.agree R hR) hS p)
    (L.keep_eq _ _ _ k hk R hR) (hQ' R hR) T hT e).symm

/-- **The warm start.** From a nonnegative fixed point `Γ` of `G` at `(γ, m)`, carried to a
productive `G'` along the rule map with nonnegative start values at new rules, at a
positive charge and a share vector of `G'` with fixed point `Γ'`: every unaffected rule keeps the
solved charge of the rule it carries; every fair iteration from the carried state converges to
`Γ'`; when `Γ'` exceeds the carried value at some carried rule the carried state is not a
supersolution; and the carried state checked against `G'`, with the structural bound as fallback,
is a supersolution. -/
theorem warmStart [DecidableEq V'] (C : RecordedChange G s G' s' G'' s'' Rec SRec)
    {γ m : G.ProdFun} {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hΓ0 : ∀ R, 0 ≤ Γ R)
    (hp' : G'.Productive) {γ' m' : G'.ProdFun} (hγ' : G'.IsPositiveCharge γ')
    (hm' : G'.IsShareVector m') {Γ' : V' → ℝ} (hΓ' : G'.IsNonnegFixedPoint γ' m' Γ')
    (hstart : ∀ R, 0 ≤ C.newRuleStart R) :
    (∀ R' ∈ C.unaffectedRules γ m γ' m', ∀ R : V, C.origin R' = some R → Γ' R' = Γ R) ∧
    (∀ U : ℕ → Finset V', IsFair U →
      Tendsto (G'.chargedIter γ' m' U (C.carriedState Γ C.newRuleStart)) atTop (𝓝 Γ')) ∧
    ((∃ (R' : V') (R : V), C.origin R' = some R ∧ Γ R < Γ' R') →
      ¬ G'.IsSupersolution γ' m' (C.carriedState Γ C.newRuleStart)) ∧
    G'.IsSupersolution γ' m' (G'.checkedStart γ' m' (C.carriedState Γ C.newRuleStart)
      (G'.boundStart γ' m' (C.carriedState Γ C.newRuleStart))) :=
  ⟨(C.unaffectedRules_resolve hΓ hγ' hm'.1 hΓ').2.1,
    ((C.carriedState_resolve_tendsto hΓ0 hγ' hm' hΓ') _ hstart).1,
    fun h => C.not_isSupersolution_carriedState hγ' hm'.1 hΓ' h _,
    (GrammarChange.certifiedWarmStart C.toGrammarChange hΓ hγ' hm' hp' hΓ' C.newRuleStart).2⟩

/-- **The composite** of recorded changes `G ⇝ G'` and `G' ⇝ G₂`, at an intermediate charge `γmid`
on `G'` and a charge `γmid''` on the second change's return, given that the first change of a
preconditioned, productive `G` has a preconditioned `G'`: the rule and derivation maps
compose; the records and the share records are the pairs; its altered rules are the first's
together with the rules of `G` the second's altered rules carry; its KEEP hands the first
change's KEEP vector to the second (equal shares where the first offers none, the convention of
`Skeleton.handOn`; the second's share record is written there too), and it offers no law vector; its
inverse is the reversed composite, which returns the first change's `G''`. -/
noncomputable def comp [DecidableEq V]
    {Rec₁ : Type v₁} {SRec₁ : Type w₁}
    (C₁ : RecordedChange G s G' s' G'' s'' Rec₁ SRec₁)
    {G₂ : Skeleton V₂} {s₂ : V₂} {G₂'' : Skeleton V₂''} {s₂'' : V₂''}
    {Rec₂ : Type v₂} {SRec₂ : Type w₂}
    (C₂ : RecordedChange G' s' G₂ s₂ G₂'' s₂'' Rec₂ SRec₂) (γmid : G'.ProdFun)
    (γmid'' : G₂''.ProdFun)
    (hpre : G.IsPreconditioned s → G.Productive → G'.IsPreconditioned s') :
    RecordedChange G s G₂ s₂ G'' s'' (Rec₁ × Rec₂) (SRec₁ × SRec₂) where
  origin := fun R₂ => (C₂.origin R₂).bind C₁.origin
  newRuleStart := fun R₂ => (C₂.origin R₂).elim (C₂.newRuleStart R₂) C₁.newRuleStart
  derivMap := C₁.derivMap.bind fun f => C₂.derivMap.map fun g => g ∘ f
  record := (C₁.record, C₂.record)
  inverse := fun r => C₁.inverse r.1
  inverse_spec := C₁.inverse_spec
  undo := C₁.undo
  shareRecord := fun γ m =>
    (C₁.shareRecord γ m, C₂.shareRecord γmid ((C₁.offer γmid γ m).keep.getD G'.equalShares))
  offer := fun γ₂ γ m =>
    ⟨(handOn (C₁.offer γmid γ m) .keep).bind fun k => (C₂.offer γ₂ γmid k).keep, none⟩
  undoOffer := fun r γ'' γ₂ m₂ =>
    ⟨(handOn (C₂.undoOffer r.2 γmid'' γ₂ m₂) .keep).bind fun k =>
        (C₁.undoOffer r.1 γ'' γmid (C₂.undo.pullProdFun k)).keep, none⟩
  gate := fun hpr hp => C₂.gate (hpre hpr hp) (C₁.gate hpr hp)
  KeepStanding := fun γ m γ₂ => C₁.KeepStanding γ m γmid ∧
    ∀ k, G'.IsShareVector k → C₂.KeepStanding γmid k γ₂
  keep_safe := fun γ m γ₂ hk hm k₂ hk₂ => by
    have h' : ((handOn (C₁.offer γmid γ m) .keep).bind fun k => (C₂.offer γ₂ γmid k).keep) =
        some k₂ := hk₂
    obtain ⟨k, hk1, hk2⟩ := Option.bind_eq_some_iff.1 h'
    have hk1' : G'.IsShareVector k :=
      isShareVector_of_handOn_keep (C₁.keep_safe γ m γmid hk.1 hm) hk1
    exact C₂.keep_safe γmid k γ₂ (hk.2 k hk1') hk1' k₂ hk2
  LawStanding := fun _ _ _ => True
  law_safe := fun _ _ _ _ _ _ hl => nomatch hl
  altered := C₁.altered ∪ Finset.univ.filter fun R => ∃ R' ∈ C₂.altered, C₁.origin R' = some R

/-- **Composites at KEEP.** If the first change returns `m` in a KEEP–KEEP round trip (handing on
`k`) and the second change returns `k` in a KEEP–KEEP round trip, then the composite returns `m` in
a KEEP–KEEP round trip; the second inverse computes the second change's return from its record, and
the composite's inverse, at the pair of records, computes what the first inverse computes from the
first record. Here the first change, from `G` to `G'`, gives a preconditioned `G'` when `G` is
preconditioned and productive. -/
theorem comp_roundTrip_keep [DecidableEq V] {Rec₁ : Type v₁} {SRec₁ : Type w₁}
    (C₁ : RecordedChange G s G' s' G'' s'' Rec₁ SRec₁)
    {G₂ : Skeleton V₂} {s₂ : V₂} {G₂'' : Skeleton V₂''} {s₂'' : V₂''}
    {Rec₂ : Type v₂} {SRec₂ : Type w₂}
    (C₂ : RecordedChange G' s' G₂ s₂ G₂'' s₂'' Rec₂ SRec₂) (γmid : G'.ProdFun)
    (γmid'' : G₂''.ProdFun)
    (hpre : G.IsPreconditioned s → G.Productive → G'.IsPreconditioned s')
    {γ m : G.ProdFun} {γ₂ : G₂.ProdFun} {γ'' : G''.ProdFun} {k : G'.ProdFun}
    (hk : handOn (C₁.offer γmid γ m) .keep = some k)
    (h₁ : C₁.RoundTrip .keep .keep γ m γmid γ'')
    (h₂ : C₂.RoundTrip .keep .keep γmid k γ₂ γmid'') :
    C₂.inverse C₂.record = (G₂'', s₂'') ∧
      (C₁.comp C₂ γmid γmid'' hpre).inverse (C₁.comp C₂ γmid γmid'' hpre).record =
        C₁.inverse C₁.record ∧
      (C₁.comp C₂ γmid γmid'' hpre).RoundTrip .keep .keep γ m γ₂ γ'' := by
  refine ⟨C₂.inverse_spec, rfl, ?_⟩
  obtain ⟨k₁, k₁'', hk₁, hk₁'', hpull₁⟩ := h₁
  obtain ⟨k₂, k₂'', hk₂, hk₂'', hpull₂⟩ := h₂
  rw [hk] at hk₁
  cases hk₁
  refine ⟨k₂, k₁'', ?_, ?_, hpull₁⟩
  · change handOn (ShareRules.mk ((handOn (C₁.offer γmid γ m) .keep).bind fun k =>
        (C₂.offer γ₂ γmid k).keep) none) .keep = some k₂
    rw [hk, Option.bind_some]
    exact hk₂
  · have hget : (C₁.offer γmid γ m).keep.getD G'.equalShares = k := Option.some.inj hk
    change handOn (ShareRules.mk ((handOn (C₂.undoOffer (C₂.shareRecord γmid
        ((C₁.offer γmid γ m).keep.getD G'.equalShares)) γmid'' γ₂ k₂) .keep).bind fun k =>
        (C₁.undoOffer (C₁.shareRecord γ m) γ'' γmid (C₂.undo.pullProdFun k)).keep) none) .keep =
          some k₁''
    rw [hget, hk₂'', Option.bind_some, hpull₂]
    exact hk₁''

section

variable {V V' V'' V₂ V₂'' : Type u} [Fintype V] [Fintype V'] [Fintype V''] [Fintype V₂]
  [Fintype V₂''] {G : Skeleton V} {s : V} {G' : Skeleton V'} {s' : V'}
  {G'' : Skeleton V''} {s'' : V''}

/-- **KEEP and LAW agree off the altered rules, at a share vector.** Under a family satisfying the
contract, on a `G` admissible at the family's charge and a productive `G'`, given locality data of a
recorded change from `G` to `G'`, at old shares `m` a share vector of `G`: where the change offers a
keep vector and a law vector (at the two family charges and `m`), the two agree at every production
of every rule reached from the image of a rule that reaches no altered rule. -/
theorem keep_eq_law_off_altered_of_isShareVector [DecidableEq V] [DecidableEq V']
    {Rec : Type v} {SRec : Type w}
    (C : RecordedChange G s G' s' G'' s'' Rec SRec) (L : C.Locality)
    (𝓕 : UniformCostFamily.{u}) (hc : 𝓕.SatisfiesContract)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G))
    (hp' : G'.Productive) {m : G.ProdFun} {k l : G'.ProdFun} (hm : G.IsShareVector m)
    (hk : (C.offer ((𝓕.family V').charge G') ((𝓕.family V).charge G) m).keep = some k)
    (hl : (C.offer ((𝓕.family V').charge G') ((𝓕.family V).charge G) m).law = some l) :
    ∀ R, (∀ A ∈ C.altered, ¬ G.Reach R A) → ∀ T : V', G'.Reach (L.img R) T →
      ∀ e : G'.Production T, k T e = l T e := by
  intro R hR T hT e
  obtain ⟨Q', rfl, hQ'⟩ := L.law_eq _ _ _ l hl
  set a := L.agree R hR
  obtain ⟨⟨S, hS⟩, hST⟩ := a.ruleEquiv.surjective ⟨T, hT⟩
  have hT' : T = (a.ruleEquiv ⟨S, hS⟩).1 := congrArg Subtype.val hST.symm
  subst hT'
  obtain ⟨p, rfl⟩ := (a.productionEquiv ⟨S, hS⟩).surjective e
  rw [L.keep_eq _ _ _ k hk R hR S hS p, lawShares_eq_chartInv,
    ReachAgreement.chartInv_eq a
      (fun S hS p => hc.isLocal.charge_eq_of_reach hadm.productive hp' a hS p)
      (hQ' R hR) S hS p,
    ChargedChartBijection.chartInv_chart hadm.productive hadm.charge_pos hm]

section

variable {V V' V'' V₂ V₂'' : Type u} [Fintype V] [Fintype V'] [Fintype V''] [Fintype V₂]
  [Fintype V₂''] {G : Skeleton V} {s : V} {G' : Skeleton V'} {s' : V'}
  {G'' : Skeleton V''} {s'' : V''}

/-- **Composites at KEEP, with their inverse identities.** For the composite of recorded changes
`G ⇝ G'` and `G' ⇝ G₂`: the second inverse computes the second change's return from its record; the
composite's inverse, at the pair of records, computes what the first inverse computes from the first
record; and at every old charge and shares, when the first change returns `m` in a KEEP–KEEP round
trip (handing on `k`) and the second change returns `k` in a KEEP–KEEP round trip, the composite
returns `m` in a KEEP–KEEP round trip. Here the first change, from `G` to `G'`, gives a
preconditioned `G'` when `G` is preconditioned and productive. -/
theorem comp_inverse_roundTrip_keep [DecidableEq V] {Rec₁ : Type v₁} {SRec₁ : Type w₁}
    (C₁ : RecordedChange G s G' s' G'' s'' Rec₁ SRec₁)
    {G₂ : Skeleton V₂} {s₂ : V₂} {G₂'' : Skeleton V₂''} {s₂'' : V₂''}
    {Rec₂ : Type v₂} {SRec₂ : Type w₂}
    (C₂ : RecordedChange G' s' G₂ s₂ G₂'' s₂'' Rec₂ SRec₂) (γmid : G'.ProdFun)
    (γmid'' : G₂''.ProdFun)
    (hpre : G.IsPreconditioned s → G.Productive → G'.IsPreconditioned s') :
    C₂.inverse C₂.record = (G₂'', s₂'') ∧
      (C₁.comp C₂ γmid γmid'' hpre).inverse (C₁.comp C₂ γmid γmid'' hpre).record =
        C₁.inverse C₁.record ∧
      ∀ (γ m : G.ProdFun) (γ₂ : G₂.ProdFun) (γ'' : G''.ProdFun) (k : G'.ProdFun),
        handOn (C₁.offer γmid γ m) .keep = some k → C₁.RoundTrip .keep .keep γ m γmid γ'' →
        C₂.RoundTrip .keep .keep γmid k γ₂ γmid'' →
        (C₁.comp C₂ γmid γmid'' hpre).RoundTrip .keep .keep γ m γ₂ γ'' :=
  ⟨C₂.inverse_spec, rfl, fun _ _ _ _ _ hk h₁ h₂ =>
    (C₁.comp_roundTrip_keep C₂ γmid γmid'' hpre hk h₁ h₂).2.2⟩

end

end

end RecordedChange

end Skeleton

end PricedGrammars
