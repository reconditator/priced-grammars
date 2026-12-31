/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.Pricing.FamilyBaseReadout
public import PricedGrammars.StructureChange.ChangeRecord
import PricedGrammars.ChargedOperator.ChargedLfpComap
import PricedGrammars.Pricing.ReachAgreementSolve

/-!
# The pricing of a skeleton is read off its isomorphism class

An isomorphism of skeletons with starts matches the rules, the productions of each rule, the
references and the surcharge field. A cost family that is naming invariant then charges
corresponding productions alike, and everything the pricing produces from the charge at equal
shares is matched as well: the from-zero solves, the chart, and, for the base readout,
the solved charges and rows of the cut skeleton. The from-zero solves and the chart
are matched more generally at any charges and share vectors that correspond through the
isomorphism, so the family's pricing is matched at every pair of corresponding share vectors.
Unmasking a mask by its own record returns the skeleton up to such an isomorphism, so the round trip
of a mask returns the charge and, at equal shares, the pricing; a summand of a union is isomorphic
to its selection from the union.

## Main results

* `Skeleton.SkeletonIso.familyPricing_transport` — **along an isomorphism, a naming
  invariant family's charge, the from-zero solves and the chart at equal shares, and
  the base readout's solved charges and rows correspond**, the source being admissible under
  the family.
* `ChangeRecord.unmaskMaskSkeletonIso`, `ChangeRecord.maskSkeletonIsoUnmask` — unmasking the kept
  subgraph by the kept set's record is an isomorphism of skeletons with starts back onto the
  skeleton, in both directions.
* `ChangeRecord.unmask_maskSub_pricing` — **the round trip of a mask returns the skeleton, the
  charge of a naming invariant family under which it is admissible and, at equal shares, the
  pricing**; a mask orphaning no rule keeps every rule in the reach of the start;
  `ChangeRecord.unmask_maskSub_pricing_rebased` adds the base readout, under the same hypotheses.
* `Skeleton.SkeletonIso.chargedLfp_chart_eq` — **at charges and shares that
  correspond through an isomorphism, the from-zero solves and the charts correspond**; any
  charges
  and shares, no admissibility.
* `Skeleton.SkeletonIso.familyPricing_transport_shares` — along an isomorphism from a
  skeleton admissible under a naming invariant family, the family's charges correspond, and at
  every pair of share vectors matched through the isomorphism the solved charges and the charts
  at the family's charges correspond.
* `Skeleton.SkeletonIso.familyPricing_at_pair` — the same read at one production and its
  image, given as an equality of tagged productions, with the base rows.
* `Skeleton.SkeletonIso.familyPricing_transport_allShares` — the same transport with the
  equal shares of corresponding productions agreeing and, for every pair of production functions
  matched through the isomorphism, the from-zero solves and the charts agreeing.
* `ChangeRecord.unionSummandSkeletonIso` — a summand `G i` and its selection from the union, as an
  isomorphism of skeletons with starts with identity maps.

That an isomorphism carries productivity to the image skeleton
(`Skeleton.SkeletonIso.isProductive_map`, `Skeleton.SkeletonIso.productive`) is proved in
`PricedGrammars.Skeleton.GrammarIso`.

## Modeling decisions

* **Transport through agreements.** An isomorphism is an agreement from every rule and its image
  (`SkeletonIso.toReachAgreement`); the from-zero solve and the chart are carried across
  agreements at every agreeing charge and shares (`ReachAgreement.chargedLfp_eq`,
  `ReachAgreement.chart_eq`), junk values included, so no fixed-point uniqueness is used. The
  base readout is carried through the agreement the isomorphism induces on the cut skeletons
  (`ReachAgreement.cut`).
* **Pricing coordinates only.** The objects compared are a charge, shares (equal shares on both
  sides, or shares given on both sides and asked to correspond), solved charges and the pricing
  output.
* **Admissibility on one side.** Admissibility is asked of the source skeleton only; the image
  inherits productivity, which is all the naming-invariance clause reads.

## Scope

The family transport (`familyPricing_transport`) and the mask round trips are at equal shares;
the transport at other shares (`familyPricing_transport_shares`, `familyPricing_at_pair`) asks the
two share vectors to correspond through the isomorphism, and nothing is said about shares that do
not. The charge is the family's own charge on each side, except in `chargedLfp_chart_eq`,
which takes any corresponding charges. The mask round trips are for a kept set (a mask keeping a
production at every rule). Nothing is said about a mask whose preconditioning
prunes rules beyond the statement that a mask orphaning no rule keeps every rule reachable.

## Tags

isomorphism, naming invariance, reversibility, mask, record, pricing transport
-/

@[expose] public section

namespace PricedGrammars

universe u v

namespace Skeleton

namespace SkeletonIso

variable {V : Type u} [Fintype V] {V' : Type v} [Fintype V']
variable {G : Skeleton V} {G' : Skeleton V'} {s : V} {s' : V'}

end SkeletonIso

namespace SkeletonIso

variable {V W : Type u} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **The pricing is read off the isomorphism class.** Along an isomorphism of skeletons with
starts, from a skeleton admissible under a naming invariant family: the family's charges of
corresponding productions agree; at equal shares the from-zero solves of corresponding rules and the
charts of corresponding productions agree; and the base readout's solved charges and rows (the cut
pricing at the family's charge and equal shares) correspond. -/
theorem familyPricing_transport (G : Skeleton V) (H : Skeleton W) (s : V) (s' : W)
    (e : G.SkeletonIso H s s') (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    (∀ (R : V) (p : G.Production R),
      (𝓕.family W).charge H (e.ruleEquiv R) (e.productionEquiv R p) = (𝓕.family V).charge G R p) ∧
    (∀ R : V,
      H.chargedLfp ((𝓕.family W).charge H) H.equalShares (e.ruleEquiv R) =
        G.chargedLfp ((𝓕.family V).charge G) G.equalShares R) ∧
    (∀ (R : V) (p : G.Production R),
      H.chart ((𝓕.family W).charge H) H.equalShares (e.ruleEquiv R) (e.productionEquiv R p) =
        G.chart ((𝓕.family V).charge G) G.equalShares R p) ∧
    ((∀ R : V, (PricingReadout.familyReadout (𝓕.family W) H).solvedCharge (e.ruleEquiv R) =
        (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge R) ∧
      ∀ (R : V) (p : G.Production R),
        PricingReadout.familyBaseRows (𝓕.family W) H (e.ruleEquiv R) (e.productionEquiv R p) =
          PricingReadout.familyBaseRows (𝓕.family V) G R p) := by
  have hcharge : ∀ (R : V) (p : G.Production R),
      (𝓕.family W).charge H (e.ruleEquiv R) (e.productionEquiv R p) = (𝓕.family V).charge G R p :=
    h𝓕 V W G H s s' hadm.productive (e.productive hadm.productive) e
  refine ⟨hcharge, fun R => ?_, fun R p => ?_, ⟨fun R => ?_, fun R p => ?_⟩⟩
  · exact (e.toReachAgreement R).chargedLfp_eq (fun S _ p =>
      hcharge S p) (fun _ _ _ => rfl) R
      CountFlow.UsedReaches.refl
  · exact (e.toReachAgreement R).chart_eq (fun S _ p => hcharge S p) (fun _ _ _ => rfl) R
      CountFlow.UsedReaches.refl p
  · exact (e.toReachAgreement R).cut.chargedLfp_eq (γ := (𝓕.family V).charge G)
      (m := G.equalShares) (γ' := (𝓕.family W).charge H) (m' := H.equalShares)
      (fun S _ p => hcharge S p) (fun _ _ _ => rfl) R CountFlow.UsedReaches.refl
  · exact (e.toReachAgreement R).cut.chart_eq (γ := (𝓕.family V).charge G)
      (m := G.equalShares) (γ' := (𝓕.family W).charge H) (m' := H.equalShares)
      (fun S _ p => hcharge S p) (fun _ _ _ => rfl) R CountFlow.UsedReaches.refl p

end SkeletonIso

end Skeleton

namespace ChangeRecord

open Skeleton

variable {V : Type} [Fintype V]

/-- **Unmasking a mask by its record, as an isomorphism of skeletons with starts** onto the
skeleton: the rules are untouched and the productions are matched by `unmaskEquiv`, which keeps
the references and the surcharge field. -/
noncomputable def unmaskMaskSkeletonIso (G : Skeleton V) (A : G.KeptSet)
    (s : V) : (unmask (G.maskSub A) (maskRecord G A)).SkeletonIso G s s where
  ruleEquiv := Equiv.refl V
  ruleEquiv_start := rfl
  productionEquiv := unmaskEquiv G A
  mult_eq R p S := (unmask_maskSub_mult G A R p S).symm
  cost_eq R p := (unmask_maskSub_cost G A R p).symm

/-- **The skeleton, as an isomorphism of skeletons with starts onto its unmasked mask**: the
inverse of `unmaskMaskSkeletonIso`. -/
noncomputable def maskSkeletonIsoUnmask (G : Skeleton V) (A : G.KeptSet)
    (s : V) : G.SkeletonIso (unmask (G.maskSub A) (maskRecord G A)) s s where
  ruleEquiv := Equiv.refl V
  ruleEquiv_start := rfl
  productionEquiv R := (unmaskEquiv G A R).symm
  mult_eq R p S := by
    change (unmask (G.maskSub A) (maskRecord G A)).mult R ((unmaskEquiv G A R).symm p) S = _
    rw [unmask_maskSub_mult, Equiv.apply_symm_apply]
  cost_eq R p := by
    change (unmask (G.maskSub A) (maskRecord G A)).cost R ((unmaskEquiv G A R).symm p) = _
    rw [unmask_maskSub_cost, Equiv.apply_symm_apply]

variable [DecidableEq V]

/-- **The round trip of a mask returns the skeleton and its pricing.** Unmasking the kept
subgraph by the kept set's own record keeps every production count, reference and surcharge
through `unmaskEquiv`; it is an isomorphism of skeletons with starts back onto the skeleton; for a
naming invariant family and a skeleton admissible under it, the charges correspond and, at equal
shares, the from-zero solves and the charts agree; and a mask that orphans no rule keeps
every rule in the reach of the start. -/
theorem unmask_maskSub_pricing (G : Skeleton V) (s : V) (A : G.KeptSet)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    (∀ R : V, (unmask (G.maskSub A) (maskRecord G A)).n R = G.n R) ∧
    (∀ (R : V) (p : (unmask (G.maskSub A) (maskRecord G A)).Production R) (S : V),
      (unmask (G.maskSub A) (maskRecord G A)).mult R p S =
        G.mult R (unmaskEquiv G A R p) S) ∧
    (∀ (R : V) (p : (unmask (G.maskSub A) (maskRecord G A)).Production R),
      (unmask (G.maskSub A) (maskRecord G A)).cost R p = G.cost R (unmaskEquiv G A R p)) ∧
    Nonempty ((unmask (G.maskSub A) (maskRecord G A)).SkeletonIso G s s) ∧
    (∀ (R : V) (p : (unmask (G.maskSub A) (maskRecord G A)).Production R),
      (𝓕.family V).charge (unmask (G.maskSub A) (maskRecord G A)) R p =
        (𝓕.family V).charge G R (unmaskEquiv G A R p)) ∧
    (∀ R : V,
      (unmask (G.maskSub A) (maskRecord G A)).chargedLfp
          ((𝓕.family V).charge (unmask (G.maskSub A) (maskRecord G A)))
          (unmask (G.maskSub A) (maskRecord G A)).equalShares R =
        G.chargedLfp ((𝓕.family V).charge G) G.equalShares R) ∧
    (∀ (R : V) (p : (unmask (G.maskSub A) (maskRecord G A)).Production R),
      (unmask (G.maskSub A) (maskRecord G A)).chart
          ((𝓕.family V).charge (unmask (G.maskSub A) (maskRecord G A)))
          (unmask (G.maskSub A) (maskRecord G A)).equalShares R p =
        G.chart ((𝓕.family V).charge G) G.equalShares R (unmaskEquiv G A R p)) ∧
    ((∀ R : V, ¬ G.IsMaskOrphan A s R) → ∀ R : V, R ∈ (G.maskSub A).reachSet s) := by
  obtain ⟨hch, hW, hchart, -⟩ := SkeletonIso.familyPricing_transport G _ s s
    (maskSkeletonIsoUnmask G A s) 𝓕 h𝓕 hadm
  refine ⟨unmask_maskSub_n G A, unmask_maskSub_mult G A, unmask_maskSub_cost G A,
    ⟨unmaskMaskSkeletonIso G A s⟩, fun R p => ?_, hW, fun R p => ?_, fun h R => ?_⟩
  · have := hch R (unmaskEquiv G A R p)
    rwa [show (maskSkeletonIsoUnmask G A s).productionEquiv R (unmaskEquiv G A R p) = p from
      (unmaskEquiv G A R).symm_apply_apply p] at this
  · have := hchart R (unmaskEquiv G A R p)
    rwa [show (maskSkeletonIsoUnmask G A s).productionEquiv R (unmaskEquiv G A R p) = p from
      (unmaskEquiv G A R).symm_apply_apply p] at this
  · have hR := h R
    rw [isMaskOrphan_iff_maskSub, not_and, not_not] at hR
    exact ((G.maskSub A).mem_reachSet).2 (hR (hadm.preconditioned R))

/-- **The round trip of a mask returns the skeleton, its pricing and its base.** Everything
`unmask_maskSub_pricing` states, and in addition the base readout of the unmasked skeleton (its
solved charges and its base rows) is that of the skeleton through the production match. -/
theorem unmask_maskSub_pricing_rebased {V : Type} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (s : V) (A : G.KeptSet)
    (𝓕 : PricedGrammars.UniformCostFamily) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) : (∀ (R : V),
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).n R = G.n R) ∧ (∀ (R : V) (p :
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).Production R) (S : V),
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).mult R p S = G.mult R
    ((PricedGrammars.ChangeRecord.unmaskEquiv G A R :
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).Production R → G.Production R) p) S) ∧ (∀
        (R : V) (p
    : (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).Production R),
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).cost R p = G.cost R
    ((PricedGrammars.ChangeRecord.unmaskEquiv G A R :
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).Production R → G.Production R) p))
        ∧ Nonempty
    ((PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).SkeletonIso G s s) ∧ (∀ (R : V) (p :
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).Production R), (𝓕.family V).charge
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)) R p = (𝓕.family V).charge G R
    ((PricedGrammars.ChangeRecord.unmaskEquiv G A R :
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).Production R → G.Production R) p)) ∧ (∀
        (R : V),
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).chargedLfp ((𝓕.family V).charge
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)))
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).equalShares R
        = G.chargedLfp ((𝓕.family
    V).charge G) G.equalShares R) ∧ (∀ (R : V) (p : (PricedGrammars.ChangeRecord.unmask
    (G.maskSub A) (PricedGrammars.ChangeRecord.maskRecord G A)).Production R),
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).chart ((𝓕.family V).charge
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)))
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).equalShares R p = G.chart ((𝓕.family
    V).charge G) G.equalShares R ((PricedGrammars.ChangeRecord.unmaskEquiv G A R :
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).Production R → G.Production R) p)) ∧ ((∀
        (R :
    V), (PricedGrammars.PricingReadout.familyReadout (𝓕.family V)
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A))).solvedCharge R =
    (PricedGrammars.PricingReadout.familyReadout (𝓕.family V) G).solvedCharge R)
        ∧ ∀ (R : V) (p :
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).Production R),
    PricedGrammars.PricingReadout.familyBaseRows (𝓕.family V)
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)) R p =
    PricedGrammars.PricingReadout.familyBaseRows (𝓕.family V) G R
    ((PricedGrammars.ChangeRecord.unmaskEquiv G A R :
    (PricedGrammars.ChangeRecord.unmask (G.maskSub A)
    (PricedGrammars.ChangeRecord.maskRecord G A)).Production R → G.Production R) p)) ∧ ((∀
        (R : V),
    ¬G.IsMaskOrphan A s R) → ∀ (R : V), R ∈ (G.maskSub A).reachSet s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h9⟩ := unmask_maskSub_pricing G s A 𝓕 h𝓕 hadm
  obtain ⟨-, -, -, hbase⟩ := SkeletonIso.familyPricing_transport G _ s s
    (maskSkeletonIsoUnmask G A s) 𝓕 h𝓕 hadm
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ⟨hbase.1, fun R p => ?_⟩, h9⟩
  have := hbase.2 R (unmaskEquiv G A R p)
  rwa [show (maskSkeletonIsoUnmask G A s).productionEquiv R (unmaskEquiv G A R p) = p from
    (unmaskEquiv G A R).symm_apply_apply p] at this

end ChangeRecord

/-- **At corresponding charges and shares the pricing corresponds**: along an isomorphism of
skeletons with starts, when the charges `γ`, `γ'` and the shares `m`, `m'` agree on corresponding
productions, the from-zero solves of corresponding rules and the charts of corresponding
productions agree. -/
theorem Skeleton.SkeletonIso.chargedLfp_chart_eq {V : Type u} [Fintype V]
    {W : Type v}
    [Fintype W] {G : PricedGrammars.Skeleton V}
    {H : PricedGrammars.Skeleton W} {s : V} {s' : W} (e : G.SkeletonIso H s s')
    {γ m : G.ProdFun} {γ' m' : H.ProdFun}
    (hγ : ∀ (R : V) (p : G.Production R), γ' ((e.ruleEquiv : V → W) R)
      ((e.productionEquiv R : G.Production R → H.Production ((e.ruleEquiv : V → W) R)) p) = γ R p)
    (hm : ∀ (R : V) (p : G.Production R), m' ((e.ruleEquiv : V → W) R)
      ((e.productionEquiv R : G.Production R → H.Production ((e.ruleEquiv : V → W) R)) p) = m R p) :
    (∀ (R : V),
        H.chargedLfp γ' m' ((e.ruleEquiv : V → W) R) = G.chargedLfp γ m R)
            ∧ ∀ (R : V) (p
    : G.Production R), H.chart γ' m' ((e.ruleEquiv : V → W) R) ((e.productionEquiv R : G.Production
        R → H.Production
    ((e.ruleEquiv : V → W) R)) p) = G.chart γ m R p :=
  ⟨fun R => (e.toReachAgreement R).chargedLfp_eq (fun S _ p =>
      hγ S p) (fun S _ p => hm S p) R
      CountFlow.UsedReaches.refl,
    fun R p => (e.toReachAgreement R).chart_eq (fun S _ p => hγ S p) (fun S _ p => hm S p) R
      CountFlow.UsedReaches.refl p⟩

section

open PricedGrammars.Skeleton PricedGrammars.Skeleton.SkeletonIso
variable {V W : Type u} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **The pricing at corresponding shares is read off the isomorphism class.** Along an isomorphism
of skeletons with starts, from a skeleton admissible under a naming invariant family: the family's
charges of corresponding productions agree, and for share vectors `m` of the source and `m'` of
the target agreeing on corresponding productions, the from-zero solves of corresponding
rules and the charts of corresponding productions at the family's charges agree. -/
theorem Skeleton.SkeletonIso.familyPricing_transport_shares (G : Skeleton V)
    (H : Skeleton W) (s : V)
    (s' : W) (e : G.SkeletonIso H s s') (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) {m : G.ProdFun} {m' : H.ProdFun}
    (hm : ∀ (R : V) (p : G.Production R), m' (e.ruleEquiv R) (e.productionEquiv R p) = m R p) :
    (∀ (R : V) (p : G.Production R),
      (𝓕.family W).charge H (e.ruleEquiv R) (e.productionEquiv R p) = (𝓕.family V).charge G R p) ∧
    (∀ R : V,
      H.chargedLfp ((𝓕.family W).charge H) m' (e.ruleEquiv R) =
        G.chargedLfp ((𝓕.family V).charge G) m R) ∧
    ∀ (R : V) (p : G.Production R),
      H.chart ((𝓕.family W).charge H) m' (e.ruleEquiv R) (e.productionEquiv R p) =
        G.chart ((𝓕.family V).charge G) m R p := by
  have hcharge := (familyPricing_transport G H s s' e 𝓕 h𝓕 hadm).1
  exact ⟨hcharge, (e.chargedLfp_chart_eq hcharge hm).1,
      (e.chargedLfp_chart_eq hcharge hm).2⟩

/-- **The pricing at a matched production.** Along an isomorphism from a skeleton admissible under a
naming invariant family, at share vectors matched through the isomorphism: for a production `p` of
`R` whose image is the production `p'` of `R'`, the family's charges, the charts and the base rows
at `(R, p)` and at `(R', p')` agree. -/
theorem Skeleton.SkeletonIso.familyPricing_at_pair (G : Skeleton V)
    (H : Skeleton W) (s : V) (s' : W)
    (e : G.SkeletonIso H s s') (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) {m : G.ProdFun} {m' : H.ProdFun}
    (hm : ∀ (R : V) (p : G.Production R), m' (e.ruleEquiv R) (e.productionEquiv R p) = m R p) {R :
        V}
    {p : G.Production R} {R' : W} {p' : H.Production R'}
    (hpair : (⟨e.ruleEquiv R, e.productionEquiv R p⟩ : Σ X, H.Production X) = ⟨R', p'⟩) :
    (𝓕.family V).charge G R p = (𝓕.family W).charge H R' p' ∧
    G.chart ((𝓕.family V).charge G) m R p = H.chart ((𝓕.family W).charge H) m' R' p' ∧
    (PricingReadout.familyBaseRows (𝓕.family V) G R p =
        PricingReadout.familyBaseRows (𝓕.family W) H R' p') := by
  obtain ⟨hch, -, hchart⟩ := familyPricing_transport_shares G H s s' e 𝓕 h𝓕 hadm hm
  obtain ⟨-, -, -, hbase⟩ := familyPricing_transport G H s s' e 𝓕 h𝓕 hadm
  cases hpair
  exact ⟨(hch R p).symm, (hchart R p).symm, (hbase.2 R p).symm⟩

open scoped BigOperators in
/-- **A summand is isomorphic, start to start, to its selection from the union**: the rules,
the productions, the multiplicities and the surcharges of the summand kept are those of `G i`,
and the match is the identity. -/
def ChangeRecord.unionSummandSkeletonIso {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : ι → Type}
    [(i : ι) → Fintype (V i)] [(i : ι) → DecidableEq (V i)]
    (G : (i : ι) → PricedGrammars.Skeleton (V i)) (s : (i : ι) → V i) (i : ι) : (G
    i).SkeletonIso (PricedGrammars.ChangeRecord.unionSummand
    (PricedGrammars.Skeleton.unionGraph G s) i) (s i) (s i) where
  ruleEquiv := Equiv.refl _
  ruleEquiv_start := rfl
  productionEquiv _ := Equiv.refl _
  mult_eq R p S := unionSummand_unionGraph_mult G s i R p S
  cost_eq _ _ := rfl

/-- **The pricing at every share vector is read off the isomorphism class.** Along an isomorphism
of skeletons with starts, from a skeleton admissible under a naming invariant family: equal shares
of corresponding productions agree, and for every production function `m` of the source and `m'`
of the target agreeing on corresponding productions, the from-zero solves of
corresponding rules and the charts of corresponding productions at the family's charges agree. -/
theorem Skeleton.SkeletonIso.familyPricing_transport_allShares (G : Skeleton V)
    (H : Skeleton W) (s : V)
    (s' : W) (e : G.SkeletonIso H s s') (𝓕 : UniformCostFamily.{u})
    (h𝓕 : 𝓕.IsNamingInvariant) (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    (∀ (R : V) (p : G.Production R),
      H.equalShares (e.ruleEquiv R) (e.productionEquiv R p) = G.equalShares R p) ∧
    ∀ (m : G.ProdFun) (m' : H.ProdFun),
      (∀ (R : V) (p : G.Production R), m' (e.ruleEquiv R) (e.productionEquiv R p) = m R p) →
      (∀ R : V,
        H.chargedLfp ((𝓕.family W).charge H) m' (e.ruleEquiv R) =
          G.chargedLfp ((𝓕.family V).charge G) m R) ∧
      ∀ (R : V) (p : G.Production R),
        H.chart ((𝓕.family W).charge H) m' (e.ruleEquiv R) (e.productionEquiv R p) =
          G.chart ((𝓕.family V).charge G) m R p :=
  ⟨fun _ _ => rfl, fun _ _ hm =>
    ⟨(familyPricing_transport_shares G H s s' e 𝓕 h𝓕 hadm hm).2.1,
      (familyPricing_transport_shares G H s s' e 𝓕 h𝓕 hadm hm).2.2⟩⟩

end

end PricedGrammars
