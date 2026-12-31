/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.CountFlow
public import PricedGrammars.Pricing.ConditionedSkeleton
public import PricedGrammars.Pricing.GeometricMixture
public import PricedGrammars.Skeleton.ReferenceComponents
public import PricedGrammars.StructureChange.SharePolicy
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredSystem
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.GeometricMixtureBeyondUnit
import PricedGrammars.Pricing.GeometricMixtureRows
import PricedGrammars.Pricing.NamedLawDoor
import PricedGrammars.Pricing.NamedLawInstancesBase

/-!
# Readings along a family of productions, without forming a masked grammar

Two statements read along an arbitrary family `A` of productions (one finite set `A R` at every
rule, possibly empty) through relations that need no masked grammar, or on the restriction along
the support of a law (`Skeleton.restrictToKept`).

* **A family that removes every stay of a rule isolates it.** If no production of `A R` is a stay
  of `R` in `G`, then the only rule that `R` reaches along `A` and that reaches `R` back along `A`
  is `R` itself, and no production of `A R` leads to a rule that reaches `R` along `A`: `R` is
  alone and acyclic in the reach relation of `A`.
* **The geometric mixture of order in `(0, 1]` on the restriction along a support.** At proper
  subcritical rows `P` (zeros allowed) and drawn rows `Q` on a skeleton, read on the
  restriction along the support of `P` at a start `s`, the rows of the geometric mixture of
  order `α ∈ (0, 1]` are, at every positive charge of that restriction, the pricing of exactly one
  share vector; at order one that share vector is the one of `P` read there.

## Main results

* `Skeleton.keptComponent_eq_singleton_of_forall_not_isStay` — for every family `A` and every
  rule `R` none of whose productions in `A R` is a stay of `R` in `G`: mutual reach along `A`
  from `R` returns only `R`, and no production of `A R` references a rule reaching `R` along `A`.
* `Skeleton.geometricMixtureRows_keptSupport_lawShares` — on a skeleton, at proper
  subcritical `P`, drawn `Q` and `α ∈ (0, 1]`, on the restriction along the support of `P` at
  `s`: `lawShares γ` of the mixture rows read there is a share vector, prices to them, and is the
  only share vector that does, at every positive charge `γ` of the restriction; at `α = 1` it is
  `lawShares γ` of `P` read there.

## Modeling decisions

* **Reach along a family** is `CountFlow.UsedReaches G (fun T q => q ∈ A T)`: reflexive,
  stepping along productions of `A` with a nonzero multiplicity. No masked grammar is formed, so
  a family emptying some rule needs no special case.
* **The restriction along the support** is `G.restrictToKept (G.supportMask P) s _`, formed
  because the start derives within the support of a proper subcritical law
  (`NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw`); a row assignment of `G` is read
  on it through `keptProdFun`.
* **The mixture is a reading.** The mixture rows are read, never edited; the share vector is the one
  the chart reads off them (`lawShares`).

## Scope

* The isolation statement is about the reach relation along `A`; the Diversity charges of a
  grammar formed from `A` are not treated here.
* The share-vector statement is made at orders in `(0, 1]` only; orders above one are not
  treated here.

## Tags

kept family, reach, stay, condensation, geometric mixture, support, restriction, share vector
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap NamedLaw

variable {V : Type*} [Fintype V]

/-- Reach along a family, read in the reference graph: equal, or reached along a nonempty path
of references. -/
theorem eq_or_reach_of_usedReaches (G : Skeleton V) {used : ∀ T : V, G.Production T → Prop}
    {T S : V} (h : CountFlow.UsedReaches G used T S) :
    S = T ∨ Condensation.ReachByStep G T S := by
  induction h with
  | refl => exact Or.inl rfl
  | @step U W _ q _ hm ih =>
    rcases ih with rfl | hTU
    · exact Or.inr (Relation.TransGen.single ⟨q, hm⟩)
    · exact Or.inr (hTU.tail ⟨q, hm⟩)

/-- Reach along a family, read from its first step: equal, or a first production of the family
at the source followed by reach along the family. -/
theorem eq_or_head_of_usedReaches (G : Skeleton V) {used : ∀ T : V, G.Production T → Prop}
    {T S : V} (h : CountFlow.UsedReaches G used T S) :
    S = T ∨ ∃ (p : G.Production T) (U : V), used T p ∧ G.mult T p U ≠ 0 ∧
      CountFlow.UsedReaches G used U S := by
  induction h with
  | refl => exact Or.inl rfl
  | @step U W _ q hq hm ih =>
    rcases ih with rfl | ⟨p, X, hp, hpX, hXU⟩
    · exact Or.inr ⟨q, W, hq, hm, .refl⟩
    · exact Or.inr ⟨p, X, hp, hpX, hXU.step q hq hm⟩

variable [DecidableEq V]

/-- **A family that removes every stay of a rule isolates it.** For any family `A` of productions
and a rule `R` none of whose productions in `A R` is a stay of `R` in `G`: a rule that `R` reaches
along `A` and that reaches `R` back along `A` is `R`, and no production of `A R` references a rule
that reaches `R` along `A` (so `R` is acyclic for `A`). -/
theorem keptComponent_eq_singleton_of_forall_not_isStay (G : Skeleton V)
    (A : ∀ R, Finset (G.Production R)) (R : V)
    (hmask : ∀ p : G.Production R, p ∈ A R → ¬ Condensation.IsStay G R p) :
    (∀ S, CountFlow.UsedReaches G (fun T q => q ∈ A T) R S →
      CountFlow.UsedReaches G (fun T q => q ∈ A T) S R → S = R) ∧
    ∀ p ∈ A R, ∀ T, G.mult R p T ≠ 0 →
      ¬ CountFlow.UsedReaches G (fun T q => q ∈ A T) T R := by
  have key : ∀ p ∈ A R, ∀ T, G.mult R p T ≠ 0 →
      ¬ CountFlow.UsedReaches G (fun T q => q ∈ A T) T R := by
    intro p hp T hT hTR
    refine hmask p hp ⟨T, ?_, hT⟩
    rw [Condensation.mem_component_iff]
    rcases eq_or_reach_of_usedReaches G hTR with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨Relation.TransGen.single ⟨p, hT⟩, h⟩
  refine ⟨fun S hRS hSR => ?_, key⟩
  rcases eq_or_head_of_usedReaches G hRS with h | ⟨p, U, hp, hpU, hUS⟩
  · exact h
  · exact (key p hp U hpU (hUS.trans hSR)).elim

variable {G : Skeleton V} in
/-- **The geometric mixture of order in `(0, 1]` on the restriction along a support.** On a
skeleton, at proper subcritical `P` (zeros allowed), drawn `Q`, a start `s` and
`α ∈ (0, 1]`, read on the restriction along the support of `P` at `s`: at every positive charge
`γ` there, `lawShares γ` of the mixture rows read there is a share vector, prices to them, and is
the only share vector that does; at `α = 1` it is `lawShares γ` of `P` read there. -/
theorem geometricMixtureRows_keptSupport_lawShares (s : V) {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (hQ : Skeleton.IsDrawnRows G Q) :
    (∀ α ∈ Set.Ioc (0 : ℝ) 1,
      ∀ γ : (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).ProdFun,
      (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).IsPositiveCharge γ →
      (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).IsShareVector
        ((G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
            (G.geometricMixtureRows P Q α))) ∧
      (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).chart γ
        ((G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
            (G.geometricMixtureRows P Q α))) =
        G.keptProdFun (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
          (G.geometricMixtureRows P Q α) ∧
      ∀ m : (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).ProdFun,
        (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).IsShareVector m →
        (G.restrictToKept (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).chart γ m =
          G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
            (G.geometricMixtureRows P Q α) →
        m = (G.restrictToKept (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
            (G.geometricMixtureRows P Q α))) ∧
    ∀ γ : (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).ProdFun,
      (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
            (G.geometricMixtureRows P Q 1)) =
        (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s) P) := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQs := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  refine ⟨fun α hα γ hγ => ?_, fun γ => by rw [geometricMixtureRows_one hPp hPs Q]⟩
  have hZs : G.twoLawPoweredSum P Q α s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (twoLawPoweredSum_le_one hPp hPs hQp hQs hQpos hα.1.le hα.2 s)
  obtain ⟨-, hpre, hprod', hcpos, -, hrows, hpropK, hposK, -⟩ :=
    geometricMixture_support_core s hPp hPs hQpos hZs
  obtain ⟨-, -, -, hsize⟩ := geometricMixture_mask_door s P Q hPp hPs hQ α hα
  have hsizeK := door_of_start hprod' hpre hcpos hsize
  obtain ⟨-, -, -, -, hsubK, -, -⟩ := door hprod' hcpos hsizeK
  rw [hrows] at hsubK
  exact ⟨isShareVector_lawShares hprod' hγ hpropK hposK hsubK,
    chart_lawShares hprod' hγ hpropK hposK hsubK,
    fun _ hm hc => ImportedLaw.eq_chartInv_of_chart_eq hprod' hγ hm hc⟩

end Skeleton

end PricedGrammars
