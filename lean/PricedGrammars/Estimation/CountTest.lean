/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Pricing.GatedShare
import PricedGrammars.DerivationLaw.Visitation.ExpectedCounts
import PricedGrammars.Pricing.ClosedFacePricing

/-!
# The count test: the data support of a corpus is productive

A weighted corpus of complete derivations of a grammar `G` determines its data support: at a rule
the corpus visits, the productions it counts with positive weight; at a rule it never visits, every
production. This file proves the count test: on an admissible grammar, the data support passes the
productivity gate on the priced skeleton of either arm, and so does every mask containing it.
Consequently a closed share vector whose support contains the data support is gated, and it is
priced by its support mask: the from-zero solve of the mask is a nonnegative fixed point and the
re-priced output is proper, positive on the support and subcritical on `G`.

## Main results

* `Skeleton.Corpus.count_pos_of_derivProductionCount_ne_zero`,
  `Skeleton.Corpus.exists_derivProductionCount_ne_zero_of_count_pos` — a production has a
  positive corpus count exactly when some derivation of the corpus uses it.
* `Skeleton.Corpus.isKeptSet_dataSupport`, `Skeleton.Corpus.dataSupportKept` — the data support
  keeps a production at every rule carrying one: it is a kept set; `Skeleton.IsKeptSet.mono` —
  so is every family containing it.
* `Skeleton.Corpus.isMaskProductive_dataSupport_of_isVisited` — at a visited rule the data
  support is productive, witnessed by a complete subderivation of the corpus.
* `Skeleton.Corpus.isMaskProductive_dataSupport` — every productive rule of `G` is
  productive under the data support.
* `Skeleton.Corpus.productive_maskSub_of_dataSupport_subset` — on a productive grammar,
  every mask containing the data support gives a productive restricted grammar.
* `Skeleton.Corpus.countTest` — the count test on an admissible grammar, on either arm,
  with the pricing of every closed share vector whose support contains the data support.

## Modeling decisions

* **The corpus is its own certificate at visited rules.** A counted production occurs in some
  derivation of the corpus; at a visited rule the subderivation rooted there uses only counted
  productions, so it certifies productivity under the data support.
* **Unvisited rules keep every production**, so there the productivity witness of `G` itself is
  admitted, and the argument is an induction over the productivity of `G`.
* **Every mask here is a kept set.** The data support keeps a production at every rule carrying
  one, and so does every family containing it; the support mask of a closed share vector is a kept
  set by share-normalization (`Skeleton.supportOf`). The restricted grammars are formed on these
  kept sets, with their proofs passed explicitly.
* **The cut arm deletes references only.** The cut skeleton has the productions of `G` and no
  reference `G` lacks, so the identity map on productions carries productivity of a restricted
  grammar of `G` to the same restriction of the cut skeleton. That transfer is another module's
  lemma (`Skeleton.productive_cutIf_maskSub` of `CutSkeletonChoice`), as is the support
  of a complete derivation by any mask containing every production it counts
  (`Skeleton.isSupported_of_derivProductionCount_ne_zero` of `ExpectedCounts`).

## Scope

* The count test needs `G` productive (it is part of admissibility); the positivity of the
  provenance weights is what makes a used production counted.
* The pricing clause uses the positivity of the charge, a part of admissibility; on the cut arm
  the charge is read on the cut skeleton, which has the same productions.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **A family containing a kept set is a kept set.** -/
theorem IsKeptSet.mono {G : Skeleton V} {A B : ∀ R, Finset (G.Production R)} (hA : G.IsKeptSet A)
    (hAB : ∀ R, A R ⊆ B R) : G.IsKeptSet B :=
  fun R => (hA R).mono (hAB R)

namespace Corpus

variable {G : Skeleton V} {s : V}

/-- A production used by one derivation of the corpus has a positive corpus count. -/
theorem count_pos_of_derivProductionCount_ne_zero (c : G.Corpus s) {R : V} {p : G.Production R}
    (i : Fin c.size) (hi : derivProductionCount G p (c.tree i) ≠ 0) : 0 < c.count R p := by
  have hterm : ∀ j ∈ Finset.univ,
      0 ≤ c.weight j * (derivProductionCount G p (c.tree j)).toReal :=
    fun j _ => mul_nonneg (c.weight_pos j).le ENNReal.toReal_nonneg
  have hpos : 0 < c.weight i * (derivProductionCount G p (c.tree i)).toReal :=
    mul_pos (c.weight_pos i)
      (ENNReal.toReal_pos hi (CountFlow.derivProductionCount_ne_top G p (c.tree i)))
  exact lt_of_lt_of_le hpos (Finset.single_le_sum hterm (Finset.mem_univ i))

/-- A production with a positive corpus count is used by some derivation of the corpus. -/
theorem exists_derivProductionCount_ne_zero_of_count_pos (c : G.Corpus s) {R : V}
    {p : G.Production R} (hp : 0 < c.count R p) :
    ∃ i, derivProductionCount G p (c.tree i) ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : c.count R p = 0 := by
    rw [count_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [h i, ENNReal.toReal_zero, mul_zero]
  exact hp.ne' hzero

/-- A visited rule has a production with a positive corpus count. -/
theorem exists_count_pos_of_isVisited (c : G.Corpus s) {R : V} (hR : c.IsVisited R) :
    ∃ p : G.Production R, 0 < c.count R p := by
  by_contra h
  push Not at h
  have hle : c.ruleCount R ≤ 0 := by
    rw [ruleCount_apply]
    exact Finset.sum_nonpos fun p _ => h p
  exact (not_lt.mpr hle) hR

/-- A production used by a derivation of the corpus is in the data support. -/
theorem mem_dataSupport_of_derivProductionCount_ne_zero (c : G.Corpus s) {R : V}
    {p : G.Production R} (i : Fin c.size) (hi : derivProductionCount G p (c.tree i) ≠ 0) :
    p ∈ c.dataSupport R := by
  by_cases hR : c.IsVisited R
  · exact (c.mem_dataSupport_of_visited hR p).mpr
      (c.count_pos_of_derivProductionCount_ne_zero i hi)
  · exact c.mem_dataSupport_of_not_visited hR p

/-- **The data support is a kept set**: it keeps a production at every rule that has one. -/
theorem isKeptSet_dataSupport (c : G.Corpus s) : G.IsKeptSet c.dataSupport := by
  intro R
  by_cases hv : c.IsVisited R
  · obtain ⟨p, hp⟩ := c.exists_count_pos_of_isVisited hv
    exact ⟨p, (c.mem_dataSupport_of_visited hv p).mpr hp⟩
  · have : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero Fintype.card_ne_zero)
    obtain ⟨p⟩ := this
    exact ⟨p, c.mem_dataSupport_of_not_visited hv p⟩

/-- **The data support as a kept set.** -/
noncomputable def dataSupportKept (c : G.Corpus s) : G.KeptSet :=
  ⟨c.dataSupport, c.isKeptSet_dataSupport⟩

/-- **At a visited rule the data support is productive**: the subderivation of the corpus rooted
at the rule uses only counted productions. -/
theorem isMaskProductive_dataSupport_of_isVisited (c : G.Corpus s) {R : V}
    (hR : c.IsVisited R) : G.IsMaskProductive c.dataSupport R := by
  obtain ⟨p, hp⟩ := c.exists_count_pos_of_isVisited hR
  obtain ⟨i, hi⟩ := c.exists_derivProductionCount_ne_zero_of_count_pos hp
  have hvis : derivVisits G (c.tree i) R ≠ 0 := pos_iff_ne_zero.mp
    (lt_of_lt_of_le (pos_iff_ne_zero.mpr hi) (JointEstimator.derivProductionCount_le_derivVisits p
        _))
  obtain ⟨u, hu⟩ := ExpectedCounts.exists_subderivation_of_derivVisits_ne_zero G (c.tree i) hvis
  exact G.isMaskProductive_of_isSupported (isSupported_of_derivProductionCount_ne_zero _ u
    fun T q hq => c.mem_dataSupport_of_derivProductionCount_ne_zero i (hu T q hq))

/-- **Every productive rule is productive under the data support.** -/
theorem isMaskProductive_dataSupport (c : G.Corpus s) {R : V} (hR : G.IsProductive R) :
    G.IsMaskProductive c.dataSupport R := by
  induction hR with
  | @step R p _ ih =>
    by_cases hv : c.IsVisited R
    · exact c.isMaskProductive_dataSupport_of_isVisited hv
    · exact IsMaskProductive.step p (c.mem_dataSupport_of_not_visited hv p) ih

/-- **Every mask containing the data support is productive** on a productive grammar. -/
theorem productive_maskSub_of_dataSupport_subset (c : G.Corpus s) (hG : G.Productive)
    {F : ∀ R, Finset (G.Production R)} (hF : ∀ R, c.dataSupport R ⊆ F R) :
    (G.maskSub ⟨F, c.isKeptSet_dataSupport.mono hF⟩).Productive :=
  fun R => G.isProductive_maskSub_of_isMaskProductive ⟨F, c.isKeptSet_dataSupport.mono hF⟩
    (SupportFamily.isMaskProductive_mono hF (c.isMaskProductive_dataSupport (hG R)))

end Corpus

namespace Corpus

variable {G : Skeleton V} {s : V}

/-- **The count test.** On an admissible grammar, for every corpus and on either arm: the data
support is productive on the priced skeleton, so is every mask containing it, and every closed share
vector whose support contains the data support is gated on the priced skeleton and priced by its
support mask (the from-zero solve of the mask is a nonnegative fixed point and the re-priced output
is proper, positive on the support and subcritical on `G`). -/
theorem countTest (G : Skeleton V) (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (c : G.Corpus s) :
    ((G.cutIf cut).maskSub c.dataSupportKept).Productive ∧
    (∀ F : ∀ R, Finset (G.Production R), ∀ hF : (∀ R, c.dataSupport R ⊆ F R),
      ((G.cutIf cut).maskSub ⟨F, c.isKeptSet_dataSupport.mono hF⟩).Productive) ∧
    (∀ m : G.ProdFun, ∀ hm : G.IsClosedShare m, (∀ R, c.dataSupport R ⊆ G.supportMask m R) →
      (G.cutIf cut).IsGatedClosedShare m ∧
      (((G.cutIf cut).maskSub ((G.cutIf cut).supportOf m hm.2.isKeptSet_supportMask)).Productive ∧
        ((G.cutIf cut).maskSub
            ((G.cutIf cut).supportOf m hm.2.isKeptSet_supportMask)).IsNonnegFixedPoint
          ((G.cutIf cut).maskCharge γ ((G.cutIf cut).supportOf m hm.2.isKeptSet_supportMask))
          ((G.cutIf cut).maskSubShares ((G.cutIf cut).supportOf m hm.2.isKeptSet_supportMask)
            ((G.cutIf cut).faceShares m hm.2.isKeptSet_supportMask))
          ((G.cutIf cut).repricedChargedLfp γ m) ∧
        G.IsProperLaw ((G.cutIf cut).repricedOutput γ m) ∧
        (∀ R (p : G.Production R), 0 < m R p → 0 < (G.cutIf cut).repricedOutput γ m R p) ∧
        G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ m))) := by
  have hF : ∀ F : ∀ R, Finset (G.Production R), ∀ hF : (∀ R, c.dataSupport R ⊆ F R),
      ((G.cutIf cut).maskSub ⟨F, c.isKeptSet_dataSupport.mono hF⟩).Productive := fun F hF =>
    ((G.cutIf cut).maskProductive_iff_maskSub_productive _).1
      (G.productive_cutIf_maskSub cut
        ((G.maskProductive_iff_maskSub_productive _).2
          (c.productive_maskSub_of_dataSupport_subset hadm.productive hF)))
  refine ⟨hF _ fun _ => subset_rfl, hF, fun m hm hsub => ?_⟩
  have hprod := hF (G.supportMask m) hsub
  exact ⟨IsGatedClosedShare.mk hm.1 hm.2 hprod,
    G.cutIf_repricedOutput_pricing cut hadm.charge_pos hm hprod⟩

end Corpus

end Skeleton

end PricedGrammars
