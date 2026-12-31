/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Estimation.CountConditions
public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.StructureChange.KeptRestriction
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Divergence.RowKL
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.AnchoredCountSystem
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CountConditionsClosest
import PricedGrammars.Estimation.CountConditionsRefusal
import PricedGrammars.Estimation.CountDivergenceProjection
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.StructureChange.MaskOrphanTheory

/-!
# Count conditions: the rounds of the peel, the peel as a complete refusal, and the closest law when
  it ends on a face

Conditions on the expected production uses from a start rule `s` are finitely many linear
inequalities `Σ_p a_i(p)·N(p) ≤ a_{i,0}`. A certificate `(ζ, π)` (nonnegative multipliers on the
conditions, real potentials on the rules) has a reduced cost at each production,
`Skeleton.refusalReducedCost`, and a value at `s`, `Skeleton.refusalValue`. The peel
(`Skeleton.IsPeelRound`, `Skeleton.peelMask`) removes productions round by round: a
round at the kept productions is a certificate whose reduced cost is nonnegative at the kept
productions of the rules `s` still reaches along the kept productions, with value at most zero,
and the productions of positive reduced cost are dropped.

This module proves that every dropped production is a forced zero of every law meeting the
conditions, that after at most one round per production some chain ends either in a round of
negative value or in a flow on the peeled face meeting the conditions, and that the first ending
happens exactly when no law on `Der(s)` meets the conditions. When the peel ends on a flow — a
vector positive exactly at the kept productions `M` of the reached rules — the conditions can be met
only on that face, and no share vector (strictly positive) need meet them; the start then derives
within `M` and the restriction along `M` is admissible, and the module finds the closest law on the
face: the count function of a base law is minimised over the flows living on the face, the minimiser
uses the whole face and is unique, and its law is the re-priced law of a closed share vector with
support `M`, which prices by its mask. Its divergence from the base law is at most that of every
probability law on `Der(s)` meeting the conditions, with equality only at itself. The grammar is
admissible at a charge `γ`; the conditions and the peel do not mention the charge; the base law is
the drawn rows of a share vector at a positive charge, on either arm.

## Main definitions

* `Skeleton.IsPeelRound` — a certificate is a round of the peel at a set of kept
  productions.
* `Skeleton.peelMask` — the productions kept after `j` rounds driven by a sequence of
  certificates.
* `Skeleton.faceFlows` — the vectors conserving flow with root mass `𝟙_s`, meeting the count
  conditions and vanishing wherever a given vector `N₁` vanishes.
* `PeelFaceWitness.peelPair`, `PeelFaceWitness.peelCondition`, `PeelFaceWitness.peelRounds` — a
  witness grammar `S → a | ⟨R⟩`, `R → b | b'`, its count condition and its rounds.

## Main results

### The rounds of the peel

* `Skeleton.peelMask_zero`, `Skeleton.peelMask_succ`,
  `Skeleton.mem_peelMask_succ` — the kept productions after zero and after `j + 1` rounds.

### The peel as a complete refusal

* `Skeleton.expectedCountsUnder_eq_zero_of_not_mem_peelMask` — on any grammar: after valid rounds
  `0, …, j`, every probability law on `Der(s)` whose expected uses meet the conditions has expected
  uses zero outside the family kept at round `j + 1`.
* `Skeleton.exists_peel_chain` — on any grammar (no admissibility needed), after at most `Σ_R n_R`
  valid rounds some chain ends in a valid round of negative value or in a vector positive exactly on
  the kept productions of the reached rules that conserves flow from `s` and meets the conditions.
* `Skeleton.not_exists_usesMeetCountConditions_iff` — at an admissible grammar, a chain
  ending in a valid round of negative value exists exactly when no law meets the conditions.
* `Skeleton.exists_isPeelRound_of_not_exists` — the theorem of the alternative on the
  reached kept productions: no such flow gives a round of negative value or with a positive
  reduced cost at a reached kept production (the theorem of the alternative on a family,
  `Skeleton.exists_refusal_of_not_exists_on_family` of
  `PricedGrammars.Estimation.CountConditionsRefusal`, at that family).
* `Skeleton.isPeelRound_flow`, `Skeleton.eq_zero_of_not_mem_peelMask` — along a flow from `s`
  meeting the conditions and living on the reached kept productions, a round has value zero and
  forces zeros at positive reduced cost; anchored flows from `s` meeting the conditions vanish
  outside the families kept after valid rounds.
* `Skeleton.isProbabilityMeasure_shareLaw_countSystemShares`,
  `Skeleton.lintegral_derivProductionCount_shareLaw_countSystemShares`,
  `Skeleton.expectedCountsUnder_shareLaw_countSystemShares` — at an admissible grammar, on either
  arm, with a share vector as base shares, an anchored flow from `s` is the vector of expected uses
  of the law at its shares (share map at counts), a probability law with finite expected uses.
* `Skeleton.conservesFlow_isAnchored_of_usesMeetCountConditions` — the expected uses of a
  law meeting the conditions at a grammar are an anchored flow.

### The closest law on the face

* `Skeleton.isAdmissibleGrammar_precondition_peelMask`,
  `Skeleton.exists_closest_of_peelMask` — at an admissible grammar, on either arm, with a base
  law at a positive charge, valid rounds `0, …, n − 1` of the peel and a flow on the peeled face
  meeting the conditions: the start derives within the peel family `M` (no refusal) and the
  restriction along `M` at `s` is admissible at the restricted charge (no base law or round is
  needed for this); and there is a closed share vector `m̄` with support
  `M` at the reached rules and positive at the others, pricing by its mask (the clauses of
  `Skeleton.cutIf_repricedOutput_pricing`), whose re-priced law is a probability law
  meeting the conditions and is the unique closest law to the base among all probability laws on
  `Der(s)` meeting them.
* `Skeleton.exists_isMinOn_faceFlows`, `Skeleton.pos_of_isMinOn_faceFlows`,
  `Skeleton.eq_of_isMinOn_faceFlows` — at an admissible grammar and a base law, over the face
  flows of an anchored face flow `N₁`, the count function attains its minimum; every minimiser is
  positive wherever `N₁` is; and the minimiser is the only face flow with that value.
* `Skeleton.isClosed_faceFlows`, `Skeleton.convex_faceFlows` — the face flows form a
  closed convex set.

### The peeled face is not a kept set

* `PeelFaceWitness.not_isKeptSet_peelMask_two` — on the admissible grammar
  `S → a | ⟨R⟩`, `R → b | b'` with one count condition, two valid rounds of the peel and a flow
  on the peeled face meeting the condition, the family kept after the two rounds keeps no
  production at `R`.

## Modeling decisions

* A law on derivations is any probability measure on `Der(s)`; "meets the conditions" is
  `Skeleton.UsesMeetCountConditions` (finite expected uses meeting the inequalities).
* Kept productions are a plain family `A : ∀ R, Finset (G.Production R)`, which may keep no
  production at some rule (`PeelFaceWitness.not_isKeptSet_peelMask_two`); no masked skeleton is
  formed from it. "Reached" is `CountFlow.UsedReaches G (· ∈ A ·) s R`: `R` is reached from `s`
  along productions of `A`. A vector on the peeled face is a vector on the productions of the
  grammar, zero off the kept productions of the reached rules; orphans (rules the family cuts off
  from `s`) are not pruned from the type, and `peelMask` performs no preconditioning. That the
  support of an anchored flow is reached along the family, and that a flow positive exactly on the
  reached kept productions is anchored, are `Skeleton.usedReaches_of_isAnchored` and
  `Skeleton.isAnchored_of_face` of `PricedGrammars.StructureChange.MaskOrphanTheory`.
* The grammar of the face is the restriction along the peel family at `s`
  (`Skeleton.restrictToKept`), formed under the proof that the start derives within the family
  (`Skeleton.IsMaskProductive`); that proof is part of the conclusion of
  `Skeleton.isAdmissibleGrammar_precondition_peelMask`, obtained from the flow: every reached
  rule carries positive mass, and the count matrix of an anchored flow has summable powers.
* `peelMask` takes an arbitrary sequence `c j = (ζ_j, π_j)` of certificates; it does not require
  each `c j` to be a round at the mask it acts on. That requirement is stated separately with
  `IsPeelRound`, so the mask is defined for every sequence. Round `j + 1` keeps the productions of
  round `j` whose reduced cost under `c j` is at most zero, at every rule (reached or not);
  productions at unreached rules are not used by any derivation from `s`, so the choice there does
  not affect what is reached.
* The theorem of the alternative on a family
  (`Skeleton.exists_refusal_of_not_exists_on_family`, proved on the grammar itself by Farkas'
  lemma in `PricedGrammars.Estimation.CountConditionsRefusal`) is applied on the face of the peel
  to the kept productions of the reached rules.
* The chain of `exists_peel_chain` is built by choosing, at each kept family without a flow on it,
  a round from the theorem of the alternative; it stops at the first family that carries a flow
  or whose chosen round has negative value. Each continuing round drops a production, which gives
  the bound by the number of productions.
* The face is the support of the flow given by the peel; face flows are read on the grammar
  itself, with zeros off the face, so no change of rule type is needed.
* The closest law is found through the count function: the divergence of any law meeting the
  conditions is at least the count function at its expected uses
  (`Skeleton.ofReal_countDivergence_le_discreteRelEntropy`), the expected uses of such a law
  are a face flow by the forced zeros of the peel, and equality holds only at the law of the count
  rows. The total of a nonnegative flow is bounded by the count function,
  `t·Σ_p N(p) ≤ 𝒦(N) + C` (`Skeleton.exists_mul_sum_le_countDivergence` of
  `PricedGrammars.Estimation.CountConditionsClosest`), and two flows with the same root
  mass and
  count rows, the first anchored, are equal (`Skeleton.eq_of_isAnchored_of_countRows_eq` of
  `PricedGrammars.Estimation.AnchoredCountSystem`).
* The law from an anchored flow is the law at the shares of the flow on the priced skeleton of
  either arm: shares are read from counts by the share map at counts. The closed share vector `m̄`
  is the share map at counts of the minimising face flow, from equal base shares: at the rules of
  positive mass its shares are positive exactly on the face, at the others (the orphans of the
  mask) they are the base shares. Its law is the re-priced law of `m̄`, written as
  `cond cut (cutRepricedMeasure …) (repricedMeasure …)` for the two arms; it equals the priced law
  at `m̄`. No probability row is formed except as the pricing output. The support of `m̄` is a
  kept set because `m̄` is a closed share vector (`Skeleton.supportOf`), and its pricing clauses
  are read on the skeleton masked to that kept set.

## Scope

* The bound on the number of rounds is the crude one, one round per production. The chain is not
  unique and the rounds are chosen, not computed; no algorithm is given.
* The forced zeros and the refusal hold for probability laws with finite expected uses; laws with
  an infinite expected use never meet the conditions by definition.
* The closest-law statement is conditional on the peel ending on a flow (rounds valid and the flow
  given); that some chain so ends when some law meets the conditions is
  `Skeleton.not_exists_usesMeetCountConditions_iff` with `Skeleton.exists_peel_chain`, and the
  converse is `Skeleton.exists_closest_of_peelMask` itself, which gives such a law.
* The base law must be the drawn rows of a share vector at a positive charge (strictly positive,
  proper, subcritical rows).
* No exponential form or multiplier for the face minimiser is proved here, and no algorithm for it
  is given.
* The peel family is not claimed to keep a production at every rule; it fails
  to at a rule the start no longer reaches (`PeelFaceWitness.not_isKeptSet_peelMask_two`). The
  grammar of the face is therefore stated on the restriction along the family, never on a skeleton
  masked to it.

## Tags

count conditions, refusal certificate, peel, forced zero, theorem of the alternative, face,
relative entropy, closest pricing, closed share vector

-/

@[expose] public section
section PeelRounds

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **A round of the peel** at the kept productions `A` from the start `s`: nonnegative
multipliers `ζ` and real potentials `π` whose reduced cost is nonnegative at every kept production
of every rule the start `s` reaches along the kept productions, with value
`Σ_i ζ_i a_{i,0} + π(s)` at most zero. -/
def IsPeelRound {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (s : V)
    (A : ∀ R, Finset (G.Production R)) (ζ : Fin k → ℝ) (π : V → ℝ) : Prop :=
  (∀ i, 0 ≤ ζ i) ∧
    (∀ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R → ∀ p ∈ A R,
      0 ≤ G.refusalReducedCost a ζ π R p) ∧
    refusalValue abar ζ π s ≤ 0

open Classical in
/-- **The kept productions of a peel** driven by certificates `c j = (ζ_j, π_j)`: every production
at round `0`; round `j + 1` keeps the productions of round `j` whose reduced cost under `c j` is at
most zero (the productions of positive reduced cost at round `j` are dropped). -/
noncomputable def peelMask {k : ℕ} (a : Fin k → G.ProdFun) (c : ℕ → (Fin k → ℝ) × (V → ℝ)) :
    ℕ → ∀ R, Finset (G.Production R)
  | 0 => fun _ => Finset.univ
  | j + 1 => fun R =>
      (peelMask a c j R).filter fun p => G.refusalReducedCost a (c j).1 (c j).2 R p ≤ 0

/-- **A peel starts from every production**: after zero rounds, along any sequence `c` of
certificates, every production of every rule `R` is kept. -/
@[simp]
lemma peelMask_zero {k : ℕ} (a : Fin k → G.ProdFun) (c : ℕ → (Fin k → ℝ) × (V → ℝ)) (R : V) :
    G.peelMask a c 0 R = Finset.univ :=
  rfl

open Classical in
/-- **One round of a peel**: at every rule `R`, the productions kept after `j + 1` rounds along a
sequence `c` of certificates are those kept after `j` rounds whose reduced cost under the
certificate `c j` is at most zero. -/
lemma peelMask_succ {k : ℕ} (a : Fin k → G.ProdFun) (c : ℕ → (Fin k → ℝ) × (V → ℝ)) (j : ℕ)
    (R : V) :
    G.peelMask a c (j + 1) R =
      (G.peelMask a c j R).filter fun p => G.refusalReducedCost a (c j).1 (c j).2 R p ≤ 0 :=
  rfl

/-- **Membership after one round of a peel**: along a sequence `c` of certificates, a production `p`
of a rule `R` is kept after `j + 1` rounds exactly when it is kept after `j` rounds and its reduced
cost under the certificate `c j` is at most zero. -/
@[simp]
lemma mem_peelMask_succ {k : ℕ} (a : Fin k → G.ProdFun) (c : ℕ → (Fin k → ℝ) × (V → ℝ))
    (j : ℕ) (R : V) (p : G.Production R) :
    p ∈ G.peelMask a c (j + 1) R ↔
      p ∈ G.peelMask a c j R ∧ G.refusalReducedCost a (c j).1 (c j).2 R p ≤ 0 := by
  classical
  rw [peelMask_succ, Finset.mem_filter]

end Skeleton

end PricedGrammars

end PeelRounds

section PeelRefusal

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Flows on the reached kept productions -/

/-- **A round of the peel along a flow.** Let `N` be a flow from the start `s` meeting the count
conditions and positive only at kept productions of rules the start reaches along the kept
productions. At a round of the peel at that family, the value is zero and `N` vanishes at every
production of positive reduced cost. -/
theorem isPeelRound_flow {k : ℕ} {a : Fin k → G.ProdFun} {abar : Fin k → ℝ} {s : V}
    {A : ∀ R, Finset (G.Production R)} {ζ : Fin k → ℝ} {π : V → ℝ} {N : G.ProdFun}
    (hflow : G.ConservesFlow N (Pi.single s 1)) (hmeet : G.MeetsCountConditions a abar N)
    (hface : ∀ R (p : G.Production R), 0 < N R p →
      CountFlow.UsedReaches G (fun T q => q ∈ A T) s R ∧ p ∈ A R)
    (hround : G.IsPeelRound a abar s A ζ π) :
    refusalValue abar ζ π s = 0 ∧
      ∀ R (p : G.Production R), 0 < G.refusalReducedCost a ζ π R p → N R p = 0 := by
  obtain ⟨hζ, hr, hval⟩ := hround
  have hterm : ∀ R (p : G.Production R), 0 ≤ G.refusalReducedCost a ζ π R p * N R p := by
    intro R p
    rcases (hflow.count_nonneg R p).lt_or_eq with hp | hp
    · exact mul_nonneg (hr R (hface R p hp).1 p (hface R p hp).2) hp.le
    · rw [← hp, mul_zero]
  have hsum := sum_refusalReducedCost_mul hflow a ζ π
  have hle : ∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * N R p + π s ≤
      refusalValue abar ζ π s := by
    rw [refusalValue_eq]
    exact add_le_add_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmeet i)
      (hζ i)) _
  have hnn : 0 ≤ ∑ R, ∑ p : G.Production R, G.refusalReducedCost a ζ π R p * N R p :=
    Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun p _ => hterm R p
  have hz : ∑ R, ∑ p : G.Production R, G.refusalReducedCost a ζ π R p * N R p = 0 := by linarith
  refine ⟨by linarith, fun R p hp => ?_⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun R _ => Finset.sum_nonneg fun p _ =>
    hterm R p).1 hz R (Finset.mem_univ R)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hterm R p).1 h1 p (Finset.mem_univ p)
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h hp.ne'
  · exact h

/-- **The forced zeros along an anchored flow.** An anchored flow from the start `s` meeting the
count conditions vanishes outside the productions kept after `j` valid rounds of the peel. -/
theorem eq_zero_of_not_mem_peelMask {k : ℕ} {a : Fin k → G.ProdFun} {abar : Fin k → ℝ} {s : V}
    {c : ℕ → (Fin k → ℝ) × (V → ℝ)} {N : G.ProdFun}
    (hflow : G.ConservesFlow N (Pi.single s 1)) (hanc : G.IsAnchored N (Pi.single s 1))
    (hmeet : G.MeetsCountConditions a abar N) :
    ∀ j : ℕ, (∀ i < j, G.IsPeelRound a abar s (G.peelMask a c i) (c i).1 (c i).2) →
      ∀ R (p : G.Production R), p ∉ G.peelMask a c j R → N R p = 0 := by
  intro j
  induction j with
  | zero => intro _ R p hp; simp at hp
  | succ j ih =>
    intro hr R p hp
    have hprev := ih fun i hi => hr i (Nat.lt_succ_of_lt hi)
    have hface : ∀ R (p : G.Production R), 0 < N R p →
        CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c j T) s R ∧
          p ∈ G.peelMask a c j R := by
      intro R p hp
      refine ⟨usedReaches_of_isAnchored hflow.count_nonneg hprev hanc hp, ?_⟩
      by_contra h
      rw [hprev R p h] at hp
      exact lt_irrefl _ hp
    have h := (isPeelRound_flow hflow hmeet hface (hr j (Nat.lt_succ_self j))).2
    rw [mem_peelMask_succ, not_and_or, not_le] at hp
    rcases hp with hp | hp
    · exact hprev R p hp
    · exact h R p hp

/-! ### The theorem of the alternative on a face -/

/-- **The theorem of the alternative on the reached kept productions.** If no vector positive
exactly at the kept productions of the rules the start `s` reaches along the kept productions
conserves flow with root mass `𝟙_s` and meets the count conditions, there is a round of the peel
at that family whose value is negative or whose reduced cost is positive at some kept production
of a reached rule. -/
theorem exists_isPeelRound_of_not_exists {k : ℕ} {a : Fin k → G.ProdFun} {abar : Fin k → ℝ}
    {s : V} {A : ∀ R, Finset (G.Production R)}
    (hno : ¬ ∃ N : G.ProdFun,
      (∀ R (p : G.Production R), CountFlow.UsedReaches G (fun T q => q ∈ A T) s R ∧ p ∈ A R →
        0 < N R p) ∧
      (∀ R (p : G.Production R), ¬ (CountFlow.UsedReaches G (fun T q => q ∈ A T) s R ∧
        p ∈ A R) → N R p = 0) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N) :
    ∃ (ζ : Fin k → ℝ) (π : V → ℝ), G.IsPeelRound a abar s A ζ π ∧
      (refusalValue abar ζ π s < 0 ∨
        ∃ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R ∧
          ∃ p ∈ A R, 0 < G.refusalReducedCost a ζ π R p) := by
  classical
  set K : ∀ R, Finset (G.Production R) := fun R =>
    (A R).filter fun _ => CountFlow.UsedReaches G (fun T q => q ∈ A T) s R with hKdef
  have hK : ∀ R (p : G.Production R),
      p ∈ K R ↔ CountFlow.UsedReaches G (fun T q => q ∈ A T) s R ∧ p ∈ A R := by
    intro R p
    simp only [hKdef, Finset.mem_filter]
    exact and_comm
  obtain ⟨ζ, π, hζ, hr, hval⟩ := exists_refusal_of_not_exists_on_family (F := K)
    fun ⟨N, hpos, hzero, hrest⟩ => hno ⟨N, fun R p hp => hpos R p ((hK R p).2 hp),
      fun R p hp => hzero R p fun h => hp ((hK R p).1 h), hrest⟩
  refine ⟨ζ, π, ⟨hζ, fun R hR p hp => hr R p ((hK R p).2 ⟨hR, hp⟩), ?_⟩, ?_⟩
  · rcases hval with h | h
    · exact h.le
    · exact h.1
  · rcases hval with h | ⟨-, R, q, hq, hpos⟩
    · exact Or.inl h
    · right
      exact ⟨R, ((hK R q).1 hq).1, q, ((hK R q).1 hq).2, hpos⟩

/-! ### A law from a flow -/

/-- **The law of the share map at counts of an anchored flow is a probability law**: at an
admissible grammar with start `s`, on either arm, for a flow `N` from `s` anchored at `𝟙_s` and
base shares `m⁰` a share vector. -/
theorem isProbabilityMeasure_shareLaw_countSystemShares {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    {N : G.ProdFun} (hflow : G.ConservesFlow N (Pi.single s 1))
    (hanc : G.IsAnchored N (Pi.single s 1)) :
    IsProbabilityMeasure (G.shareLaw cut γ ((G.cutIf cut).countSystemShares γ m0 N) s) := by
  obtain ⟨-, hgated, -, -⟩ := countSystemShares_of_anchored hadm cut hm0 hflow hanc
  obtain ⟨hQ, -, hsub, -⟩ := drawnChart_gated_safe hadm cut hgated
  rw [shareLaw_of_isProperLaw _ _ _ _ _ hQ]
  exact isProbabilityMeasure_derivationMeasure hQ hsub s

/-- **The expected uses of the law of the share map at counts of an anchored flow are the flow**:
at an admissible grammar with start `s`, on either arm, for a flow `N` from `s` anchored at `𝟙_s`
and base shares `m⁰` a share vector, the expected number of uses of every production `p` under the
law at the share map at counts of `N` is `N(p)` (finite). -/
theorem lintegral_derivProductionCount_shareLaw_countSystemShares {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    {N : G.ProdFun} (hflow : G.ConservesFlow N (Pi.single s 1))
    (hanc : G.IsAnchored N (Pi.single s 1)) (R : V) (p : G.Production R) :
    ∫⁻ τ, DerivationLaw.derivProductionCount G p τ
        ∂G.shareLaw cut γ ((G.cutIf cut).countSystemShares γ m0 N) s =
      ENNReal.ofReal (N R p) := by
  rw [← lintegral_useCount_countSystemShares hadm cut hm0 hflow hanc R p]
  simp only [VisitationNeumann.useCount_cast]

/-- **An anchored flow is the expected uses of the law of its shares**: at an admissible grammar
with start `s`, on either arm, for a flow `N` from `s` anchored at `𝟙_s` and base shares `m⁰` a
share vector, the expected counts under the law at the share map at counts of `N` are `N`. -/
theorem expectedCountsUnder_shareLaw_countSystemShares {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    {N : G.ProdFun} (hflow : G.ConservesFlow N (Pi.single s 1))
    (hanc : G.IsAnchored N (Pi.single s 1)) :
    G.expectedCountsUnder
      (G.shareLaw cut γ ((G.cutIf cut).countSystemShares γ m0 N) s) = N := by
  funext R p
  rw [expectedCountsUnder_apply,
    lintegral_derivProductionCount_shareLaw_countSystemShares hadm cut hm0 hflow hanc R p,
    ENNReal.toReal_ofReal (hflow.count_nonneg R p)]

/-! ### The peel ends -/

/-- **The peel ends within one round per production.** Some sequence of certificates has rounds
`0, …, n − 1` valid at the families they keep, with `n` at most the number of productions,
and either round `n` is valid with negative value, or a vector positive exactly at the kept
productions of the rules the start `s` reaches along the kept productions conserves flow with root
mass `𝟙_s` and meets the count conditions. -/
theorem exists_peel_chain {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (s : V) :
    ∃ (n : ℕ) (c : ℕ → (Fin k → ℝ) × (V → ℝ)), n ≤ Fintype.card (Σ R, G.Production R) ∧
      (∀ j < n, G.IsPeelRound a abar s (G.peelMask a c j) (c j).1 (c j).2) ∧
      ((G.IsPeelRound a abar s (G.peelMask a c n) (c n).1 (c n).2 ∧
          refusalValue abar (c n).1 (c n).2 s < 0) ∨
        ∃ N : G.ProdFun,
          (∀ R (p : G.Production R),
            CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c n T) s R ∧
              p ∈ G.peelMask a c n R → 0 < N R p) ∧
          (∀ R (p : G.Production R),
            ¬ (CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c n T) s R ∧
              p ∈ G.peelMask a c n R) → N R p = 0) ∧
          G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N) := by
  classical
  set FF : (∀ R, Finset (G.Production R)) → Prop := fun A => ∃ N : G.ProdFun,
    (∀ R (p : G.Production R), CountFlow.UsedReaches G (fun T q => q ∈ A T) s R ∧ p ∈ A R →
      0 < N R p) ∧
    (∀ R (p : G.Production R), ¬ (CountFlow.UsedReaches G (fun T q => q ∈ A T) s R ∧ p ∈ A R) →
      N R p = 0) ∧
    G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N with hFF
  set Good : (∀ R, Finset (G.Production R)) → (Fin k → ℝ) × (V → ℝ) → Prop := fun A x =>
    G.IsPeelRound a abar s A x.1 x.2 ∧ (refusalValue abar x.1 x.2 s < 0 ∨
      ∃ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R ∧
        ∃ p ∈ A R, 0 < G.refusalReducedCost a x.1 x.2 R p)
    with hGood
  set choice : (∀ R, Finset (G.Production R)) → (Fin k → ℝ) × (V → ℝ) := fun A =>
    if h : ∃ x, Good A x then h.choose else 0 with hchoice_def
  have hchoice : ∀ A, ¬ FF A → Good A (choice A) := fun A hA => by
    obtain ⟨ζ, π, h⟩ := exists_isPeelRound_of_not_exists hA
    have hex : ∃ x, Good A x := ⟨(ζ, π), h⟩
    simp only [hchoice_def, dif_pos hex]
    exact hex.choose_spec
  set M : ℕ → ∀ R, Finset (G.Production R) := fun j =>
    Nat.rec (motive := fun _ => ∀ R, Finset (G.Production R)) (fun _ => Finset.univ)
      (fun _ Mj R => (Mj R).filter fun p =>
        G.refusalReducedCost a (choice Mj).1 (choice Mj).2 R p ≤ 0) j with hMdef
  have hM0 : M 0 = fun _ => Finset.univ := rfl
  have hMs : ∀ j R, M (j + 1) R = (M j R).filter fun p =>
      G.refusalReducedCost a (choice (M j)).1 (choice (M j)).2 R p ≤ 0 := fun _ _ => rfl
  set c : ℕ → (Fin k → ℝ) × (V → ℝ) := fun j => choice (M j) with hc
  have hpeel : ∀ j, G.peelMask a c j = M j := by
    intro j
    induction j with
    | zero => funext R; rw [peelMask_zero, hM0]
    | succ j ih => funext R; rw [peelMask_succ, ih, hMs]
  set Stop : ℕ → Prop := fun j => FF (M j) ∨ refusalValue abar (c j).1 (c j).2 s < 0
    with hStop
  set Φ : ℕ → ℕ := fun j => ∑ R, (M j R).card with hΦ
  have hdrop : ∀ j, ¬ Stop j → Φ (j + 1) < Φ j := by
    intro j hj
    have hF : ¬ FF (M j) := fun h => hj (Or.inl h)
    obtain ⟨-, hv⟩ := hchoice (M j) hF
    rcases hv with hv | ⟨R, -, p, hp, hpos⟩
    · exact absurd (Or.inr hv) hj
    refine Finset.sum_lt_sum (fun R _ => ?_) ⟨R, Finset.mem_univ R, ?_⟩
    · rw [hMs]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    · rw [hMs]
      refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨p, hp, ?_⟩)
      exact not_le.2 hpos
  have hΦ0 : Φ 0 = Fintype.card (Σ R, G.Production R) := by
    simp only [hΦ, hM0, Finset.card_univ, Fintype.card_sigma]
  have hbound : ∀ j, (∀ i < j, ¬ Stop i) → Φ j + j ≤ Fintype.card (Σ R, G.Production R) := by
    intro j
    induction j with
    | zero => intro _; rw [hΦ0, add_zero]
    | succ j ih =>
      intro h
      have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
      have h2 := hdrop j (h j (Nat.lt_succ_self j))
      omega
  have hex : ∃ j, Stop j := by
    by_contra h
    have := hbound (Fintype.card (Σ R, G.Production R) + 1) fun i _ hi => h ⟨i, hi⟩
    omega
  set n := Nat.find hex with hn
  have hmin : ∀ i < n, ¬ Stop i := fun i hi => Nat.find_min hex hi
  refine ⟨n, c, by have := hbound n hmin; omega, fun j hj => ?_, ?_⟩
  · rw [hpeel j]
    exact (hchoice (M j) fun h => hmin j hj (Or.inl h)).1
  · rw [hpeel n]
    by_cases hF : FF (M n)
    · exact Or.inr hF
    · left
      refine ⟨(hchoice (M n) hF).1, ?_⟩
      rcases Nat.find_spec hex with h | h
      · exact absurd h hF
      · exact h

/-- The expected uses of a probability law on `Der(s)` meeting the count conditions form a flow from
the start `s` anchored at `𝟙_s`. -/
theorem conservesFlow_isAnchored_of_usesMeetCountConditions {s : V} {k : ℕ}
    {a : Fin k → G.ProdFun} {abar : Fin k → ℝ} (μ : Measure (G.Derivation s))
    [IsProbabilityMeasure μ] (h : G.UsesMeetCountConditions a abar μ) :
    G.ConservesFlow (G.expectedCountsUnder μ) (Pi.single s 1) ∧
      G.IsAnchored (G.expectedCountsUnder μ) (Pi.single s 1) :=
  ⟨conservesFlow_expectedCountsUnder μ (hasFiniteMeanSize_of_usesMeetCountConditions h),
    isAnchored_expectedCountsUnder μ (hasFiniteMeanSize_of_usesMeetCountConditions h)⟩

/-- **The peel removes only productions no law meeting the conditions uses.** For a start `s` and
count conditions `(a_i, a_{i,0})`, on any grammar: after valid rounds `0, …, j` of the peel, every
probability law on `Der(s)` whose expected uses meet the conditions has expected uses zero outside
the family kept at round `j + 1`. -/
theorem expectedCountsUnder_eq_zero_of_not_mem_peelMask (G : Skeleton V) (s : V)
    {k : ℕ} (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (c : ℕ → (Fin k → ℝ) × (V → ℝ)) (j : ℕ)
    (hr : ∀ i ≤ j, G.IsPeelRound a abar s (G.peelMask a c i) (c i).1 (c i).2)
    (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ]
    (hmeet : G.UsesMeetCountConditions a abar μ) (R : V) (p : G.Production R)
    (hp : p ∉ G.peelMask a c (j + 1) R) : G.expectedCountsUnder μ R p = 0 := by
  obtain ⟨hflow, hanc⟩ := conservesFlow_isAnchored_of_usesMeetCountConditions μ hmeet
  exact eq_zero_of_not_mem_peelMask hflow hanc hmeet.2 (j + 1)
    (fun i hi => hr i (Nat.lt_succ_iff.1 hi)) R p hp

/-- **The peel is a complete refusal.** At an admissible grammar with start `s` and count conditions
`(a_i, a_{i,0})`, a chain of valid rounds `0, …, n` of the peel, `n` at most the number of
productions, whose round `n` has negative value exists exactly when no probability law on `Der(s)`
has expected uses meeting the conditions. -/
theorem not_exists_usesMeetCountConditions_iff (G : Skeleton V) (s : V) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) :
    (¬ ∃ μ : Measure (G.Derivation s), IsProbabilityMeasure μ ∧
        G.UsesMeetCountConditions a abar μ) ↔
      ∃ (n : ℕ) (c : ℕ → (Fin k → ℝ) × (V → ℝ)), n ≤ Fintype.card (Σ R, G.Production R) ∧
        (∀ j ≤ n, G.IsPeelRound a abar s (G.peelMask a c j) (c j).1 (c j).2) ∧
        refusalValue abar (c n).1 (c n).2 s < 0 := by
  refine ⟨fun hno => ?_, ?_⟩
  · obtain ⟨n, c, hn, hr, h⟩ := exists_peel_chain a abar s
    rcases h with ⟨hrn, hneg⟩ | ⟨N, hpos, hzero, hflow, hmeet⟩
    · refine ⟨n, c, hn, fun j hj => ?_, hneg⟩
      rcases hj.lt_or_eq with hj | hj
      · exact hr j hj
      · rw [hj]; exact hrn
    · have hanc := isAnchored_of_face hpos hzero
      exact absurd ⟨_, isProbabilityMeasure_shareLaw_countSystemShares hadm false
          isShareVector_equalShares hflow hanc,
        fun R p => by
          rw [lintegral_derivProductionCount_shareLaw_countSystemShares hadm false
            isShareVector_equalShares hflow hanc R p]
          exact ENNReal.ofReal_ne_top,
        by rw [expectedCountsUnder_shareLaw_countSystemShares hadm false isShareVector_equalShares
          hflow hanc]; exact hmeet⟩ hno
  · rintro ⟨n, c, -, hr, hneg⟩ ⟨μ, hμ, hmeet⟩
    obtain ⟨hflow, hanc⟩ := conservesFlow_isAnchored_of_usesMeetCountConditions μ hmeet
    have hprev := eq_zero_of_not_mem_peelMask hflow hanc hmeet.2 n fun i hi => hr i hi.le
    have hface : ∀ R (p : G.Production R), 0 < G.expectedCountsUnder μ R p →
        CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c n T) s R ∧
          p ∈ G.peelMask a c n R := by
      intro R p hp
      refine ⟨usedReaches_of_isAnchored hflow.count_nonneg hprev hanc hp, ?_⟩
      by_contra h
      rw [hprev R p h] at hp
      exact lt_irrefl _ hp
    have h := (isPeelRound_flow hflow hmeet.2 hface (hr n le_rfl)).1
    rw [h] at hneg
    exact lt_irrefl _ hneg

end Skeleton

end PricedGrammars

end PeelRefusal

section FaceClosest

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The flows on the face of a vector -/

/-- **The face flows** of a vector `N₁` on productions: the vectors conserving flow from the start
`s` with root mass `𝟙_s`, meeting the count conditions `(a, a_{·,0})` and vanishing wherever `N₁`
vanishes. -/
def faceFlows (s : V) {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (N₁ : G.ProdFun) :
    Set G.ProdFun :=
  {N | G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N ∧
    ∀ R (p : G.Production R), N₁ R p = 0 → N R p = 0}

/-- The face flows of a vector form a closed set. -/
theorem isClosed_faceFlows (s : V) {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ)
    (N₁ : G.ProdFun) : IsClosed (G.faceFlows s a abar N₁) := by
  have h₁ := isClosed_setOf_flow_meets (G := G) (s := s) a abar
  have hev : ∀ R (p : G.Production R), Continuous fun N : G.ProdFun => N R p := fun R p =>
    (continuous_apply p).comp (continuous_apply R)
  have h₂ : IsClosed {N : G.ProdFun | ∀ R (p : G.Production R), N₁ R p = 0 → N R p = 0} := by
    have e : {N : G.ProdFun | ∀ R (p : G.Production R), N₁ R p = 0 → N R p = 0} =
        ⋂ R, ⋂ p : G.Production R, {N : G.ProdFun | N₁ R p = 0 → N R p = 0} := by
      ext N
      simp
    rw [e]
    refine isClosed_iInter fun R => isClosed_iInter fun p => ?_
    by_cases h : N₁ R p = 0
    · convert isClosed_eq (hev R p) (continuous_const (y := (0 : ℝ))) using 1
      ext N
      simp [h]
    · convert isClosed_univ using 1
      ext N
      simp [h]
  convert h₁.inter h₂ using 1
  ext N
  simp only [faceFlows, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hf, hm, hz⟩
    exact ⟨⟨hf.count_nonneg, hf.balance, hm⟩, hz⟩
  · rintro ⟨⟨hnn, hbal, hm⟩, hz⟩
    refine ⟨⟨hnn, fun R => ?_, hbal⟩, hm, hz⟩
    by_cases h : R = s
    · subst h; simp
    · simp [h]

/-- The face flows of a vector form a convex set. -/
theorem convex_faceFlows (s : V) {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ)
    (N₁ : G.ProdFun) : Convex ℝ (G.faceFlows s a abar N₁) := by
  intro N hN M hM x y hx hy hxy
  refine ⟨?_, fun i => ?_, fun R p h => ?_⟩
  · have h := (hN.1.const_mul hx).add (hM.1.const_mul hy)
    rw [← add_smul, hxy, one_smul] at h
    exact h
  · have e : ∑ R, ∑ p : G.Production R, a i R p * (x • N + y • M) R p =
        x * ∑ R, ∑ p : G.Production R, a i R p * N R p + y * ∑ R, ∑ p : G.Production R, a i R p * M
            R p := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => by ring
    rw [e]
    calc _ ≤ x * abar i + y * abar i :=
          add_le_add (mul_le_mul_of_nonneg_left (hN.2.1 i) hx)
            (mul_le_mul_of_nonneg_left (hM.2.1 i) hy)
      _ = abar i := by rw [← add_mul, hxy, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hN.2.2 R p h, hM.2.2 R p h]
    ring

/-! ### A closest face flow exists -/

/-- **A closest face flow exists.** At an admissible grammar with start `s` and a base law priced
at a positive charge and a share vector, if `N₁` is one of its own face flows, the count function
of the base law attains its minimum over the face flows of `N₁`. -/
theorem exists_isMinOn_faceFlows {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cutb : Bool) {γb mb : G.ProdFun} (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb)
    {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) {N₁ : G.ProdFun}
    (hN₁ : N₁ ∈ G.faceFlows s a abar N₁) :
    ∃ Nstar ∈ G.faceFlows s a abar N₁,
      IsMinOn (G.countDivergence (G.drawnChart cutb γb mb)) (G.faceFlows s a abar N₁) Nstar := by
  set S := G.faceFlows s a abar N₁ with hSdef
  set F := G.countDivergence (G.drawnChart cutb γb mb) with hFdef
  obtain ⟨t, ht, C, hC⟩ := exists_mul_sum_le_countDivergence hadm cutb hγb hmb (s := s)
  have hPpos := (drawnChart_safe (hadm.of_isPositiveCharge hγb) cutb hmb).2.1
  have hFc : ContinuousOn F {N : G.ProdFun | ∀ R (p : G.Production R), 0 ≤ N R p} :=
    continuousOn_countDivergence hPpos
  have hSnn : S ⊆ {N : G.ProdFun | ∀ R (p : G.Production R), 0 ≤ N R p} := fun N hN =>
    hN.1.count_nonneg
  have hSc : IsClosed S := isClosed_faceFlows s a abar N₁
  set L := S ∩ F ⁻¹' Set.Iic (F N₁) with hL
  have hLclosed : IsClosed L := (hFc.mono hSnn).preimage_isClosed_of_isClosed hSc isClosed_Iic
  set b := (F N₁ + C) / t with hb
  have hLbox : L ⊆ Set.univ.pi fun R => Set.univ.pi fun (_ : G.Production R) => Set.Icc (0 : ℝ) b
      := by
    intro N hN
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro R p
    have hnn := hSnn hN.1
    refine ⟨hnn R p, ?_⟩
    have h1 : N R p ≤ ∑ R, ∑ p : G.Production R, N R p :=
      (Finset.single_le_sum (fun q _ => hnn R q) (Finset.mem_univ p)).trans
        (Finset.single_le_sum (f := fun R => ∑ p : G.Production R, N R p)
          (fun R' _ => Finset.sum_nonneg fun q _ => hnn R' q) (Finset.mem_univ R))
    have h2 := hC N hN.1.1
    have h3 : F N ≤ F N₁ := hN.2
    rw [hb, le_div_iff₀ ht]
    nlinarith
  have hLc : IsCompact L := (isCompact_univ_pi fun R => isCompact_univ_pi fun _ =>
    isCompact_Icc).of_isClosed_subset hLclosed hLbox
  have hN₁L : N₁ ∈ L := ⟨hN₁, show F N₁ ≤ F N₁ from le_refl _⟩
  obtain ⟨Nstar, hNL, hmin⟩ := hLc.exists_isMinOn ⟨N₁, hN₁L⟩
    ((hFc.mono hSnn).mono Set.inter_subset_left)
  refine ⟨Nstar, hNL.1, fun N hN => ?_⟩
  by_cases hle : F N ≤ F N₁
  · exact hmin ⟨hN, hle⟩
  · exact le_trans (show F Nstar ≤ F N₁ from hmin hN₁L) (le_of_not_ge hle)

/-! ### The closest face flow uses the whole face -/

/-- **A closest face flow uses every production of the face.** For rows `P` strictly positive on
every production and a face flow `N₁` of itself from the start `s`, anchored at `𝟙_s`, a minimiser
of the count function `𝒦_P` over the face flows of `N₁` is positive wherever `N₁` is: at a zero
inside the face the slope of `𝒦_P` towards `N₁` is `−∞`. -/
theorem pos_of_isMinOn_faceFlows {P : G.ProdFun} (hP : G.IsPositiveLaw P) {s : V} {k : ℕ}
    {a : Fin k → G.ProdFun} {abar : Fin k → ℝ} {N₁ Nstar : G.ProdFun}
    (hN₁ : N₁ ∈ G.faceFlows s a abar N₁) (hanc : G.IsAnchored N₁ (Pi.single s 1))
    (hmem : Nstar ∈ G.faceFlows s a abar N₁)
    (hmin : IsMinOn (G.countDivergence P) (G.faceFlows s a abar N₁) Nstar) :
    ∀ R (p : G.Production R), 0 < N₁ R p → 0 < Nstar R p := by
  classical
  have hflow := hmem.1
  have hflow₁ := hN₁.1
  have hmass₁ : ∀ R (p : G.Production R), 0 < N₁ R p → 0 < G.ruleMass N₁ R := fun R p hp => by
    rw [ruleMass_apply]
    exact lt_of_lt_of_le hp (Finset.single_le_sum (fun q _ => hflow₁.count_nonneg R q)
      (Finset.mem_univ p))
  intro R₁ p₁ h₁
  by_contra hneg
  have h0 : Nstar R₁ p₁ = 0 := le_antisymm (not_lt.1 hneg) (hflow.count_nonneg R₁ p₁)
  -- a rule in use with an unused production of the face
  obtain ⟨R₀, p₀, hA, hb, hz⟩ : ∃ R, ∃ p : G.Production R,
      0 < G.ruleMass Nstar R ∧ 0 < N₁ R p ∧ Nstar R p = 0 := by
    by_contra hall
    simp only [not_exists, not_and] at hall
    have hused : ∀ R (p : G.Production R), 0 < G.ruleMass Nstar R → 0 < N₁ R p → 0 < Nstar R p :=
      fun R p hR hp => (hflow.count_nonneg R p).lt_of_ne fun h => hall R p hR hp h.symm
    have hreach : ∀ R, CountFlow.UsedReaches G (fun T q => 0 < N₁ T q) s R →
        0 < G.ruleMass Nstar R := fun R =>
      ruleMass_pos_of_usedReaches hflow fun T q _ hT hq => hused T q hT hq
    obtain ⟨T, hT, hTR⟩ := hanc R₁ (hmass₁ R₁ p₁ h₁)
    have hTs : T = s := by
      by_contra h
      rw [Pi.single_eq_of_ne h] at hT
      exact lt_irrefl _ hT
    subst hTs
    exact hneg (hused R₁ p₁ (hreach R₁ hTR) h₁)
  set term : ℝ → ℝ → ℝ := fun u v => u * Real.log (u / v) with hterm
  set c : ∀ R, G.Production R → ℝ := fun R p =>
    term (N₁ R p) (G.ruleMass N₁ R * P R p) - term (Nstar R p) (G.ruleMass Nstar R * P R p)
    with hc
  set b := N₁ R₀ p₀ with hbdef
  set K := b * Real.log (2 * b / (G.ruleMass Nstar R₀ * P R₀ p₀)) +
    ∑ R, ∑ p : G.Production R, |c R p| with hK
  set t := min (1 / 2 : ℝ) (Real.exp (-(K + 1) / b)) with htdef
  have ht : 0 < t := lt_min (by norm_num) (Real.exp_pos _)
  have ht2 : t ≤ 1 / 2 := min_le_left _ _
  have hlogt : b * Real.log t ≤ -(K + 1) := by
    have h := Real.log_le_log ht (min_le_right (1 / 2 : ℝ) (Real.exp (-(K + 1) / b)))
    rw [Real.log_exp] at h
    have := mul_le_mul_of_nonneg_left h hb.le
    rwa [mul_div_cancel₀ _ hb.ne'] at this
  -- the moved point is a face flow
  set Nt := (1 - t) • Nstar + t • N₁ with hNt
  have hNtmem : Nt ∈ G.faceFlows s a abar N₁ :=
    convex_faceFlows s a abar N₁ hmem hN₁ (by linarith) ht.le (by ring)
  have hmass : ∀ R, G.ruleMass Nt R = (1 - t) * G.ruleMass Nstar R + t * G.ruleMass N₁ R :=
    fun R => by
      simp only [hNt, ruleMass_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
  have hmnn : ∀ R, 0 ≤ G.ruleMass Nstar R := fun R => by
    rw [ruleMass_apply]; exact Finset.sum_nonneg fun q _ => hflow.count_nonneg R q
  -- the termwise bounds
  set d : ∀ R, G.Production R → ℝ := fun R p =>
    term (Nt R p) (G.ruleMass Nt R * P R p) - term (Nstar R p) (G.ruleMass Nstar R * P R p)
    with hd
  have hdle : ∀ R (p : G.Production R), d R p ≤ t * |c R p| := by
    intro R p
    rcases (hflow₁.count_nonneg R p).lt_or_eq with hp | hp
    · have h := mul_log_div_add_le (hflow.count_nonneg R p) hp.le
        (mul_nonneg (hmnn R) (hP R p).le) (mul_pos (hmass₁ R p hp) (hP R p)).le
        (fun h => by
          rcases mul_eq_zero.1 h with h | h
          · rw [ruleMass_apply] at h
            exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hflow.count_nonneg R q).1 h p
              (Finset.mem_univ p)
          · exact absurd h (hP R p).ne')
        (fun h => absurd h (mul_pos (hmass₁ R p hp) (hP R p)).ne')
        (by linarith : (0 : ℝ) ≤ 1 - t) ht.le (by ring)
      have e : G.ruleMass Nt R * P R p =
          (1 - t) * (G.ruleMass Nstar R * P R p) + t * (G.ruleMass N₁ R * P R p) := by
        rw [hmass R]; ring
      have e' : Nt R p = (1 - t) * Nstar R p + t * N₁ R p := rfl
      simp only [hd, hterm, e, e']
      have := le_abs_self (c R p)
      simp only [hc, hterm] at this
      nlinarith
    · have hs : Nstar R p = 0 := hmem.2.2 R p hp.symm
      have e' : Nt R p = 0 := by
        change (1 - t) * Nstar R p + t * N₁ R p = 0
        rw [hs, ← hp]
        ring
      simp only [hd, hterm, e', hs, zero_mul, sub_zero]
      exact mul_nonneg ht.le (abs_nonneg _)
  have hdbad : d R₀ p₀ ≤ t * (b * Real.log t +
      b * Real.log (2 * b / (G.ruleMass Nstar R₀ * P R₀ p₀))) := by
    have e' : Nt R₀ p₀ = t * b := by
      change (1 - t) * Nstar R₀ p₀ + t * N₁ R₀ p₀ = t * b
      rw [hz, hbdef]
      ring
    have h := mul_log_div_le_of_zero hA (hmass₁ R₀ p₀ hb).le (hP R₀ p₀) hb ht ht2
      (B := G.ruleMass N₁ R₀)
    simp only [hd, hterm, e', hmass R₀, hz, zero_mul, sub_zero]
    exact h
  -- summing
  have hsum : G.countDivergence P Nt - G.countDivergence P Nstar ≤ t * (b * Real.log t + K) := by
    have e : G.countDivergence P Nt - G.countDivergence P Nstar =
        ∑ x : (R : V) × G.Production R, d x.1 x.2 := by
      rw [countDivergence_eq, countDivergence_eq, ← Finset.sum_sub_distrib, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun R _ => by rw [← Finset.sum_sub_distrib]
    have hsplit := Finset.add_sum_erase Finset.univ (fun x : (R : V) × G.Production R => d x.1 x.2)
      (Finset.mem_univ (⟨R₀, p₀⟩ : (R : V) × G.Production R))
    have hrest : ∑ x ∈ Finset.univ.erase (⟨R₀, p₀⟩ : (R : V) × G.Production R), d x.1 x.2 ≤
        t * ∑ R, ∑ p : G.Production R, |c R p| := by
      calc ∑ x ∈ Finset.univ.erase (⟨R₀, p₀⟩ : (R : V) × G.Production R), d x.1 x.2
          ≤ ∑ x ∈ Finset.univ.erase (⟨R₀, p₀⟩ : (R : V) × G.Production R), t * |c x.1 x.2| :=
            Finset.sum_le_sum fun x _ => hdle x.1 x.2
        _ ≤ ∑ x : (R : V) × G.Production R, t * |c x.1 x.2| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun x _ _ => mul_nonneg ht.le (abs_nonneg _)
        _ = t * ∑ R, ∑ p : G.Production R, |c R p| := by
            rw [← Finset.mul_sum, Fintype.sum_sigma]
    rw [e, ← hsplit, hK]
    nlinarith
  have hminNt : G.countDivergence P Nstar ≤ G.countDivergence P Nt := hmin hNtmem
  have : t * (b * Real.log t + K) < 0 := mul_neg_of_pos_of_neg ht (by linarith)
  linarith

/-! ### The closest face flow is unique -/

/-- **The closest face flow is unique.** For rows `P` strictly positive on every production and a
face flow `N₁` of itself from the start `s`, anchored at `𝟙_s`, a minimiser of the count function
`𝒦_P` over the face flows of `N₁` is the only face flow where `𝒦_P` takes its value. -/
theorem eq_of_isMinOn_faceFlows {P : G.ProdFun} (hP : G.IsPositiveLaw P) {s : V} {k : ℕ}
    {a : Fin k → G.ProdFun} {abar : Fin k → ℝ} {N₁ Nstar N : G.ProdFun}
    (hN₁ : N₁ ∈ G.faceFlows s a abar N₁) (hanc : G.IsAnchored N₁ (Pi.single s 1))
    (hmem : Nstar ∈ G.faceFlows s a abar N₁)
    (hmin : IsMinOn (G.countDivergence P) (G.faceFlows s a abar N₁) Nstar)
    (hN : N ∈ G.faceFlows s a abar N₁)
    (heq : G.countDivergence P N = G.countDivergence P Nstar) : N = Nstar := by
  have hminN : IsMinOn (G.countDivergence P) (G.faceFlows s a abar N₁) N := fun M hM => by
    change G.countDivergence P N ≤ G.countDivergence P M
    rw [heq]
    exact hmin hM
  have posS := pos_of_isMinOn_faceFlows hP hN₁ hanc hmem hmin
  have posN := pos_of_isMinOn_faceFlows hP hN₁ hanc hN hminN
  have hmpos : ∀ K : G.ProdFun, G.ConservesFlow K (Pi.single s 1) → ∀ R (p : G.Production R),
      0 < K R p → 0 < G.ruleMass K R := fun K hK R p hp => by
    rw [ruleMass_apply]
    exact lt_of_lt_of_le hp (Finset.single_le_sum (fun q _ => hK.count_nonneg R q)
      (Finset.mem_univ p))
  have hrow : ∀ R (p : G.Production R), N R p / G.ruleMass N R = Nstar R p / G.ruleMass Nstar R
      := by
    by_contra hall
    push Not at hall
    obtain ⟨R₀, p₀, hne⟩ := hall
    have h₁ : 0 < N₁ R₀ p₀ := by
      rcases (hN₁.1.count_nonneg R₀ p₀).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [hN.2.2 R₀ p₀ h.symm, hmem.2.2 R₀ p₀ h.symm, zero_div, zero_div])
          hne
    set Mid := (1 / 2 : ℝ) • N + (1 / 2 : ℝ) • Nstar with hMid
    have hMidmem : Mid ∈ G.faceFlows s a abar N₁ :=
      convex_faceFlows s a abar N₁ hN hmem (by norm_num) (by norm_num) (by norm_num)
    have hmass : ∀ R, G.ruleMass Mid R =
        1 / 2 * G.ruleMass N R + 1 / 2 * G.ruleMass Nstar R := fun R => by
      simp only [hMid, ruleMass_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
    have hmnn : ∀ K : G.ProdFun, G.ConservesFlow K (Pi.single s 1) → ∀ R,
        0 ≤ G.ruleMass K R := fun K hK R => by
      rw [ruleMass_apply]; exact Finset.sum_nonneg fun q _ => hK.count_nonneg R q
    have hzero : ∀ K : G.ProdFun, G.ConservesFlow K (Pi.single s 1) → ∀ R (p : G.Production R),
        G.ruleMass K R * P R p = 0 → K R p = 0 := fun K hK R p h => by
      rcases mul_eq_zero.1 h with h | h
      · rw [ruleMass_apply] at h
        exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hK.count_nonneg R q).1 h p
          (Finset.mem_univ p)
      · exact absurd h (hP R p).ne'
    have hterm : ∀ R (p : G.Production R),
        Mid R p * Real.log (Mid R p / (G.ruleMass Mid R * P R p)) ≤
          1 / 2 * (N R p * Real.log (N R p / (G.ruleMass N R * P R p))) +
            1 / 2 * (Nstar R p * Real.log (Nstar R p / (G.ruleMass Nstar R * P R p))) :=
      fun R p => by
        have h := mul_log_div_add_le (hN.1.count_nonneg R p) (hmem.1.count_nonneg R p)
          (mul_nonneg (hmnn N hN.1 R) (hP R p).le) (mul_nonneg (hmnn Nstar hmem.1 R) (hP R p).le)
          (hzero N hN.1 R p) (hzero Nstar hmem.1 R p) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        rw [show (1 / 2 : ℝ) * (G.ruleMass N R * P R p) + 1 / 2 * (G.ruleMass Nstar R * P R p) =
          (1 / 2 * G.ruleMass N R + 1 / 2 * G.ruleMass Nstar R) * P R p by ring] at h
        rw [hmass R]
        exact h
    have hstrict :
        Mid R₀ p₀ * Real.log (Mid R₀ p₀ / (G.ruleMass Mid R₀ * P R₀ p₀)) <
          1 / 2 * (N R₀ p₀ * Real.log (N R₀ p₀ / (G.ruleMass N R₀ * P R₀ p₀))) +
            1 / 2 * (Nstar R₀ p₀ *
              Real.log (Nstar R₀ p₀ / (G.ruleMass Nstar R₀ * P R₀ p₀))) := by
      have hv₁ := mul_pos (hmpos N hN.1 R₀ p₀ (posN R₀ p₀ h₁)) (hP R₀ p₀)
      have hv₂ := mul_pos (hmpos Nstar hmem.1 R₀ p₀ (posS R₀ p₀ h₁)) (hP R₀ p₀)
      have hne' : N R₀ p₀ / (G.ruleMass N R₀ * P R₀ p₀) ≠
          Nstar R₀ p₀ / (G.ruleMass Nstar R₀ * P R₀ p₀) := by
        rw [← div_div, ← div_div]
        exact fun h => hne ((div_left_inj' (hP R₀ p₀).ne').1 h)
      have h := mul_log_div_add_lt (hN.1.count_nonneg R₀ p₀) (hmem.1.count_nonneg R₀ p₀) hv₁ hv₂
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) hne'
      rw [show (1 / 2 : ℝ) * (G.ruleMass N R₀ * P R₀ p₀) +
          1 / 2 * (G.ruleMass Nstar R₀ * P R₀ p₀) =
          (1 / 2 * G.ruleMass N R₀ + 1 / 2 * G.ruleMass Nstar R₀) * P R₀ p₀ by ring] at h
      rw [hmass R₀]
      exact h
    have hlt : G.countDivergence P Mid <
        1 / 2 * G.countDivergence P N + 1 / 2 * G.countDivergence P Nstar := by
      simp only [countDivergence_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_lt_sum (fun R _ => Finset.sum_le_sum fun p _ => hterm R p)
        ⟨R₀, Finset.mem_univ _, Finset.sum_lt_sum (fun p _ => hterm R₀ p)
          ⟨p₀, Finset.mem_univ _, hstrict⟩⟩
    have hle : G.countDivergence P Nstar ≤ G.countDivergence P Mid := hmin hMidmem
    rw [heq] at hlt
    linarith
  have hancN : G.IsAnchored N (Pi.single s 1) := by
    intro R hR
    obtain ⟨p, -, hp⟩ : ∃ p ∈ Finset.univ, N R p ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [← ruleMass_apply]; exact hR.ne')
    have hp₁ : 0 < N₁ R p :=
      (hN₁.1.count_nonneg R p).lt_of_ne fun h => hp (hN.2.2 R p h.symm)
    obtain ⟨T, hT, hTR⟩ := hanc R (hmpos N₁ hN₁.1 R p hp₁)
    exact ⟨T, hT, hTR.mono fun T q hq => posN T q hq⟩
  exact eq_of_isAnchored_of_countRows_eq hN.1 hmem.1 hancN hrow

/-! ### The closest law when the peel ends on a face -/

/-- **The face of a peel carries an admissible grammar.** At an admissible grammar with start `s`
and charge `γ`, for the family `M` that a peel for count conditions with coefficients `a` leaves: if
a vector positive exactly at the kept productions `M` of the rules the start reaches along `M`
conserves flow from `s`, then the start derives within `M` (the peel family does not refuse it), and
the restriction along `M` at `s` is admissible at the restricted charge. -/
theorem isAdmissibleGrammar_precondition_peelMask (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (k : ℕ) (a : Fin k → G.ProdFun)
    (c : ℕ → (Fin k → ℝ) × (V → ℝ)) (n : ℕ)
    (hflow : ∃ N : G.ProdFun,
      (∀ R (p : G.Production R),
        CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c n T) s R ∧
          p ∈ G.peelMask a c n R → 0 < N R p) ∧
      (∀ R (p : G.Production R),
        ¬ (CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c n T) s R ∧
          p ∈ G.peelMask a c n R) → N R p = 0) ∧
      G.ConservesFlow N (Pi.single s 1)) :
    ∃ hs : G.IsMaskProductive (G.peelMask a c n) s,
      (G.restrictToKept (G.peelMask a c n) s hs).IsAdmissibleGrammar
        (G.keptStart (G.peelMask a c n) s hs) (G.keptProdFun (G.peelMask a c n) s hs γ) := by
  obtain ⟨N₁, hpos₁, hzero₁, hflow₁⟩ := hflow
  set M := G.peelMask a c n with hM
  have hanc₁ : G.IsAnchored N₁ (Pi.single s 1) := isAnchored_of_face hpos₁ hzero₁
  have hface : ∀ R (p : G.Production R),
      CountFlow.UsedReaches G (fun T q => q ∈ M T) s R ∧ p ∈ M R ↔ 0 < N₁ R p :=
    fun R p => ⟨hpos₁ R p, fun h => by
      by_contra h'
      rw [hzero₁ R p h'] at h
      exact lt_irrefl _ h⟩
  have hmass_s : 0 < G.ruleMass N₁ s :=
    ruleMass_pos_of_usedReaches (used := fun T q => q ∈ M T) hflow₁
      (fun R p hR _ hp => hpos₁ R p ⟨hR, hp⟩) .refl
  have hprod : G.IsMaskProductive M s :=
    G.isMaskProductive_of_summable hflow₁.count_nonneg
      (fun R p S hp hm => ruleMass_pos_of_conservesFlow hflow₁ hp hm)
      (summable_countMatrix_pow_of_anchored hflow₁ hanc₁ false)
      (fun R p hp => ((hface R p).2 hp).2) hmass_s
  have hgen : ∀ R, G.IsMaskProductive M R → G.IsMaskProductive M R := by
    intro R h
    induction h with
    | step p hp _ ih => exact .step p hp ih
  have hs : G.IsMaskProductive M s := hgen s hprod
  -- the restriction is preconditioned at its start and productive (A57's lemma)
  obtain ⟨hpre', hprod'⟩ := restrictToKept_isPreconditioned_productive G M hs
  exact ⟨hs, hpre', hprod', fun R _ p => hadm.charge_pos R.1 p.1⟩

/-- **The rows of a closest face flow price the closest law.** Let `s` be a rule and
`(a_i, a_{i,0})` (`i < k`) count conditions. Let `P` be positive, proper and subcritical rows, `N₁`
a face flow of itself anchored at `𝟙_s`, `N*` a minimiser of the count divergence `𝒦_P` over the
face flows of `N₁`, and `Q` proper subcritical rows whose law from `s` has expected uses `N*`. Then
for every probability law `μ` on `Der(s)` that meets the conditions and whose expected uses vanish
wherever `N₁` does, the divergence of the law of `Q` from the law of `P` is at most that of `μ`,
with equality of the two only when `μ` is the law of `Q`. -/
theorem discreteRelEntropy_le_of_isMinOn_faceFlows {P Q : G.ProdFun} {hP : G.IsProperLaw P}
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V} {k : ℕ}
    {a : Fin k → G.ProdFun} {abar : Fin k → ℝ} {N₁ Nstar : G.ProdFun}
    (hN₁ : N₁ ∈ G.faceFlows s a abar N₁) (hanc : G.IsAnchored N₁ (Pi.single s 1))
    (hmem : Nstar ∈ G.faceFlows s a abar N₁)
    (hmin : IsMinOn (G.countDivergence P) (G.faceFlows s a abar N₁) Nstar)
    {hQ : G.IsProperLaw Q} (hQsub : G.IsSubcriticalLaw Q)
    (hE : G.expectedCountsUnder (G.derivationMeasure Q hQ s) = Nstar)
    (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ]
    (hmeet : G.UsesMeetCountConditions a abar μ)
    (hface : ∀ R (p : G.Production R), N₁ R p = 0 → G.expectedCountsUnder μ R p = 0) :
    InformationTheory.discreteRelEntropy (G.derivationMeasure Q hQ s)
        (G.derivationMeasure P hP s) ≤
      InformationTheory.discreteRelEntropy μ (G.derivationMeasure P hP s) ∧
    (InformationTheory.discreteRelEntropy μ (G.derivationMeasure P hP s) =
        InformationTheory.discreteRelEntropy (G.derivationMeasure Q hQ s)
          (G.derivationMeasure P hP s) →
      μ = G.derivationMeasure Q hQ s) := by
  have hKLlaw : InformationTheory.discreteRelEntropy (G.derivationMeasure Q hQ s)
      (G.derivationMeasure P hP s) = ENNReal.ofReal (G.countDivergence P Nstar) := by
    rw [discreteRelEntropy_derivationMeasure_eq_countDivergence hQ hQsub hP hPpos hPsub s,
      ← expectedCountsUnder_derivationMeasure hQ hQsub s, hE]
  have hDnn : 0 ≤ G.countDivergence P Nstar := by
    rw [← hE, expectedCountsUnder_derivationMeasure hQ hQsub s,
      countDivergence_lawUses_eq hQ P (treeLawVisitation_nonneg hQ.1 s)]
    exact Finset.sum_nonneg fun R _ => mul_nonneg (treeLawVisitation_nonneg hQ.1 s R)
      (DivergenceRigidity.rowKL_nonneg hQ hP hPpos R)
  obtain ⟨hflowμ, -⟩ := conservesFlow_isAnchored_of_usesMeetCountConditions μ hmeet
  set Nμ := G.expectedCountsUnder μ with hNμ
  have hNμmem : Nμ ∈ G.faceFlows s a abar N₁ := ⟨hflowμ, hmeet.2, hface⟩
  have hlow := ofReal_countDivergence_le_discreteRelEntropy μ hmeet.1 hP hPpos hPsub
  have hminμ : G.countDivergence P Nstar ≤ G.countDivergence P Nμ := hmin hNμmem
  refine ⟨?_, fun heq => ?_⟩
  · rw [hKLlaw]
    exact (ENNReal.ofReal_le_ofReal hminμ).trans hlow
  · rw [hKLlaw] at heq
    have h1 : G.countDivergence P Nμ ≤ G.countDivergence P Nstar :=
      (ENNReal.ofReal_le_ofReal_iff hDnn).1 (hlow.trans heq.le)
    have hNeq : Nμ = Nstar := eq_of_isMinOn_faceFlows hPpos hN₁ hanc hmem hmin hNμmem
      (le_antisymm h1 hminμ)
    refine eq_derivationMeasure_of_discreteRelEntropy_eq μ hmeet.1 hP hPpos hPsub hQ hQsub
      (fun R p => ?_) (by rw [heq, ← hNμ, hNeq])
    have hv : (fun R p => G.treeLawVisitation Q s R * Q R p) = Nstar :=
      (expectedCountsUnder_derivationMeasure hQ hQsub s).symm.trans hE
    rw [← hNμ, hNeq, ← hv]
    simp only [ruleMass_apply, ← Finset.mul_sum, hQ.2 R, mul_one]

/-- **The closest law on the face of a peel.** At an admissible grammar with start `s` and charge
`γ`, on either arm, a base law priced at a positive charge `γb` and a share vector `mb` on either
arm, and count conditions `(a, a_{·,0})`: let rounds `0, …, n − 1` of the peel be valid and let a
vector positive exactly at the kept productions `M` of the rules `s` reaches along `M` conserve
flow from `s` and meet the conditions. Then there is a closed share vector `m̄` with support `M`
at the reached rules and positive at the others, which prices by its mask (its support as a kept
set), whose
re-priced law is a probability law meeting the conditions, and whose divergence from the base law
is at most that of every probability law on `Der(s)` meeting the conditions, with equality only at
that law. -/
theorem exists_closest_of_peelMask (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (c : ℕ → (Fin k → ℝ) × (V → ℝ)) (n : ℕ)
    (hround : ∀ j < n, G.IsPeelRound a abar s (G.peelMask a c j) (c j).1 (c j).2)
    (hflow : ∃ N : G.ProdFun,
      (∀ R (p : G.Production R),
        CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c n T) s R ∧
          p ∈ G.peelMask a c n R → 0 < N R p) ∧
      (∀ R (p : G.Production R),
        ¬ (CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c n T) s R ∧
          p ∈ G.peelMask a c n R) → N R p = 0) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N) :
    ∃ (mbar : G.ProdFun) (hmbar : G.IsClosedShare mbar),
      (∀ R, CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c n T) s R →
        G.supportMask mbar R = G.peelMask a c n R) ∧
      (∀ R, ¬ CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c n T) s R →
        ∀ p : G.Production R, 0 < mbar R p) ∧
      (((G.cutIf cut).maskSub
          ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive ∧
        ((G.cutIf cut).maskSub
            ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).IsNonnegFixedPoint
          ((G.cutIf cut).maskCharge γ
            ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask))
          ((G.cutIf cut).maskSubShares
            ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)
            ((G.cutIf cut).faceShares mbar hmbar.2.isKeptSet_supportMask))
          ((G.cutIf cut).repricedChargedLfp γ mbar) ∧
        G.IsProperLaw ((G.cutIf cut).repricedOutput γ mbar) ∧
        (∀ R (p : G.Production R), 0 < mbar R p →
          0 < (G.cutIf cut).repricedOutput γ mbar R p) ∧
        G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ mbar)) ∧
      IsProbabilityMeasure
        (cond cut (G.cutRepricedMeasure γ mbar s) (G.repricedMeasure γ mbar s)) ∧
      G.UsesMeetCountConditions a abar
        (cond cut (G.cutRepricedMeasure γ mbar s) (G.repricedMeasure γ mbar s)) ∧
      ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
        G.UsesMeetCountConditions a abar μ →
        InformationTheory.discreteRelEntropy
            (cond cut (G.cutRepricedMeasure γ mbar s) (G.repricedMeasure γ mbar s))
            (G.shareLaw cutb γb mb s) ≤
          InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) ∧
        (InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
            InformationTheory.discreteRelEntropy
              (cond cut (G.cutRepricedMeasure γ mbar s) (G.repricedMeasure γ mbar s))
              (G.shareLaw cutb γb mb s) →
          μ = cond cut (G.cutRepricedMeasure γ mbar s) (G.repricedMeasure γ mbar s)) := by
  obtain ⟨N₁, hpos₁, hzero₁, hflow₁, hmeet₁⟩ := hflow
  set M := G.peelMask a c n with hM
  have hanc₁ : G.IsAnchored N₁ (Pi.single s 1) := isAnchored_of_face hpos₁ hzero₁
  have hreach : ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ M T) s R →
      0 < G.ruleMass N₁ R := fun R =>
    ruleMass_pos_of_usedReaches hflow₁ fun T q hT _ hq => hpos₁ T q ⟨hT, hq⟩
  have hexpos : ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ M T) s R →
      ∃ p : G.Production R, 0 < N₁ R p := by
    intro R hR
    obtain ⟨p, -, hp⟩ : ∃ p ∈ Finset.univ, N₁ R p ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [← ruleMass_apply]; exact (hreach R hR).ne')
    exact ⟨p, (hflow₁.count_nonneg R p).lt_of_ne (Ne.symm hp)⟩
  -- the base law and the closest face flow
  obtain ⟨hP, hPpos, hPsub⟩ := drawnChart_safe (hadm.of_isPositiveCharge hγb) cutb hmb
  have hN₁mem : N₁ ∈ G.faceFlows s a abar N₁ := ⟨hflow₁, hmeet₁, fun _ _ h => h⟩
  obtain ⟨Nstar, hmem, hmin⟩ := exists_isMinOn_faceFlows hadm cutb hγb hmb a abar hN₁mem
  have hposS := pos_of_isMinOn_faceFlows hPpos hN₁mem hanc₁ hmem hmin
  have hancS : G.IsAnchored Nstar (Pi.single s 1) :=
    isAnchored_of_face (fun R p h => hposS R p (hpos₁ R p h))
      (fun R p h => hmem.2.2 R p (hzero₁ R p h))
  -- the closed share vector
  set mbar : G.ProdFun := (G.cutIf cut).countSystemShares γ G.equalShares Nstar
    with hmbar
  obtain ⟨-, hgated, -, -⟩ :=
    countSystemShares_of_anchored hadm cut isShareVector_equalShares hmem.1 hancS
  have hμprob :=
    isProbabilityMeasure_shareLaw_countSystemShares hadm cut isShareVector_equalShares hmem.1 hancS
  have hμfin : ∀ R (p : G.Production R), ∫⁻ τ, DerivationLaw.derivProductionCount G p τ
      ∂G.shareLaw cut γ ((G.cutIf cut).countSystemShares γ G.equalShares Nstar) s ≠ ⊤ :=
    fun R p => by
      rw [lintegral_derivProductionCount_shareLaw_countSystemShares hadm cut
        isShareVector_equalShares hmem.1 hancS R p]
      exact ENNReal.ofReal_ne_top
  have hμE :=
    expectedCountsUnder_shareLaw_countSystemShares hadm cut isShareVector_equalShares hmem.1 hancS
  obtain ⟨hQ, -, hQsub, -⟩ := drawnChart_gated_safe hadm cut hgated
  have hlaw : cond cut (G.cutRepricedMeasure γ mbar s) (G.repricedMeasure γ mbar s) =
      G.shareLaw cut γ mbar s := by
    rw [show G.shareLaw cut γ mbar s = G.rowsMeasure (G.drawnChart cut γ mbar) s from rfl,
      (Corpus.drawnChart_eq_repricedOutput G s γ hadm cut hgated).1]
    cases cut <;> rfl
  have hclosed : G.IsClosedShare mbar := ⟨hgated.nonneg, hgated.share⟩
  have hsupp : ∀ R (p : G.Production R), 0 < mbar R p ↔ (0 < G.ruleMass Nstar R → 0 < Nstar R p)
      := by
    intro R p
    rw [show mbar R p = (G.cutIf cut).shareAtCounts γ G.equalShares
        ((G.cutIf cut).countSystemSolution γ Nstar) Nstar R p from
      congrFun (congrFun ((G.cutIf cut).countSystemShares_eq γ G.equalShares Nstar) R) p]
    exact shareAtCounts_pos_iff (G.cutIf cut) (m0 := G.equalShares) hadm.charge_pos
      (isShareVector_equalShares (G := G))
      (countSystemSolution_nonneg (G.cutIf cut) hmem.1.count_nonneg
        fun R p => (hadm.charge_pos R p).le)
      hmem.1.count_nonneg R p
  have hmassS : ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ M T) s R →
      0 < G.ruleMass Nstar R := by
    intro R hR
    obtain ⟨p, hp⟩ := hexpos R hR
    rw [ruleMass_apply]
    exact lt_of_lt_of_le (hposS R p hp) (Finset.single_le_sum
      (fun q _ => hmem.1.count_nonneg R q) (Finset.mem_univ p))
  refine ⟨mbar, hclosed, fun R hR => ?_, fun R hR p => ?_,
    cutIf_repricedOutput_pricing G cut hadm.charge_pos hclosed
      hgated.productive, by rw [hlaw]; exact hμprob,
    by rw [hlaw]; exact ⟨hμfin, by rw [hμE]; exact hmem.2.1⟩, fun μ hμ hmeetμ => ?_⟩
  · ext p
    rw [mem_supportMask, hsupp R p]
    constructor
    · intro h
      have h' := h (hmassS R hR)
      by_contra hp
      have := hmem.2.2 R p (hzero₁ R p fun hf => hp hf.2)
      rw [this] at h'
      exact lt_irrefl _ h'
    · intro hp _
      exact hposS R p (hpos₁ R p ⟨hR, hp⟩)
  · have hm0 : ¬ 0 < G.ruleMass Nstar R := by
      rw [ruleMass_apply, Finset.sum_eq_zero fun q _ =>
        hmem.2.2 R q (hzero₁ R q fun hf => hR hf.1)]
      exact lt_irrefl _
    have h2 : mbar R p = G.equalShares R p :=
      (congrFun (congrFun ((G.cutIf cut).countSystemShares_eq γ G.equalShares Nstar) R)
        p).trans ((G.cutIf cut).shareAtCounts_of_not_pos γ G.equalShares
          ((G.cutIf cut).countSystemSolution γ Nstar) Nstar hm0 p)
    rw [h2]
    exact isShareVector_equalShares.1 R p
  -- the comparison with every law meeting the conditions
  rw [hlaw, shareLaw_of_isProperLaw _ _ _ _ _ hP, shareLaw_of_isProperLaw _ _ _ _ _ hQ]
  rw [shareLaw_of_isProperLaw _ _ _ _ _ hQ] at hμE
  refine discreteRelEntropy_le_of_isMinOn_faceFlows hPpos hPsub hN₁mem hanc₁ hmem hmin hQsub hμE
    μ hmeetμ (fun R p h => ?_)
  obtain ⟨hflowμ, hancμ⟩ := conservesFlow_isAnchored_of_usesMeetCountConditions μ hmeetμ
  have hprev := eq_zero_of_not_mem_peelMask hflowμ hancμ hmeetμ.2 n hround
  have hnf : ¬ (CountFlow.UsedReaches G (fun T q => q ∈ M T) s R ∧ p ∈ M R) := fun hf => by
    have := hpos₁ R p hf
    rw [h] at this
    exact lt_irrefl _ this
  by_contra hne
  have hp : 0 < G.expectedCountsUnder μ R p := (hflowμ.count_nonneg R p).lt_of_ne (Ne.symm hne)
  refine hnf ⟨usedReaches_of_isAnchored hflowμ.count_nonneg hprev hancμ hp, ?_⟩
  by_contra hpM
  exact hne (hprev R p hpM)

end Skeleton

end PricedGrammars

end FaceClosest

section PeelWitness

open scoped BigOperators

namespace PricedGrammars

namespace PeelFaceWitness

open Skeleton

/-- **The witness grammar** `S → a | ⟨R⟩`, `R → b | b'` on `Fin 2` (`S = 0`, `R = 1`): at `S`
production `0` is `a` and production `1` is `⟨R⟩`; at `R` both productions are terminal. -/
abbrev peelPair : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ p.val = 1 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The count condition** of the witness grammar `peelPair`: the coefficient `1` at `S → ⟨R⟩` and
`0` elsewhere (with bound `0`, the condition is that `S → ⟨R⟩` is never used). -/
def peelCondition : Fin 1 → peelPair.ProdFun := fun _ R p => if R = 0 ∧ p.val = 1 then 1 else 0

/-- **The rounds** of the witness grammar `peelPair`: round `0` has multiplier `1` and potentials
`0`; every later round has multiplier `0` and potential `1` at `R`, `0` at `S`. -/
noncomputable def peelRounds : ℕ → (Fin 1 → ℝ) × (Fin 2 → ℝ) := fun j =>
  if j = 0 then (fun _ => 1, fun _ => 0) else (fun _ => 0, fun R => if R = 1 then 1 else 0)

/-- **The peeled face is not a kept set under the face's hypotheses.** On the witness grammar
`peelPair`, `S → a | ⟨R⟩`, `R → b | b'`, which is admissible at the unit charge, with the count
condition that `S → ⟨R⟩` is never used: rounds `0` and `1` of the peel are valid, a vector positive
exactly at the kept productions of the rules the start reaches along the family kept after two
rounds conserves flow from `S` and meets the condition, and yet that family is not a kept set: it
keeps no production at `R`.

Kept, though the proof does not read it: that the rule is reached, in the clause on the positive
entries of `N`. The witness lists what the clause it refutes assumes, in the words of that clause.
-/
theorem not_isKeptSet_peelMask_two :
    peelPair.IsAdmissibleGrammar 0 (fun _ _ => 1) ∧
      (∀ j < 2, peelPair.IsPeelRound peelCondition 0 0
        (peelPair.peelMask peelCondition peelRounds j) (peelRounds j).1 (peelRounds j).2) ∧
      (∃ N : peelPair.ProdFun,
        (∀ R (p : peelPair.Production R),
          CountFlow.UsedReaches peelPair
              (fun T q => q ∈ peelPair.peelMask peelCondition peelRounds 2 T) 0 R ∧
            p ∈ peelPair.peelMask peelCondition peelRounds 2 R → 0 < N R p) ∧
        (∀ R (p : peelPair.Production R),
          ¬ (CountFlow.UsedReaches peelPair
              (fun T q => q ∈ peelPair.peelMask peelCondition peelRounds 2 T) 0 R ∧
            p ∈ peelPair.peelMask peelCondition peelRounds 2 R) → N R p = 0) ∧
        peelPair.ConservesFlow N (Pi.single 0 1) ∧
        peelPair.MeetsCountConditions peelCondition 0 N) ∧
      ¬ peelPair.IsKeptSet (peelPair.peelMask peelCondition peelRounds 2) := by
  -- the family kept after one and after two rounds
  have hm1 : ∀ R (p : Fin 2), p ∈ peelPair.peelMask peelCondition peelRounds 1 R ↔
      ¬ (R = 0 ∧ p.val = 1) := by
    intro R p
    refine (mem_peelMask_succ peelPair peelCondition peelRounds 0 R p).trans ?_
    simp only [peelMask_zero, Finset.mem_univ, true_and, refusalReducedCost_apply, peelRounds,
      peelCondition, if_true, one_mul, Finset.univ_unique, Finset.sum_singleton, mul_zero,
      Finset.sum_const_zero, add_zero, sub_zero]
    split_ifs with h <;> simp [h]
  have hm2 : ∀ R (p : Fin 2), p ∈ peelPair.peelMask peelCondition peelRounds 2 R ↔
      R = 0 ∧ p.val = 0 := by
    intro R p
    refine (mem_peelMask_succ peelPair peelCondition peelRounds 1 R p).trans ?_
    rw [hm1]
    fin_cases R <;> fin_cases p <;>
      simp [refusalReducedCost_apply, peelRounds, peelCondition]
  -- along a family keeping only `a` at `S`, the start reaches only itself
  have hloc : ∀ A : ∀ R, Finset (peelPair.Production R),
      (∀ p ∈ A 0, p.val ≠ 1) → ∀ R, CountFlow.UsedReaches peelPair (fun T q => q ∈ A T) 0 R →
        R = 0 := by
    intro A hA R h
    induction h with
    | refl => rfl
    | step _ q hq hm ih =>
      subst ih
      simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hm
      exact absurd hm.1.2.1 (hA q hq)
  refine ⟨⟨fun R => ?_, fun R => ?_, fun _ _ _ => one_pos⟩, fun j hj => ?_,
    ⟨fun R p => if R = 0 ∧ p.val = 0 then 1 else 0, fun R p h => ?_, fun R p h => ?_,
      ⟨fun R p => ?_, fun R => ?_, fun R => ?_⟩, fun i => ?_⟩, fun h => ?_⟩
  · fin_cases R
    · exact .refl
    · exact .step (T := 0) .refl (⟨1, by decide⟩ : Fin 2) trivial (by simp)
  · exact IsProductive.step (G := peelPair) (R := R) (⟨0, by decide⟩ : Fin 2) fun S hS => by
      simp at hS
  · interval_cases j
    · refine ⟨fun _ => by simp [peelRounds], fun R _ p _ => ?_, ?_⟩
      · simp only [refusalReducedCost_apply, peelRounds, peelCondition, if_true]
        split_ifs <;> simp
      · simp [refusalValue_eq, peelRounds]
    · refine ⟨fun _ => by simp [peelRounds], fun R hR p hp => ?_, ?_⟩
      · have hR0 := hloc _ (fun p hp => by
          have := (hm1 0 p).1 hp
          simpa using this) R hR
        subst hR0
        have hp1 := (hm1 0 p).1 hp
        simp only [true_and] at hp1
        simp [refusalReducedCost_apply, peelRounds, peelCondition, hp1]
      · simp [refusalValue_eq, peelRounds]
  · obtain ⟨hR, hp⟩ := (hm2 R p).1 h.2
    simp [hR, hp]
  · by_contra hne
    have hRp : R = 0 ∧ p.val = 0 := by
      by_contra hc
      exact hne (if_neg hc)
    refine h ⟨?_, (hm2 R p).2 hRp⟩
    rw [hRp.1]
    exact .refl
  · split_ifs <;> norm_num
  · rw [Pi.single_apply]
    split_ifs <;> norm_num
  · fin_cases R <;> simp [ruleMass_apply, countInflow_apply, Fin.sum_univ_two]
  · simp [peelCondition, Fin.sum_univ_two]
  · obtain ⟨p, hp⟩ := h 1
    exact absurd ((hm2 1 p).1 hp).1 (by decide)

end PeelFaceWitness

end PricedGrammars

end PeelWitness
