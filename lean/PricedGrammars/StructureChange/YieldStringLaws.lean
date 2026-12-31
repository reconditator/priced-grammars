/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.StructureChange.YieldImages
public import PricedGrammars.Sweep.StageDrawRepeats
import PricedGrammars.Estimation.GeneralizedEMRounds
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.Sweep.StageImageRepeats

/-!
# The string laws a pricing gives, and repeats read on words

Bodies `β` print a word `β.yield τ` for every derivation `τ`; a law `P` on derivations from `s` is
read on words through the parse sets `w ↦ P(β.stringObs s w)`. This module proves two readings at
the yield.

**The string laws of the pricing outputs.** At every positive charge, on either arm, the string
laws of the pricing outputs at share vectors are exactly the string laws of the proper, strictly
positive, subcritical laws on the grammar; the right side names no charge and no arm, so the set
is the same at every positive charge and on both arms. At the gated closed share vectors of the
priced skeleton (zeros allowed, the support productive) the string laws are exactly those of the
proper subcritical laws, zeros allowed.

**Repeats on words.** Draw derivations from `s` in a staged run. A draw that repeats an earlier
derivation repeats its word, so the expected fraction of the first `M` draws whose word repeats an
earlier word is at least the run's repeat fraction; where every word has at most `K` parses, a run
whose repeat fraction is at most `δ` repeats a word on an expected fraction at most `1 − (1 − δ)/K`
of its first `M` draws.

## Main results

* `Skeleton.BodyAssignment.stringLaws_shareLaw_eq` — for a productive grammar, a
  positive charge `γ` and either arm `cut`: the set of string laws of `G.shareLaw cut γ m s` over
  share vectors `m` equals the set of string laws of `G.derivationMeasure Q` over proper, strictly
  positive, subcritical `Q`.
* `Skeleton.BodyAssignment.stringLaws_shareLaw_eq_of_isGatedClosedShare` — for a positive
  charge `γ` and either arm `cut`: the set of string laws of
  `G.shareLaw cut γ m s` over gated closed share vectors `m` of `G.cutIf cut` equals the set of
  string laws of `G.derivationMeasure Q` over proper subcritical `Q`.
* `Skeleton.BodyAssignment.repeatFraction_le_one_sub_integral_distinctCountUpto_yield` — for every
  staged run of derivations from `s`, `rep(M) ≤ 1 − E[U^w(M)]/M`, `rep(M)` the repeat fraction of
  its first `M` draws and `U^w(M)` the number of distinct words among the first `M` draws.
* `Skeleton.BodyAssignment.one_sub_integral_distinctCountUpto_yield_le_of_parseCount_le` — if
  every word has at most `K` parses from `s`, `rep(M) ≤ δ` gives `1 − E[U^w(M)]/M ≤ 1 − (1 − δ)/K`.

## Modeling decisions

* **A law on words is read, never formed.** The string law of `P` is the function
  `w ↦ P(β.stringObs s w)` on `List T`, as the string statements of
  `PricedGrammars.StructureChange.YieldInformation` read it; no σ-algebra on words is used, and
  nothing is installed on words. Both readings take a law the pricing produced (or a law on
  derivations that is read) and look at it through the yield.
* **The arms.** `G.shareLaw cut γ m s` is the derivation law of the drawn rows
  `G.drawnChart cut γ m`, the chart of `G.cutIf cut`; on the cut arm the chart of the cut skeleton
  covers the same laws as the chart of `G` (`Skeleton.bijOn_chart_cutGraph`), which is why the
  right-hand sets do not depend on the arm.
* **The word repeat fraction** is `1 − E[U^w(M)]/M` under the run's law on derivations, with
  `U^w(M)` the distinct count of the words of the first `M` draws. It needs no countability of the
  token type `T`; it is the repeat fraction of the run of the image laws wherever that run is
  formed (`StageClock.integral_distinctCountUpto_map`).
* **The bound on parses** `β.parseCount s w ≤ K` counts every parse of `w`, so it implies the
  bound on the fibres of `β.yield` that the general ceiling reads, which counts only parses of
  positive mass under some stage law.

## Scope

* The equalities of sets compare string laws as functions on words; they say nothing about which
  share vector gives a given string law (the parse sets may identify several). The share-vector
  form needs a productive grammar and a positive charge; the face form needs a positive
  charge. An admissible grammar gives both (`IsAdmissibleGrammar.productive`,
  `IsAdmissibleGrammar.charge_pos`).
* The repeat statements are expected repeat fractions at a fixed number of draws; the ceiling needs
  a bound on parses, and a bound on the fibres cannot be dropped from the general ceiling
  (`ImageRepeatsWitness.not_ceiling_const`). No ramp, repeat measure or budget on words is defined
  here.

## Tags

string law, yield, parse count, repeat fraction, share vector, closed face
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory.Occupancy

namespace PricedGrammars.Skeleton.BodyAssignment

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {T : Type*}

/-- **The string laws a pricing gives at share vectors**: at every positive charge and on either
arm, the string laws of the pricing outputs at share vectors are exactly the string laws of the
proper, strictly positive, subcritical laws. Here `G` is productive. -/
theorem stringLaws_shareLaw_eq (hG : G.Productive) (cut : Bool) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (β : G.BodyAssignment T) (s : V) :
    {f : List T → ENNReal | ∃ m, G.IsShareVector m ∧
        f = fun w ↦ G.shareLaw cut γ m s (β.stringObs s w)} =
      {f | ∃ Q, ∃ hQ : G.IsProperLaw Q, G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q ∧
        f = fun w ↦ G.derivationMeasure Q hQ s (β.stringObs s w)} := by
  have hbij : Set.BijOn (G.drawnChart cut γ) {m | G.IsShareVector m}
      {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q} := by
    cases cut
    · exact (ChargedChartBijection.chart_bijection G hG γ hγ).1
    · exact bijOn_chart_cutGraph G hG hγ
  ext f
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hp, hpos, hsub⟩ := hbij.mapsTo hm
    refine ⟨G.drawnChart cut γ m, hp, hpos, hsub, ?_⟩
    rw [G.shareLaw_of_isProperLaw cut γ m s hp]
  · rintro ⟨Q, hQ, hpos, hsub, rfl⟩
    obtain ⟨m, hm, hmQ⟩ := hbij.surjOn ⟨hQ, hpos, hsub⟩
    refine ⟨m, hm, ?_⟩
    subst hmQ
    rw [G.shareLaw_of_isProperLaw cut γ m s hQ]

/-- **The string laws a pricing gives at gated closed share vectors**: at every positive charge
on a grammar, on either arm, the string laws of the pricing outputs at the gated closed
share vectors of the priced skeleton are exactly the string laws of the proper subcritical laws,
zeros allowed. -/
theorem stringLaws_shareLaw_eq_of_isGatedClosedShare (cut : Bool)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (β : G.BodyAssignment T) (s : V) :
    {f : List T → ENNReal | ∃ m, (G.cutIf cut).IsGatedClosedShare m ∧
        f = fun w ↦ G.shareLaw cut γ m s (β.stringObs s w)} =
      {f | ∃ Q, ∃ hQ : G.IsProperLaw Q, G.IsSubcriticalLaw Q ∧
        f = fun w ↦ G.derivationMeasure Q hQ s (β.stringObs s w)} := by
  have hdrawn : ∀ m, (G.cutIf cut).IsGatedClosedShare m →
      G.drawnChart cut γ m = (G.cutIf cut).repricedOutput γ m ∧
        G.IsProperLaw (G.drawnChart cut γ m) ∧ G.IsSubcriticalLaw (G.drawnChart cut γ m) := by
    intro m hm
    have heq : G.drawnChart cut γ m = (G.cutIf cut).repricedOutput γ m :=
      rfl
    obtain ⟨-, -, hp, -, hsub⟩ :=
      G.cutIf_repricedOutput_pricing cut hγ ⟨hm.nonneg, hm.share⟩ hm.productive
    exact ⟨heq, heq ▸ hp, heq ▸ hsub⟩
  ext f
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨-, hp, hsub⟩ := hdrawn m hm
    refine ⟨G.drawnChart cut γ m, hp, hsub, ?_⟩
    rw [G.shareLaw_of_isProperLaw cut γ m s hp]
  · rintro ⟨Q, hQ, hsub, rfl⟩
    have hγ' : (G.cutIf cut).IsPositiveCharge γ := hγ
    have hsub' : (G.cutIf cut).IsSubcriticalLaw Q := by
      cases cut
      · exact hsub
      · exact (isSubcriticalLaw_cutGraph_iff G hQ.1).2 hsub
    obtain ⟨hm, hrep⟩ := isGatedClosedShare_chartInv_and_repricedOutput_eq hγ' hQ hsub'
    set m : G.ProdFun := (G.cutIf cut).chartInv γ Q
    have hmQ : G.drawnChart cut γ m = Q := (hdrawn m hm).1.trans hrep
    refine ⟨m, hm, ?_⟩
    clear_value m
    subst hmQ
    rw [G.shareLaw_of_isProperLaw cut γ m s hQ]

omit [DecidableEq V] in
/-- **Words repeat at least as often as derivations**: in every staged run of derivations from
`s`, the expected fraction of the first `M` draws whose word repeats an earlier word is at least
the run's repeat fraction. -/
theorem repeatFraction_le_one_sub_integral_distinctCountUpto_yield (β : G.BodyAssignment T)
    (s : V) (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure (G.Derivation s)) (M : ℕ) :
    (StageClock.runDrawFamily N law M).repeatFraction ≤
      1 - (∫ ω, distinctCountUpto M (β.yield ∘ ω) ∂StageClock.sweepMeasure N law) / M :=
  StageClock.repeatFraction_le_one_sub_integral_distinctCountUpto_comp N law β.yield M

omit [DecidableEq V] in
/-- **At most `K` parses bound the word repeats**: if every word has at most `K` parses from `s`,
a staged run whose repeat fraction is at most `δ` repeats a word on an expected fraction at most
`1 − (1 − δ)/K` of its first `M` draws. -/
theorem one_sub_integral_distinctCountUpto_yield_le_of_parseCount_le (β : G.BodyAssignment T)
    (s : V) (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure (G.Derivation s)) (K : ℕ)
    (hK : ∀ w, β.parseCount s w ≤ K) (M : ℕ) {δ : ℝ}
    (hδ : (StageClock.runDrawFamily N law M).repeatFraction ≤ δ) :
    1 - (∫ ω, distinctCountUpto M (β.yield ∘ ω) ∂StageClock.sweepMeasure N law) / M ≤
      1 - (1 - δ) / K :=
  StageClock.one_sub_integral_distinctCountUpto_comp_le_of_boundedFibers N law β.yield K
    (fun w ↦ (Set.encard_le_encard Set.inter_subset_left).trans (hK w)) M hδ

end PricedGrammars.Skeleton.BodyAssignment
