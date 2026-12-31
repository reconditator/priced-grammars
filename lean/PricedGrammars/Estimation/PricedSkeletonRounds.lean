/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Estimation.ShareEM

/-!
# The plug-in estimate and the MAP round on the skeleton chosen by the cut flag

The estimates and the expectation-maximisation objects of a skeleton `G` come in two versions, one
on `G` itself and one on its cut skeleton. This module names, for a flag `cut : Bool`, the version
on the skeleton that is priced (`G.cutIf cut`), so that a statement about both is written once: the
plug-in estimate of a corpus and of the first `n` records of a random sequence of derivations; the
law at a closed share vector; the counts, the round, the iterates and the fit of the MAP rounds. It
also names the law of the records of a table seen through its finished derivations.

## Main definitions

* `Skeleton.sampleCorpus` — the unweighted corpus of the first `n` derivations of a sequence.
* `Skeleton.plugInAt` — the plug-in estimate of a corpus.
* `Skeleton.plugInAlong` — the plug-in estimate of the first `n` records, along one outcome.
* `Skeleton.finishedRecordLaw` — the law of a derivation from `s` given that it finishes.
* `Skeleton.repricedMeasureAt`, `Skeleton.emLikelihoodAt`, `Skeleton.IsFedAt`, `Skeleton.emCounts` —
  the law at a closed share vector, the observed fit, the fed set, the posterior expected counts.
* `Skeleton.mapCountsAt`, `Skeleton.mapRoundAt`, `Skeleton.mapIterateAt`, `Skeleton.augFitAt` — the
  augmented counts, the MAP round, its iterates and the augmented fit.

## Main results

* `Skeleton.mapIterateAt_succ` — the iterate `k + 1` is the MAP round of the iterate `k`. The module
  is otherwise definitions.

## Modeling decisions

* `cut = false` is the full skeleton and `cut = true` the cut skeleton; the choice is `cond cut`, or
  `if cut` for the fed set.
* The derivations, the corpora and the observation data are those of `G` on both arms.
* The augmented fit is `e^{LL^pr}`, not `LL^pr`: a row entry `0` with a positive exponent makes it
  `0`.
* `plugInAlong` takes the random sequence and the outcome separately, so that along a fixed outcome
  it is a sequence of share families.
* Nothing here forms or edits a probability row: the law of the records is a law of the data.

## Scope

* No property of these objects is proved here beyond the recursion of the iterates.
* Values where the objects have no meaning are those of the definitions they select: the zero
  measure where the re-priced rows are not a proper subcritical law, `0` for an infinite expected
  count, and the zero measure for the records of a table that finishes with probability `0`.

## Tags

plug-in estimate, MAP round, expectation-maximisation, cut skeleton
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

section Records

variable {G : Skeleton V} {s : V}

/-- The unweighted corpus of the first `n` derivations of a sequence (`Corpus.ofSeq` at unit
provenance weights). -/
def sampleCorpus (τ : ℕ → G.Derivation s) (n : ℕ) : G.Corpus s :=
  Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n

/-- The plug-in estimate of a corpus on the skeleton chosen by the cut flag:
`Corpus.plugInEstimate`, or `Corpus.cutPlugInEstimate` on the cut arm. -/
noncomputable def plugInAt (cut : Bool) (c : G.Corpus s) (γ m0 : G.ProdFun) : G.ProdFun :=
  cond cut (c.cutPlugInEstimate γ m0) (c.plugInEstimate γ m0)

end Records

/-- **The plug-in estimate along the records**: at the outcome `ω` of a random sequence `τ` of
derivations, the plug-in estimate (`plugInAt`) of the unweighted corpus of its first `n`
derivations `τ_0(ω), …, τ_{n−1}(ω)`, as a sequence in `n`. -/
noncomputable def plugInAlong {Ω : Type*} (cut : Bool) (G : Skeleton V) (γ m0 : G.ProdFun) {s : V}
    (τ : ℕ → Ω → G.Derivation s) (ω : Ω) (n : ℕ) : G.ProdFun :=
  plugInAt cut (sampleCorpus (fun i => τ i ω) n) γ m0

/-- The law of the records of `Q` seen through its finished derivations: the mass `Q(τ)/q_s` at
every finite derivation `τ` from `s`, with `q_s` the probability that a derivation from `s` finishes
(`extinctionVector`). JUNK VALUE: the zero measure when `q_s = 0`. See also
`Skeleton.conditionedDerivPMF`, the probability mass function with these masses at a proper law with
`q_s > 0`. -/
noncomputable def finishedRecordLaw (G : Skeleton V) (Q : G.ProdFun) (s : V) :
    Measure (G.Derivation s) :=
  Measure.sum fun τ : G.Derivation s =>
    ENNReal.ofReal (τ.prob Q / G.extinctionVector Q s) • Measure.dirac τ

/-- The law at a closed share vector on the skeleton chosen by the cut flag: the derivation law of
its re-priced grammar (`repricedMeasure`, or `cutRepricedMeasure` on the cut arm). JUNK VALUE: the
zero measure where the re-priced rows are not a proper subcritical law. -/
noncomputable def repricedMeasureAt (cut : Bool) (G : Skeleton V) (γ m : G.ProdFun) (s : V) :
    Measure (G.Derivation s) :=
  cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s)

/-- The observed fit `Π_i P_m(O_i)^{ω_i}` on the skeleton chosen by the cut flag (`emLikelihood`, or
`cutEmLikelihood` on the cut arm). It inherits the junk value of the law at `m`
(`repricedMeasureAt`). -/
noncomputable def emLikelihoodAt (cut : Bool) (G : Skeleton V) (γ : G.ProdFun) {s : V}
    (d : G.ObservationData s) (m : G.ProdFun) : ℝ :=
  cond cut (G.cutEmLikelihood γ d m) (G.emLikelihood γ d m)

/-- The fed set on the skeleton chosen by the cut flag (`IsFed`, or `IsCutFed` on the cut arm): a
closed share vector with productive support that gives every observation positive mass. -/
def IsFedAt (cut : Bool) (G : Skeleton V) (γ : G.ProdFun) {s : V}
    (d : G.ObservationData s) (m : G.ProdFun) : Prop :=
  if cut then G.IsCutFed γ d m else G.IsFed γ d m

/-- The posterior expected counts `N_m` at `m`: the expected counts of the posterior mixture of the
law at `m`. JUNK VALUE: `0` where the expected count is infinite. -/
noncomputable def emCounts (cut : Bool) (G : Skeleton V) (γ : G.ProdFun) {s : V}
    (d : G.ObservationData s) (m : G.ProdFun) : G.ProdFun :=
  G.expectedCountsUnder (d.posteriorMix (repricedMeasureAt cut G γ m s))

/-- The augmented counts `N^pr_m = N_m + N^pr·t^0_s` at `m`: the posterior expected counts
(`emCounts`) plus the prior pseudo-counts of the base `m⁰` at strength `N^pr` (`priorCounts`). -/
noncomputable def mapCountsAt (cut : Bool) (G : Skeleton V) (γ m0 : G.ProdFun) (Npr : ℝ)
    {s : V} (d : G.ObservationData s) (m : G.ProdFun) : G.ProdFun :=
  emCounts cut G γ d m + G.priorCounts cut γ m0 s Npr

/-- **The MAP round** `m ↦ m⁺` on the skeleton chosen by the cut flag: the count-system shares of
the augmented counts at `m` (`mapCountsAt`), with `m⁰` kept on any rule without count mass. -/
noncomputable def mapRoundAt (cut : Bool) (G : Skeleton V) (γ m0 : G.ProdFun) (Npr : ℝ)
    {s : V} (d : G.ObservationData s) (m : G.ProdFun) : G.ProdFun :=
  (G.cutIf cut).countSystemShares γ m0 (mapCountsAt cut G γ m0 Npr d m)

/-- **The MAP rounds from `m`**: the sequence `m, m⁺, m⁺⁺, …` of the iterates of `mapRoundAt`. -/
noncomputable def mapIterateAt (cut : Bool) (G : Skeleton V) (γ m0 : G.ProdFun) (Npr : ℝ)
    {s : V} (d : G.ObservationData s) (m : G.ProdFun) (k : ℕ) : G.ProdFun :=
  (mapRoundAt cut G γ m0 Npr d)^[k] m

/-- **The augmented fit** `e^{LL^pr(m)}`,
`LL^pr(m) = LL(m) + Σ_R Σ_{p∈R} N^pr t^0_s(p)·ln P_m(p|R)`, read through its exponential: the
observed fit `emLikelihoodAt` times `Π_R Π_{p∈R} P_m(p|R)^{N^pr t^0_s(p)}`, with `P_m` the re-priced
output of the skeleton chosen by the cut flag and the exponents the prior pseudo-counts
`priorCounts`. A row entry `0` with a positive exponent makes it `0`. -/
noncomputable def augFitAt (cut : Bool) (G : Skeleton V) (γ m0 : G.ProdFun) (Npr : ℝ)
    {s : V} (d : G.ObservationData s) (m : G.ProdFun) : ℝ :=
  emLikelihoodAt cut G γ d m *
    ∏ R, ∏ p : G.Production R,
      (G.cutIf cut).repricedOutput γ m R p ^ G.priorCounts cut γ m0 s Npr R p

/-- The iterate `k + 1` of the MAP rounds is the MAP round of the iterate `k`. -/
theorem mapIterateAt_succ (cut : Bool) (G : Skeleton V) (γ m0 : G.ProdFun) (Npr : ℝ) {s : V}
    (d : G.ObservationData s) (m : G.ProdFun) (k : ℕ) :
    mapIterateAt cut G γ m0 Npr d m (k + 1) =
      mapRoundAt cut G γ m0 Npr d (mapIterateAt cut G γ m0 Npr d m k) :=
  Function.iterate_succ_apply' _ k m

end Skeleton

end PricedGrammars
