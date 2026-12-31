/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ConditionalProbability
public import PricedGrammars.Estimation.ShareEstimators
import PricedGrammars.Classical.Probability.CondLintegral

/-!
# Partial observations and the expectation-maximisation step in shares

Data sometimes arrive as partial observations: for each item, only the set of complete derivations
from the start consistent with what was seen. This file names the objects of the
expectation-maximisation step read in shares, at a general charge `γ`, general base shares `m⁰`
and general provenance weights, on the full skeleton and on the cut skeleton.

* **Partial observations.** A partial observation is a nonempty set `O` of complete derivations
  from `s`. Observation data are finitely many partial observations `O_1, …, O_N` with
  provenance weights `ω_i > 0`, `Σ_i ω_i = 1`.
* **The law at a closed share vector.** The derivation law, from `s`, of the pricing output of
  the re-priced grammar of a closed share vector `m` (the from-zero solve of its support mask). On
  the cut arm the re-priced grammar is that of the cut skeleton, and its output rows are drawn on
  the full skeleton.
* **The fed set** `𝔽 := {m closed share vector with productive support : P_m(O_i) > 0 ∀ i}`.
* **The posterior mixture** `q := Σ_i ω_i·P(· | O_i)` of a law `P` on derivations: the law
  conditioned on each observation, mixed by the provenance weights.
* **Expected counts** `N_q(p) := 𝔼_q[cnt_τ(p)]` of a law `q` on derivations.
* **The maximisation step** `𝔪_{Γ̄_{N_q}}[N_q]`: the shares of the count vector `N_q` (the share map
  at counts at the solution of the count system of `N_q`), with that solution in the place
  of the solved charges.
* **The EM step in shares** `m⁺ := 𝔪_{Γ̄_{N_m}}[N_m]`, `N_m = N_{P^post_m}`, with `P^post_m` the
  posterior mixture of the law at `m`, its iterates, and the observed likelihood
  `Π_i P_m(O_i)^{ω_i}`.
* **The local variant.** The share map at counts `N_q` read at the expected pooled subtree
  charge `𝔼_q[Γ^Σ(S)]/N_q(S)` instead of the count-system solution; only its maximisation step
  is named.
* **Singleton observations.** The observation data of a corpus: each derivation observed exactly,
  with its provenance weight normalised by the total weight.

## Main definitions

* `Skeleton.PartialObservation`, `Skeleton.PartialObservation.singleton` — a nonempty
  set of complete derivations, and the observation of one derivation.
* `Skeleton.ObservationData`, `ObservationData.ofCorpus` — weighted observation data, and
  the data of a corpus.
* `Skeleton.rowsMeasure` — the derivation law of rows, with the zero measure off proper
  rows.
* `Skeleton.repricedMeasure`, `Skeleton.cutRepricedMeasure` — the law at a closed share
  vector, full and cut arms.
* `ObservationData.posteriorMix`, `ObservationData.observationLikelihood` — `q` and
  `Π_i P(O_i)^{ω_i}` for any law `P`.
* `Skeleton.HasFiniteMeanSize` — a law on derivations with finite mean size.
* `Skeleton.expectedCountsUnder` — `N_q`.
* `Skeleton.mStep`, `Skeleton.cutMStep` — `𝔪_{Γ̄_{N_q}}[N_q]` on the full and cut
  skeleton.
* `Skeleton.IsFed`, `Skeleton.fedSet`, `Skeleton.IsCutFed`,
  `Skeleton.cutFedSet` — the fed set, both arms.
* `Skeleton.emStep`, `Skeleton.emIterate`, `Skeleton.emLikelihood` and their cut
  readings `cutEmStep`, `cutEmIterate`, `cutEmLikelihood`.
* `Skeleton.expectedSubtreeCharge`, `Skeleton.expectedPooledCharge`,
  `Skeleton.localMStep` — the local variant of the maximisation step; on the cut
  skeleton `expectedPieceCharge`, `expectedPiecePooledCharge`, `cutLocalMStep`.

## Main results

Definitional lemmas: unfolding equations, the two branches of `rowsMeasure`, membership in
the fed sets, the zero and successor iterates, the fields of the data of a corpus, and the
positivity of the total weight of a nonempty corpus (the well-typedness of those data). Beyond
those:

* `Skeleton.posteriorMix_isProbabilityMeasure_hasFiniteMeanSize` — the posterior mixture
  of a probability law with finite expected size giving every observation positive mass is a
  probability law with finite mean size.
* `Skeleton.posteriorMix_singleton_pos` — under a finite law, a derivation of positive mass lying in
  some observation has positive mass under the posterior mixture.
* `Skeleton.ObservationData.integrable_posteriorMix`,
  `Skeleton.ObservationData.integral_posteriorMix` — a function integrable under a law is integrable
  under its posterior mixture, and its integral there is the weighted sum of its means over the
  observations.
* `Skeleton.ObservationData.eq_ofCorpus_of_carrier_eq_singleton` — observation data whose
  observations are single derivations are the data of the corpus of those derivations, carrying the
  data weights.
* `Skeleton.observationLikelihood_nonneg`, `Skeleton.observationLikelihood_pos`,
  `Skeleton.arm_emLikelihood_nonneg` — the observed likelihood of any law is nonnegative,
  positive under a probability law giving every observation positive mass; the fit on either arm
  is nonnegative.

## Modeling decisions

* **Pricing coordinates.** The EM step moves shares only. The posterior mixture reads the derivation
  law of the current pricing output and conditions it on external observations: an output is read,
  nothing is installed. The expected counts are a count vector, never a row; the new shares are the
  library's `countSystemShares` at those counts, so the share map reads the count-system solution,
  and the new pricing is whatever the from-zero solve at the new shares outputs. No object here
  forms a probability row from counts (no refit), tilts, mixes, floors or smooths a row.
* **The charge is a separate argument.** Every charge is a `G.ProdFun`; the `cost` field is never
  read. The cut arm passes the same charge to the objects of `Condensation.cutGraph G` (same
  productions); for a component-supplied family this is the frozen charge of the skeleton.
* **The law at shares is the re-priced grammar.** For a closed share vector the law is the pricing
  of its support mask at its face shares; `repricedMeasure γ m s` is the derivation law of
  `repricedOutput γ m`, the chart at `m` (which vanishes off the support of a closed share
  vector). It is formed through `rowsMeasure`,
  which needs the rows to be proper. JUNK VALUES: the zero measure when the re-priced output is
  not a proper assignment, and (inherited from the library's `derivationMeasure`) when it is not
  subcritical; the junk values of the from-zero solve pass through. On the cut arm the re-priced
  output of the cut skeleton is read as rows on `G`, and derivations are those of `G`.
* **Observation data are indexed by `Fin size`**, as corpora are. The provenance weights are a
  normalised family (`Σ ω_i = 1` is a field, which forces `size ≥ 1`); their provenance (fixed
  before any score, not computed from a pricing) is a hypothesis of the statements, not a field.
* **Conditioning** is Mathlib's `ProbabilityTheory.cond`, `P(· | O) = P(O)⁻¹ • P.restrict O`. JUNK
  VALUE: when `P(O_i) = 0` the conditioned law is the zero measure, so that observation contributes
  nothing; the posterior mixture is then not a probability measure. The weights enter as
  `ENNReal.ofReal ω_i`.
* **Counts pass through the library's derivation counter** `derivProductionCount`, exactly as the
  corpus counts do, so singleton observation data give the corpus counts divided by the total
  weight. `expectedCountsUnder q` is the `toReal` of the lower integral. JUNK VALUE: `0` when the
  expected count is infinite.
* **The M-step is defined for every law** on derivations, `mStep γ m⁰ q`, so the maximisation step
  of any law, the EM step and the plug-in estimate are the same construction at different count
  vectors. It inherits the junk values of the count-system solve and of the share map at counts,
  and gives `m⁰` at rules with no expected count.
* **The fed set** asks a closed share vector, the productivity gate on its support mask (the
  library's `(G.maskSub h.support).Productive` on the support of the closed share vector, as a
  kept set), and positive mass of every observation
  under the law at `m`. The cut arm reads all three on the cut skeleton's objects, the mass under
  the cut law.
* **Iterates** are `Nat.iterate` of the step; no fixed point or limit is chosen.
* **The observed likelihood** `Π_i P(O_i)^{ω_i}` uses `toReal` of the masses and the real power.
  JUNK VALUE: `toReal ⊤ = 0`, never reached under a finite law.
* **Finite mean size** is the lower integral of the library's `nodeCount` (the number of applying
  nodes) being finite.
* **The local variant** reads the expected accumulated subtree charge `𝔼_q[Γ^Σ(S)]` through the
  library's fringe total of the accumulated charge, pooled by the expected rule count. JUNK VALUES:
  `0` when the expectation is infinite, `0` at a rule with no expected count. On the cut skeleton
  the accumulated charge of a subtree is replaced by that of its piece.

## Scope

Objects, definitional lemmas, the posterior-mixture facts, the singleton-data identity and the signs
of the observed likelihood above only. Nothing here proves that the expected counts of a law with
finite mean size conserve flow or are anchored, that the M-step output is a closed share vector with
productive support or reproduces the count ratios, that the law at a fed share vector has finite
mean size (the hypothesis the posterior-mixture fact needs), that the EM step maps the fed set into
itself, that the fed set contains the strictly positive share vectors, that the observed likelihood
is nondecreasing along iterates, the characterisation of fixed points, or that one step on singleton
data is the plug-in estimate. No EM step built on the local maximisation step is defined.

## Tags

partial observation, expectation-maximisation, posterior, expected counts, count system,
share map, fed set, likelihood
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory ProbabilityTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Partial observations and observation data -/

/-- A **partial observation** from a start rule `s`: a nonempty set of complete derivations from
`s` (those consistent with what was seen). -/
structure PartialObservation (s : V) where
  /-- The derivations consistent with the observation. -/
  carrier : Set (G.Derivation s)
  /-- At least one derivation is consistent with the observation. -/
  nonempty : carrier.Nonempty

/-- **Observation data** from a start rule `s`: finitely many partial observations, indexed by
`Fin size`, with strictly positive provenance weights summing to one. -/
structure ObservationData (s : V) where
  /-- The number of observations. -/
  size : ℕ
  /-- The observations. -/
  obs : Fin size → G.PartialObservation s
  /-- The provenance weight of each observation. -/
  weight : Fin size → ℝ
  /-- Every provenance weight is strictly positive. -/
  weight_pos : ∀ i, 0 < weight i
  /-- The provenance weights sum to one. -/
  weight_sum : ∑ i, weight i = 1

namespace PartialObservation

variable {G} {s : V}

/-- **The exact observation** of a derivation `τ`: the singleton `{τ}`. -/
def singleton (τ : G.Derivation s) : G.PartialObservation s :=
  ⟨{τ}, Set.singleton_nonempty τ⟩

/-- The exact observation of `τ` is the singleton `{τ}`. -/
@[simp]
lemma singleton_carrier (τ : G.Derivation s) : (singleton τ).carrier = {τ} := rfl

end PartialObservation

namespace Corpus

variable {G} {s : V}

/-- The total weight of a nonempty corpus is strictly positive. -/
lemma totalWeight_pos (c : G.Corpus s) (hc : 0 < c.size) : 0 < c.totalWeight :=
  Finset.sum_pos (fun i _ => c.weight_pos i) ⟨⟨0, hc⟩, Finset.mem_univ _⟩

end Corpus

namespace ObservationData

variable {G} {s : V}

/-- **The observation data of a nonempty corpus**: every derivation observed exactly, with its
provenance weight divided by the total weight of the corpus. -/
noncomputable def ofCorpus (c : G.Corpus s) (hc : 0 < c.size) :
    G.ObservationData s where
  size := c.size
  obs i := PartialObservation.singleton (c.tree i)
  weight i := c.weight i / c.totalWeight
  weight_pos i := div_pos (c.weight_pos i) (c.totalWeight_pos hc)
  weight_sum := by
    rw [← Finset.sum_div]
    exact div_self (c.totalWeight_pos hc).ne'

/-- The size of the data of a corpus. -/
@[simp]
lemma ofCorpus_size (c : G.Corpus s) (hc : 0 < c.size) :
    (ofCorpus c hc).size = c.size := rfl

/-- The observations of the data of a corpus are its derivations, observed exactly. -/
@[simp]
lemma ofCorpus_obs (c : G.Corpus s) (hc : 0 < c.size) (i : Fin c.size) :
    (ofCorpus c hc).obs i = PartialObservation.singleton (c.tree i) := rfl

/-- The weights of the data of a corpus are its provenance weights over the total weight. -/
@[simp]
lemma ofCorpus_weight (c : G.Corpus s) (hc : 0 < c.size) (i : Fin c.size) :
    (ofCorpus c hc).weight i = c.weight i / c.totalWeight := rfl

/-- **Singleton data are the data of their corpus.** Observation data whose `i`-th observation
is exactly the derivation `τ i` are the data of the corpus of those derivations carrying the
data weights. -/
theorem eq_ofCorpus_of_carrier_eq_singleton (d : G.ObservationData s)
    (τ : Fin d.size → G.Derivation s) (hd : ∀ i, (d.obs i).carrier = {τ i})
    (hc : 0 < (⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).size) :
    d = ofCorpus ⟨d.size, τ, d.weight, d.weight_pos⟩ hc := by
  obtain ⟨n, obs, w, hw, hsum⟩ := d
  have htot : (⟨n, τ, w, hw⟩ : G.Corpus s).totalWeight = 1 := hsum
  simp only [ofCorpus, htot, div_one]
  congr
  funext i
  have h : (obs i).carrier = {τ i} := hd i
  revert h
  cases obs i
  intro h
  subst h
  rfl

/-- **The posterior mixture** `q := Σ_i ω_i·P(· | O_i)` of a law `P` on derivations from `s`: the
law conditioned on each observation (Mathlib's `ProbabilityTheory.cond`), mixed by the provenance
weights. JUNK VALUE: an observation with `P(O_i) = 0` contributes the zero measure. -/
noncomputable def posteriorMix (d : G.ObservationData s) (P : Measure (G.Derivation s)) :
    Measure (G.Derivation s) :=
  ∑ i, ENNReal.ofReal (d.weight i) • P[|(d.obs i).carrier]

/-- Unfolding the posterior mixture. -/
lemma posteriorMix_eq (d : G.ObservationData s) (P : Measure (G.Derivation s)) :
    d.posteriorMix P = ∑ i, ENNReal.ofReal (d.weight i) • P[|(d.obs i).carrier] := rfl

/-- **The observed likelihood** `Π_i P(O_i)^{ω_i}` of the data, with observations `O_i` and
provenance weights `ω_i`, under a law `P` (masses read by `toReal`, real powers). JUNK VALUE: an
infinite mass is read as `0`. -/
noncomputable def observationLikelihood (d : G.ObservationData s)
    (P : Measure (G.Derivation s)) : ℝ :=
  ∏ i, (P (d.obs i).carrier).toReal ^ d.weight i

/-- Unfolding the observed likelihood. -/
lemma observationLikelihood_eq (d : G.ObservationData s) (P : Measure (G.Derivation s)) :
    d.observationLikelihood P = ∏ i, (P (d.obs i).carrier).toReal ^ d.weight i := rfl

end ObservationData

/-! ### Laws on derivations -/

/-- A law `q` on derivations from `s` has **finite mean size** when the expected number of applying
nodes (the library's `nodeCount`) is finite. -/
def HasFiniteMeanSize {s : V} (q : Measure (G.Derivation s)) : Prop :=
  ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂q ≠ ⊤

variable [DecidableEq V]

open Classical in
/-- **The derivation law of rows** `Q` from `s`: the library's derivation measure when `Q` is a
proper assignment. JUNK VALUES: the zero measure when `Q` is not proper, and (inherited) when its
law is not subcritical. -/
noncomputable def rowsMeasure (Q : G.ProdFun) (s : V) : Measure (G.Derivation s) :=
  if h : G.IsProperLaw Q then G.derivationMeasure Q h s else 0

/-- At proper rows the derivation law of rows is the library's derivation measure. -/
lemma rowsMeasure_of_isProperLaw (Q : G.ProdFun) (s : V) (h : G.IsProperLaw Q) :
    G.rowsMeasure Q s = G.derivationMeasure Q h s :=
  dif_pos h

/-- Off proper rows the derivation law of rows is the zero measure (junk value). -/
lemma rowsMeasure_of_not_isProperLaw (Q : G.ProdFun) (s : V) (h : ¬ G.IsProperLaw Q) :
    G.rowsMeasure Q s = 0 :=
  dif_neg h

/-- **The law at a closed share vector** `m` at a charge `γ`, from `s`: the derivation law of the
re-priced output of `m` (the chart at `m`; at a closed share vector, the pricing of its support at
its face shares, extended by zero). It inherits the junk values of `rowsMeasure` and of the
from-zero solve. -/
noncomputable def repricedMeasure (γ m : G.ProdFun) (s : V) : Measure (G.Derivation s) :=
  G.rowsMeasure (G.repricedOutput γ m) s

/-- Unfolding the law at a closed share vector. -/
lemma repricedMeasure_eq (γ m : G.ProdFun) (s : V) :
    G.repricedMeasure γ m s = G.rowsMeasure (G.repricedOutput γ m) s := rfl

/-- **The cut law at a closed share vector** `m` at the charge `γ` of a cut pricing, from `s`: the
output of the re-priced grammar of `m` on the cut skeleton, drawn as rows on the full skeleton,
and the derivation law of those rows on `G`. It inherits the junk values of `rowsMeasure` and of
the from-zero solve. -/
noncomputable def cutRepricedMeasure (γ m : G.ProdFun) (s : V) : Measure (G.Derivation s) :=
  G.rowsMeasure ((Condensation.cutGraph G).repricedOutput γ m) s

/-! ### Expected counts and the maximisation step -/

/-- **The expected counts** `N_q(p) := 𝔼_q[cnt_τ(p)]` of a law `q` on derivations from `s`, through
the library's `derivProductionCount`. JUNK VALUE: `0` where the expected count is infinite. -/
noncomputable def expectedCountsUnder {s : V} (q : Measure (G.Derivation s)) : G.ProdFun :=
  fun _ p => (∫⁻ τ, DerivationLaw.derivProductionCount G p τ ∂q).toReal

/-- Unfolding the expected counts. -/
@[simp]
lemma expectedCountsUnder_apply {s : V} (q : Measure (G.Derivation s)) (R : V) (p : G.Production R)
    :
    G.expectedCountsUnder q R p =
      (∫⁻ τ, DerivationLaw.derivProductionCount G p τ ∂q).toReal := rfl

/-- **The maximisation step** `𝔪_{Γ̄_{N_q}}[N_q]` of a law `q` at a charge `γ` and base shares `m⁰`:
the shares of the count vector `N_q` (share map at counts at the count-system solution). It
inherits their junk values. -/
noncomputable def mStep (γ m0 : G.ProdFun) {s : V} (q : Measure (G.Derivation s)) : G.ProdFun :=
  G.countSystemShares γ m0 (G.expectedCountsUnder q)

/-- **The maximisation step on the cut skeleton**: the shares of the count vector `N_q` computed by
the count system and the share map of the cut skeleton, at the charge `γ` of the cut pricing. It
inherits the junk values of the expected counts and of `countSystemShares`. -/
noncomputable def cutMStep (γ m0 : G.ProdFun) {s : V} (q : Measure (G.Derivation s)) :
    G.ProdFun :=
  (Condensation.cutGraph G).countSystemShares γ m0 (G.expectedCountsUnder q)

/-! ### The fed set -/

/-- A share vector `m` is **fed** by observation data `d` at a charge `γ`: a closed share vector,
with productive support, under whose law every observation has positive mass. -/
structure IsFed (γ : G.ProdFun) {s : V} (d : G.ObservationData s) (m : G.ProdFun) : Prop where
  /-- The share vector is closed. -/
  isClosedShare : G.IsClosedShare m
  /-- The support of the closed share vector, as a kept set, is productive. -/
  productive : (G.maskSub isClosedShare.support).Productive
  /-- Every observation has positive mass under the law at `m`. -/
  obs_pos : ∀ i, 0 < G.repricedMeasure γ m s (d.obs i).carrier

/-- **The fed set** `𝔽` of observation data at a charge `γ`. -/
def fedSet (γ : G.ProdFun) {s : V} (d : G.ObservationData s) : Set G.ProdFun :=
  {m | G.IsFed γ d m}

/-- Membership in the fed set. -/
@[simp]
lemma mem_fedSet (γ : G.ProdFun) {s : V} (d : G.ObservationData s) (m : G.ProdFun) :
    m ∈ G.fedSet γ d ↔ G.IsFed γ d m := Iff.rfl

/-- A share vector `m` is **fed on the cut arm** by observation data `d` at the charge `γ` of a cut
pricing: a closed share vector of the cut skeleton, with productive support there, under whose cut
law every observation has positive mass. -/
structure IsCutFed (γ : G.ProdFun) {s : V} (d : G.ObservationData s) (m : G.ProdFun) : Prop where
  /-- The share vector is closed on the cut skeleton. -/
  isClosedShare : (Condensation.cutGraph G).IsClosedShare m
  /-- The support of the closed share vector, as a kept set of the cut skeleton, is productive on
  the cut skeleton. -/
  productive : ((Condensation.cutGraph G).maskSub isClosedShare.support).Productive
  /-- Every observation has positive mass under the cut law at `m`. -/
  obs_pos : ∀ i, 0 < G.cutRepricedMeasure γ m s (d.obs i).carrier

/-- **The fed set on the cut arm** of observation data at a charge `γ`. -/
def cutFedSet (γ : G.ProdFun) {s : V} (d : G.ObservationData s) : Set G.ProdFun :=
  {m | G.IsCutFed γ d m}

/-- Membership in the fed set on the cut arm. -/
@[simp]
lemma mem_cutFedSet (γ : G.ProdFun) {s : V} (d : G.ObservationData s) (m : G.ProdFun) :
    m ∈ G.cutFedSet γ d ↔ G.IsCutFed γ d m := Iff.rfl

/-! ### The EM step in shares -/

/-- **The EM step in shares** `m⁺ := 𝔪_{Γ̄_{N_m}}[N_m]` (`N_m = N_{P^post_m}`) at a charge `γ` and
base shares `m⁰`: the maximisation step of the posterior mixture of the law at `m`. It inherits the
junk values of the law at `m`, of the posterior mixture and of the maximisation step. -/
noncomputable def emStep (γ m0 : G.ProdFun) {s : V} (d : G.ObservationData s) (m : G.ProdFun) :
    G.ProdFun :=
  G.mStep γ m0 (d.posteriorMix (G.repricedMeasure γ m s))

/-- Unfolding the EM step. -/
lemma emStep_eq (γ m0 : G.ProdFun) {s : V} (d : G.ObservationData s) (m : G.ProdFun) :
    G.emStep γ m0 d m =
      G.countSystemShares γ m0 (G.expectedCountsUnder (d.posteriorMix (G.repricedMeasure γ m s))) :=
  rfl

/-- **The iterates of the EM step** from a share vector `m`. -/
noncomputable def emIterate (γ m0 : G.ProdFun) {s : V} (d : G.ObservationData s) (m : G.ProdFun)
    (k : ℕ) : G.ProdFun :=
  (G.emStep γ m0 d)^[k] m

/-- The zeroth EM iterate is the start. -/
@[simp]
lemma emIterate_zero (γ m0 : G.ProdFun) {s : V} (d : G.ObservationData s) (m : G.ProdFun) :
    G.emIterate γ m0 d m 0 = m := rfl

/-- The next EM iterate is one EM step from the current one. -/
lemma emIterate_succ (γ m0 : G.ProdFun) {s : V} (d : G.ObservationData s) (m : G.ProdFun)
    (k : ℕ) : G.emIterate γ m0 d m (k + 1) = G.emStep γ m0 d (G.emIterate γ m0 d m k) :=
  Function.iterate_succ_apply' _ k m

/-- **The observed likelihood at a share vector** `m`: `Π_i P_m(O_i)^{ω_i}` under the law at `m`.
Inherits the junk values of `Skeleton.repricedMeasure`. -/
noncomputable def emLikelihood (γ : G.ProdFun) {s : V} (d : G.ObservationData s)
    (m : G.ProdFun) : ℝ :=
  d.observationLikelihood (G.repricedMeasure γ m s)

/-- Unfolding the observed likelihood at a share vector. -/
lemma emLikelihood_eq (γ : G.ProdFun) {s : V} (d : G.ObservationData s) (m : G.ProdFun) :
    G.emLikelihood γ d m = d.observationLikelihood (G.repricedMeasure γ m s) := rfl

/-- **The EM step on the cut arm**: the maximisation step on the cut skeleton of the posterior
mixture of the cut law at `m`. -/
noncomputable def cutEmStep (γ m0 : G.ProdFun) {s : V} (d : G.ObservationData s)
    (m : G.ProdFun) : G.ProdFun :=
  G.cutMStep γ m0 (d.posteriorMix (G.cutRepricedMeasure γ m s))

/-- **The iterates of the EM step on the cut arm** from a share vector `m`. -/
noncomputable def cutEmIterate (γ m0 : G.ProdFun) {s : V} (d : G.ObservationData s)
    (m : G.ProdFun) (k : ℕ) : G.ProdFun :=
  (G.cutEmStep γ m0 d)^[k] m

/-- The zeroth cut EM iterate is the start. -/
@[simp]
lemma cutEmIterate_zero (γ m0 : G.ProdFun) {s : V} (d : G.ObservationData s) (m : G.ProdFun) :
    G.cutEmIterate γ m0 d m 0 = m := rfl

/-- The next cut EM iterate is one cut EM step from the current one. -/
lemma cutEmIterate_succ (γ m0 : G.ProdFun) {s : V} (d : G.ObservationData s) (m : G.ProdFun)
    (k : ℕ) :
    G.cutEmIterate γ m0 d m (k + 1) = G.cutEmStep γ m0 d (G.cutEmIterate γ m0 d m k) :=
  Function.iterate_succ_apply' _ k m

/-- **The observed likelihood on the cut arm** at a share vector `m`: `Π_i P_m(O_i)^{ω_i}` under
the cut law at `m`. -/
noncomputable def cutEmLikelihood (γ : G.ProdFun) {s : V} (d : G.ObservationData s)
    (m : G.ProdFun) : ℝ :=
  d.observationLikelihood (G.cutRepricedMeasure γ m s)

/-- Unfolding the observed likelihood on the cut arm. -/
lemma cutEmLikelihood_eq (γ : G.ProdFun) {s : V} (d : G.ObservationData s) (m : G.ProdFun) :
    G.cutEmLikelihood γ d m = d.observationLikelihood (G.cutRepricedMeasure γ m s) := rfl

/-! ### The local variant -/

/-- **The expected accumulated subtree charge** `𝔼_q[Γ^Σ(S)]` of a law `q` at a charge `γ`: the
expectation of the library's fringe total of the accumulated charge at `S`. JUNK VALUES: `0` where
the expectation is infinite; a negative charge of a production enters as `0`. -/
noncomputable def expectedSubtreeCharge (γ : G.ProdFun) {s : V} (q : Measure (G.Derivation s)) :
    V → ℝ :=
  fun S => (∫⁻ τ, DerivationLaw.derivFringeTotal (G.accumulatedCharge γ) S τ ∂q).toReal

/-- **The expected pooled subtree charge** `𝔼_q[Γ^Σ(S)]/N_q(S)` of a law `q` at a charge `γ`. JUNK
VALUE: `0` at a rule with no expected count. -/
noncomputable def expectedPooledCharge (γ : G.ProdFun) {s : V} (q : Measure (G.Derivation s)) :
    V → ℝ :=
  fun S => G.expectedSubtreeCharge γ q S / G.ruleMass (G.expectedCountsUnder q) S

/-- **The local maximisation step** of a law `q`: the share map at counts `N_q` read at the
expected pooled subtree charge. It inherits the junk values of both. -/
noncomputable def localMStep (γ m0 : G.ProdFun) {s : V} (q : Measure (G.Derivation s)) :
    G.ProdFun :=
  G.shareAtCounts γ m0 (G.expectedPooledCharge γ q) (G.expectedCountsUnder q)

/-- **The expected piece charge** `𝔼_q[Γ^{Σ,cut}(S)]` of a law `q` at a charge `γ`: the expectation
of the library's fringe total of the accumulated piece charge at `S`. JUNK VALUES: `0` where the
expectation is infinite; a negative charge of a production enters as `0`. -/
noncomputable def expectedPieceCharge (γ : G.ProdFun) {s : V} (q : Measure (G.Derivation s)) :
    V → ℝ :=
  fun S => (∫⁻ τ, DerivationLaw.derivFringeTotal (G.pieceAccumulatedCharge γ) S τ ∂q).toReal

/-- **The expected pooled piece charge** `𝔼_q[Γ^{Σ,cut}(S)]/N_q(S)` of a law `q` at a charge `γ`.
JUNK VALUE: `0` at a rule with no expected count. -/
noncomputable def expectedPiecePooledCharge (γ : G.ProdFun) {s : V}
    (q : Measure (G.Derivation s)) : V → ℝ :=
  fun S => G.expectedPieceCharge γ q S / G.ruleMass (G.expectedCountsUnder q) S

/-- **The local maximisation step on the cut skeleton**: the share map at counts `N_q` of the cut
skeleton, read at the expected pooled piece charge, at the charge `γ` of the cut pricing. -/
noncomputable def cutLocalMStep (γ m0 : G.ProdFun) {s : V} (q : Measure (G.Derivation s)) :
    G.ProdFun :=
  (Condensation.cutGraph G).shareAtCounts γ m0 (G.expectedPiecePooledCharge γ q)
    (G.expectedCountsUnder q)

/-- **The posterior mixture of a law with finite mean size.** If `P` is a probability law on the
derivations from `s` with finite expected size, giving every observation positive mass, its
posterior mixture is a probability law with finite mean size. -/
theorem posteriorMix_isProbabilityMeasure_hasFiniteMeanSize {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {s : V} (d : G.ObservationData s)
    (P : MeasureTheory.Measure (G.Derivation s)) [MeasureTheory.IsProbabilityMeasure P]
    (hP : ∫⁻ (τ : G.Derivation s), (↑(PricedGrammars.DerivationLaw.nodeCount τ) :
        ENNReal) ∂P ≠ ⊤)
    (hpos : ∀ (i : Fin d.size), (0 : ENNReal) < (P : Set (G.Derivation s) → ENNReal) (d.obs
        i).carrier) :
    MeasureTheory.IsProbabilityMeasure (d.posteriorMix P) ∧ G.HasFiniteMeanSize (d.posteriorMix P)
        :=
    by
  have hcond : ∀ i, IsProbabilityMeasure (P[|(d.obs i).carrier]) := fun i =>
    cond_isProbabilityMeasure (hpos i).ne'
  refine ⟨⟨?_⟩, ?_⟩
  · rw [ObservationData.posteriorMix_eq, Measure.coe_finsetSum, Finset.sum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (d.weight_pos i).le), d.weight_sum,
      ENNReal.ofReal_one]
  · unfold HasFiniteMeanSize
    rw [ObservationData.posteriorMix_eq, lintegral_finsetSum_measure]
    refine ENNReal.sum_ne_top.2 fun i _ => ?_
    rw [lintegral_smul_measure]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [ProbabilityTheory.cond, lintegral_smul_measure]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (hpos i).ne') ?_
    exact ne_top_of_le_ne_top hP (setLIntegral_le_lintegral _ _)

/-- **A derivation of positive mass under a finite law is charged by its posterior mixture** when
it lies in one of the observations. -/
theorem posteriorMix_singleton_pos {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {s : V} (d : G.ObservationData s)
    (P : MeasureTheory.Measure (G.Derivation s)) [MeasureTheory.IsFiniteMeasure P]
    {i : Fin d.size} {τ : G.Derivation s} (hτ : τ ∈ (d.obs i).carrier)
    (hτP : (0 : ENNReal) < (P : Set (G.Derivation s) → ENNReal) {τ}) : (0 : ENNReal) <
    (d.posteriorMix P : Set (G.Derivation s) → ENNReal) {τ} := by
  rw [ObservationData.posteriorMix_eq, Measure.coe_finsetSum, Finset.sum_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j =>
    (ENNReal.ofReal (d.weight j) • P[|(d.obs j).carrier]) {τ})
    (fun j _ => bot_le) (Finset.mem_univ i))
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [cond_apply (MeasurableSet.of_discrete) P,
    Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hτ)]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 (d.weight_pos i)).ne' ?_
  exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (measure_ne_top P _)) hτP.ne').ne'

open Filter in
open scoped Topology in
/-- A function integrable under a law on derivations is integrable under its posterior mixture. -/
theorem ObservationData.integrable_posteriorMix {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {s : V} (d : G.ObservationData s)
    {P : MeasureTheory.Measure (G.Derivation s)} {X : G.Derivation s → ℝ}
    (hX : MeasureTheory.Integrable X P) : MeasureTheory.Integrable X (d.posteriorMix P) := by
  rw [posteriorMix_eq]
  refine integrable_finsetSum_measure.2 fun i _ => ?_
  exact (hX.cond _).smul_measure ENNReal.ofReal_ne_top

open Filter in
open scoped Topology in
/-- **The integral against the posterior mixture** `Σ_i ω_i·P(· | O_i)` of a function `X` integrable
under the law `P`: `Σ_i ω_i·P(O_i)⁻¹·∫_{O_i} X dP` (masses read by `toReal`). -/
theorem ObservationData.integral_posteriorMix {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {s : V} (d : G.ObservationData s)
    {P : MeasureTheory.Measure (G.Derivation s)} {X : G.Derivation s → ℝ}
    (hX : MeasureTheory.Integrable X P) : ∫ (τ : G.Derivation s), X τ ∂d.posteriorMix P = ∑ i,
    d.weight i * (((P : Set (G.Derivation s) → ENNReal) (d.obs i).carrier).toReal⁻¹ * ∫ (τ :
    G.Derivation s), (d.obs i).carrier.indicator X τ ∂P) := by
  have hi := (d.integrable_posteriorMix hX)
  rw [posteriorMix_eq] at hi ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.1 hi)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (d.weight_pos i).le, ProbabilityTheory.cond,
    integral_smul_measure, integral_indicator (DiscreteMeasurableSpace.forall_measurableSet _),
    ENNReal.toReal_inv, smul_eq_mul, smul_eq_mul]

end Skeleton

namespace Skeleton

/-! ### Signs of the observed likelihood and of the fit -/

variable {V : Type*} [Fintype V]

/-- The observed likelihood of any law is nonnegative. -/
theorem observationLikelihood_nonneg {G : Skeleton V} {s : V} (d : G.ObservationData s)
    (P : Measure (G.Derivation s)) : 0 ≤ d.observationLikelihood P := by
  rw [ObservationData.observationLikelihood_eq]
  exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- The observed likelihood of a probability law charging every observation is positive. -/
theorem observationLikelihood_pos {G : Skeleton V} {s : V} {P : Measure (G.Derivation s)}
    [IsProbabilityMeasure P] (d : G.ObservationData s) (hpos : ∀ i, 0 < P (d.obs i).carrier) :
    0 < d.observationLikelihood P := by
  rw [ObservationData.observationLikelihood_eq]
  exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos
    (ENNReal.toReal_pos (hpos i).ne' (measure_ne_top P _)) _

/-- The fit on either arm is nonnegative. -/
theorem arm_emLikelihood_nonneg [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (cut : Bool) (d : G.ObservationData s) (m : G.ProdFun) :
    0 ≤ cond cut (G.cutEmLikelihood γ d m) (G.emLikelihood γ d m) := by
  cases cut
  · rw [cond_false, emLikelihood_eq]; exact observationLikelihood_nonneg d _
  · rw [cond_true, cutEmLikelihood_eq]; exact observationLikelihood_nonneg d _

end Skeleton

end PricedGrammars
