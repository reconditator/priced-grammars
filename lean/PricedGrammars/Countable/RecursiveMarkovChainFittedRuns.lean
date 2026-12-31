/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationConstructors
public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairSkeleton
public import PricedGrammars.Countable.StartCorpus

/-!
# Shares fitted from finished runs of a recursive Markov chain

The finished runs of a recursive Markov chain from a vertex `s` are derivations on its returnable
pairs, from the pairs `(s, x)`. Put a start rule over these pairs. At every positive charge, the
shares fitted from finitely many finished runs, one at least, price a law that finishes from the
start and from every pair a run visits.

## Main definitions

* `RecursiveMarkovChain.outletRun`, `stepRun`, `callRun` — finished runs built step by step.
* `RecursiveMarkovChain.runVisits`, `RecursiveMarkovChain.runSteps` — the visits of a run to a
  vertex and its steps between two vertices.

## Main results

* `RecursiveMarkovChain.fittedRuns_prices` — at a positive charge and at least one run, the law
  priced by the fitted shares finishes from the start and from every visited pair, takes each outlet
  with the relative weight of the runs that return by it, and has as its expected charge the
  weighted mean of the start charge plus the charge of the run.

## Modeling decisions

* The start rule has one production for every outlet returnable from the start vertex; its row is
  the relative frequency of the outlets, which the rows at the pairs do not hold.
* The runs carry positive weights, as the derivations of a corpus do.

## Scope

The vertices are countable, and the charge is any positive charge. The fitted law is a law on the
returnable pairs; whether it is the pair law of a chain is not treated here.

## Tags

recursive Markov chain, finished run, returnable pair, corpus, plug-in shares, start rule
-/

@[expose] public section

noncomputable section

universe u

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type u} {Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}

/-! ### Building finished runs -/

theorem mult_returnStep {v x : V} (h : 𝔠.CanReturnBy v x) (s : Option V)
    (hs : 𝔠.IsReturnStep v x s) (q : 𝔠.ReturnPair) :
    𝔠.returnPairSkeleton.mult ⟨(v, x), h⟩ (returnStep h s hs) q = 𝔠.returnMult v x s q.1 :=
  Finsupp.subtypeDomain_apply

/-- The finished run at an outlet. -/
def outletRun {x : V} (hk : 𝔠.kind x = .outlet) :
    𝔠.returnPairSkeleton.Derivation ⟨(x, x), .outlet hk⟩ :=
  .leafNode (returnStep (.outlet hk) none hk) (by
    exact Finsupp.ext fun q => mult_returnStep (.outlet hk) none hk q)

/-- A finished run from an ordinary vertex: a step and a finished run from the vertex it reaches. -/
def stepRun {v w x : V} (hk : 𝔠.kind v = .ordinary)
    (ht : 𝔠.transition v w ≠ 0) (hw : 𝔠.CanReturnBy w x)
    (τ : 𝔠.returnPairSkeleton.Derivation ⟨(w, x), hw⟩) :
    𝔠.returnPairSkeleton.Derivation ⟨(v, x), .ordinary hk ht hw⟩ :=
  .singleNode (returnStep (.ordinary hk ht hw) (some w) (Or.inl ⟨hk, ht, hw⟩)) (by
    classical
    refine Finsupp.ext fun q =>
      (mult_returnStep (.ordinary hk ht hw) (some w) (Or.inl ⟨hk, ht, hw⟩) q).trans ?_
    rw [returnMult_ordinary hk, Finsupp.single_apply, Finsupp.single_apply]
    simp only [Subtype.ext_iff]) τ

/-- A finished run from a call: a finished run of the called routine returning by `y` and a finished
run from the return vertex of `y`. -/
def callRun {c y x : V} (hk : 𝔠.kind c = .call)
    (hm : y ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c)))
    (hy : 𝔠.CanReturnBy (𝔠.inlet c) y) (hr : 𝔠.CanReturnBy (𝔠.returnVertex c y) x)
    (τ₁ : 𝔠.returnPairSkeleton.Derivation ⟨(𝔠.inlet c, y), hy⟩)
    (τ₂ : 𝔠.returnPairSkeleton.Derivation ⟨(𝔠.returnVertex c y, x), hr⟩) :
    𝔠.returnPairSkeleton.Derivation ⟨(c, x), .call hk hm hy hr⟩ :=
  .pairNode (returnStep (.call hk hm hy hr) (some y) (Or.inr ⟨hk, hm, hy, hr⟩)) (by
    classical
    refine Finsupp.ext fun q =>
      (mult_returnStep (.call hk hm hy hr) (some y) (Or.inr ⟨hk, hm, hy, hr⟩) q).trans ?_
    rw [returnMult_call hk, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp only [Subtype.ext_iff]) τ₁ τ₂

open scoped Classical in
/-- **The visits of a finished run** to the vertex `v`. -/
def runVisits (v : V) {r : 𝔠.ReturnPair} (τ : 𝔠.returnPairSkeleton.Derivation r) : ℝ≥0∞ :=
  τ.statisticSum fun r _ => if r.1.1 = v then 1 else 0

open scoped Classical in
/-- **The steps of a finished run** from the vertex `v` to the vertex `w`. -/
def runSteps (v w : V) {r : 𝔠.ReturnPair} (τ : 𝔠.returnPairSkeleton.Derivation r) : ℝ≥0∞ :=
  τ.statisticSum fun (r : 𝔠.ReturnPair) (p : 𝔠.returnPairSkeleton.Production r) =>
    if r.1.1 = v ∧ p.1 = some w then 1 else 0

theorem runVisits_outletRun [DecidableEq V] (v : V) {x : V} (hk : 𝔠.kind x = .outlet) :
    runVisits v (outletRun hk) = if x = v then 1 else 0 := by
  rw [runVisits, outletRun, Derivation.statisticSum_leafNode]
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem runVisits_stepRun [DecidableEq V] (u : V) {v w x : V} (hk : 𝔠.kind v = .ordinary)
    (ht : 𝔠.transition v w ≠ 0) (hw : 𝔠.CanReturnBy w x)
    (τ : 𝔠.returnPairSkeleton.Derivation ⟨(w, x), hw⟩) :
    runVisits u (stepRun hk ht hw τ) = (if v = u then 1 else 0) + runVisits u τ := by
  rw [runVisits, stepRun, Derivation.statisticSum_singleNode]
  exact congrArg (· + _) (ite_congr rfl (fun _ => rfl) fun _ => rfl)

theorem runVisits_callRun [DecidableEq V] (u : V) {c y x : V} (hk : 𝔠.kind c = .call)
    (hm : y ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c)))
    (hy : 𝔠.CanReturnBy (𝔠.inlet c) y) (hr : 𝔠.CanReturnBy (𝔠.returnVertex c y) x)
    (τ₁ : 𝔠.returnPairSkeleton.Derivation ⟨(𝔠.inlet c, y), hy⟩)
    (τ₂ : 𝔠.returnPairSkeleton.Derivation ⟨(𝔠.returnVertex c y, x), hr⟩) :
    runVisits u (callRun hk hm hy hr τ₁ τ₂) =
      (if c = u then 1 else 0) + (runVisits u τ₁ + runVisits u τ₂) := by
  rw [runVisits, callRun, Derivation.statisticSum_pairNode]
  exact congrArg (· + _) (ite_congr rfl (fun _ => rfl) fun _ => rfl)

theorem runSteps_outletRun (u w : V) {x : V} (hk : 𝔠.kind x = .outlet) :
    runSteps u w (outletRun hk) = 0 := by
  rw [runSteps, outletRun, Derivation.statisticSum_leafNode]
  exact if_neg fun h => absurd h.2 (Option.some_ne_none w).symm

theorem runSteps_stepRun [DecidableEq V] (u u' : V) {v w x : V} (hk : 𝔠.kind v = .ordinary)
    (ht : 𝔠.transition v w ≠ 0) (hw : 𝔠.CanReturnBy w x)
    (τ : 𝔠.returnPairSkeleton.Derivation ⟨(w, x), hw⟩) :
    runSteps u u' (stepRun hk ht hw τ) =
      (if v = u ∧ w = u' then 1 else 0) + runSteps u u' τ := by
  rw [runSteps, stepRun, Derivation.statisticSum_singleNode]
  refine congrArg (· + _) (ite_congr (propext (and_congr Iff.rfl ?_)) (fun _ => rfl) fun _ => rfl)
  exact Option.some_inj

theorem runSteps_callRun [DecidableEq V] (u u' : V) {c y x : V} (hk : 𝔠.kind c = .call)
    (hm : y ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c)))
    (hy : 𝔠.CanReturnBy (𝔠.inlet c) y) (hr : 𝔠.CanReturnBy (𝔠.returnVertex c y) x)
    (τ₁ : 𝔠.returnPairSkeleton.Derivation ⟨(𝔠.inlet c, y), hy⟩)
    (τ₂ : 𝔠.returnPairSkeleton.Derivation ⟨(𝔠.returnVertex c y, x), hr⟩) :
    runSteps u u' (callRun hk hm hy hr τ₁ τ₂) =
      (if c = u ∧ y = u' then 1 else 0) + (runSteps u u' τ₁ + runSteps u u' τ₂) := by
  rw [runSteps, callRun, Derivation.statisticSum_pairNode]
  refine congrArg (· + _) (ite_congr (propext (and_congr Iff.rfl ?_)) (fun _ => rfl) fun _ => rfl)
  exact Option.some_inj

/-! ### Shares fitted from finished runs -/

variable (𝔠) in
/-- The rules a start rule aims at for a chain started at `s`: the pairs `(s, x)`, one for every
outlet `x` returnable from `s`. -/
def startPair (s : V) (x : {x // 𝔠.CanReturnBy s x}) : 𝔠.ReturnPair := ⟨(s, x), x.2⟩

open scoped Classical in
/-- **Shares fitted from finitely many finished runs of a chain price a law that finishes.** Let
some outlet be returnable from `s`, put a start rule over the pairs `(s, x)`, and fit shares from
finitely many finished runs from `s`, one at least, with positive weights. At every positive charge,
and whatever the base shares at the pairs no run visits, the priced law finishes from the start and
from every visited pair, takes the outlet `x` with the relative weight of the runs that return by
`x`, has the relative frequencies of the runs at every visited pair, and has as its expected charge
the weighted mean, over the runs, of the charge of the start production plus the charge of the
run. -/
theorem fittedRuns_prices (s : V) [Nonempty {x // 𝔠.CanReturnBy s x}] {n : ℕ} (hn : n ≠ 0)
    (runs : Fin n → Σ x, 𝔠.returnPairSkeleton.Derivation (𝔠.startPair s x)) (w : Fin n → ℝ≥0)
    (hw : ∀ i, 0 < w i)
    {γ : ∀ r, (𝔠.returnPairSkeleton.addStart (𝔠.startPair s)).Production r → ℝ≥0}
    (hγ : (𝔠.returnPairSkeleton.addStart (𝔠.startPair s)).IsPositiveCharge γ)
    (m0 : ∀ r, (𝔠.returnPairSkeleton.addStart (𝔠.startPair s)).Production r → ℝ≥0∞) :
    let G := 𝔠.returnPairSkeleton.addStart (𝔠.startPair s)
    let P := G.chart γ ((startCorpus (𝔠.startPair s) runs w hw).plugInEstimate γ m0)
    G.extinctionVector P none = 1 ∧
      (∀ r, (∃ i, (runs i).2.visitCount r ≠ 0) → G.extinctionVector P (some r) = 1) ∧
      (∀ x, P none x = (∑ i, if (runs i).1 = x then (w i : ℝ≥0∞) else 0) / ∑ i, (w i : ℝ≥0∞)) ∧
      (∀ r, (∃ i, (runs i).2.visitCount r ≠ 0) → ∀ p : 𝔠.returnPairSkeleton.Production r,
        P (some r) p = (∑ i, (w i : ℝ≥0∞) * (runs i).2.useCount p) /
          ∑ i, (w i : ℝ≥0∞) * (runs i).2.visitCount r) ∧
      G.expectedCharge γ P none =
        (∑ i, (w i : ℝ≥0∞) * (γ none (runs i).1 +
          (runs i).2.statisticSum fun r p => (γ (some r) p : ℝ≥0∞))) / ∑ i, (w i : ℝ≥0∞) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := startCorpus_prices (target := 𝔠.startPair s) (runs := runs)
    (w := w) (hw := hw) hn hγ m0
  exact ⟨h1, h2, fun x => (h3 x).trans (congrArg (· / _) (Finset.sum_congr rfl fun i _ =>
    ite_congr rfl (fun _ => rfl) fun _ => rfl)), h4, h5⟩

end RecursiveMarkovChain

end PricedGrammars
