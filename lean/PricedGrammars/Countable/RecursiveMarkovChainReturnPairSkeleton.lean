/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.NamedLaw
public import PricedGrammars.Countable.RecursiveMarkovChainEveryOutlet
public import PricedGrammars.Countable.RecursiveMarkovChainStackRun
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.NonnegKernel.TerminalStates
import PricedGrammars.Countable.EveryRuleCanFinish
import PricedGrammars.Countable.RecursiveMarkovChainOutcomes

/-!
# The skeleton of returnable pairs of a recursive Markov chain

A routine of a recursive Markov chain may have several outlets. The probabilities `ot(v, x)` that
the run from a vertex `v` returns by an outlet `x` solve a system of equations on the pairs
`(v, x)`. This module reads that system as a countable skeleton with a law. The rules are the
*returnable pairs*: the pairs `(v, x)` such that steps of positive probability lead from `v` to a
return by `x`. A derivation from `(v, x)` reads as a run from `v` that returns by `x`, and the *pair
law* as the law of the run given that it returns by `x`. The pair law is strictly positive, and
under it a derivation from every returnable pair finishes with probability one, whether or not the
chain returns with probability one.

## Main definitions

* `RecursiveMarkovChain.returnProb` — the return probability at every pair of vertices.
* `RecursiveMarkovChain.ReturnPair`, `RecursiveMarkovChain.returnPairSkeleton` — the returnable
  pairs and their skeleton.
* `RecursiveMarkovChain.returnWeightTable` — the weight table of the returnable pairs: a step of an
  ordinary vertex at its probability, every other production at one.
* `RecursiveMarkovChain.pairLaw` — the pair law, the named law of that table.

## Main results

* `RecursiveMarkovChain.returnProb_ordinary`, `returnProb_outlet`, `returnProb_call` — the system of
  equations of the return probabilities at each kind of vertex.
* `RecursiveMarkovChain.stackRun_returnPathsBy_of_kind` — the run from `v` returns by the outlet `x`
  with the return probability `ot(v, x)`, whatever the routine of `x`.
* `RecursiveMarkovChain.returnProb_ne_zero_iff` — a pair is returnable iff its return probability is
  positive.
* `RecursiveMarkovChain.productive_returnPairSkeleton` — the skeleton is productive, at every chain.
* `RecursiveMarkovChain.extinctionVector_returnWeightTable` — the total weight of the derivations
  from `(v, x)` is the return probability `ot(v, x)`.
* `RecursiveMarkovChain.isFinishing_pairLaw`, `RecursiveMarkovChain.isPositiveLaw_pairLaw` — the
  pair law is strictly positive and finishes from every returnable pair.
* `RecursiveMarkovChain.derivMass_pairLaw` — the probability of a derivation under the pair law is
  its weight over the return probability.

## Modeling decisions

* A pair is returnable by the steps of positive probability alone (`CanReturnBy`), so the skeleton
  is fixed by the steps of the chain and not by their probabilities; `returnProb_ne_zero_iff` says
  that these are the pairs of positive return probability.
* The productions at a pair are named by an `Option V`: `none` at an outlet, the next vertex at an
  ordinary vertex, the outlet of the callee at a call. A call makes two references.
* `RecursiveMarkovChain.returnProb` is read at every pair of vertices and is zero where `x` is not
  an outlet of the routine of `v`. The run on stack configurations is
  `RecursiveMarkovChain.stackRun`.

## Scope

The vertices are countable; a routine may have any number of outlets, returnable or not, and the
chain need not return with probability one. No charge and no share vector appears here, and which
laws on the returnable pairs are the pair law of a chain is not treated here.

## References

* T. Brázdil, S. Kiefer, A. Kučera, I. Hutařová Vařeková, Runtime analysis of probabilistic programs
  with unbounded recursion: a probabilistic pushdown automaton turned into one without return
  values.

## Tags

recursive Markov chain, returnable pair, return probability, pair law, weight table, countable
skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} (𝔠 : RecursiveMarkovChain V Rt)

/-! ### The probability of returning by an outlet -/

/-- The **return probability** `ot(v, x)`, read at every pair of vertices: the outcome total at the
pair `(v, x)` when `x` is an outlet of the routine of `v`, and zero otherwise. -/
def returnProb [Countable V] (v x : V) : ℝ≥0∞ := atOutlet 𝔠.outcomeTotal v x

/-- A **returnable pair**: a vertex with an outlet returnable from it, read from the steps of the
chain. -/
abbrev ReturnPair : Type _ := {r : V × V // 𝔠.CanReturnBy r.1 r.2}

/-- The **productions of the skeleton of returnable pairs** at `(v, x)`, named by an `Option V`: at
an outlet the single production `none`; at an ordinary vertex `some w` for every step to a `w` from
which `x` is returnable; at a call vertex `some y` for every outlet `y` of the called routine
returnable from the inlet and with `x` returnable from the return vertex of `y`. -/
def IsReturnStep (v x : V) : Option V → Prop
  | none => 𝔠.kind v = .outlet
  | some w => (𝔠.kind v = .ordinary ∧ 𝔠.transition v w ≠ 0 ∧ 𝔠.CanReturnBy w x) ∨
      (𝔠.kind v = .call ∧ w ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet v)) ∧
        𝔠.CanReturnBy (𝔠.inlet v) w ∧ 𝔠.CanReturnBy (𝔠.returnVertex v w) x)

/-- The **references of a production of the skeleton of returnable pairs**, as pairs of vertices:
`⟨(w, x)⟩` at an ordinary vertex, none at an outlet, `⟨(il(c), y)⟩⟨(rv(c, y), x)⟩` at a call vertex
`c`. -/
def returnMult (v x : V) : Option V → V × V →₀ ℕ
  | none => 0
  | some w => match 𝔠.kind v with
    | .ordinary => Finsupp.single (w, x) 1
    | .outlet => 0
    | .call => Finsupp.single (𝔠.inlet v, w) 1 + Finsupp.single (𝔠.returnVertex v w, x) 1

/-- The **weight of a production of the skeleton of returnable pairs**: `tr(v, w)` at a step of an
ordinary vertex, one at an outlet and at a call. -/
def returnWeight (v : V) : Option V → ℝ≥0∞
  | none => 1
  | some w => if 𝔠.kind v = .ordinary then 𝔠.transition v w else 1

variable {𝔠}

theorem CanReturnBy.kind {v x : V} (h : 𝔠.CanReturnBy v x) : 𝔠.kind x = .outlet :=
  (mem_outlets_of_canReturnBy h).1

theorem canReturnBy_outlet_iff {v x : V} (hv : 𝔠.kind v = .outlet) :
    𝔠.CanReturnBy v x ↔ x = v := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact .outlet hv⟩
  cases h with
  | outlet _ => rfl
  | ordinary h _ _ => rw [hv] at h; cases h
  | call h _ _ _ => rw [hv] at h; cases h

theorem canReturnBy_ordinary_iff {v x : V} (hv : 𝔠.kind v = .ordinary) :
    𝔠.CanReturnBy v x ↔ ∃ w, 𝔠.transition v w ≠ 0 ∧ 𝔠.CanReturnBy w x := by
  refine ⟨fun h => ?_, fun ⟨w, hw, h⟩ => .ordinary hv hw h⟩
  cases h with
  | outlet h => rw [hv] at h; cases h
  | ordinary _ hw h => exact ⟨_, hw, h⟩
  | call h _ _ _ => rw [hv] at h; cases h

theorem canReturnBy_call_iff {c x : V} (hc : 𝔠.kind c = .call) :
    𝔠.CanReturnBy c x ↔ ∃ y, 𝔠.CanReturnBy (𝔠.inlet c) y ∧
      𝔠.CanReturnBy (𝔠.returnVertex c y) x := by
  refine ⟨fun h => ?_, fun ⟨y, hy, h⟩ => .call hc (mem_outlets_of_canReturnBy hy) hy h⟩
  cases h with
  | outlet h => rw [hc] at h; cases h
  | ordinary h _ _ => rw [hc] at h; cases h
  | call _ _ hy h => exact ⟨_, hy, h⟩

theorem exists_isReturnStep {v x : V} (h : 𝔠.CanReturnBy v x) : ∃ s, 𝔠.IsReturnStep v x s := by
  cases h with
  | outlet h => exact ⟨none, h⟩
  | ordinary hv hw h => exact ⟨some _, Or.inl ⟨hv, hw, h⟩⟩
  | call hc hm hy h => exact ⟨some _, Or.inr ⟨hc, hm, hy, h⟩⟩

theorem returnMult_ordinary {v w x : V} (hv : 𝔠.kind v = .ordinary) :
    𝔠.returnMult v x (some w) = Finsupp.single (w, x) 1 := by simp [returnMult, hv]

theorem returnMult_call {c y x : V} (hc : 𝔠.kind c = .call) :
    𝔠.returnMult c x (some y) =
      Finsupp.single (𝔠.inlet c, y) 1 + Finsupp.single (𝔠.returnVertex c y, x) 1 := by
  simp [returnMult, hc]

/-- Every reference of a production of the skeleton of returnable pairs is a returnable pair. -/
theorem IsReturnStep.canReturnBy {v x : V} {s : Option V} (hs : 𝔠.IsReturnStep v x s)
    {q : V × V} (hq : 𝔠.returnMult v x s q ≠ 0) : 𝔠.CanReturnBy q.1 q.2 := by
  classical
  cases s with
  | none => simp [returnMult] at hq
  | some w =>
    rcases hs with ⟨hv, _, hw⟩ | ⟨hv, _, hw, hr⟩
    · rw [returnMult_ordinary hv, Finsupp.single_apply] at hq
      obtain rfl : (w, x) = q := by by_contra h; exact hq (if_neg h)
      exact hw
    · rw [returnMult_call hv, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at hq
      by_cases h1 : (𝔠.inlet v, w) = q
      · subst h1; exact hw
      · by_cases h2 : (𝔠.returnVertex v w, x) = q
        · subst h2; exact hr
        · simp [h1, h2] at hq

theorem IsReturnStep.isVertexStep {v x w : V} (hs : 𝔠.IsReturnStep v x (some w))
    (hv : 𝔠.kind v = .ordinary) : 𝔠.IsVertexStep v w := by
  rcases hs with ⟨_, h, _⟩ | ⟨h, _⟩
  · exact Or.inl ⟨hv, h⟩
  · rw [hv] at h; cases h

theorem IsReturnStep.transition_ne_zero {v x w : V} (hs : 𝔠.IsReturnStep v x (some w))
    (hv : 𝔠.kind v = .ordinary) : 𝔠.transition v w ≠ 0 ∧ 𝔠.CanReturnBy w x := by
  rcases hs with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · rw [hv] at h; cases h

theorem returnMult_le_two (v x : V) (s : Option V) (q : V × V) : 𝔠.returnMult v x s q ≤ 2 := by
  classical
  cases s with
  | none => simp [returnMult]
  | some w =>
    rcases hk : 𝔠.kind v with _ | _ | _
    · simp [returnMult, hk]
    · rw [returnMult_ordinary hk, Finsupp.single_apply]; split_ifs <;> omega
    · rw [returnMult_call hk, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> omega

variable (𝔠) [Countable V]

/-- **The skeleton of returnable pairs** of a recursive Markov chain: the rules are the pairs
`(v, x)` of a vertex and an outlet returnable from it, read as "the run from `v` returns by `x`". An
ordinary vertex steps, an outlet stops, and a call has one production for every outlet `y` its
callee can return by such that `x` is returnable from the return vertex of `y`, with two references:
the callee's run, told that outlet, and the run from the return vertex. It is formed at every chain,
with any number of outlets. -/
def returnPairSkeleton : CountableSkeleton 𝔠.ReturnPair where
  Production r := {s : Option V // 𝔠.IsReturnStep r.1.1 r.1.2 s}
  countable _ := inferInstance
  nonempty r := let ⟨s, h⟩ := exists_isReturnStep r.2; ⟨⟨s, h⟩⟩
  mult r p := (𝔠.returnMult r.1.1 r.1.2 p.1).subtypeDomain fun q => 𝔠.CanReturnBy q.1 q.2

/-- The **weight table of the returnable pairs**: a step of an ordinary vertex at its probability,
every other production at one. -/
def returnWeightTable (r : 𝔠.ReturnPair) (p : 𝔠.returnPairSkeleton.Production r) : ℝ≥0∞ :=
  𝔠.returnWeight r.1.1 p.1

variable {𝔠}

/-- The production of the skeleton of returnable pairs at `(v, x)` named by `s`. -/
def returnStep {v x : V} (h : 𝔠.CanReturnBy v x) (s : Option V) (hs : 𝔠.IsReturnStep v x s) :
    𝔠.returnPairSkeleton.Production ⟨(v, x), h⟩ := ⟨s, hs⟩

/-- A sum over the productions at a returnable pair, of a function of the name that vanishes off
those productions, is its sum over every `Option V`. -/
theorem tsum_returnPairSkeleton_production (r : 𝔠.ReturnPair) (F : Option V → ℝ≥0∞)
    (hF : ∀ s, F s ≠ 0 → 𝔠.IsReturnStep r.1.1 r.1.2 s) :
    ∑' p : 𝔠.returnPairSkeleton.Production r, F p.1 = F none + ∑' w, F (some w) :=
  (tsum_subtype_eq_of_support_subset (s := {s | 𝔠.IsReturnStep r.1.1 r.1.2 s}) (f := F)
    fun s hs => hF s hs).trans (ENNReal.tsum_option F)

theorem returnPairSkeleton_mult_apply (r : 𝔠.ReturnPair) (p : 𝔠.returnPairSkeleton.Production r)
    (q : 𝔠.ReturnPair) :
    𝔠.returnPairSkeleton.mult r p q = 𝔠.returnMult r.1.1 r.1.2 p.1 q.1 := rfl

/-- A product over the references of a production of the skeleton of returnable pairs is the product
over the pairs of vertices they name. -/
theorem prod_returnPairSkeleton_mult (f : V × V → ℝ≥0∞) (r : 𝔠.ReturnPair)
    (p : 𝔠.returnPairSkeleton.Production r) :
    ((𝔠.returnPairSkeleton.mult r p).prod fun S k => f S.1 ^ k) =
      (𝔠.returnMult r.1.1 r.1.2 p.1).prod fun S k => f S ^ k := by
  classical
  exact Finsupp.prod_subtypeDomain_index (p := fun q : V × V => 𝔠.CanReturnBy q.1 q.2)
    (h := fun S k => f S ^ k) fun q hq => p.2.canReturnBy (Finsupp.mem_support_iff.1 hq)

/-- Every production of the skeleton of returnable pairs makes at most two references. -/
theorem refCount_returnPairSkeleton_le (r : 𝔠.ReturnPair)
    (p : 𝔠.returnPairSkeleton.Production r) : 𝔠.returnPairSkeleton.refCount p ≤ 2 := by
  classical
  have h : 𝔠.returnPairSkeleton.refCount p =
      (𝔠.returnMult r.1.1 r.1.2 p.1).sum fun _ k => k := by
    exact Finsupp.sum_subtypeDomain_index (p := fun q : V × V => 𝔠.CanReturnBy q.1 q.2)
      (h := fun _ k => k) fun q hq => p.2.canReturnBy (Finsupp.mem_support_iff.1 hq)
  rw [h]
  obtain ⟨s, hs⟩ := p
  cases s with
  | none => simp [returnMult]
  | some w =>
    rcases hs with ⟨hv, -⟩ | ⟨hv, -⟩
    · simp [returnMult_ordinary hv]
    · rw [returnMult_call hv, Finsupp.sum_add_index' (by simp) (by simp)]; simp

/-! ### The tree system of the table is the chain's system of equations -/

theorem generatingMap_returnWeightTable_ordinary {t : V → V → ℝ≥0∞}
    (ht : ∀ v x, ¬𝔠.CanReturnBy v x → t v x = 0) {r : 𝔠.ReturnPair}
    (hv : 𝔠.kind r.1.1 = .ordinary) :
    𝔠.returnPairSkeleton.generatingMap 𝔠.returnWeightTable (fun q => t q.1.1 q.1.2) r =
      ∑' w, 𝔠.transition r.1.1 w * t w r.1.2 := by
  classical
  rw [generatingMap_apply]
  let F : Option V → ℝ≥0∞ := fun s : Option V => s.elim 0 fun w => 𝔠.transition r.1.1 w * t w r.1.2
  have hF : ∀ p : 𝔠.returnPairSkeleton.Production r, 𝔠.returnWeightTable r p *
      (𝔠.returnPairSkeleton.mult r p).prod (fun S k => t S.1.1 S.1.2 ^ k) =
      F p.1 := by
    intro p
    rw [prod_returnPairSkeleton_mult (fun q => t q.1 q.2)]
    obtain ⟨s, hs⟩ := p
    cases s with
    | none => simp [IsReturnStep, hv] at hs
    | some w => simp [F, returnWeightTable, returnWeight, returnMult_ordinary hv, hv]
  refine (tsum_congr hF).trans ((tsum_returnPairSkeleton_production r F fun s hs => ?_).trans ?_)
  · cases s with
    | none => exact absurd rfl hs
    | some w =>
      have hs' := mul_ne_zero_iff.1 hs
      exact Or.inl ⟨hv, hs'.1, by by_contra h; exact hs'.2 (ht _ _ h)⟩
  · simp [F]

theorem generatingMap_returnWeightTable_outlet {t : V → V → ℝ≥0∞} {r : 𝔠.ReturnPair}
    (hv : 𝔠.kind r.1.1 = .outlet) :
    𝔠.returnPairSkeleton.generatingMap 𝔠.returnWeightTable (fun q => t q.1.1 q.1.2) r = 1 := by
  classical
  rw [generatingMap_apply]
  have hnone : 𝔠.IsReturnStep r.1.1 r.1.2 none := hv
  let F : Option V → ℝ≥0∞ := fun s : Option V => s.elim 1 fun _ => 0
  have hF : ∀ p : 𝔠.returnPairSkeleton.Production r, 𝔠.returnWeightTable r p *
      (𝔠.returnPairSkeleton.mult r p).prod (fun S k => t S.1.1 S.1.2 ^ k) =
      F p.1 := by
    intro p
    rw [prod_returnPairSkeleton_mult (fun q => t q.1 q.2)]
    obtain ⟨s, hs⟩ := p
    cases s with
    | none => simp [F, returnWeightTable, returnWeight, returnMult]
    | some w => simp [IsReturnStep, hv] at hs
  refine (tsum_congr hF).trans ((tsum_returnPairSkeleton_production r F fun s hs => ?_).trans ?_)
  · cases s with
    | none => exact hnone
    | some w => exact absurd rfl hs
  · simp [F]

theorem generatingMap_returnWeightTable_call {t : V → V → ℝ≥0∞}
    (ht : ∀ v x, ¬𝔠.CanReturnBy v x → t v x = 0) {r : 𝔠.ReturnPair}
    (hv : 𝔠.kind r.1.1 = .call) :
    𝔠.returnPairSkeleton.generatingMap 𝔠.returnWeightTable (fun q => t q.1.1 q.1.2) r =
      ∑' y, t (𝔠.inlet r.1.1) y * t (𝔠.returnVertex r.1.1 y) r.1.2 := by
  classical
  rw [generatingMap_apply]
  let F : Option V → ℝ≥0∞ := fun s : Option V => s.elim 0 fun y =>
        t (𝔠.inlet r.1.1) y * t (𝔠.returnVertex r.1.1 y) r.1.2
  have hF : ∀ p : 𝔠.returnPairSkeleton.Production r, 𝔠.returnWeightTable r p *
      (𝔠.returnPairSkeleton.mult r p).prod (fun S k => t S.1.1 S.1.2 ^ k) =
      F p.1 := by
    intro p
    rw [prod_returnPairSkeleton_mult (fun q => t q.1 q.2)]
    obtain ⟨s, hs⟩ := p
    cases s with
    | none => simp [IsReturnStep, hv] at hs
    | some w =>
      rw [returnMult_call hv]
      have h := prod_single_add_single (𝔠.inlet r.1.1, w) (𝔠.returnVertex r.1.1 w, r.1.2)
        (fun q : V × V => t q.1 q.2)
      rw [h]
      simp [F, returnWeightTable, returnWeight, hv]
  refine (tsum_congr hF).trans ((tsum_returnPairSkeleton_production r F fun s hs => ?_).trans ?_)
  · cases s with
    | none => exact absurd rfl hs
    | some y =>
      have hs' := mul_ne_zero_iff.1 hs
      have h1 : 𝔠.CanReturnBy (𝔠.inlet r.1.1) y := by by_contra h; exact hs'.1 (ht _ _ h)
      exact Or.inr ⟨hv, mem_outlets_of_canReturnBy h1, h1,
        by by_contra h; exact hs'.2 (ht _ _ h)⟩
  · simp [F]

/-! ### The return probabilities -/

theorem returnProb_of_mem {v x : V} (hx : x ∈ 𝔠.outlets (𝔠.routine v)) :
    𝔠.returnProb v x = 𝔠.outcomeTotal (𝔠.pair v (some x)) := atOutlet_of_mem _ hx

/-- **The return probabilities at an ordinary vertex** `v`: `ot(v, x) = Σ_w tr(v, w)·ot(w, x)`, for
every vertex `x`. -/
theorem returnProb_ordinary {v : V} (hv : 𝔠.kind v = .ordinary) (x : V) :
    𝔠.returnProb v x = ∑' w, 𝔠.transition v w * 𝔠.returnProb w x := by
  have h := atOutlet_generatingMap_ordinary 𝔠.outcomeTotal hv x
  rwa [generatingMap_extinctionVector] at h

open scoped Classical in
/-- **The return probabilities at an outlet** `v`: `ot(v, x)` is `1` at `x = v` and `0` otherwise.
-/
theorem returnProb_outlet {v : V} (hv : 𝔠.kind v = .outlet) (x : V) :
    𝔠.returnProb v x = if x = v then 1 else 0 := by
  have h := atOutlet_generatingMap_outlet 𝔠.outcomeTotal hv x
  rwa [generatingMap_extinctionVector] at h

/-- **The return probabilities at a call vertex** `c`:
`ot(c, x) = Σ_y ot(il(c), y)·ot(rv(c, y), x)`, for every vertex `x`. -/
theorem returnProb_call {c : V} (hc : 𝔠.kind c = .call) (x : V) :
    𝔠.returnProb c x = ∑' y, 𝔠.returnProb (𝔠.inlet c) y *
      𝔠.returnProb (𝔠.returnVertex c y) x := by
  have h := atOutlet_generatingMap_call 𝔠.outcomeTotal hc x
  rwa [generatingMap_extinctionVector] at h

theorem canReturnBy_of_returnProb_ne_zero {v x : V} (h : 𝔠.returnProb v x ≠ 0) :
    𝔠.CanReturnBy v x := by
  unfold returnProb atOutlet at h
  split_ifs at h with hx
  · exact canReturnBy_of_outcomeTotal_ne_zero h
  · exact absurd rfl h

/-- **An outlet is returnable from a vertex exactly when the run returns by it with positive
probability**, at every chain. -/
theorem returnProb_ne_zero_iff {v x : V} : 𝔠.returnProb v x ≠ 0 ↔ 𝔠.CanReturnBy v x := by
  refine ⟨canReturnBy_of_returnProb_ne_zero, fun h => ?_⟩
  induction h with
  | outlet hx => rw [returnProb_outlet hx, if_pos rfl]; exact one_ne_zero
  | @ordinary v w x hv hw _ ih =>
    rw [returnProb_ordinary hv]
    exact fun h => mul_ne_zero hw ih (ENNReal.tsum_eq_zero.1 h w)
  | @call c y x hc _ _ _ ih1 ih2 =>
    rw [returnProb_call hc]
    exact fun h => mul_ne_zero ih1 ih2 (ENNReal.tsum_eq_zero.1 h y)

theorem returnProb_eq_zero {v x : V} (h : ¬𝔠.CanReturnBy v x) : 𝔠.returnProb v x = 0 := by
  by_contra h0; exact h (returnProb_ne_zero_iff.1 h0)

theorem tsum_returnProb_eq (v : V) : ∑' x, 𝔠.returnProb v x =
    ∑' x : 𝔠.outlets (𝔠.routine v), 𝔠.outcomeTotal (𝔠.pair v (some x.1)) := by
  classical
  rw [tsum_subtype (𝔠.outlets (𝔠.routine v)) fun x => 𝔠.outcomeTotal (𝔠.pair v (some x))]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ 𝔠.outlets (𝔠.routine v)
  · rw [Set.indicator_of_mem hx, returnProb_of_mem hx]
  · rw [Set.indicator_of_notMem hx]; exact atOutlet_of_notMem _ hx

theorem tsum_returnProb_le_one (v : V) : ∑' x, 𝔠.returnProb v x ≤ 1 :=
  (tsum_returnProb_eq v).trans_le (tsum_outcomeTotal_le_one v)

theorem returnProb_le_one (v x : V) : 𝔠.returnProb v x ≤ 1 :=
  (ENNReal.le_tsum x).trans (tsum_returnProb_le_one v)

theorem returnProb_ne_top (v x : V) : 𝔠.returnProb v x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (returnProb_le_one v x)

/-- **The run on stack configurations from `v` returns by `x` with probability `ot(v, x)`**, at
every vertex `v` and every outlet `x` of its routine. -/
theorem stackRun_returnPathsBy_eq_returnProb {v x : V} (hx : x ∈ 𝔠.outlets (𝔠.routine v)) :
    𝔠.stackRun v (returnPathsBy x) = 𝔠.returnProb v x := by
  rw [stackRun_returnPathsBy hx, returnProb_of_mem hx]

open NonnegKernel in
/-- **The run returns by `x` with the return probability of the pair**, at every outlet `x` of the
chain. -/
theorem stackRun_returnPathsBy_of_kind {v x : V} (hx : 𝔠.kind x = .outlet) :
    𝔠.stackRun v (returnPathsBy x) = 𝔠.returnProb v x := by
  by_cases h : x ∈ 𝔠.outlets (𝔠.routine v)
  · exact stackRun_returnPathsBy_eq_returnProb h
  · rw [returnProb_eq_zero fun h' => h (mem_outlets_of_canReturnBy h')]
    have h1 := pathLaw_dirac_exists_mem_of_row_eq_zero (isSubstochastic_stackKernel (𝔠 := 𝔠))
      {([], x)} (by rintro _ rfl j; simp [stackKernel, hx]) ([], v)
    rw [tsum_singleton (([], x) : List V × V) (green 𝔠.stackKernel ([], v)),
      green_stackKernel_of_notMem hx h] at h1
    rw [← h1, stackRun]
    simp [returnPathsBy]

open NonnegKernel in
theorem green_eq_returnProb {v x : V} (hx : 𝔠.kind x = .outlet) :
    green 𝔠.stackKernel ([], v) ([], x) = 𝔠.returnProb v x := by
  by_cases h : x ∈ 𝔠.outlets (𝔠.routine v)
  · rw [green_stackKernel h, returnProb_of_mem h]
  · rw [green_stackKernel_of_notMem hx h, returnProb, atOutlet_of_notMem _ h]

/-- The run on stack configurations from `v` returns with probability `Σ_x ot(v, x)`. -/
theorem stackRun_returnPaths_eq_tsum_returnProb (v : V) :
    𝔠.stackRun v 𝔠.returnPaths = ∑' x, 𝔠.returnProb v x := by
  rw [stackRun_returnPaths, tsum_returnProb_eq]

/-- **The tree total of the table of the returnable pairs is the return probability.** -/
theorem extinctionVector_returnWeightTable (r : 𝔠.ReturnPair) :
    𝔠.returnPairSkeleton.extinctionVector 𝔠.returnWeightTable r = 𝔠.returnProb r.1.1 r.1.2 := by
  classical
  have h0 : ∀ v x, ¬𝔠.CanReturnBy v x → 𝔠.returnProb v x = 0 := fun _ _ => returnProb_eq_zero
  refine le_antisymm (extinctionVector_le_of_generatingMap_le
    (s := fun q : 𝔠.ReturnPair => 𝔠.returnProb q.1.1 q.1.2) (fun q => ?_) r) ?_
  · change _ ≤ 𝔠.returnProb q.1.1 q.1.2
    rcases hk : 𝔠.kind q.1.1 with _ | _ | _
    · rw [generatingMap_returnWeightTable_outlet hk, returnProb_outlet hk,
        if_pos ((canReturnBy_outlet_iff hk).1 q.2)]
    · rw [generatingMap_returnWeightTable_ordinary h0 hk, ← returnProb_ordinary hk]
    · rw [generatingMap_returnWeightTable_call h0 hk, ← returnProb_call hk]
  · set e := 𝔠.returnPairSkeleton.extinctionVector 𝔠.returnWeightTable with he
    let t : V → V → ℝ≥0∞ := fun v x => if h : 𝔠.CanReturnBy v x then e ⟨(v, x), h⟩ else 0
    have ht0 : ∀ v x, ¬𝔠.CanReturnBy v x → t v x = 0 := fun v x h => dif_neg h
    have ht : (fun q : 𝔠.ReturnPair => t q.1.1 q.1.2) = e := funext fun q => dif_pos q.2
    have hfix : ∀ q : 𝔠.ReturnPair, t q.1.1 q.1.2 =
        𝔠.returnPairSkeleton.generatingMap 𝔠.returnWeightTable (fun q => t q.1.1 q.1.2) q := by
      intro q
      rw [ht, he, generatingMap_extinctionVector, ← he, ← ht]
    have hsol : 𝔠.IsReturnSolution t := by
      refine ⟨fun v hv x _ => ?_, fun x hx => ?_, fun x hx y _ hne => ?_, fun c hc x _ => ?_⟩
      · by_cases h : 𝔠.CanReturnBy v x
        · rw [hfix ⟨(v, x), h⟩, generatingMap_returnWeightTable_ordinary ht0 hv]
        · rw [ht0 v x h, eq_comm, ENNReal.tsum_eq_zero]
          intro w
          by_contra hw
          have hw' := mul_ne_zero_iff.1 hw
          exact h (.ordinary hv hw'.1 (by by_contra h'; exact hw'.2 (ht0 _ _ h')))
      · rw [hfix ⟨(x, x), .outlet hx⟩, generatingMap_returnWeightTable_outlet hx]
      · exact ht0 _ _ fun h => hne ((canReturnBy_outlet_iff hx).1 h)
      · have hsum : ∑' y : 𝔠.outlets (𝔠.routine (𝔠.inlet c)),
            t (𝔠.inlet c) y.1 * t (𝔠.returnVertex c y.1) x =
            ∑' y, t (𝔠.inlet c) y * t (𝔠.returnVertex c y) x :=
          tsum_subtype_eq_of_support_subset
            (f := fun y => t (𝔠.inlet c) y * t (𝔠.returnVertex c y) x) fun y hy =>
            mem_outlets_of_canReturnBy (by
              by_contra h'; exact (mul_ne_zero_iff.1 hy).1 (ht0 _ _ h'))
        rw [hsum]
        by_cases h : 𝔠.CanReturnBy c x
        · rw [hfix ⟨(c, x), h⟩, generatingMap_returnWeightTable_call ht0 hc]
        · rw [ht0 c x h, eq_comm, ENNReal.tsum_eq_zero]
          intro y
          by_contra hy
          have hy' := mul_ne_zero_iff.1 hy
          have h1 : 𝔠.CanReturnBy (𝔠.inlet c) y := by by_contra h'; exact hy'.1 (ht0 _ _ h')
          exact h (.call hc (mem_outlets_of_canReturnBy h1) h1
            (by by_contra h'; exact hy'.2 (ht0 _ _ h')))
    have hx := mem_outlets_of_canReturnBy r.2
    rw [returnProb_of_mem hx]
    refine (hsol.outcomeTotal_le hx).trans_eq ?_
    exact congrFun ht r

/-- **The skeleton of returnable pairs is productive**, at every chain. -/
theorem productive_returnPairSkeleton : 𝔠.returnPairSkeleton.Productive :=
  productive_of_forall_extinctionVector_ne_zero (Q := 𝔠.returnWeightTable) fun r => by
    rw [extinctionVector_returnWeightTable]; exact returnProb_ne_zero_iff.2 r.2

/-! ### The pair law -/

variable (𝔠) in
/-- **The pair law** of a recursive Markov chain: the law, on the skeleton of returnable pairs, of
the run from `v` given that it returns by `x`
(`RecursiveMarkovChain.cond_stackRun_returnPathsBy`). A step of an ordinary vertex has probability
`tr(v, w)·ot(w, x)/ot(v, x)`, a call whose callee returns by `y` has probability
`ot(il(c), y)·ot(rv(c, y), x)/ot(c, x)`, and an outlet stops. It is read from the chain: the named
law of the chain's weights. -/
def pairLaw : 𝔠.returnPairSkeleton.ProperLaw :=
  𝔠.returnPairSkeleton.namedLaw 𝔠.returnWeightTable
    (fun r => by rw [extinctionVector_returnWeightTable]; exact returnProb_ne_zero_iff.2 r.2)
    (fun r => by rw [extinctionVector_returnWeightTable]; exact returnProb_ne_top _ _)

theorem pairLaw_rows (r : 𝔠.ReturnPair) (p : 𝔠.returnPairSkeleton.Production r) :
    𝔠.pairLaw.rows r p = 𝔠.returnWeight r.1.1 p.1 *
      ((𝔠.returnMult r.1.1 r.1.2 p.1).prod fun S k => 𝔠.returnProb S.1 S.2 ^ k) /
        𝔠.returnProb r.1.1 r.1.2 := by
  unfold pairLaw
  rw [namedLaw_rows, extinctionDualRows_apply, extinctionVector_returnWeightTable,
    ← prod_returnPairSkeleton_mult (fun q => 𝔠.returnProb q.1 q.2)]
  simp only [extinctionVector_returnWeightTable]
  rfl

theorem pairLaw_rows_ne_top (r : 𝔠.ReturnPair) (p : 𝔠.returnPairSkeleton.Production r) :
    𝔠.pairLaw.rows r p ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.le_tsum p).trans_eq (𝔠.pairLaw.tsum_rows r))

theorem pairLaw_rows_ordinary {v w x : V} (hv : 𝔠.kind v = .ordinary) (h : 𝔠.CanReturnBy v x)
    (hs : 𝔠.IsReturnStep v x (some w)) :
    𝔠.pairLaw.rows ⟨(v, x), h⟩ (returnStep h _ hs) =
      𝔠.transition v w * 𝔠.returnProb w x / 𝔠.returnProb v x := by
  rw [pairLaw_rows]
  simp [returnStep, returnWeight, hv, returnMult_ordinary hv]

theorem pairLaw_rows_call {c y x : V} (hc : 𝔠.kind c = .call) (h : 𝔠.CanReturnBy c x)
    (hs : 𝔠.IsReturnStep c x (some y)) :
    𝔠.pairLaw.rows ⟨(c, x), h⟩ (returnStep h _ hs) =
      𝔠.returnProb (𝔠.inlet c) y * 𝔠.returnProb (𝔠.returnVertex c y) x / 𝔠.returnProb c x := by
  classical
  rw [pairLaw_rows]
  simp only [returnStep, returnMult_call hc]
  rw [prod_single_add_single (𝔠.inlet c, y) (𝔠.returnVertex c y, x)
    (fun q : V × V => 𝔠.returnProb q.1 q.2)]
  simp [returnWeight, hc]

theorem returnWeightTable_ne_zero (r : 𝔠.ReturnPair) (p : 𝔠.returnPairSkeleton.Production r) :
    𝔠.returnWeightTable r p ≠ 0 := by
  obtain ⟨s, hs⟩ := p
  cases s with
  | none => exact one_ne_zero
  | some w =>
    rcases hs with ⟨hv, hw, -⟩ | ⟨hv, -⟩
    · simpa [returnWeightTable, returnWeight, hv] using hw
    · simp [returnWeightTable, returnWeight, hv]

/-- **The pair law is strictly positive.** -/
theorem isPositiveLaw_pairLaw : IsPositiveLaw 𝔠.pairLaw :=
  isPositiveLaw_namedLaw _ _ _ returnWeightTable_ne_zero

/-- **The pair law finishes from every returnable pair**, whether or not the chain returns with
probability one. -/
theorem isFinishing_pairLaw : 𝔠.returnPairSkeleton.IsFinishing 𝔠.pairLaw.rows := by
  unfold pairLaw
  rw [namedLaw_rows]
  exact isFinishing_extinctionDualRows _
    (fun r => by rw [extinctionVector_returnWeightTable]; exact returnProb_ne_zero_iff.2 r.2)
    (fun r => by rw [extinctionVector_returnWeightTable]; exact returnProb_ne_top _ _)

/-- **The mass of a derivation under the pair law** is the product of the probabilities of its steps
divided by the probability of returning by the outlet. -/
theorem derivMass_pairLaw {r : 𝔠.ReturnPair} (τ : 𝔠.returnPairSkeleton.Derivation r) :
    𝔠.returnPairSkeleton.derivMass 𝔠.pairLaw.rows τ =
      𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable τ / 𝔠.returnProb r.1.1 r.1.2 := by
  unfold pairLaw
  rw [namedLaw_rows, derivMass_extinctionDualRows, extinctionVector_returnWeightTable]
  · exact fun r => by rw [extinctionVector_returnWeightTable]; exact returnProb_ne_zero_iff.2 r.2
  · exact fun r => by rw [extinctionVector_returnWeightTable]; exact returnProb_ne_top _ _

end RecursiveMarkovChain

end PricedGrammars
