/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainEveryOutlet
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealCoordinateSums
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.RecursiveMarkovChainOutcomes

/-!
# Comparison of a recursive Markov chain with its vertex skeleton at every outlet

Let `Q` be a law on the vertex skeleton at every outlet of a recursive Markov chain in which every
call has finitely many returnable outlets, and read its rows into the chain
(`RecursiveMarkovChain.ofVertexLaw`): the chain whose ordinary vertices step along `Q`'s rows. A
call of the skeleton at every outlet runs its callee and then every continuation the callee could
return to, where the run takes one. This module is the comparison step between the two, the standard
over-approximation of a run by the tree that takes every continuation: the finishing probabilities
of `Q` are at most the probability that the chain returns, and the expected charge carried by the
returning runs is at most the expected charge of `Q`, summed over the outlets. The statements on the
priced chain (`RecursiveMarkovChain.pricedLaw_everyOutlet_returns`) use it.

## Main results

* `RecursiveMarkovChain.extinctionVector_le_tsum_outcomeTotal_everyOutlet` — for every law `Q`
  on the vertex skeleton at every outlet and every vertex `v`, the finishing probability of `Q` at
  `v` is at most `Σ_x ot(v, x)` for the chain read from `Q`.
* `RecursiveMarkovChain.tsum_tsum_derivMass_mul_accumulatedCharge_le_of_le_everyOutlet` — for
  every law `Q`, every charge `γ` and every charge on the outcome skeleton at most the charge read
  from `γ` where the outcome table is positive, the sum over the outlets and the finite derivations
  of mass times accumulated charge is at most the expected charge of `Q`;
  `RecursiveMarkovChain.tsum_tsum_derivMass_mul_accumulatedCharge_le_everyOutlet` at the charge
  read from `γ`, `RecursiveMarkovChain.tsum_tsum_derivMass_mul_nodeCount_le_everyOutlet` at the
  number of nodes (bounded by the expected size), and
  `RecursiveMarkovChain.ofVertexLaw_everyOutlet_compare` the pair of comparisons.
* `RecursiveMarkovChain.everyOutletOutcomeCharge_ofVertexLaw` — on the chain read from a law, every
  production of the outcome skeleton reads a vertex production of the chain.

## Modeling decisions

* **No hypothesis on the law.** The comparisons hold for every law on the vertex skeleton at
  every outlet, strictly positive or not; the outlets of a call by which its callee cannot return
  carry outcome total zero (`RecursiveMarkovChain.canReturnBy_of_outcomeTotal_ne_zero`), which is
  why the skeleton needs only the returnable outlets.
* **The returning runs are the finite derivations of the outcome skeleton** from the pairs `(v, x)`,
  weighted by the outcome table of the chain read from `Q`, as in the reading of the outcome
  probabilities. The bounds are on their sum over the outlets; no separate bound at one outlet is
  stated.

## Scope

* Only upper bounds are stated; no equality and no lower bound.
* The bound on the expected charge is on the returning runs; the probability of no return is the
  object of the first comparison, and is zero wherever the finishing probability is one.

## Tags

recursive Markov chain, every outlet, comparison, over-approximation, finishing probabilities,
outcome probability, expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton


variable {V : Type*} {Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}

variable (h𝔣 : 𝔠.FiniteReturns)

/-- The reference multiset at every outlet of a call, as a product of a vector over it: `s(il(c))`
times the product of `s(rv(c, x))` over the returnable outlets `x`. Here every call has finitely
many returnable outlets. -/
theorem everyOutletSkeleton_mult_call_prod {c : V} (hc : 𝔠.kind c = .call)
    (p : (𝔠.everyOutletSkeleton h𝔣).Production c) (s : V → ℝ≥0∞) :
    ((𝔠.everyOutletSkeleton h𝔣).mult c p).prod (fun S k => s S ^ k) =
      s (𝔠.inlet c) * ∏ x ∈ (h𝔣 c hc).toFinset, s (𝔠.returnVertex c x) := by
  rw [everyOutletSkeleton_mult_call h𝔣 hc, Finsupp.prod_add_index' (by simp)
    (fun _ _ _ => pow_add _ _ _), prod_single_one, ← Finsupp.prod_finsetSum_index (by simp)
    (fun _ _ _ => pow_add _ _ _)]
  simp only [prod_single_one]

/-- **The comparison of finishing with returning.** For every law `Q` on the vertex skeleton at
every outlet, the finishing probability of `Q` at `v` is at most the probability that the chain read
from `Q` returns from `v`, the sum of its outlet probabilities. Here every call has finitely many
returnable outlets. -/
theorem extinctionVector_le_tsum_outcomeTotal_everyOutlet
    (Q : (𝔠.everyOutletSkeleton h𝔣).ProperLaw) (v : V) :
    (𝔠.everyOutletSkeleton h𝔣).extinctionVector Q.rows v ≤
      ∑' x : (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outlets
          ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).routine v),
        (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeTotal
          ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).pair v (some x.1)) := by
  classical
  set 𝔡 := 𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q) with h𝔡
  set F := (𝔠.everyOutletSkeleton h𝔣).generatingMap Q.rows with hF
  set g := 𝔡.outcomeSkeleton.generatingMap 𝔡.outcomeTable with hg
  have hq1 : ∀ n S, (⇑F)^[n] 0 S ≤ 1 := fun n S =>
    (iterate_generatingMap_zero_le Q.rows n S).trans (extinctionVector_le_one Q S)
  have key : ∀ n v, (⇑F)^[n] 0 v ≤
      ∑' x : 𝔡.outlets (𝔡.routine v), (⇑g)^[n] 0 (𝔡.pair v (some x.1)) := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hF,
        generatingMap_apply]
      set q := (⇑F)^[n] 0 with hq
      set s := (⇑g)^[n] 0 with hs
      rcases hk : 𝔠.kind v with _ | _ | _
      · -- an outlet
        have hv : v ∈ 𝔡.outlets (𝔡.routine v) := ⟨hk, rfl⟩
        have hT : ∀ x : 𝔡.outlets (𝔡.routine v), g s (𝔡.pair v (some x.1)) =
            if x = ⟨v, hv⟩ then 1 else 0 := fun x => by
          rw [hg, generatingMap_outcomeTable_outlet (by rw [pair_fst]; exact hk), pair_fst,
            pair_snd_some x.2]
          simp [Subtype.ext_iff]
        rw [tsum_congr hT, tsum_ite_eq]
        calc ∑' p, Q.rows v p * ((𝔠.everyOutletSkeleton h𝔣).mult v p).prod
              (fun S k => q S ^ k)
            = ∑' p, Q.rows v p := tsum_congr fun p => by
              rw [everyOutletSkeleton_mult_of_ne_call h𝔣 (by rw [hk]; decide), vertexMult, hk]
              simp
          _ = 1 := Q.tsum_rows v
          _ ≤ 1 := le_rfl
      · -- an ordinary vertex
        have hT : ∀ x : 𝔡.outlets (𝔡.routine v), g s (𝔡.pair v (some x.1)) =
            ∑' w, 𝔡.transition v w * s (𝔡.pair w (some x.1)) := fun x => by
          rw [hg, generatingMap_outcomeTable_ordinary (by rw [pair_fst]; exact hk), pair_fst,
            pair_snd_some x.2]
        rw [tsum_congr hT, ENNReal.tsum_comm]
        calc ∑' p, Q.rows v p * ((𝔠.everyOutletSkeleton h𝔣).mult v p).prod
              (fun S k => q S ^ k)
            = ∑' w, 𝔡.transition v w * q w := by
              rw [h𝔡, tsum_ofVertexLaw_transition_mul hk]
              refine tsum_congr fun p => ?_
              rw [everyOutletSkeleton_mult_of_ne_call h𝔣 (by rw [hk]; decide), vertexMult, hk]
              simp only [prod_single_one]
              rfl
          _ ≤ ∑' w, ∑' x : 𝔡.outlets (𝔡.routine v), 𝔡.transition v w * s (𝔡.pair w (some x.1)) :=
              ENNReal.tsum_le_tsum fun w => by
                rw [ENNReal.tsum_mul_left]
                by_cases hw : 𝔡.transition v w = 0
                · simp [hw]
                · gcongr
                  rw [tsum_outlets_congr_routine (𝔡.transition_routine v hk w hw)]
                  exact ih w
      · -- a call vertex
        have hT : ∀ x : 𝔡.outlets (𝔡.routine v), g s (𝔡.pair v (some x.1)) =
            ∑' x' : 𝔡.outlets (𝔡.routine (𝔡.inlet v)),
              s (𝔡.pair (𝔡.inlet v) (some x'.1)) *
                s (𝔡.pair (𝔡.returnVertex v x'.1) (some x.1)) := fun x => by
          rw [hg, generatingMap_outcomeTable_call (by rw [pair_fst]; exact hk), pair_fst,
            pair_snd_some x.2]
          simp
        rw [tsum_congr hT, ENNReal.tsum_comm]
        set P := ∏ y ∈ (h𝔣 v hk).toFinset, q (𝔠.returnVertex v y) with hP
        have hzero : ∀ x' : 𝔡.outlets (𝔡.routine (𝔡.inlet v)),
            s (𝔡.pair (𝔡.inlet v) (some x'.1)) ≠ 0 → x'.1 ∈ (h𝔣 v hk).toFinset := by
          intro x' hx'
          rw [Set.Finite.mem_toFinset]
          exact (canReturnBy_of_iterate_ne_zero n hx').of_ofVertexLaw
        calc ∑' p, Q.rows v p * ((𝔠.everyOutletSkeleton h𝔣).mult v p).prod
              (fun S k => q S ^ k)
            = q (𝔠.inlet v) * P := by
              simp only [everyOutletSkeleton_mult_call_prod h𝔣 hk, ENNReal.tsum_mul_right,
                Q.tsum_rows, one_mul]
              rfl
          _ ≤ (∑' x' : 𝔡.outlets (𝔡.routine (𝔡.inlet v)),
                s (𝔡.pair (𝔡.inlet v) (some x'.1))) * P := by
              gcongr
              exact ih (𝔡.inlet v)
          _ = ∑' x' : 𝔡.outlets (𝔡.routine (𝔡.inlet v)),
                s (𝔡.pair (𝔡.inlet v) (some x'.1)) * P := ENNReal.tsum_mul_right.symm
          _ ≤ ∑' x' : 𝔡.outlets (𝔡.routine (𝔡.inlet v)), ∑' x : 𝔡.outlets (𝔡.routine v),
                s (𝔡.pair (𝔡.inlet v) (some x'.1)) *
                  s (𝔡.pair (𝔡.returnVertex v x'.1) (some x.1)) :=
              ENNReal.tsum_le_tsum fun x' => by
                rw [ENNReal.tsum_mul_left]
                by_cases hx' : s (𝔡.pair (𝔡.inlet v) (some x'.1)) = 0
                · simp [hx']
                · gcongr
                  have hmem := hzero x' hx'
                  calc P ≤ q (𝔠.returnVertex v x'.1) := by
                        rw [hP, ← Finset.mul_prod_erase _ _ hmem]
                        exact mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => hq1 _ _)
                    _ ≤ _ := by
                        rw [tsum_outlets_congr_routine (𝔠 := 𝔡)
                          (routine_returnVertex (𝔠 := 𝔡) hk x'.2)]
                        exact ih _
  rw [extinctionVector_apply_eq_iSup]
  refine iSup_le fun n => (key n v).trans (ENNReal.tsum_le_tsum fun x => ?_)
  exact iterate_generatingMap_zero_le 𝔡.outcomeTable n _

/-! ### One step of the charged sum on the outcome skeleton -/

section OutcomeStep

variable {𝔡 : RecursiveMarkovChain V Rt}

/-- The charged sum over the derivations of height at most `n` from a pair of the outcome
skeleton. -/
abbrev heightChargedSum (γo : ∀ R : 𝔡.OutcomePair, 𝔡.outcomeSkeleton.Production R → ℝ≥0) (n : ℕ)
    (R : 𝔡.OutcomePair) : ℝ≥0∞ :=
  ∑' τ : 𝔡.outcomeSkeleton.Derivation R,
    if τ.height ≤ n then 𝔡.outcomeSkeleton.derivMass 𝔡.outcomeTable τ * τ.accumulatedCharge γo
    else 0

open scoped Classical in
/-- **One step of the charged sum on the outcome skeleton**, with the charge bounded by a function
`c` of the production's name wherever the outcome table is positive: an upper bound on the sum at
height at most `n + 1`. -/
theorem heightChargedSum_succ_le (γo : ∀ R : 𝔡.OutcomePair, 𝔡.outcomeSkeleton.Production R → ℝ≥0)
    (n : ℕ) (R : 𝔡.OutcomePair) (c : Option V → ℝ≥0)
    (hc : ∀ p : 𝔡.outcomeSkeleton.Production R, 𝔡.outcomeTable R p ≠ 0 → γo R p ≤ c p.1) :
    heightChargedSum γo (n + 1) R ≤
      ∑' p : 𝔡.outcomeSkeleton.Production R, 𝔡.outcomeWeight R.1.1 R.1.2 p.1 *
        ((c p.1 : ℝ≥0∞) *
          (𝔡.outcomeMult R.1.1 R.1.2 p.1).prod (fun S k => 𝔡.outcomeTotal S ^ k) +
        ∑ S ∈ (𝔡.outcomeMult R.1.1 R.1.2 p.1).support,
          ((𝔡.outcomeMult R.1.1 R.1.2 p.1 S : ℕ) : ℝ≥0∞) * heightChargedSum γo n S *
          ∏ T ∈ (𝔡.outcomeMult R.1.1 R.1.2 p.1).support, 𝔡.outcomeTotal T ^
            (if T = S then 𝔡.outcomeMult R.1.1 R.1.2 p.1 T - 1
              else 𝔡.outcomeMult R.1.1 R.1.2 p.1 T)) := by
  refine (tsum_ite_height_le_succ_mul_accumulatedCharge_le 𝔡.outcomeTable γo n R).trans
    (ENNReal.tsum_le_tsum fun p => ?_)
  rw [← outcomeTable_apply]
  by_cases hp : 𝔡.outcomeTable R p = 0
  · simp [hp]
  · refine mul_le_mul' le_rfl (add_le_add (mul_le_mul' ?_ le_rfl) (le_of_eq ?_))
    · exact_mod_cast hc p hp
    · rfl

/-- One step of the charged sum at a pair of an ordinary vertex: an upper bound, with the charge
bounded by a function `c` of the production's name wherever the outcome table is positive. -/
theorem heightChargedSum_succ_le_ordinary
    (γo : ∀ R : 𝔡.OutcomePair, 𝔡.outcomeSkeleton.Production R → ℝ≥0) (n : ℕ)
    {R : 𝔡.OutcomePair} (hk : 𝔡.kind R.1.1 = .ordinary) (c : Option V → ℝ≥0)
    (hc : ∀ p : 𝔡.outcomeSkeleton.Production R, 𝔡.outcomeTable R p ≠ 0 → γo R p ≤ c p.1) :
    heightChargedSum γo (n + 1) R ≤
      ∑' w, 𝔡.transition R.1.1 w * ((c (some w) : ℝ≥0∞) * 𝔡.outcomeTotal (𝔡.pair w R.1.2) +
        heightChargedSum γo n (𝔡.pair w R.1.2)) := by
  classical
  refine (heightChargedSum_succ_le γo n R c hc).trans (le_of_eq ?_)
  rw [tsum_outcomeProduction_eq R (fun t => ((c t : ℝ≥0∞) *
      (𝔡.outcomeMult R.1.1 R.1.2 t).prod (fun S k => 𝔡.outcomeTotal S ^ k) +
      ∑ S ∈ (𝔡.outcomeMult R.1.1 R.1.2 t).support,
        ((𝔡.outcomeMult R.1.1 R.1.2 t S : ℕ) : ℝ≥0∞) * heightChargedSum γo n S *
        ∏ T ∈ (𝔡.outcomeMult R.1.1 R.1.2 t).support, 𝔡.outcomeTotal T ^
          (if T = S then 𝔡.outcomeMult R.1.1 R.1.2 t T - 1
            else 𝔡.outcomeMult R.1.1 R.1.2 t T)))]
  simp only [outcomeWeight, outcomeMult, hk, zero_mul, zero_add, prod_single_one]
  refine tsum_congr fun w => ?_
  congr 2
  convert Finsupp.sum_slot_form_single (𝔡.pair w R.1.2) (heightChargedSum γo n) 𝔡.outcomeTotal

open scoped Classical in
/-- One step of the charged sum at a pair of an outlet. -/
theorem heightChargedSum_succ_le_outlet
    (γo : ∀ R : 𝔡.OutcomePair, 𝔡.outcomeSkeleton.Production R → ℝ≥0) (n : ℕ)
    {R : 𝔡.OutcomePair} (hk : 𝔡.kind R.1.1 = .outlet) (c : Option V → ℝ≥0)
    (hc : ∀ p : 𝔡.outcomeSkeleton.Production R, 𝔡.outcomeTable R p ≠ 0 → γo R p ≤ c p.1) :
    heightChargedSum γo (n + 1) R ≤ if R.1.2 = some R.1.1 then (c none : ℝ≥0∞) else 0 := by
  classical
  refine (heightChargedSum_succ_le γo n R c hc).trans (le_of_eq ?_)
  rw [tsum_outcomeProduction_eq R (fun t => ((c t : ℝ≥0∞) *
      (𝔡.outcomeMult R.1.1 R.1.2 t).prod (fun S k => 𝔡.outcomeTotal S ^ k) +
      ∑ S ∈ (𝔡.outcomeMult R.1.1 R.1.2 t).support,
        ((𝔡.outcomeMult R.1.1 R.1.2 t S : ℕ) : ℝ≥0∞) * heightChargedSum γo n S *
        ∏ T ∈ (𝔡.outcomeMult R.1.1 R.1.2 t).support, 𝔡.outcomeTotal T ^
          (if T = S then 𝔡.outcomeMult R.1.1 R.1.2 t T - 1
            else 𝔡.outcomeMult R.1.1 R.1.2 t T)))]
  simp [outcomeWeight, outcomeMult, hk]

/-- One step of the charged sum at a pair of a call vertex and an outlet outcome: an upper bound,
with the charge bounded by a function `c` of the production's name wherever the outcome table is
positive. -/
theorem heightChargedSum_succ_le_call
    (γo : ∀ R : 𝔡.OutcomePair, 𝔡.outcomeSkeleton.Production R → ℝ≥0) (n : ℕ)
    {R : 𝔡.OutcomePair} (hk : 𝔡.kind R.1.1 = .call) (ho : R.1.2 ≠ none) (c : Option V → ℝ≥0)
    (hc : ∀ p : 𝔡.outcomeSkeleton.Production R, 𝔡.outcomeTable R p ≠ 0 → γo R p ≤ c p.1) :
    heightChargedSum γo (n + 1) R ≤
      ∑' x' : 𝔡.outlets (𝔡.routine (𝔡.inlet R.1.1)),
        ((c (some x'.1) : ℝ≥0∞) * (𝔡.outcomeTotal (𝔡.pair (𝔡.inlet R.1.1) (some x'.1)) *
            𝔡.outcomeTotal (𝔡.pair (𝔡.returnVertex R.1.1 x'.1) R.1.2)) +
          (heightChargedSum γo n (𝔡.pair (𝔡.inlet R.1.1) (some x'.1)) *
              𝔡.outcomeTotal (𝔡.pair (𝔡.returnVertex R.1.1 x'.1) R.1.2) +
            𝔡.outcomeTotal (𝔡.pair (𝔡.inlet R.1.1) (some x'.1)) *
              heightChargedSum γo n (𝔡.pair (𝔡.returnVertex R.1.1 x'.1) R.1.2))) := by
  classical
  refine (heightChargedSum_succ_le γo n R c hc).trans (le_of_eq ?_)
  rw [tsum_outcomeProduction_eq R (fun t => ((c t : ℝ≥0∞) *
      (𝔡.outcomeMult R.1.1 R.1.2 t).prod (fun S k => 𝔡.outcomeTotal S ^ k) +
      ∑ S ∈ (𝔡.outcomeMult R.1.1 R.1.2 t).support,
        ((𝔡.outcomeMult R.1.1 R.1.2 t S : ℕ) : ℝ≥0∞) * heightChargedSum γo n S *
        ∏ T ∈ (𝔡.outcomeMult R.1.1 R.1.2 t).support, 𝔡.outcomeTotal T ^
          (if T = S then 𝔡.outcomeMult R.1.1 R.1.2 t T - 1
            else 𝔡.outcomeMult R.1.1 R.1.2 t T))),
    tsum_subtype (𝔡.outlets (𝔡.routine (𝔡.inlet R.1.1))) (fun w =>
      (c (some w) : ℝ≥0∞) * (𝔡.outcomeTotal (𝔡.pair (𝔡.inlet R.1.1) (some w)) *
          𝔡.outcomeTotal (𝔡.pair (𝔡.returnVertex R.1.1 w) R.1.2)) +
        (heightChargedSum γo n (𝔡.pair (𝔡.inlet R.1.1) (some w)) *
            𝔡.outcomeTotal (𝔡.pair (𝔡.returnVertex R.1.1 w) R.1.2) +
          𝔡.outcomeTotal (𝔡.pair (𝔡.inlet R.1.1) (some w)) *
            heightChargedSum γo n (𝔡.pair (𝔡.returnVertex R.1.1 w) R.1.2)))]
  simp only [outcomeWeight, outcomeMult, hk, if_neg ho, zero_mul, zero_add]
  refine tsum_congr fun w => ?_
  simp only [Set.indicator, prod_single_add_single]
  split_ifs with hw
  · rw [one_mul]
    congr 1
    convert Finsupp.sum_slot_form_single_add_single (𝔡.pair (𝔡.inlet R.1.1) (some w))
      (𝔡.pair (𝔡.returnVertex R.1.1 w) R.1.2) (heightChargedSum γo n) 𝔡.outcomeTotal
  · simp

end OutcomeStep

/-! ### The comparison of the charge on returning with the expected charge at every outlet -/

omit [Countable V] in
/-- A production of a vertex that is not ordinary is its single production. -/
theorem eq_of_isVertexStep_of_ne_ordinary {u : V} (hk : 𝔠.kind u ≠ .ordinary)
    (p : {v' : V // 𝔠.IsVertexStep u v'}) : p = ⟨u, Or.inr ⟨hk, rfl⟩⟩ := by
  rcases p with ⟨w, hw | hw⟩
  · exact absurd hw.1 hk
  · exact Subtype.ext hw.2

/-- At a vertex that is not ordinary, a series against a law's row is the value at the single
production. Here every call has finitely many returnable outlets. -/
theorem tsum_rows_mul_of_ne_ordinary (Q : (𝔠.everyOutletSkeleton h𝔣).ProperLaw) {u : V}
    (hk : 𝔠.kind u ≠ .ordinary) (f : (𝔠.everyOutletSkeleton h𝔣).Production u → ℝ≥0∞) :
    ∑' p, Q.rows u p * f p = f ⟨u, Or.inr ⟨hk, rfl⟩⟩ := by
  have h : ∀ p : (𝔠.everyOutletSkeleton h𝔣).Production u, f p = f ⟨u, Or.inr ⟨hk, rfl⟩⟩ :=
    fun p => by rw [eq_of_isVertexStep_of_ne_ordinary hk p]
  simp only [h, ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]

/-- The production charge of the production of a call vertex at a vector `y`: its charge, plus `y`
at the inlet, plus `y` at the return vertex of every returnable outlet. Here every call has finitely
many returnable outlets. -/
theorem prodCharge_everyOutletSkeleton_call (γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0)
    (y : V → ℝ≥0∞) {c : V} (hc : 𝔠.kind c = .call)
    (p : (𝔠.everyOutletSkeleton h𝔣).Production c) :
    (𝔠.everyOutletSkeleton h𝔣).prodCharge γ y p =
      γ c p + (y (𝔠.inlet c) + ∑ x ∈ (h𝔣 c hc).toFinset, y (𝔠.returnVertex c x)) := by
  rw [prodCharge, everyOutletSkeleton_mult_call h𝔣 hc]
  congr 1
  have hsum : ∀ B : V →₀ ℕ, ∑ S ∈ B.support, (B S : ℝ≥0∞) * y S =
      B.sum fun S k => (k : ℝ≥0∞) * y S := fun B => rfl
  rw [hsum, Finsupp.sum_add_index' (by simp) (fun _ _ _ => by push_cast; ring),
    ← Finsupp.sum_finsetSum_index (by simp) (fun _ _ _ => by push_cast; ring)]
  simp

/-- The production charge of a production of an ordinary vertex at a vector `y`: its charge, plus
`y` at the vertex it steps to. Here every call has finitely many returnable outlets. -/
theorem prodCharge_everyOutletSkeleton_ordinary
    (γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0) (y : V → ℝ≥0∞) {u : V}
    (hk : 𝔠.kind u = .ordinary) (p : (𝔠.everyOutletSkeleton h𝔣).Production u) :
    (𝔠.everyOutletSkeleton h𝔣).prodCharge γ y p = γ u p + y p.1 := by
  rw [prodCharge, everyOutletSkeleton_mult_of_ne_call h𝔣 (by rw [hk]; decide), vertexMult, hk]
  simp

/-- **One step of the charged sums at an outlet.** At an outlet `u`, the sum over the outcomes of
the charged sums of height at most `n + 1` of the chain read from a law is at most the expected
charge of `Q` at `u`, for a charge on the outcome skeleton at most the charge read from `γ` where
the outcome table is positive. -/
private theorem tsum_heightChargedSum_succ_le_expectedCharge_outlet
    (Q : (𝔠.everyOutletSkeleton h𝔣).ProperLaw)
    (γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0)
    (Q' : 𝔠.vertexSkeleton.ProperLaw)
    (γo : ∀ R : (𝔠.ofVertexLaw Q').OutcomePair,
      (𝔠.ofVertexLaw Q').outcomeSkeleton.Production R → ℝ≥0)
    (hγo : ∀ R p, (𝔠.ofVertexLaw Q').outcomeTable R p ≠ 0 →
      γo R p ≤ everyOutletOutcomeCharge 𝔠 h𝔣 (𝔠.ofVertexLaw Q') γ R p)
    (n : ℕ) {u : V}
    (hk : 𝔠.kind u = .outlet) :
    ∑' x : (𝔠.ofVertexLaw Q').outlets ((𝔠.ofVertexLaw Q').routine u),
        heightChargedSum γo (n + 1) ((𝔠.ofVertexLaw Q').pair u (some x.1)) ≤
      (𝔠.everyOutletSkeleton h𝔣).expectedCharge γ Q.rows u := by
  classical
  revert γo hγo
  set 𝔡 := 𝔠.ofVertexLaw Q'
  intro γo hγo
  set door := (𝔠.everyOutletSkeleton h𝔣).expectedCharge γ Q.rows
  have hfix : ∀ u, door u = ∑' p, Q.rows u p * (𝔠.everyOutletSkeleton h𝔣).prodCharge γ door p :=
    fun u => expectedCharge_eq_tsum_rows_mul_prodCharge γ Q.rows u
  set ch : 𝔡.OutcomePair → Option V → ℝ≥0 := fun R t =>
    if h : 𝔠.IsVertexStep R.1.1 (if 𝔡.kind R.1.1 = .ordinary then t.getD R.1.1 else R.1.1) then
      γ R.1.1 ⟨_, h⟩
    else 0 with hch
  have hc : ∀ R (p : 𝔡.outcomeSkeleton.Production R), 𝔡.outcomeTable R p ≠ 0 →
      γo R p ≤ ch R p.1 := fun R p hp => hγo R p hp
  have hγeq' : ∀ a b (hab : a = b) (h1 : 𝔠.IsVertexStep a a) (h2 : 𝔠.IsVertexStep b b),
      γ a ⟨a, h1⟩ = γ b ⟨b, h2⟩ := by
    intro a b hab h1 h2
    subst hab
    rfl
  have hne : 𝔠.kind u ≠ .ordinary := by rw [hk]; decide
  have hu : u ∈ 𝔡.outlets (𝔡.routine u) := ⟨hk, rfl⟩
  calc ∑' x : 𝔡.outlets (𝔡.routine u), heightChargedSum γo (n + 1) (𝔡.pair u (some x.1))
      ≤ ∑' x : 𝔡.outlets (𝔡.routine u),
          if x = ⟨u, hu⟩ then (γ u ⟨u, Or.inr ⟨hne, rfl⟩⟩ : ℝ≥0∞) else 0 :=
        ENNReal.tsum_le_tsum fun x => by
          refine (heightChargedSum_succ_le_outlet γo n (by rw [pair_fst]; exact hk)
            (ch _) (hc _)).trans (le_of_eq ?_)
          rw [pair_fst, pair_snd_some x.2]
          by_cases hx : x = ⟨u, hu⟩
          · subst hx
            rw [if_pos rfl, if_pos rfl, hch]
            dsimp only
            rw [if_neg (show 𝔡.kind (𝔡.pair u (some u)).1.1 ≠ .ordinary by
              rw [pair_fst]; exact hne)]
            rw [dif_pos (by rw [pair_fst]; exact Or.inr ⟨hne, rfl⟩)]
            exact congrArg _ (hγeq' _ _ (pair_fst _ _) _ _)
          · rw [if_neg (fun h => hx (Subtype.ext (Option.some_injective _ h))), if_neg hx]
    _ = γ u ⟨u, Or.inr ⟨hne, rfl⟩⟩ := tsum_ite_eq _ _
    _ ≤ door u := by
        rw [hfix u, tsum_rows_mul_of_ne_ordinary h𝔣 Q hne]
        unfold CountableSkeleton.prodCharge
        exact le_self_add

/-- **One step of the charged sums at an ordinary vertex.** For the chain read from `Q`, and a
charge on the outcome skeleton at most the charge read from `γ` where the outcome table is positive,
at an ordinary vertex `u`: if the sum over the outcomes of the charged sums of height at most `n` is
at most the expected charge of `Q` at every vertex that `u` steps to, then the sum of height at most
`n + 1` is at most the expected charge at `u`. -/
private theorem tsum_heightChargedSum_succ_le_expectedCharge_ordinary
    (Q : (𝔠.everyOutletSkeleton h𝔣).ProperLaw)
    (γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0)
    (γo : ∀ R : (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).OutcomePair,
      (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeSkeleton.Production R → ℝ≥0)
    (hγo : ∀ R p, (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeTable R p ≠ 0 →
      γo R p ≤ everyOutletOutcomeCharge 𝔠 h𝔣 (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)) γ R p)
    (n : ℕ) {u : V}
    (hk : 𝔠.kind u = .ordinary)
    (ih : ∀ w, (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).transition u w ≠ 0 →
      ∑' x : (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outlets
          ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).routine w),
        heightChargedSum γo n ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).pair w (some x.1)) ≤
      (𝔠.everyOutletSkeleton h𝔣).expectedCharge γ Q.rows w) :
    ∑' x : (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outlets
          ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).routine u),
        heightChargedSum γo (n + 1)
          ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).pair u (some x.1)) ≤
      (𝔠.everyOutletSkeleton h𝔣).expectedCharge γ Q.rows u := by
  classical
  revert γo hγo ih
  set 𝔡 := 𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q) with h𝔡
  intro γo hγo ih
  set door := (𝔠.everyOutletSkeleton h𝔣).expectedCharge γ Q.rows
  have hfix : ∀ u, door u = ∑' p, Q.rows u p * (𝔠.everyOutletSkeleton h𝔣).prodCharge γ door p :=
    fun u => expectedCharge_eq_tsum_rows_mul_prodCharge γ Q.rows u
  set ch : 𝔡.OutcomePair → Option V → ℝ≥0 := fun R t =>
    if h : 𝔠.IsVertexStep R.1.1 (if 𝔡.kind R.1.1 = .ordinary then t.getD R.1.1 else R.1.1) then
      γ R.1.1 ⟨_, h⟩
    else 0 with hch
  have hc : ∀ R (p : 𝔡.outcomeSkeleton.Production R), 𝔡.outcomeTable R p ≠ 0 →
      γo R p ≤ ch R p.1 := fun R p hp => hγo R p hp
  have hγeq : ∀ a b w (hab : a = b) (h1 : 𝔠.IsVertexStep a w) (h2 : 𝔠.IsVertexStep b w),
      γ a ⟨w, h1⟩ = γ b ⟨w, h2⟩ := by
    intro a b w hab h1 h2
    subst hab
    rfl
  set cw : V → ℝ≥0∞ := fun w =>
    ((if h : 𝔠.IsVertexStep u w then γ u ⟨w, h⟩ else 0 : ℝ≥0) : ℝ≥0∞) with hcw
  calc ∑' x : 𝔡.outlets (𝔡.routine u), heightChargedSum γo (n + 1) (𝔡.pair u (some x.1))
      ≤ ∑' x : 𝔡.outlets (𝔡.routine u), ∑' w, 𝔡.transition u w *
          (cw w * 𝔡.outcomeTotal (𝔡.pair w (some x.1)) +
            heightChargedSum γo n (𝔡.pair w (some x.1))) :=
        ENNReal.tsum_le_tsum fun x => by
          refine (heightChargedSum_succ_le_ordinary γo n (by rw [pair_fst]; exact hk)
            (ch _) (hc _)).trans (le_of_eq ?_)
          rw [pair_fst, pair_snd_some x.2]
          refine tsum_congr fun w => ?_
          congr 3
          rw [hch, hcw]
          dsimp only
          rw [if_pos (show 𝔡.kind (𝔡.pair u (some x.1)).1.1 = .ordinary by
            rw [pair_fst]; exact hk)]
          simp only [Option.getD_some]
          by_cases hs : 𝔠.IsVertexStep u w
          · rw [dif_pos (by rw [pair_fst]; exact hs), dif_pos hs]
            exact congrArg _ (hγeq _ _ _ (pair_fst _ _) _ _)
          · rw [dif_neg (by rw [pair_fst]; exact hs), dif_neg hs]
    _ = ∑' w, 𝔡.transition u w * (cw w * ∑' x : 𝔡.outlets (𝔡.routine u),
          𝔡.outcomeTotal (𝔡.pair w (some x.1)) + ∑' x : 𝔡.outlets (𝔡.routine u),
          heightChargedSum γo n (𝔡.pair w (some x.1))) := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun w => ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ ≤ ∑' w, 𝔡.transition u w * (cw w + door w) :=
        ENNReal.tsum_le_tsum fun w => by
          by_cases hw : 𝔡.transition u w = 0
          · simp [hw]
          · have hr := 𝔡.transition_routine u hk w hw
            rw [tsum_outlets_congr_routine (𝔠 := 𝔡) hr,
              tsum_outlets_congr_routine (𝔠 := 𝔡) hr]
            gcongr
            · exact mul_le_of_le_one_right' (tsum_outcomeTotal_le_one w)
            · exact ih w hw
    _ = ∑' p, Q.rows u p * (𝔠.everyOutletSkeleton h𝔣).prodCharge γ door p := by
        rw [h𝔡, tsum_ofVertexLaw_transition_mul hk]
        refine tsum_congr fun p => ?_
        rw [prodCharge_everyOutletSkeleton_ordinary h𝔣 γ door hk p, hcw]
        dsimp only
        rw [dif_pos p.2]
        rfl
    _ = door u := (hfix u).symm

/-- **One step of the charged sums at a call vertex.** For the chain read from a law, and a charge
on the outcome skeleton at most the charge read from `γ` where the outcome table is positive, at a
call vertex `u`: if the sum over the outcomes of the charged sums of height at most `n` is at most
the expected charge of `Q` at the inlet and at the return vertex of every returnable outlet, then
the sum of height at most `n + 1` is at most the expected charge at `u`. -/
private theorem tsum_heightChargedSum_succ_le_expectedCharge_call
    (Q : (𝔠.everyOutletSkeleton h𝔣).ProperLaw)
    (γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0)
    (Q' : 𝔠.vertexSkeleton.ProperLaw)
    (γo : ∀ R : (𝔠.ofVertexLaw Q').OutcomePair,
      (𝔠.ofVertexLaw Q').outcomeSkeleton.Production R → ℝ≥0)
    (hγo : ∀ R p, (𝔠.ofVertexLaw Q').outcomeTable R p ≠ 0 →
      γo R p ≤ everyOutletOutcomeCharge 𝔠 h𝔣 (𝔠.ofVertexLaw Q') γ R p)
    (n : ℕ) {u : V}
    (hk : 𝔠.kind u = .call)
    (ihc : ∑' x : (𝔠.ofVertexLaw Q').outlets ((𝔠.ofVertexLaw Q').routine (𝔠.inlet u)),
        heightChargedSum γo n ((𝔠.ofVertexLaw Q').pair (𝔠.inlet u) (some x.1)) ≤
      (𝔠.everyOutletSkeleton h𝔣).expectedCharge γ Q.rows (𝔠.inlet u))
    (ihr : ∀ y ∈ (h𝔣 u hk).toFinset,
      ∑' x : (𝔠.ofVertexLaw Q').outlets ((𝔠.ofVertexLaw Q').routine (𝔠.returnVertex u y)),
        heightChargedSum γo n ((𝔠.ofVertexLaw Q').pair (𝔠.returnVertex u y) (some x.1)) ≤
      (𝔠.everyOutletSkeleton h𝔣).expectedCharge γ Q.rows (𝔠.returnVertex u y)) :
    ∑' x : (𝔠.ofVertexLaw Q').outlets ((𝔠.ofVertexLaw Q').routine u),
        heightChargedSum γo (n + 1) ((𝔠.ofVertexLaw Q').pair u (some x.1)) ≤
      (𝔠.everyOutletSkeleton h𝔣).expectedCharge γ Q.rows u := by
  classical
  revert γo hγo ihc ihr
  set 𝔡 := 𝔠.ofVertexLaw Q'
  intro γo hγo ihc ihr
  set door := (𝔠.everyOutletSkeleton h𝔣).expectedCharge γ Q.rows
  have hfix : ∀ u, door u = ∑' p, Q.rows u p * (𝔠.everyOutletSkeleton h𝔣).prodCharge γ door p :=
    fun u => expectedCharge_eq_tsum_rows_mul_prodCharge γ Q.rows u
  set ch : 𝔡.OutcomePair → Option V → ℝ≥0 := fun R t =>
    if h : 𝔠.IsVertexStep R.1.1 (if 𝔡.kind R.1.1 = .ordinary then t.getD R.1.1 else R.1.1) then
      γ R.1.1 ⟨_, h⟩
    else 0 with hch
  have hc : ∀ R (p : 𝔡.outcomeSkeleton.Production R), 𝔡.outcomeTable R p ≠ 0 →
      γo R p ≤ ch R p.1 := fun R p hp => hγo R p hp
  have hγeq' : ∀ a b (hab : a = b) (h1 : 𝔠.IsVertexStep a a) (h2 : 𝔠.IsVertexStep b b),
      γ a ⟨a, h1⟩ = γ b ⟨b, h2⟩ := by
    intro a b hab h1 h2
    subst hab
    rfl
  have hZ1 : ∀ u (x : 𝔡.outlets (𝔡.routine u)), 𝔡.outcomeTotal (𝔡.pair u (some x.1)) ≤ 1 :=
    fun u x => (ENNReal.le_tsum x).trans (tsum_outcomeTotal_le_one u)
  have hne : 𝔠.kind u ≠ .ordinary := by rw [hk]; decide
  set g0 : ℝ≥0∞ := ((γ u ⟨u, Or.inr ⟨hne, rfl⟩⟩ : ℝ≥0) : ℝ≥0∞) with hg0
  set il := 𝔠.inlet u
  have hmem : ∀ x' : 𝔡.outlets (𝔡.routine (𝔡.inlet u)),
      𝔡.outcomeTotal (𝔡.pair (𝔡.inlet u) (some x'.1)) ≠ 0 →
        x'.1 ∈ (h𝔣 u hk).toFinset := fun x' hx' => by
    rw [Set.Finite.mem_toFinset]
    exact (canReturnBy_of_outcomeTotal_ne_zero hx').of_ofVertexLaw
  calc ∑' x : 𝔡.outlets (𝔡.routine u), heightChargedSum γo (n + 1) (𝔡.pair u (some x.1))
      ≤ ∑' x : 𝔡.outlets (𝔡.routine u), ∑' x' : 𝔡.outlets (𝔡.routine (𝔡.inlet u)),
          (g0 * (𝔡.outcomeTotal (𝔡.pair (𝔡.inlet u) (some x'.1)) *
              𝔡.outcomeTotal (𝔡.pair (𝔡.returnVertex u x'.1) (some x.1))) +
            (heightChargedSum γo n (𝔡.pair (𝔡.inlet u) (some x'.1)) *
                𝔡.outcomeTotal (𝔡.pair (𝔡.returnVertex u x'.1) (some x.1)) +
              𝔡.outcomeTotal (𝔡.pair (𝔡.inlet u) (some x'.1)) *
                heightChargedSum γo n (𝔡.pair (𝔡.returnVertex u x'.1) (some x.1)))) :=
        ENNReal.tsum_le_tsum fun x => by
          refine (heightChargedSum_succ_le_call γo n (by rw [pair_fst]; exact hk)
            (by rw [pair_snd_some x.2]; simp) (ch _) (hc _)).trans (le_of_eq ?_)
          rw [pair_fst, pair_snd_some x.2]
          refine tsum_congr fun x' => ?_
          congr 2
          rw [hch, hg0]
          dsimp only
          rw [if_neg (show 𝔡.kind (𝔡.pair u (some x.1)).1.1 ≠ .ordinary by
            rw [pair_fst]; exact hne)]
          rw [dif_pos (by rw [pair_fst]; exact Or.inr ⟨hne, rfl⟩)]
          exact congrArg _ (hγeq' _ _ (pair_fst _ _) _ _)
    _ = ∑' x' : 𝔡.outlets (𝔡.routine (𝔡.inlet u)),
          (g0 * 𝔡.outcomeTotal (𝔡.pair (𝔡.inlet u) (some x'.1)) *
              ∑' x : 𝔡.outlets (𝔡.routine u),
                𝔡.outcomeTotal (𝔡.pair (𝔡.returnVertex u x'.1) (some x.1)) +
            (heightChargedSum γo n (𝔡.pair (𝔡.inlet u) (some x'.1)) *
                ∑' x : 𝔡.outlets (𝔡.routine u),
                  𝔡.outcomeTotal (𝔡.pair (𝔡.returnVertex u x'.1) (some x.1)) +
              𝔡.outcomeTotal (𝔡.pair (𝔡.inlet u) (some x'.1)) *
                ∑' x : 𝔡.outlets (𝔡.routine u),
                  heightChargedSum γo n (𝔡.pair (𝔡.returnVertex u x'.1) (some x.1)))) := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun x' => ?_
        rw [ENNReal.tsum_add, ENNReal.tsum_add]
        simp only [ENNReal.tsum_mul_left, mul_assoc]
    _ ≤ ∑' x' : 𝔡.outlets (𝔡.routine (𝔡.inlet u)),
          (g0 * 𝔡.outcomeTotal (𝔡.pair (𝔡.inlet u) (some x'.1)) +
            (heightChargedSum γo n (𝔡.pair (𝔡.inlet u) (some x'.1)) +
              (if x'.1 ∈ (h𝔣 u hk).toFinset then door (𝔠.returnVertex u x'.1) else 0))) :=
        ENNReal.tsum_le_tsum fun x' => by
          have hr := routine_returnVertex (𝔠 := 𝔡) hk x'.2
          rw [tsum_outlets_congr_routine (𝔠 := 𝔡) hr,
            tsum_outlets_congr_routine (𝔠 := 𝔡) hr]
          refine add_le_add (mul_le_of_le_one_right' (tsum_outcomeTotal_le_one _))
            (add_le_add (mul_le_of_le_one_right' (tsum_outcomeTotal_le_one _)) ?_)
          by_cases hx' : 𝔡.outcomeTotal (𝔡.pair (𝔡.inlet u) (some x'.1)) = 0
          · simp [hx']
          · rw [if_pos (hmem x' hx')]
            exact (mul_le_of_le_one_left' (hZ1 _ x')).trans (ihr _ (hmem x' hx'))
    _ ≤ g0 * 1 + (door (𝔠.inlet u) +
          ∑ y ∈ (h𝔣 u hk).toFinset, door (𝔠.returnVertex u y)) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left]
        gcongr
        · exact tsum_outcomeTotal_le_one _
        · exact ihc
        · calc ∑' x' : 𝔡.outlets (𝔡.routine (𝔡.inlet u)),
                (if x'.1 ∈ (h𝔣 u hk).toFinset then door (𝔠.returnVertex u x'.1) else 0)
              ≤ ∑' y : V, (if y ∈ (h𝔣 u hk).toFinset then door (𝔠.returnVertex u y)
                  else 0) :=
                ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
                  (fun y => if y ∈ (h𝔣 u hk).toFinset then door (𝔠.returnVertex u y) else 0)
            _ = ∑ y ∈ (h𝔣 u hk).toFinset, door (𝔠.returnVertex u y) := by
                rw [tsum_eq_sum (s := (h𝔣 u hk).toFinset) fun y hy => if_neg hy]
                exact Finset.sum_congr rfl fun y hy => if_pos hy
    _ = door u := by
        rw [hfix u, tsum_rows_mul_of_ne_ordinary h𝔣 Q hne, mul_one]
        exact (prodCharge_everyOutletSkeleton_call h𝔣 γ door hk _).symm

/-- **The comparison of the charge on returning with the expected charge at every outlet**, for a
charge on the outcome skeleton bounded by the charge read from `γ` wherever the outcome table is
positive. For every law `Q` on the vertex skeleton at every outlet, the sum over the outlets `x` and
the finite derivations from `(v, x)` of the chain read from `Q` of mass times accumulated charge is
at most the expected charge of `Q` at `v`. Here every call has finitely many returnable outlets. -/
theorem tsum_tsum_derivMass_mul_accumulatedCharge_le_of_le_everyOutlet
    (Q : (𝔠.everyOutletSkeleton h𝔣).ProperLaw)
    (γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0)
    (γo : ∀ R : (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).OutcomePair,
      (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeSkeleton.Production R → ℝ≥0)
    (hγo : ∀ R p, (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeTable R p ≠ 0 →
      γo R p ≤ everyOutletOutcomeCharge 𝔠 h𝔣 (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)) γ R p)
    (v : V) :
    ∑' x : (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outlets
        ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).routine v),
      ∑' τ : (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeSkeleton.Derivation
          ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).pair v (some x.1)),
        (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeSkeleton.derivMass
          (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeTable τ *
          τ.accumulatedCharge γo ≤
      (𝔠.everyOutletSkeleton h𝔣).expectedCharge γ Q.rows v := by
  classical
  revert γo hγo v
  set 𝔡 := 𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)
  intro γo hγo v
  have key : ∀ n u, ∑' x : 𝔡.outlets (𝔡.routine u),
      heightChargedSum γo n (𝔡.pair u (some x.1)) ≤
        (𝔠.everyOutletSkeleton h𝔣).expectedCharge γ Q.rows u := by
    intro n
    induction n with
    | zero =>
      intro u
      refine le_of_eq_of_le (ENNReal.tsum_eq_zero.mpr fun x => ?_) zero_le
      exact ENNReal.tsum_eq_zero.mpr fun τ => if_neg (Nat.not_le.mpr τ.one_le_height)
    | succ n ih =>
      intro u
      rcases hk : 𝔠.kind u with _ | _ | _
      · exact tsum_heightChargedSum_succ_le_expectedCharge_outlet h𝔣 Q γ _ γo hγo n hk
      · exact tsum_heightChargedSum_succ_le_expectedCharge_ordinary h𝔣 Q γ γo hγo n hk
          fun w _ => ih w
      · exact tsum_heightChargedSum_succ_le_expectedCharge_call h𝔣 Q γ _ γo hγo n hk (ih _)
          fun y _ => ih _
  have hmono : ∀ R : 𝔡.OutcomePair, Monotone fun n => heightChargedSum γo n R :=
    fun R m k hmk => ENNReal.tsum_le_tsum fun τ => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans hmk) h2
      · exact zero_le
      · exact le_rfl
  calc _ = ∑' x : 𝔡.outlets (𝔡.routine v), ⨆ n, heightChargedSum γo n (𝔡.pair v (some x.1)) :=
        tsum_congr fun x => tsum_eq_iSup_tsum_ite_height_le _
    _ = ⨆ n, ∑' x : 𝔡.outlets (𝔡.routine v), heightChargedSum γo n (𝔡.pair v (some x.1)) :=
        ENNReal.tsum_iSup_of_monotone fun x => hmono _
    _ ≤ _ := iSup_le fun n => key n v

/-- **Every production of the outcome skeleton of the chain read from a law reads a vertex
production of the chain**: the junk branch of `RecursiveMarkovChain.everyOutletOutcomeCharge` is
never met there. -/
theorem isVertexStep_outcomeTarget_ofVertexLaw (Q' : 𝔠.vertexSkeleton.ProperLaw)
    (R : (𝔠.ofVertexLaw Q').OutcomePair) (p : (𝔠.ofVertexLaw Q').outcomeSkeleton.Production R) :
    𝔠.IsVertexStep R.1.1
      (if (𝔠.ofVertexLaw Q').kind R.1.1 = .ordinary then p.1.getD R.1.1 else R.1.1) := by
  by_cases hk : (𝔠.ofVertexLaw Q').kind R.1.1 = .ordinary
  · obtain ⟨w, hp, hw, -⟩ := outcomeTable_ordinary hk p
    rw [if_pos hk, hp, Option.getD_some]
    exact isVertexStep_of_ofVertexLaw_transition_ne_zero hk hw
  · rw [if_neg hk]
    exact Or.inr ⟨hk, rfl⟩

/-- On the chain read from a law, the charge read on the outcome skeleton is the charge of the
vertex production each production reads. Here every call has finitely many returnable outlets. -/
theorem everyOutletOutcomeCharge_ofVertexLaw (Q' : 𝔠.vertexSkeleton.ProperLaw)
    (γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0)
    (R : (𝔠.ofVertexLaw Q').OutcomePair) (p : (𝔠.ofVertexLaw Q').outcomeSkeleton.Production R) :
    everyOutletOutcomeCharge 𝔠 h𝔣 (𝔠.ofVertexLaw Q') γ R p =
      γ R.1.1 ⟨_, isVertexStep_outcomeTarget_ofVertexLaw Q' R p⟩ :=
  dif_pos _

/-- **The comparison of the charge on returning with the expected charge at every outlet.** For
every law `Q` on the vertex skeleton at every outlet and every charge `γ` on it, the expected charge
carried by the runs of the chain read from `Q` that return (each visit at the charge of the vertex
production it takes) is at most the expected charge of `Q`. Here every call has finitely many
returnable outlets. -/
theorem tsum_tsum_derivMass_mul_accumulatedCharge_le_everyOutlet
    (Q : (𝔠.everyOutletSkeleton h𝔣).ProperLaw)
    (γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0) (v : V) :
    ∑' x : (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outlets
        ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).routine v),
      ∑' τ : (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeSkeleton.Derivation
          ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).pair v (some x.1)),
        (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeSkeleton.derivMass
          (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeTable τ *
          τ.accumulatedCharge
            (everyOutletOutcomeCharge 𝔠 h𝔣 (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)) γ) ≤
      (𝔠.everyOutletSkeleton h𝔣).expectedCharge γ Q.rows v :=
  tsum_tsum_derivMass_mul_accumulatedCharge_le_of_le_everyOutlet h𝔣 Q γ _ (fun _ _ _ => le_rfl) v

/-- **The expected number of visits on returning is at most the expected size at every outlet.** For
every law `Q` on the vertex skeleton at every outlet, the sum over the outlets and the finite
derivations of the chain read from `Q` of mass times number of nodes is at most the expected size of
`Q`. Here every call has finitely many returnable outlets. -/
theorem tsum_tsum_derivMass_mul_nodeCount_le_everyOutlet
    (Q : (𝔠.everyOutletSkeleton h𝔣).ProperLaw) (v : V) :
    ∑' x : (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outlets
        ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).routine v),
      ∑' τ : (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeSkeleton.Derivation
          ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).pair v (some x.1)),
        (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeSkeleton.derivMass
          (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeTable τ * (τ.nodeCount : ℝ≥0∞) ≤
      (𝔠.everyOutletSkeleton h𝔣).expectedSize Q.rows v := by
  rw [← expectedCharge_unitCharge]
  simp only [← Derivation.accumulatedCharge_unitCharge]
  refine tsum_tsum_derivMass_mul_accumulatedCharge_le_of_le_everyOutlet h𝔣 Q _ _
    (fun R p _ => ?_) v
  rw [everyOutletOutcomeCharge_ofVertexLaw]
  exact le_rfl

/-- **The comparison at every outlet**: for every law `Q` on the vertex skeleton at every outlet,
its finishing probabilities are at most the probability that the chain read from `Q` returns, and
for every charge the expected charge carried by the returning runs is at most the expected charge of
`Q`. Here every call has finitely many returnable outlets. -/
theorem ofVertexLaw_everyOutlet_compare (Q : (𝔠.everyOutletSkeleton h𝔣).ProperLaw)
    (γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0) (v : V) :
    (𝔠.everyOutletSkeleton h𝔣).extinctionVector Q.rows v ≤
      ∑' x : (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outlets
          ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).routine v),
        (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeTotal
          ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).pair v (some x.1)) ∧
    ∑' x : (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outlets
        ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).routine v),
      ∑' τ : (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeSkeleton.Derivation
          ((𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).pair v (some x.1)),
        (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeSkeleton.derivMass
          (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)).outcomeTable τ *
          τ.accumulatedCharge
            (everyOutletOutcomeCharge 𝔠 h𝔣 (𝔠.ofVertexLaw (everyOutletLawToVertex 𝔠 h𝔣 Q)) γ) ≤
      (𝔠.everyOutletSkeleton h𝔣).expectedCharge γ Q.rows v :=
  ⟨extinctionVector_le_tsum_outcomeTotal_everyOutlet h𝔣 Q v,
    tsum_tsum_derivMass_mul_accumulatedCharge_le_everyOutlet h𝔣 Q γ v⟩

end RecursiveMarkovChain

end PricedGrammars
