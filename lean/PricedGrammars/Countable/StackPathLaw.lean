/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.ChainPathLaw
public import PricedGrammars.Countable.StackRun

/-!
# The path law of the run on stacks, and the expected number of steps until the stack is empty

A proper law on a countable skeleton is run on a stack of pending rules: the rule at the top is
replaced by the references of a drawn production, and the empty stack stays empty. This module makes
the run a law on the sequences of stacks. The number of steps until the stack is empty is then a
random variable, and its expectation from the stack `[R]` is the expected size of a derivation from
`R`.

## Main definitions

* `CountableSkeleton.stackMove` — one step of the run on stacks.
* `CountableSkeleton.stackPathLaw` — the law of the run, on the sequences of stacks.
* `CountableSkeleton.stepsToEmpty` — the number of steps until the stack is empty.

## Main results

* `CountableSkeleton.lintegral_stepsToEmpty` — the expected number of steps until the stack is empty
  is the expected size.
* `CountableSkeleton.tsum_stackRun_eq_stackMoveKernel_pow` — the law of the run at each time is that
  of `CountableSkeleton.stackRun` with the accumulated charge forgotten.
* `CountableSkeleton.stackPathLaw_eval_eq_tsum_stackRun` — the same read on the path law, from any
  stack.

## Modeling decisions

* The order of the references is a parameter `refs`, with the hypothesis that `refs R p` lists the
  reference multiset of `p`, as for `CountableSkeleton.stackRun`.
* The charge is not carried by the state: the number of steps does not read it.
* The number of steps is the least time at which the stack is empty, and `∞` where there is none.

## Scope

The statements on the path law ask that the rules be countable, as the path law of a kernel is used
here on countably many states; the laws at each time are compared at any set of rules. The charge
accumulated until the stack is empty is not treated here.

## Tags

countable skeleton, stack, pushdown, path law, expected size, number of steps
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open NonnegKernel

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {refs : ∀ R, G.Production R → List V}

/-- **One step of a law on stacks**: the empty stack stays; from `R :: s` a production of `R` is
drawn by the law and its references take the place of `R`. -/
def stackMove (Q : G.ProperLaw) (refs : ∀ R, G.Production R → List V) : List V → PMF (List V)
  | [] => PMF.pure []
  | R :: s => (Q.productionLaw R).map fun p => refs R p ++ s

/-- The kernel of the chain on stacks: the probabilities of `CountableSkeleton.stackMove`. -/
def stackMoveKernel (Q : G.ProperLaw) (refs : ∀ R, G.Production R → List V) :
    NonnegKernel (List V) := fun s t => stackMove Q refs s t

theorem isSubstochastic_stackMoveKernel (Q : G.ProperLaw) :
    IsSubstochastic (stackMoveKernel Q refs) := fun s => (stackMove Q refs s).tsum_coe.le

/-- **The law of the run on stacks**: the path law of the Markov chain on stacks from the stack `s`.
Each of its rows is a probability law, and the value `none`, a stopped path, is there only because
`NonnegKernel.pathLaw` has it. The charge that
`CountableSkeleton.stackRun` accumulates is left out, and the law at each time is that of
`CountableSkeleton.stackRun` with the charge forgotten
(`CountableSkeleton.tsum_stackRun_eq_stackMoveKernel_pow`). -/
def stackPathLaw (Q : G.ProperLaw) (refs : ∀ R, G.Production R → List V) (s : List V) :
    Measure (ℕ → Option (List V)) :=
  pathLaw (stackMoveKernel Q refs) (isSubstochastic_stackMoveKernel Q) (Measure.dirac (some s))

/-- **The number of steps until the stack is empty**, `∞` if it never is. -/
def stepsToEmpty (ω : ℕ → Option (List V)) : ℝ≥0∞ := ⨅ (n : ℕ) (_ : ω n = some []), (n : ℝ≥0∞)

/-- **The run with its charge forgotten**: the probability that `CountableSkeleton.stackRun` is at
the stack `t` at the time `n`, with any accumulated charge, is an entry of the `n`-th power of the
kernel on stacks. -/
theorem tsum_stackRun_eq_stackMoveKernel_pow (Q : G.ProperLaw) (n : ℕ) : ∀ z : List V × ℝ≥0∞, ∀ t,
    ∑' g, stackRun Q γ refs n z (t, g) = (stackMoveKernel Q refs ^ n) z.1 t := by
  classical
  induction n with
  | zero =>
    rintro ⟨s, g₀⟩ t
    simp only [stackRun, pow_zero, NonnegKernel.one_apply, PMF.pure_apply, Prod.mk.injEq]
    by_cases h : t = s
    · subst h; simp
    · simp [h, Ne.symm h]
  | succ n ih =>
    rintro ⟨s, g₀⟩ t
    simp only [stackRun, PMF.bind_apply]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, ih]
    rw [pow_succ', NonnegKernel.mul_apply]
    have h : ∀ F : List V → ℝ≥0∞, ∑' z, stackStep Q γ refs (s, g₀) z * F z.1 =
        ∑' u, stackMoveKernel Q refs s u * F u := fun F => by
      cases s with
      | nil =>
        simp only [stackStep, stackMoveKernel, stackMove, PMF.pure_apply]
        rw [tsum_eq_single (([] : List V), g₀) fun z hz => by rw [if_neg hz, zero_mul],
          tsum_eq_single ([] : List V) fun z hz => by rw [if_neg hz, zero_mul]]
        simp
      | cons R s =>
        simp only [stackStep, stackMoveKernel, stackMove, PMF.map_apply]
        simp_rw [← ENNReal.tsum_mul_right]
        rw [ENNReal.tsum_comm, ENNReal.tsum_comm (α := List V)]
        refine tsum_congr fun p => ?_
        rw [tsum_eq_single (refs R p ++ s, g₀ + γ R p) fun z hz => by rw [if_neg hz, zero_mul],
          tsum_eq_single (refs R p ++ s) fun z hz => by rw [if_neg hz, zero_mul]]
        simp
    exact h fun u => (stackMoveKernel Q refs ^ n) u t

variable [Countable V]

/-- Almost surely the stack stays empty once it is empty. -/
theorem ae_stackPathLaw_nil (Q : G.ProperLaw) (s : List V) :
    ∀ᵐ ω ∂stackPathLaw Q refs s, ∀ n, ω n = some [] → ω (n + 1) = some [] := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  have hB : MeasurableSet {ω : ℕ → Option (List V) | ω 1 ≠ some []} :=
    (measurable_pi_apply 1 : Measurable fun ω : ℕ → Option (List V) => ω 1)
      (MeasurableSet.of_discrete (s := ({some []}ᶜ : Set (Option (List V)))))
  have h := pathLaw_eval_eq_inter_shift (isSubstochastic_stackMoveKernel (refs := refs) Q)
    (Measure.dirac (some s)) n (some []) hB
  have h1 : pathLaw (stackMoveKernel Q refs) (isSubstochastic_stackMoveKernel Q)
      (Measure.dirac (some [])) {ω | ω 1 = some []} = 1 := by
    rw [pathLaw_dirac_some_eval_eq_some, pow_one]
    simp [stackMoveKernel, stackMove]
  have h2 : pathLaw (stackMoveKernel Q refs) (isSubstochastic_stackMoveKernel Q)
      (Measure.dirac (some [])) {ω | ω 1 ≠ some []} = 0 :=
    (prob_compl_eq_zero_iff (measurable_pi_apply 1 (measurableSet_singleton _))).2 h1
  rw [h2, mul_zero] at h
  refine (congrArg _ (Set.ext fun ω => ?_)).trans h
  simp

/-- **The expected number of steps until the stack is empty** is the expected size: from the stack
`[R]`, with the references put on the stack in any fixed order, it is the expected number of nodes
of a derivation from `R` under the law. Both are infinite where the stack may never be empty
(`CountableSkeleton.extinctionVector_eq_one_of_expectedSize_ne_top`). -/
theorem lintegral_stepsToEmpty (Q : G.ProperLaw)
    (hrefs : ∀ R p, Finsupp.toMultiset (G.mult R p) = ↑(refs R p)) (R : V) :
    ∫⁻ ω, stepsToEmpty ω ∂stackPathLaw Q refs [R] = G.expectedSize Q.rows R := by
  classical
  have : IsProbabilityMeasure (stackPathLaw Q refs [R]) := by unfold stackPathLaw; infer_instance
  have hm : ∀ n, MeasurableSet {ω : ℕ → Option (List V) | ω n = some []} := fun n =>
    measurable_pi_apply n (measurableSet_singleton _)
  have h1 : ∀ᵐ ω ∂stackPathLaw Q refs [R], stepsToEmpty ω =
      ∑' n, ({ω : ℕ → Option (List V) | ω n = some []}ᶜ).indicator 1 ω := by
    filter_upwards [ae_stackPathLaw_nil Q [R]] with ω hω
    have hmono : ∀ {n m}, n ≤ m → ω n = some [] → ω m = some [] := fun {n m} hnm h => by
      induction hnm with
      | refl => exact h
      | step _ ih => exact hω _ ih
    by_cases he : ∃ n, ω n = some []
    · have h2 : ∀ n, ω n = some [] ↔ Nat.find he ≤ n := fun n =>
        ⟨fun h => Nat.find_min' he h, fun h => hmono h (Nat.find_spec he)⟩
      have h3 : stepsToEmpty ω = (Nat.find he : ℝ≥0∞) := by
        refine le_antisymm (iInf₂_le (Nat.find he) (Nat.find_spec he)) (le_iInf₂ fun n hn => ?_)
        exact Nat.cast_le.2 ((h2 n).1 hn)
      rw [h3, tsum_eq_sum (s := Finset.range (Nat.find he)) fun n hn => ?_]
      · rw [Finset.sum_congr rfl fun n hn => Set.indicator_of_mem (?_ : ω ∈ _) _]
        · simp
        · rw [Set.mem_compl_iff, Set.mem_ofPred_eq, h2]
          simpa using hn
      · refine Set.indicator_of_notMem ?_ _
        rw [Set.mem_compl_iff, not_not, Set.mem_ofPred_eq, h2]
        simpa using hn
    · push Not at he
      have h3 : stepsToEmpty ω = ⊤ := by simp [stepsToEmpty, he]
      rw [h3, tsum_congr fun n => Set.indicator_of_mem (he n : ω ∈ _) _]
      simp
  rw [lintegral_congr_ae h1, lintegral_tsum fun n =>
    (measurable_one.indicator (hm n).compl).aemeasurable,
    ← tsum_one_sub_tsum_stackRun_nil (Q := Q) (γ := fun _ _ => 0) hrefs R]
  refine tsum_congr fun n => ?_
  rw [lintegral_indicator_one (hm n).compl, prob_compl_eq_one_sub (hm n),
    tsum_stackRun_eq_stackMoveKernel_pow]
  exact congrArg (1 - ·) (pathLaw_dirac_some_eval_eq_some _ n [R] [])

/-- **The path law at one time**: the run from the stack `s`, read as a random sequence, is at the
stack `t` after `n` steps with the probability that `CountableSkeleton.stackRun` is there with any
accumulated charge. -/
theorem stackPathLaw_eval_eq_tsum_stackRun (Q : G.ProperLaw) (n : ℕ) (s t : List V) :
    stackPathLaw Q refs s {ω | ω n = some t} = ∑' g, stackRun Q γ refs n (s, 0) (t, g) :=
  (pathLaw_dirac_some_eval_eq_some _ n s t).trans
    (tsum_stackRun_eq_stackMoveKernel_pow Q n (s, 0) t).symm

end CountableSkeleton

end PricedGrammars
