/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.ChainPathLaw
public import PricedGrammars.Countable.RecursiveMarkovChain
import PricedGrammars.Classical.NonnegKernel.MartinExitLaw
import PricedGrammars.Classical.NonnegKernel.TerminalStates
import PricedGrammars.Countable.RecursiveMarkovChainOutcomes
import PricedGrammars.Countable.RecursiveMarkovChainVertexLaw

/-!
# A recursive Markov chain run on its stack: the return probabilities

Let `𝔠` be a recursive Markov chain on countably many vertices. A *stack configuration* is the list
of the pending call vertices, innermost first, and the current vertex. The run moves along the row
at an ordinary vertex; a call vertex is pushed on the stack and the run goes to its inlet; at an
outlet the innermost pending call is popped and the run goes to its return vertex for that outlet;
at an outlet with no call pending the run has *returned* and stops. This module builds the run as a
Markov chain on stack configurations and proves that its probabilities of returning by each outlet
are the least solution of the chain's system of equations.

## Main definitions

* `RecursiveMarkovChain.stackKernel` — the transition kernel on stack configurations.
* `RecursiveMarkovChain.stackRun` — the law of the run from a vertex with no call pending.
* `RecursiveMarkovChain.returnPathsBy`, `RecursiveMarkovChain.returnPaths` — the paths that come to
  the vertex `x`, to an outlet, with no call pending.
* `RecursiveMarkovChain.IsReturnSolution` — the chain's system of equations in the unknowns `s v x`,
  `x` an outlet of the routine of `v`.

## Main results

* `RecursiveMarkovChain.stackRun_returnPathsBy` — the run from `v` returns by the outlet `x` of its
  routine with probability the tree total of the outcome table at `(v, x)`.
* `RecursiveMarkovChain.stackRun_returnPathsBy_least` — these probabilities solve the chain's system
  of equations, and lie below every solution in `[0, ∞]`.
* `RecursiveMarkovChain.stackRun_returnPaths`, `RecursiveMarkovChain.stackRun_compl_returnPaths`,
  `RecursiveMarkovChain.stackRun_returnPaths_eq_one_iff` — the run returns with the sum of these
  probabilities over the outlets; the probability that it does not return is the no-return outcome
  probability.
* `RecursiveMarkovChain.tsum_stackKernel` — the rows of the kernel sum to one, except at an outlet
  with no call pending, where the row is zero.
* `RecursiveMarkovChain.ae_stackRun_ne_none` — almost surely, a run that does not return never
  stops.
* `RecursiveMarkovChain.stackRun_returnPaths_eq_extinctionVector` — with at most one outlet in every
  routine, the run returns with the finishing probability of the vertex law.

## Modeling decisions

* **Configurations.** A configuration is `(σ, v) : List V × V`: `σ` the pending call vertices, the
  innermost at the head, and `v` the current vertex. A path is a sequence of optional
  configurations (`NonnegKernel.pathLaw`), `none` from the step after the run has returned.
* **One step per vertex.** The step from a call vertex to its inlet and the step from an outlet to
  the return vertex each take one unit of time.
* **Returning** is coming to an outlet with the empty stack. The outlet is then an outlet of the
  start vertex's routine, up to an event of probability zero
  (`RecursiveMarkovChain.green_stackKernel_of_notMem`).
* **The system of equations** constrains `s v x` only where `x` is an outlet of the routine of `v`;
  the least solution is read there.
* The rows are read from the chain; none is formed or changed.

## Scope

* The vertices are countable (`[Countable V]`); routines may have infinitely many outlets.
* The equality with the finishing probability assumes at most one outlet in every routine
  (`RecursiveMarkovChain.AtMostOneOutlet`). Without it the equality fails at the chain of
  `RecursiveMarkovChain.ChosenOutletWitness.exists_returnPaths_lt_extinct`.
* The law of the number of steps to return, the height of the stack and averages along a run that
  does not return are not treated here.

## References

* K. Etessami, M. Yannakakis, Recursive Markov chains, stochastic grammars, and monotone systems
  of nonlinear equations, J. ACM 56(1), 2009.

## Tags

recursive Markov chain, stack configuration, run, return probability, least solution, outlet
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace PricedGrammars

namespace RecursiveMarkovChain

open NonnegKernel

variable {V : Type*} {Rt : Type*} (𝔠 : RecursiveMarkovChain V Rt)

/-! ### One step on stack configurations -/

open scoped Classical in
/-- **One step of the run on stack configurations**: a configuration is the list of the pending
call vertices, innermost first, and the current vertex. An ordinary vertex steps along its row; a
call vertex is pushed and the run goes to its inlet; an outlet pops the innermost pending call and
goes to its return vertex; at an outlet with no call pending the run has returned and the row is
zero. -/
def stackKernel : NonnegKernel (List V × V) := fun a b =>
  match 𝔠.kind a.2 with
  | .ordinary => if b.1 = a.1 then 𝔠.transition a.2 b.2 else 0
  | .call => if b = (a.2 :: a.1, 𝔠.inlet a.2) then 1 else 0
  | .outlet => match a.1 with
    | [] => 0
    | c :: σ => if b = (σ, 𝔠.returnVertex c a.2) then 1 else 0

variable {𝔠}

theorem stackKernel_smul_ordinary {v : V} (h : 𝔠.kind v = .ordinary) (σ : List V)
    (y : List V × V → ℝ≥0∞) :
    (𝔠.stackKernel • y) (σ, v) = ∑' w, 𝔠.transition v w * y (σ, w) := by
  rw [NonnegKernel.smul_apply, ENNReal.tsum_prod', tsum_eq_single σ]
  · simp [stackKernel, h]
  · intro τ hτ; simp [stackKernel, h, hτ]

theorem stackKernel_smul_call {c : V} (h : 𝔠.kind c = .call) (σ : List V)
    (y : List V × V → ℝ≥0∞) :
    (𝔠.stackKernel • y) (σ, c) = y (c :: σ, 𝔠.inlet c) := by
  rw [NonnegKernel.smul_apply, tsum_eq_single (c :: σ, 𝔠.inlet c)]
  · simp [stackKernel, h]
  · intro b hb; simp [stackKernel, h, hb]

theorem stackKernel_smul_outlet_nil {x : V} (h : 𝔠.kind x = .outlet) (y : List V × V → ℝ≥0∞) :
    (𝔠.stackKernel • y) ([], x) = 0 := by
  rw [NonnegKernel.smul_apply]; simp [stackKernel, h]

theorem stackKernel_smul_outlet_cons {x : V} (h : 𝔠.kind x = .outlet) (c : V) (σ : List V)
    (y : List V × V → ℝ≥0∞) :
    (𝔠.stackKernel • y) (c :: σ, x) = y (σ, 𝔠.returnVertex c x) := by
  rw [NonnegKernel.smul_apply, tsum_eq_single (σ, 𝔠.returnVertex c x)]
  · simp [stackKernel, h]
  · intro b hb; simp [stackKernel, h, hb]

/-- **The rows of the kernel**: the row of a configuration sums to zero at an outlet with no call
pending, and to one at every other configuration. -/
theorem tsum_stackKernel (a : List V × V) :
    (a.1 = [] ∧ 𝔠.kind a.2 = .outlet → ∑' b, 𝔠.stackKernel a b = 0) ∧
      (¬ (a.1 = [] ∧ 𝔠.kind a.2 = .outlet) → ∑' b, 𝔠.stackKernel a b = 1) := by
  obtain ⟨σ, v⟩ := a
  have h1 : ∑' b, 𝔠.stackKernel (σ, v) b = (𝔠.stackKernel • fun _ => 1) (σ, v) := by
    rw [NonnegKernel.smul_apply]; simp
  rw [h1]
  rcases h : 𝔠.kind v with _ | _ | _
  · cases σ with
    | nil => exact ⟨fun _ => stackKernel_smul_outlet_nil h _, fun hn => absurd ⟨rfl, rfl⟩ hn⟩
    | cons c σ =>
      exact ⟨fun hn => absurd hn.1 (by simp), fun _ => stackKernel_smul_outlet_cons h ..⟩
  · refine ⟨fun hn => absurd hn.2 (by simp), fun _ => ?_⟩
    rw [stackKernel_smul_ordinary h]; simp [(𝔠.transition v).tsum_coe]
  · exact ⟨fun hn => absurd hn.2 (by simp), fun _ => stackKernel_smul_call h ..⟩

theorem isSubstochastic_stackKernel : IsSubstochastic 𝔠.stackKernel := by
  rw [isSubstochastic_iff_smul_one_le]
  rintro ⟨σ, v⟩
  rcases h : 𝔠.kind v with _ | _ | _
  · cases σ with
    | nil => rw [stackKernel_smul_outlet_nil h]; exact zero_le
    | cons c σ => rw [stackKernel_smul_outlet_cons h]; rfl
  · rw [stackKernel_smul_ordinary h]; simp [(𝔠.transition v).tsum_coe]
  · rw [stackKernel_smul_call h]; rfl

/-! ### The chain's equations on all pairs of vertices -/

open scoped Classical in
/-- A vector on outcome pairs read at `(v, x)`, zero unless `x` is an outlet of `v`'s routine. -/
def atOutlet (s : 𝔠.OutcomePair → ℝ≥0∞) (v x : V) : ℝ≥0∞ :=
  if x ∈ 𝔠.outlets (𝔠.routine v) then s (𝔠.pair v (some x)) else 0

theorem atOutlet_of_mem (s : 𝔠.OutcomePair → ℝ≥0∞) {v x : V} (h : x ∈ 𝔠.outlets (𝔠.routine v)) :
    atOutlet s v x = s (𝔠.pair v (some x)) := if_pos h

theorem atOutlet_of_notMem (s : 𝔠.OutcomePair → ℝ≥0∞) {v x : V} (h : x ∉ 𝔠.outlets (𝔠.routine v)) :
    atOutlet s v x = 0 := if_neg h

variable [Countable V]

theorem atOutlet_generatingMap_ordinary (s : 𝔠.OutcomePair → ℝ≥0∞) {v : V}
    (h : 𝔠.kind v = .ordinary) (x : V) :
    atOutlet (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s) v x = ∑' w, 𝔠.transition v w *
        atOutlet s w x := by
  have hr : ∀ w, 𝔠.transition v w ≠ 0 → 𝔠.routine w = 𝔠.routine v := 𝔠.transition_routine v h
  by_cases hx : x ∈ 𝔠.outlets (𝔠.routine v)
  · rw [atOutlet_of_mem _ hx, generatingMap_outcomeTable_ordinary (by rwa [pair_fst])]
    rw [pair_fst, pair_snd_some hx]
    refine tsum_congr fun w => ?_
    by_cases hw : 𝔠.transition v w = 0
    · simp [hw]
    · rw [atOutlet_of_mem _ (by rwa [hr w hw])]
  · rw [atOutlet_of_notMem _ hx, eq_comm, ENNReal.tsum_eq_zero]
    intro w
    by_cases hw : 𝔠.transition v w = 0
    · simp [hw]
    · rw [atOutlet_of_notMem _ (by rwa [hr w hw]), mul_zero]

open scoped Classical in
theorem atOutlet_generatingMap_outlet (s : 𝔠.OutcomePair → ℝ≥0∞) {v : V} (h : 𝔠.kind v = .outlet)
    (x : V) :
    atOutlet (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s) v x = if x = v then 1 else 0 := by
  by_cases hx : x ∈ 𝔠.outlets (𝔠.routine v)
  · rw [atOutlet_of_mem _ hx, generatingMap_outcomeTable_outlet (by rwa [pair_fst]), pair_fst,
      pair_snd_some hx]
    simp
  · rw [atOutlet_of_notMem _ hx, if_neg]
    rintro rfl; exact hx ⟨h, rfl⟩

theorem atOutlet_generatingMap_call (s : 𝔠.OutcomePair → ℝ≥0∞) {c : V} (h : 𝔠.kind c = .call)
    (x : V) :
    atOutlet (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s) c x = ∑' y,
        atOutlet s (𝔠.inlet c) y * atOutlet s (𝔠.returnVertex c y) x := by
  have hr : ∀ y, y ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c)) →
      𝔠.routine (𝔠.returnVertex c y) = 𝔠.routine c := fun y hy => routine_returnVertex h hy
  by_cases hx : x ∈ 𝔠.outlets (𝔠.routine c)
  · rw [atOutlet_of_mem _ hx, generatingMap_outcomeTable_call (by rwa [pair_fst]), pair_fst,
      pair_snd_some hx, if_neg (by simp), zero_add,
      tsum_subtype (𝔠.outlets (𝔠.routine (𝔠.inlet c)))
        (fun y => s (𝔠.pair (𝔠.inlet c) (some y)) * s (𝔠.pair (𝔠.returnVertex c y) (some x)))]
    refine tsum_congr fun y => ?_
    by_cases hy : y ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c))
    · rw [Set.indicator_of_mem hy, atOutlet_of_mem _ hy, atOutlet_of_mem _ (by rwa [hr y hy])]
    · rw [Set.indicator_of_notMem hy, atOutlet_of_notMem _ hy, zero_mul]
  · rw [atOutlet_of_notMem _ hx, eq_comm, ENNReal.tsum_eq_zero]
    intro y
    by_cases hy : y ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c))
    · rw [atOutlet_of_notMem (v := 𝔠.returnVertex c y) _ (by rwa [hr y hy]), mul_zero]
    · rw [atOutlet_of_notMem _ hy, zero_mul]

/-! ### The Green kernel of the stack kernel -/

/-- The iterates from zero of the chain's equations, composed with the visits to a vertex `x` with
no call pending from the outlets under a stack, are at most the expected visits to `x` from `v`
under that stack. -/
theorem tsum_iterate_mul_green_le (x : V) (n : ℕ) : ∀ (σ : List V) (v : V),
    ∑' y, atOutlet ((𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable)^[n] 0) v y *
        green 𝔠.stackKernel (σ, y) ([], x) ≤
      green 𝔠.stackKernel (σ, v) ([], x) := by
  set H : List V × V → ℝ≥0∞ := fun a => green 𝔠.stackKernel a ([], x) with hH
  have hstep : ∀ a, (𝔠.stackKernel • H) a ≤ H a := by
    intro a
    have h := congrFun (potential_eq 𝔠.stackKernel
      (fun j => (1 : NonnegKernel (List V × V)) j ([], x))) a
    have hH' : H = potential 𝔠.stackKernel
        (fun j => (1 : NonnegKernel (List V × V)) j ([], x)) :=
      funext fun a => green_apply_eq_potential _ _ _
    rw [hH', h, Pi.add_apply]
    exact le_add_self
  induction n with
  | zero => intro σ v; simp [atOutlet]
  | succ n ih =>
    intro σ v
    rw [Function.iterate_succ_apply']
    set s := (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable)^[n] 0
    rcases h : 𝔠.kind v with _ | _ | _
    · classical
      simp_rw [atOutlet_generatingMap_outlet s h]
      simp
    · refine le_trans ?_ (hstep (σ, v))
      rw [stackKernel_smul_ordinary h]
      simp_rw [atOutlet_generatingMap_ordinary s h, ← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      refine ENNReal.tsum_le_tsum fun w => ?_
      simp_rw [mul_assoc]
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact ih σ w
    · refine le_trans ?_ (hstep (σ, v))
      rw [stackKernel_smul_call h]
      simp_rw [atOutlet_generatingMap_call s h, ← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      refine le_trans ?_ (ih (v :: σ) (𝔠.inlet v))
      refine ENNReal.tsum_le_tsum fun y => ?_
      simp_rw [mul_assoc]
      rw [ENNReal.tsum_mul_left]
      by_cases hy : y ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet v))
      · gcongr
        refine (ih σ (𝔠.returnVertex v y)).trans ?_
        have := hstep (v :: σ, y)
        rwa [stackKernel_smul_outlet_cons hy.1] at this
      · rw [atOutlet_of_notMem _ hy, zero_mul, zero_mul]

/-- The outcome totals composed along the pending calls: at the configuration `(σ, v)`, the sum over
the outlets the current run and the pending calls can return by, the last of them `x`. -/
def stackOutcomeTotal (x : V) : List V → V → ℝ≥0∞
  | [], v => atOutlet 𝔠.outcomeTotal v x
  | c :: σ, v => ∑' y, atOutlet 𝔠.outcomeTotal v y * stackOutcomeTotal x σ (𝔠.returnVertex c y)

theorem stackOutcomeTotal_ordinary (x : V) {v : V} (h : 𝔠.kind v = .ordinary) (σ : List V) :
    stackOutcomeTotal (𝔠 := 𝔠) x σ v = ∑' w, 𝔠.transition v w *
        stackOutcomeTotal (𝔠 := 𝔠) x σ w := by
  have hT := fun y => atOutlet_generatingMap_ordinary 𝔠.outcomeTotal h y
  have hF : 𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable 𝔠.outcomeTotal = 𝔠.outcomeTotal :=
    CountableSkeleton.generatingMap_extinctionVector _
  rw [hF] at hT
  cases σ with
  | nil => exact hT x
  | cons c σ =>
    simp only [stackOutcomeTotal]
    simp_rw [hT, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    simp_rw [mul_assoc]

theorem stackOutcomeTotal_call (x : V) {c : V} (h : 𝔠.kind c = .call) (σ : List V) :
    stackOutcomeTotal (𝔠 := 𝔠) x σ c = stackOutcomeTotal (𝔠 := 𝔠) x (c :: σ) (𝔠.inlet c) := by
  have hT := fun y => atOutlet_generatingMap_call 𝔠.outcomeTotal h y
  have hF : 𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable 𝔠.outcomeTotal = 𝔠.outcomeTotal :=
    CountableSkeleton.generatingMap_extinctionVector _
  rw [hF] at hT
  cases σ with
  | nil => exact hT x
  | cons d σ =>
    simp only [stackOutcomeTotal]
    simp_rw [hT, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    simp_rw [mul_assoc]

theorem stackOutcomeTotal_outlet (x : V) {y : V} (h : 𝔠.kind y = .outlet) (c : V) (σ : List V) :
    stackOutcomeTotal (𝔠 := 𝔠) x (c :: σ) y = stackOutcomeTotal (𝔠 := 𝔠) x σ
        (𝔠.returnVertex c y) := by
  classical
  have hT := fun z => atOutlet_generatingMap_outlet 𝔠.outcomeTotal h z
  have hF : 𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable 𝔠.outcomeTotal = 𝔠.outcomeTotal :=
    CountableSkeleton.generatingMap_extinctionVector _
  rw [hF] at hT
  simp only [stackOutcomeTotal]
  simp_rw [hT]
  simp

/-- The expected visits to an outlet `x` with no call pending are at most the composed totals. -/
theorem green_le_stackOutcomeTotal {x : V} (hx : 𝔠.kind x = .outlet) (σ : List V) (v : V) :
    green 𝔠.stackKernel (σ, v) ([], x) ≤ stackOutcomeTotal (𝔠 := 𝔠) x σ v := by
  classical
  have hF : 𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable 𝔠.outcomeTotal = 𝔠.outcomeTotal :=
    CountableSkeleton.generatingMap_extinctionVector _
  rw [green_apply_eq_potential]
  refine potential_le_of_le 𝔠.stackKernel (y := fun a => stackOutcomeTotal (𝔠 := 𝔠) x a.1 a.2)
    (fun a => ?_) (σ, v)
  obtain ⟨τ, w⟩ := a
  rw [Pi.add_apply]
  change _ ≤ stackOutcomeTotal x τ w
  rcases h : 𝔠.kind w with _ | _ | _
  · cases τ with
    | nil =>
      rw [stackKernel_smul_outlet_nil h, add_zero]
      by_cases hw : w = x
      · subst hw
        have := atOutlet_generatingMap_outlet 𝔠.outcomeTotal h w
        rw [hF, if_pos rfl] at this
        simp [stackOutcomeTotal, this]
      · rw [NonnegKernel.one_apply, if_neg (by simpa using hw)]; exact zero_le
    | cons c τ =>
      rw [stackKernel_smul_outlet_cons h, NonnegKernel.one_apply, if_neg (by simp), zero_add,
        stackOutcomeTotal_outlet x h]
  · rw [stackKernel_smul_ordinary h, NonnegKernel.one_apply, if_neg ?_, zero_add,
      stackOutcomeTotal_ordinary x h]
    intro he
    obtain rfl : w = x := congrArg Prod.snd he
    simp [hx] at h
  · rw [stackKernel_smul_call h, NonnegKernel.one_apply, if_neg ?_, zero_add,
      stackOutcomeTotal_call x h]
    intro he
    obtain rfl : w = x := congrArg Prod.snd he
    simp [hx] at h

/-- **The expected visits to an outlet with no call pending** from a vertex `v` with no call pending
are the outcome total at `(v, x)`, for an outlet `x` of the routine of `v`. -/
theorem green_stackKernel {v x : V} (hx : x ∈ 𝔠.outlets (𝔠.routine v)) :
    green 𝔠.stackKernel ([], v) ([], x) = 𝔠.outcomeTotal (𝔠.pair v (some x)) := by
  classical
  refine le_antisymm ((green_le_stackOutcomeTotal hx.1 [] v).trans_eq (atOutlet_of_mem _ hx)) ?_
  rw [outcomeTotal, CountableSkeleton.extinctionVector_apply_eq_iSup]
  refine iSup_le fun n => le_trans ?_ (tsum_iterate_mul_green_le x n [] v)
  refine le_trans ?_ (ENNReal.le_tsum x)
  rw [atOutlet_of_mem _ hx]
  refine le_mul_of_one_le_right (zero_le) ?_
  have : (1 : ℝ≥0∞) = ((𝔠.stackKernel) ^ 0) ([], x) ([], x) := by simp
  rw [green_apply, this]
  exact ENNReal.le_tsum 0

/-- The run from `v` with no call pending never reaches, with no call pending, an outlet of a
routine other than that of `v`. -/
theorem green_stackKernel_of_notMem {v x : V} (hx : 𝔠.kind x = .outlet)
    (h : x ∉ 𝔠.outlets (𝔠.routine v)) : green 𝔠.stackKernel ([], v) ([], x) = 0 :=
  le_antisymm ((green_le_stackOutcomeTotal hx [] v).trans_eq (atOutlet_of_notMem _ h)) (zero_le)

/-! ### The run and its return -/

variable (𝔠) in
/-- **The law of the run on stack configurations** from the vertex `v` with no call pending: the
path law of the chain with the kernel `stackKernel`. A path is a sequence of configurations, `none`
once the run has stopped. -/
def stackRun (v : V) : Measure (ℕ → Option (List V × V)) :=
  pathLaw 𝔠.stackKernel isSubstochastic_stackKernel (Measure.dirac (some ([], v)))

/-- The law of the run from `v` is a probability law. -/
instance isProbabilityMeasure_stackRun (v : V) : IsProbabilityMeasure (𝔠.stackRun v) := by
  unfold stackRun; infer_instance

/-- **The run returns by `x`**: the paths that come to the vertex `x` with no call pending. -/
def returnPathsBy (x : V) : Set (ℕ → Option (List V × V)) := {ω | ∃ n, ω n = some ([], x)}

variable (𝔠) in
/-- **The run returns**: the paths that come to an outlet with no call pending. -/
def returnPaths : Set (ℕ → Option (List V × V)) :=
  {ω | ∃ x, 𝔠.kind x = .outlet ∧ ω ∈ returnPathsBy x}

omit [Countable V] in
theorem mem_returnPathsBy {x : V} {ω : ℕ → Option (List V × V)} :
    ω ∈ returnPathsBy x ↔ ∃ n, ω n = some ([], x) := Iff.rfl

omit [Countable V] in
theorem mem_returnPaths {ω : ℕ → Option (List V × V)} :
    ω ∈ 𝔠.returnPaths ↔ ∃ x, 𝔠.kind x = .outlet ∧ ∃ n, ω n = some ([], x) := Iff.rfl

theorem measurableSet_returnPathsBy (x : V) :
    MeasurableSet (returnPathsBy x : Set (ℕ → Option (List V × V))) := by
  rw [returnPathsBy, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n => measurable_pi_apply n (measurableSet_singleton _)

omit [Countable V] in
theorem returnPaths_eq_iUnion : 𝔠.returnPaths = ⋃ x : {x // 𝔠.kind x = .outlet},
    (returnPathsBy x.1 : Set (ℕ → Option (List V × V))) := by
  ext ω; simp [mem_returnPaths, mem_returnPathsBy]

theorem measurableSet_returnPaths : MeasurableSet 𝔠.returnPaths := by
  rw [returnPaths_eq_iUnion]
  exact MeasurableSet.iUnion fun x => measurableSet_returnPathsBy x.1

/-- **The run returns by the outlet `x` with its outcome probability**: the probability that the run
from `v` comes to the outlet `x` of the routine of `v` with no call pending is the tree total of the
outcome table at `(v, x)`. -/
theorem stackRun_returnPathsBy {v x : V} (hx : x ∈ 𝔠.outlets (𝔠.routine v)) :
    𝔠.stackRun v (returnPathsBy x) = 𝔠.outcomeTotal (𝔠.pair v (some x)) := by
  have h := pathLaw_dirac_exists_mem_of_row_eq_zero (isSubstochastic_stackKernel (𝔠 := 𝔠))
    {([], x)} (by rintro _ rfl j; simp [stackKernel, hx.1]) ([], v)
  rw [tsum_singleton (([], x) : List V × V) (green 𝔠.stackKernel ([], v))] at h
  rw [← green_stackKernel hx, ← h, stackRun]
  simp [returnPathsBy]

/-- **The run returns with the sum of the outcome probabilities of the outlets** of the routine of
its start vertex. -/
theorem stackRun_returnPaths (v : V) :
    𝔠.stackRun v 𝔠.returnPaths =
      ∑' x : 𝔠.outlets (𝔠.routine v), 𝔠.outcomeTotal (𝔠.pair v (some x.1)) := by
  have hD : 𝔠.returnPaths = {ω : ℕ → Option (List V × V) |
      ∃ n, ∃ b ∈ {b : List V × V | b.1 = [] ∧ 𝔠.kind b.2 = .outlet}, ω n = some b} := by
    ext ω
    constructor
    · rintro ⟨x, hx, n, hn⟩; exact ⟨n, ([], x), ⟨rfl, hx⟩, hn⟩
    · rintro ⟨n, ⟨σ, x⟩, ⟨h1, h2⟩, hn⟩
      obtain rfl : σ = [] := h1
      exact ⟨x, h2, n, hn⟩
  rw [stackRun, hD, pathLaw_dirac_exists_mem_of_row_eq_zero
    (isSubstochastic_stackKernel (𝔠 := 𝔠)) _ ?_ ([], v)]
  · rw [tsum_subtype {b : List V × V | b.1 = [] ∧ 𝔠.kind b.2 = .outlet}
      (fun b => green 𝔠.stackKernel ([], v) b), ENNReal.tsum_prod', tsum_eq_single []]
    · rw [tsum_subtype (𝔠.outlets (𝔠.routine v))
        (fun x => 𝔠.outcomeTotal (𝔠.pair v (some x)))]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ 𝔠.outlets (𝔠.routine v)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by exact ⟨rfl, hx.1⟩),
          green_stackKernel hx]
      · rw [Set.indicator_of_notMem hx]
        by_cases hk : 𝔠.kind x = .outlet
        · rw [Set.indicator_of_mem (by exact ⟨rfl, hk⟩), green_stackKernel_of_notMem hk hx]
        · rw [Set.indicator_of_notMem (fun h => hk h.2)]
    · intro τ hτ
      exact ENNReal.tsum_eq_zero.2 fun x => Set.indicator_of_notMem (fun h => hτ h.1) _
  · rintro ⟨σ, x⟩ ⟨h1, h2⟩ j
    obtain rfl : σ = [] := h1
    have h2 : 𝔠.kind x = .outlet := h2
    simp [stackKernel, h2]

/-- **The probability that the run does not return** is the no-return outcome probability. -/
theorem stackRun_compl_returnPaths (v : V) :
    𝔠.stackRun v 𝔠.returnPathsᶜ = 𝔠.outcomeProb (𝔠.pair v none) := by
  rw [prob_compl_eq_one_sub measurableSet_returnPaths, stackRun_returnPaths, outcomeProb_pair_none]

/-- **The run returns with probability one exactly when its no-return probability is zero.** -/
theorem stackRun_returnPaths_eq_one_iff (v : V) :
    𝔠.stackRun v 𝔠.returnPaths = 1 ↔ 𝔠.outcomeProb (𝔠.pair v none) = 0 := by
  rw [← stackRun_compl_returnPaths, prob_compl_eq_zero_iff measurableSet_returnPaths]

/-- **A run that does not return never stops**, almost surely: for almost every path of the run from
`v`, either the path returns or it is at a configuration at every time. -/
theorem ae_stackRun_ne_none (v : V) :
    ∀ᵐ ω ∂𝔠.stackRun v, ω ∉ 𝔠.returnPaths → ∀ n, ω n ≠ none := by
  have h0 : ∀ᵐ ω ∂𝔠.stackRun v, ω 0 = some ([], v) := by
    have h := pathLaw_map_eval_zero (isSubstochastic_stackKernel (𝔠 := 𝔠))
      (Measure.dirac (some ([], v)))
    refine ae_of_ae_map (f := fun ω : ℕ → Option (List V × V) => ω 0)
      (p := fun o => o = some ([], v)) (measurable_pi_apply 0).aemeasurable ?_
    rw [stackRun, h, ae_dirac_iff .of_discrete]
  have hstep : ∀ᵐ ω ∂𝔠.stackRun v, ∀ b : List V × V, ¬ (b.1 = [] ∧ 𝔠.kind b.2 = .outlet) →
      ¬ ∃ n, ω n = some b ∧ ω (n + 1) = none := by
    rw [ae_all_iff]
    rintro ⟨σ, w⟩
    by_cases hb : σ = [] ∧ 𝔠.kind w = .outlet
    · exact Filter.Eventually.of_forall fun _ h => absurd hb h
    · have hrow : ∑' j, 𝔠.stackKernel (σ, w) j = 1 := by
        have h : ∑' j, 𝔠.stackKernel (σ, w) j =
            (𝔠.stackKernel • (fun _ => 1 : List V × V → ℝ≥0∞)) (σ, w) := by
          rw [NonnegKernel.smul_apply]; simp
        rw [h]
        rcases hk : 𝔠.kind w with _ | _ | _
        · cases σ with
          | nil => exact absurd ⟨rfl, hk⟩ hb
          | cons c σ => rw [stackKernel_smul_outlet_cons hk]
        · rw [stackKernel_smul_ordinary hk]; simp [(𝔠.transition w).tsum_coe]
        · rw [stackKernel_smul_call hk]
      have h := pathLaw_dirac_dies_after (isSubstochastic_stackKernel (𝔠 := 𝔠)) ([], v) (σ, w)
      rw [hrow, tsub_self, mul_zero] at h
      rw [ae_iff]
      refine measure_mono_null (fun ω hω => ?_) h
      by_contra hne
      exact hω fun _ => hne
  filter_upwards [h0, hstep] with ω hω0 hω hret n
  induction n with
  | zero => rw [hω0]; simp
  | succ n ih =>
    intro hn
    obtain ⟨⟨σ, w⟩, hb⟩ := Option.ne_none_iff_exists'.1 ih
    refine hω (σ, w) (fun ⟨h1, h2⟩ => hret ⟨w, h2, n, ?_⟩) ⟨n, hb, hn⟩
    have h1 : σ = [] := h1
    rw [hb, h1]

/-- **With at most one outlet in every routine the run returns with the finishing probability of the
vertex law.** -/
theorem stackRun_returnPaths_eq_extinctionVector (h1 : 𝔠.AtMostOneOutlet) (v : V) :
    𝔠.stackRun v 𝔠.returnPaths = 𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v := by
  rw [stackRun_returnPaths, extinctionVector_vertexLaw_eq_tsum_outcomeTotal h1]

/-! ### The least solution of the chain's system of equations -/

variable (𝔠) in
/-- **The chain's system of equations** in the unknowns `s v x`, `v` a vertex and `x` an outlet of
its routine (the entries at other `x` are not constrained): `s v x = Σ_w tr(v, w)·s w x` at an
ordinary vertex; `s x x = 1` and `s x y = 0`, `y ≠ x`, at an outlet `x`; and
`s c x = Σ_y s (il c) y · s (rv(c, y)) x` at a call vertex, `y` over the outlets of the called
routine. -/
structure IsReturnSolution (s : V → V → ℝ≥0∞) : Prop where
  /-- The equation at an ordinary vertex. -/
  ordinary : ∀ v, 𝔠.kind v = .ordinary → ∀ x ∈ 𝔠.outlets (𝔠.routine v),
    s v x = ∑' w, 𝔠.transition v w * s w x
  /-- The equation at an outlet, at the outlet itself. -/
  outlet_self : ∀ x, 𝔠.kind x = .outlet → s x x = 1
  /-- The equation at an outlet, at another outlet of its routine. -/
  outlet_ne : ∀ x, 𝔠.kind x = .outlet → ∀ y ∈ 𝔠.outlets (𝔠.routine x), y ≠ x → s x y = 0
  /-- The equation at a call vertex. -/
  call : ∀ c, 𝔠.kind c = .call → ∀ x ∈ 𝔠.outlets (𝔠.routine c),
    s c x = ∑' y : 𝔠.outlets (𝔠.routine (𝔠.inlet c)),
      s (𝔠.inlet c) y.1 * s (𝔠.returnVertex c y.1) x

/-- Every solution of the chain's system of equations is at least the outcome total at every pair of
a vertex and an outlet of its routine. -/
theorem IsReturnSolution.outcomeTotal_le {s : V → V → ℝ≥0∞} (hs : 𝔠.IsReturnSolution s) {v x : V}
    (hx : x ∈ 𝔠.outlets (𝔠.routine v)) : 𝔠.outcomeTotal (𝔠.pair v (some x)) ≤ s v x := by
  classical
  let u : 𝔠.OutcomePair → ℝ≥0∞ := fun R => R.1.2.elim 0 (s R.1.1)
  have hu : ∀ {w y : V}, y ∈ 𝔠.outlets (𝔠.routine w) → u (𝔠.pair w (some y)) = s w y := by
    intro w y hy
    simp only [u, pair_fst, pair_snd_some hy, Option.elim_some]
  have hn : ∀ w, u (𝔠.pair w none) = 0 := fun w => by simp [u]
  have hle : 𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable u ≤ u := by
    rintro ⟨⟨w, o⟩, ho⟩
    rcases o with _ | y
    · refine le_of_eq_of_le ?_ zero_le
      rcases hk : 𝔠.kind w with _ | _ | _
      · rw [generatingMap_outcomeTable_outlet hk]; simp
      · rw [generatingMap_outcomeTable_ordinary hk]; simp only [hn, mul_zero, tsum_zero]
      · rw [generatingMap_outcomeTable_call hk]; simp only [hn, mul_zero, tsum_zero, ite_self,
          add_zero]
    · have hy : y ∈ 𝔠.outlets (𝔠.routine w) := ho
      refine le_of_eq ?_
      change _ = s w y
      rcases hk : 𝔠.kind w with _ | _ | _
      · rw [generatingMap_outcomeTable_outlet hk]
        by_cases h : y = w
        · subst h; simp [hs.outlet_self y hk]
        · simp [h, hs.outlet_ne w hk y hy h]
      · rw [generatingMap_outcomeTable_ordinary hk, hs.ordinary w hk y hy]
        refine tsum_congr fun z => ?_
        by_cases hz : 𝔠.transition w z = 0
        · simp [hz]
        · rw [hu (by rwa [𝔠.transition_routine w hk z hz])]
      · rw [generatingMap_outcomeTable_call hk, hs.call w hk y hy, if_neg (by simp), zero_add]
        refine tsum_congr fun z => ?_
        rw [hu z.2, hu (by rwa [routine_returnVertex hk z.2])]
  exact (CountableSkeleton.extinctionVector_le_of_generatingMap_le hle _).trans_eq (hu hx)

/-- The return probabilities of the run solve the chain's system of equations. -/
theorem isReturnSolution_stackRun : 𝔠.IsReturnSolution fun v x => 𝔠.stackRun v
    (returnPathsBy x) := by
  classical
  have hF : 𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable 𝔠.outcomeTotal = 𝔠.outcomeTotal :=
    CountableSkeleton.generatingMap_extinctionVector _
  refine ⟨fun v hk x hx => ?_, fun x hk => ?_, fun x hk y hy hne => ?_, fun c hk x hx => ?_⟩
  · have h := congrFun hF (𝔠.pair v (some x))
    rw [generatingMap_outcomeTable_ordinary (by rwa [pair_fst]), pair_fst, pair_snd_some hx] at h
    rw [stackRun_returnPathsBy hx, ← h]
    refine tsum_congr fun w => ?_
    by_cases hw : 𝔠.transition v w = 0
    · simp [hw]
    · rw [stackRun_returnPathsBy (by rwa [𝔠.transition_routine v hk w hw])]
  · have hx : x ∈ 𝔠.outlets (𝔠.routine x) := ⟨hk, rfl⟩
    rw [stackRun_returnPathsBy hx, ← hF, generatingMap_outcomeTable_outlet (by rwa [pair_fst]),
      pair_fst, pair_snd_some hx, if_pos rfl]
  · rw [stackRun_returnPathsBy hy, ← hF, generatingMap_outcomeTable_outlet (by rwa [pair_fst]),
      pair_fst, pair_snd_some hy, if_neg (by simpa using hne)]
  · have h := congrFun hF (𝔠.pair c (some x))
    rw [generatingMap_outcomeTable_call (by rwa [pair_fst]), pair_fst, pair_snd_some hx,
      if_neg (by simp), zero_add] at h
    rw [stackRun_returnPathsBy hx, ← h]
    refine tsum_congr fun y => ?_
    rw [stackRun_returnPathsBy y.2, stackRun_returnPathsBy (by rwa [routine_returnVertex hk y.2])]

/-- **The return probabilities of a recursive Markov chain are the least solution of its system of
equations** (Etessami and Yannakakis): the probabilities that the run on stack configurations from
`v` comes to the outlet `x` with no call pending solve the system, and every solution in `[0, ∞]` is
at least these probabilities, at every vertex `v` and every outlet `x` of its routine. -/
theorem stackRun_returnPathsBy_least :
    𝔠.IsReturnSolution (fun v x => 𝔠.stackRun v (returnPathsBy x)) ∧
    ∀ s : V → V → ℝ≥0∞, 𝔠.IsReturnSolution s →
      ∀ v, ∀ x ∈ 𝔠.outlets (𝔠.routine v), 𝔠.stackRun v (returnPathsBy x) ≤ s v x :=
  ⟨isReturnSolution_stackRun, fun _ hs _ _ hx =>
    (stackRun_returnPathsBy hx).trans_le (hs.outcomeTotal_le hx)⟩

end RecursiveMarkovChain

end PricedGrammars
