/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainOutcomes
public import PricedGrammars.Countable.RecursiveMarkovChainStackRun
public import PricedGrammars.Countable.StackRun
import PricedGrammars.Countable.CutTableDerivations
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.SizeTruncatedMass

/-!
# The charge a recursive Markov chain pays before it returns

Let `𝔠` be a recursive Markov chain on countably many vertices, run on its stack configurations, and
let every visit of a vertex `w` cost `γ w`. The run from a vertex `v` returns by the outlet `x` of
its routine within `n` visits, with a given accumulated charge, along the derivations of the outcome
skeleton from `(v, x)` of size at most `n` with that charge. So, given that the run returns by `x`,
its expected total charge is the expected charge at `(v, x)` of the chain conditioned on its outlet,
and its expected number of visits is the expected size of that law there.

## Main results

* `RecursiveMarkovChain.lintegral_stackRun_returnedBy` — the run within `n` visits and the
  derivations of size at most `n`, jointly in the return and the accumulated charge.
* `RecursiveMarkovChain.setLIntegral_stackRun_returnPathsBy` — the total charge of the run on the
  event that it returns by `x`.
* `RecursiveMarkovChain.setLIntegral_stackRun_returnPathsBy_div` — the expected total charge and
  the expected number of visits, given that the run returns by `x`.

## Modeling decisions

* **The charge sits on the vertices** and is paid at each visit, the visit of the outlet by which
  the run returns included. A step without a configuration, after the run has stopped, pays nothing.
* **The stacks of pairs.** A stack configuration with the outlets by which its calls return is a
  stack of rules of the outcome skeleton, and the run on it is read by
  `CountableSkeleton.emptyWithin`; the sum over those outlets is
  `RecursiveMarkovChain.stackOutletSum`.

## Scope

* The vertices are countable and the charge is finite at each vertex; the two expectations may be
  infinite. The conditional expectations are read where the run returns by `x` with positive
  probability.

## Tags

recursive Markov chain, stack configuration, run, reward, number of visits, return, outlet
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton NonnegKernel

variable {V : Type*} {Rt : Type*} [Countable V] (𝔠 : RecursiveMarkovChain V Rt)

open scoped Classical in
/-- **The references of a production of the outcome skeleton in the order of the run**: at a call
vertex the inlet's pair comes before the return vertex's. -/
def outcomeRefList (v : V) (o : Option V) : Option V → List 𝔠.OutcomePair
  | none => match 𝔠.kind v with
    | .call => if o = none then [𝔠.pair (𝔠.inlet v) none] else []
    | _ => []
  | some w => match 𝔠.kind v with
    | .ordinary => [𝔠.pair w o]
    | .outlet => []
    | .call => [𝔠.pair (𝔠.inlet v) (some w), 𝔠.pair (𝔠.returnVertex v w) o]

/-- The references in the order of the run, at a production of a pair. -/
def outcomeRefs (R : 𝔠.OutcomePair) (p : 𝔠.outcomeSkeleton.Production R) : List 𝔠.OutcomePair :=
  𝔠.outcomeRefList R.1.1 R.1.2 p.1

omit [Countable V] in
/-- The list of the references in the order of the run lists the reference multiset. -/
theorem toMultiset_outcomeMult (v : V) (o s : Option V) :
    Finsupp.toMultiset (𝔠.outcomeMult v o s) = ↑(𝔠.outcomeRefList v o s) := by
  cases s with
  | none =>
    unfold outcomeMult outcomeRefList
    rcases h : 𝔠.kind v
    · simp
    · simp
    · dsimp only
      split_ifs <;> simp
  | some w =>
    unfold outcomeMult outcomeRefList
    rcases h : 𝔠.kind v
    · simp
    · simp
    · simp only [map_add, Finsupp.toMultiset_single, one_smul]
      rfl

variable {𝔠}

open scoped Classical in
/-- **The sum over the outlets by which the pending calls return.** For a routine `r`, a list `st`
of pending calls and an outlet `x`: the sum over the outlets `x₀` of `r`, `x₁` of the routine of the
first pending call, …, the last being `x`, of `F x₀` at the list of the pairs of the return vertices
with these outlets. -/
def stackOutletSum (𝔠 : RecursiveMarkovChain V Rt) (x : V) :
    Rt → List V → (V → List 𝔠.OutcomePair → ℝ≥0∞) → ℝ≥0∞
  | r, [], F => if x ∈ 𝔠.outlets r then F x [] else 0
  | r, c :: st, F => ∑' x' : V, if x' ∈ 𝔠.outlets r then
      stackOutletSum 𝔠 x (𝔠.routine (𝔠.returnVertex c x')) st fun x'' l =>
        F x' (𝔠.pair (𝔠.returnVertex c x') (some x'') :: l) else 0

omit [Countable V] in
/-- The sum over the return outlets reads its function at the outlets of the routine only. -/
theorem stackOutletSum_congr (x : V) (r : Rt) (st : List V)
    {F F' : V → List 𝔠.OutcomePair → ℝ≥0∞} (h : ∀ x' ∈ 𝔠.outlets r, ∀ l, F x' l = F' x' l) :
    stackOutletSum 𝔠 x r st F = stackOutletSum 𝔠 x r st F' := by
  classical
  cases st with
  | nil =>
    simp only [stackOutletSum]
    split_ifs with hx
    · exact h x hx _
    · rfl
  | cons c st =>
    simp only [stackOutletSum]
    refine tsum_congr fun x' => ?_
    split_ifs with hx
    · simp only [h x' hx]
    · rfl

omit [Countable V] in
/-- The sum over the return outlets of a weighted series is the weighted series of the sums. -/
theorem stackOutletSum_tsum {ι : Type*} (x : V) (r : Rt) (st : List V) (a : ι → ℝ≥0∞)
    (F : ι → V → List 𝔠.OutcomePair → ℝ≥0∞) :
    stackOutletSum 𝔠 x r st (fun x' l => ∑' i, a i * F i x' l) =
      ∑' i, a i * stackOutletSum 𝔠 x r st (F i) := by
  classical
  induction st generalizing r F with
  | nil =>
    simp only [stackOutletSum]
    split_ifs
    · rfl
    · simp only [mul_zero, tsum_zero]
  | cons c st ih =>
    simp only [stackOutletSum, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun x' => ?_
    split_ifs
    · exact ih _ fun i x'' l => F i x' (𝔠.pair (𝔠.returnVertex c x') (some x'') :: l)
    · simp only [mul_zero, tsum_zero]

omit [Countable V] in
/-- The sum over the return outlets of the zero function is zero. -/
theorem stackOutletSum_zero (x : V) (r : Rt) (st : List V) :
    stackOutletSum 𝔠 x r st (fun _ _ => 0) = 0 := by
  have h := stackOutletSum_tsum (𝔠 := 𝔠) x r st (fun _ : Unit => 0) fun _ _ _ => 0
  simpa only [zero_mul, tsum_zero] using h

/-- The weight of the runs on the stacks of pairs that empty within `n` steps, each visit of a
vertex `v` adding `γ v` to its charge, and each run counted with `φ` of its charge. -/
abbrev pairRuns (𝔠 : RecursiveMarkovChain V Rt) (γ : V → ℝ≥0) (n : ℕ) (l : List 𝔠.OutcomePair)
    (φ : ℝ≥0∞ → ℝ≥0∞) : ℝ≥0∞ :=
  emptyWithin (G := 𝔠.outcomeSkeleton) 𝔠.outcomeTable (fun R _ => γ R.1.1) 𝔠.outcomeRefs n l φ

/-- One step of the runs on the stacks of pairs. -/
theorem pairRuns_succ (γ : V → ℝ≥0) (n : ℕ) (R : 𝔠.OutcomePair) (l : List 𝔠.OutcomePair)
    (φ : ℝ≥0∞ → ℝ≥0∞) :
    pairRuns 𝔠 γ (n + 1) (R :: l) φ =
      𝔠.outcomeWeight R.1.1 R.1.2 none *
          pairRuns 𝔠 γ n (𝔠.outcomeRefList R.1.1 R.1.2 none ++ l) (fun g => φ (γ R.1.1 + g)) +
        ∑' w : V, 𝔠.outcomeWeight R.1.1 R.1.2 (some w) *
          pairRuns 𝔠 γ n (𝔠.outcomeRefList R.1.1 R.1.2 (some w) ++ l)
            (fun g => φ (γ R.1.1 + g)) :=
  tsum_outcomeProduction_eq R fun s =>
    pairRuns 𝔠 γ n (𝔠.outcomeRefList R.1.1 R.1.2 s ++ l) fun g => φ (γ R.1.1 + g)

/-- One step of the runs on the stacks of pairs at an ordinary vertex `v`, from its pair with an
outlet `x` of its routine. -/
theorem pairRuns_ordinary (γ : V → ℝ≥0) (n : ℕ) {v x : V} (hv : 𝔠.kind v = .ordinary)
    (hx : x ∈ 𝔠.outlets (𝔠.routine v)) (l : List 𝔠.OutcomePair) (φ : ℝ≥0∞ → ℝ≥0∞) :
    pairRuns 𝔠 γ (n + 1) (𝔠.pair v (some x) :: l) φ =
      ∑' w : V, 𝔠.transition v w *
        pairRuns 𝔠 γ n (𝔠.pair w (some x) :: l) fun g => φ (γ v + g) := by
  rw [pairRuns_succ, pair_fst, pair_snd_some hx]
  simp [outcomeWeight, outcomeRefList, hv]

open scoped Classical in
/-- One step of the runs on the stacks of pairs at an outlet `v`, from its pair with an outlet `x`
of its routine. -/
theorem pairRuns_outlet (γ : V → ℝ≥0) (n : ℕ) {v x : V} (hv : 𝔠.kind v = .outlet)
    (hx : x ∈ 𝔠.outlets (𝔠.routine v)) (l : List 𝔠.OutcomePair) (φ : ℝ≥0∞ → ℝ≥0∞) :
    pairRuns 𝔠 γ (n + 1) (𝔠.pair v (some x) :: l) φ =
      if x = v then pairRuns 𝔠 γ n l fun g => φ (γ v + g) else 0 := by
  rw [pairRuns_succ, pair_fst, pair_snd_some hx]
  simp [outcomeWeight, outcomeRefList, hv]

open scoped Classical in
/-- One step of the runs on the stacks of pairs at a call vertex `v`, from its pair with an outlet
`x` of its routine. -/
theorem pairRuns_call (γ : V → ℝ≥0) (n : ℕ) {v x : V} (hv : 𝔠.kind v = .call)
    (hx : x ∈ 𝔠.outlets (𝔠.routine v)) (l : List 𝔠.OutcomePair) (φ : ℝ≥0∞ → ℝ≥0∞) :
    pairRuns 𝔠 γ (n + 1) (𝔠.pair v (some x) :: l) φ =
      ∑' x' : V, (if x' ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet v)) then 1 else 0) *
        pairRuns 𝔠 γ n (𝔠.pair (𝔠.inlet v) (some x') ::
          𝔠.pair (𝔠.returnVertex v x') (some x) :: l) fun g => φ (γ v + g) := by
  rw [pairRuns_succ, pair_fst, pair_snd_some hx]
  simp [outcomeWeight, outcomeRefList, hv]

/-! ### The accumulated charge on the paths of the run -/

open scoped Classical in
/-- **The return by `x` within the first `n` visits, with a function of the charge**: on a path of
stack configurations, `φ` of `g` plus the charges of the first `n` configurations if one of them is
the vertex `x` with no call pending, and `0` otherwise. -/
def returnedBy (γ : V → ℝ≥0) (x : V) (n : ℕ) (g : ℝ≥0∞) (φ : ℝ≥0∞ → ℝ≥0∞)
    (ω : ℕ → Option (List V × V)) : ℝ≥0∞ :=
  if ∃ i < n, ω i = some ([], x) then
    φ (g + ∑ i ∈ Finset.range n, (ω i).elim 0 fun a => (γ a.2 : ℝ≥0∞)) else 0

/-- The return within the first `n` visits weighted by a function of its charge is a measurable
function of the path. -/
theorem measurable_returnedBy (γ : V → ℝ≥0) (x : V) (n : ℕ) (g : ℝ≥0∞) (φ : ℝ≥0∞ → ℝ≥0∞) :
    Measurable (returnedBy γ x n g φ) := by
  classical
  have h : returnedBy γ x n g φ =
      (fun y : Fin n → Option (List V × V) => if ∃ i, y i = some ([], x) then
        φ (g + ∑ i, (y i).elim 0 fun a => (γ a.2 : ℝ≥0∞)) else 0) ∘ fun ω i => ω i := by
    funext ω
    simp only [returnedBy, Function.comp_apply, Fin.exists_iff, exists_prop,
      ← Fin.sum_univ_eq_sum_range fun i => (ω i).elim 0 fun a => (γ a.2 : ℝ≥0∞)]
  rw [h]
  exact Measurable.of_discrete.comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)

omit [Countable V] in
/-- The first visit split off, at a configuration other than the vertex `x` with no call
pending. -/
theorem returnedBy_succ (γ : V → ℝ≥0) {x : V} (n : ℕ) (g : ℝ≥0∞) (φ : ℝ≥0∞ → ℝ≥0∞)
    {a : List V × V} (ha : a ≠ ([], x)) {ω : ℕ → Option (List V × V)} (hω : ω 0 = some a) :
    returnedBy γ x (n + 1) g φ ω = returnedBy γ x n (g + γ a.2) φ fun k => ω (1 + k) := by
  have h1 : (∃ i < n + 1, ω i = some ([], x)) ↔ ∃ i < n, ω (1 + i) = some ([], x) := by
    constructor
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => exact absurd (Option.some.inj (hω.symm.trans h)) ha
      | succ i => exact ⟨i, by omega, by rwa [add_comm 1 i]⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨1 + i, by omega, h⟩
  unfold returnedBy
  by_cases h : ∃ i < n + 1, ω i = some ([], x)
  · rw [if_pos h, if_pos (h1.1 h), Finset.sum_range_succ', hω, Option.elim_some, add_assoc,
      add_comm (γ a.2 : ℝ≥0∞)]
    simp only [add_comm 1]
  · rw [if_neg h, if_neg (mt h1.2 h)]

/-- The expectation of the return by `x` within `n` visits, for the run from a configuration. -/
def expectedReturnedBy (𝔠 : RecursiveMarkovChain V Rt) (γ : V → ℝ≥0) (x : V) (n : ℕ) (g : ℝ≥0∞)
    (φ : ℝ≥0∞ → ℝ≥0∞) (a : Option (List V × V)) : ℝ≥0∞ :=
  ∫⁻ ω, returnedBy γ x n g φ ω
    ∂pathLaw 𝔠.stackKernel isSubstochastic_stackKernel (Measure.dirac a)

variable (𝔠)

/-- Almost every path starts at its initial configuration. -/
theorem ae_pathLaw_dirac_eval_zero (a : Option (List V × V)) :
    ∀ᵐ ω ∂pathLaw 𝔠.stackKernel isSubstochastic_stackKernel (Measure.dirac a), ω 0 = a := by
  have h := pathLaw_map_eval_zero (isSubstochastic_stackKernel (𝔠 := 𝔠)) (Measure.dirac a)
  have h1 : ∀ᵐ o ∂(pathLaw 𝔠.stackKernel isSubstochastic_stackKernel (Measure.dirac a)).map
      (fun ω => ω 0), o = a := by
    rw [h, ae_dirac_eq]
    exact rfl
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h1

/-- **One visit of the run**: at a configuration `a` other than the vertex `x` with no call pending
the expectation is that of the next configuration, with the charge of `a` added. -/
theorem expectedReturnedBy_succ (γ : V → ℝ≥0) {x : V} (n : ℕ) (g : ℝ≥0∞) (φ : ℝ≥0∞ → ℝ≥0∞)
    {a : List V × V} (ha : a ≠ ([], x)) :
    expectedReturnedBy 𝔠 γ x (n + 1) g φ (some a) =
      (𝔠.stackKernel • fun b => expectedReturnedBy 𝔠 γ x n (g + γ a.2) φ (some b)) a +
        (1 - ∑' b, 𝔠.stackKernel a b) * expectedReturnedBy 𝔠 γ x n (g + γ a.2) φ none := by
  have hK := isSubstochastic_stackKernel (𝔠 := 𝔠)
  have h1 : expectedReturnedBy 𝔠 γ x (n + 1) g φ (some a) =
      ∫⁻ ω, returnedBy γ x n (g + γ a.2) φ (fun k => ω (1 + k))
        ∂pathLaw 𝔠.stackKernel hK (Measure.dirac (some a)) :=
    lintegral_congr_ae ((ae_pathLaw_dirac_eval_zero 𝔠 (some a)).mono fun ω hω =>
      returnedBy_succ γ n g φ ha hω)
  rw [h1, lintegral_pathLaw_shift hK _ 1
    (F := fun _ η => returnedBy γ x n (g + γ a.2) φ η)
    (fun _ => measurable_returnedBy γ x n _ φ) fun _ _ _ => rfl]
  change ∫⁻ ω, expectedReturnedBy 𝔠 γ x n (g + γ a.2) φ (ω 1)
    ∂pathLaw 𝔠.stackKernel hK (Measure.dirac (some a)) = _
  rw [← lintegral_map (Measurable.of_discrete (f := expectedReturnedBy 𝔠 γ x n (g + γ a.2) φ))
    (measurable_pi_apply 1), map_eval_one_pathLaw_dirac, lintegral_stepKernel_some,
    NonnegKernel.smul_apply]

/-- A path that has stopped does not return. -/
theorem expectedReturnedBy_none (γ : V → ℝ≥0) (x : V) (n : ℕ) (g : ℝ≥0∞) (φ : ℝ≥0∞ → ℝ≥0∞) :
    expectedReturnedBy 𝔠 γ x n g φ none = 0 := by
  have hK := isSubstochastic_stackKernel (𝔠 := 𝔠)
  have h : ∀ᵐ ω ∂pathLaw 𝔠.stackKernel hK (Measure.dirac none),
      returnedBy γ x n g φ ω = 0 := by
    filter_upwards [ae_pathLaw_dirac_eval_zero 𝔠 none, ae_pathLaw_eval_succ_eq_none hK _]
      with ω h0 hs
    have hn : ∀ i, ω i = none := fun i => by
      induction i with
      | zero => exact h0
      | succ i ih => exact hs i ih
    rw [returnedBy, if_neg]
    rintro ⟨i, -, hi⟩
    rw [hn i] at hi
    exact absurd hi (by simp)
  exact (lintegral_congr_ae h).trans lintegral_zero

/-- At an outlet `x` with no call pending the run has returned: within `n + 1` visits the
expectation is `φ(g + γ(x))`, with `g` the charge counted before. -/
theorem expectedReturnedBy_self (γ : V → ℝ≥0) {x : V} (hx : 𝔠.kind x = .outlet) (n : ℕ)
    (g : ℝ≥0∞) (φ : ℝ≥0∞ → ℝ≥0∞) :
    expectedReturnedBy 𝔠 γ x (n + 1) g φ (some ([], x)) = φ (g + γ x) := by
  have hK := isSubstochastic_stackKernel (𝔠 := 𝔠)
  have h1 : ∀ᵐ o ∂(pathLaw 𝔠.stackKernel hK (Measure.dirac (some ([], x)))).map
      (fun ω => ω 1), o = none := by
    have h := map_eval_one_pathLaw_dirac hK (some ([], x))
    have h0 : ∑' b, 𝔠.stackKernel ([], x) b = 0 := (𝔠.tsum_stackKernel ([], x)).1 ⟨rfl, hx⟩
    rw [h, ae_iff]
    have h2 := lintegral_stepKernel_some hK ([], x)
      (Set.indicator {o : Option (List V × V) | ¬ o = none} 1)
    rw [lintegral_indicator_one (MeasurableSet.of_discrete)] at h2
    rw [h2]
    have h3 : ∀ b, 𝔠.stackKernel ([], x) b = 0 := ENNReal.tsum_eq_zero.mp h0
    simp [h3]
  have h : ∀ᵐ ω ∂pathLaw 𝔠.stackKernel hK (Measure.dirac (some ([], x))),
      returnedBy γ x (n + 1) g φ ω = φ (g + γ x) := by
    filter_upwards [ae_pathLaw_dirac_eval_zero 𝔠 (some ([], x)),
      ae_of_ae_map (measurable_pi_apply 1).aemeasurable h1,
      ae_pathLaw_eval_succ_eq_none hK _] with ω h0 h1 hs
    have hn : ∀ i, ω (i + 1) = none := fun i => by
      induction i with
      | zero => exact h1
      | succ i ih => exact hs _ ih
    rw [returnedBy, if_pos ⟨0, n.succ_pos, h0⟩, Finset.sum_range_succ']
    simp [hn, h0]
  refine (lintegral_congr_ae h).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

variable {𝔠}

/-- **The run on stack configurations is the run on the stacks of pairs, summed over the return
outlets**: for an outlet `x`, the expectation of the return by `x` within `n` visits, from the
vertex `v` with the pending calls `st`, is the sum, over the outlets by which `v` and the pending
calls return, of the weight of the runs that empty the stack of the corresponding pairs within `n`
steps. -/
theorem expectedReturnedBy_eq_stackOutletSum (γ : V → ℝ≥0) {x : V} (hx : 𝔠.kind x = .outlet) (n : ℕ)
    (v : V) (st : List V) (g₀ : ℝ≥0∞) (φ : ℝ≥0∞ → ℝ≥0∞) :
    expectedReturnedBy 𝔠 γ x n g₀ φ (some (st, v)) =
      stackOutletSum 𝔠 x (𝔠.routine v) st fun x' l =>
        pairRuns 𝔠 γ n (𝔠.pair v (some x') :: l) fun g => φ (g₀ + g) := by
  classical
  induction n generalizing v st g₀ with
  | zero =>
    have h1 : expectedReturnedBy 𝔠 γ x 0 g₀ φ (some (st, v)) = 0 := by
      refine (lintegral_congr fun ω => ?_).trans lintegral_zero
      rw [returnedBy, if_neg fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)]
    exact h1.trans (stackOutletSum_zero x _ st).symm
  | succ n ih =>
    rcases hv : 𝔠.kind v
    · -- an outlet
      have hvo : v ∈ 𝔠.outlets (𝔠.routine v) := ⟨hv, rfl⟩
      rw [stackOutletSum_congr x _ st fun x' hx' l => pairRuns_outlet γ n hv hx' l _]
      cases st with
      | nil =>
        rw [stackOutletSum]
        by_cases hxv : x = v
        · subst hxv
          rw [expectedReturnedBy_self 𝔠 γ hx, if_pos hvo, if_pos rfl]
          change _ = emptyWithin _ _ _ n [] _
          rw [emptyWithin_nil, add_zero]
        · rw [expectedReturnedBy_succ 𝔠 γ n g₀ φ fun h => hxv (congrArg Prod.snd h).symm,
            stackKernel_smul_outlet_nil hv, expectedReturnedBy_none, mul_zero, add_zero,
            if_neg hxv, ite_self]
      | cons c st =>
        rw [expectedReturnedBy_succ 𝔠 γ n g₀ φ fun h => List.cons_ne_nil _ _ (congrArg Prod.fst h),
          stackKernel_smul_outlet_cons hv, expectedReturnedBy_none, mul_zero, add_zero, ih,
          stackOutletSum, tsum_eq_single v fun x' hx' => ?_]
        · rw [if_pos hvo]
          simp only [if_true, add_assoc]
        · split_ifs
          · exact stackOutletSum_zero x _ st
          · rfl
    · -- an ordinary vertex
      have hne : ((st, v) : List V × V) ≠ ([], x) := fun h => by
        have h1 : v = x := congrArg Prod.snd h
        rw [h1, hx] at hv
        exact absurd hv (by simp)
      rw [expectedReturnedBy_succ 𝔠 γ n g₀ φ hne, stackKernel_smul_ordinary hv,
        expectedReturnedBy_none, mul_zero, add_zero,
        stackOutletSum_congr x _ st fun x' hx' l => pairRuns_ordinary γ n hv hx' l _,
        stackOutletSum_tsum]
      refine tsum_congr fun w => ?_
      by_cases hw : 𝔠.transition v w = 0
      · rw [hw, zero_mul, zero_mul]
      · rw [ih, 𝔠.transition_routine v hv w hw]
        simp only [add_assoc]
    · -- a call vertex
      have hne : ((st, v) : List V × V) ≠ ([], x) := fun h => by
        have h1 : v = x := congrArg Prod.snd h
        rw [h1, hx] at hv
        exact absurd hv (by simp)
      rw [expectedReturnedBy_succ 𝔠 γ n g₀ φ hne, stackKernel_smul_call hv,
        expectedReturnedBy_none, mul_zero, add_zero, ih, stackOutletSum,
        stackOutletSum_congr x _ st fun x' hx' l => pairRuns_call γ n hv hx' l _,
        stackOutletSum_tsum]
      refine tsum_congr fun x' => ?_
      split_ifs with hx'
      · rw [one_mul, routine_returnVertex hv hx']
        simp only [add_assoc]
      · rw [zero_mul]

/-- **The run returns by `x` along the derivations from `(v, x)`, jointly in its visits and its
charge**: for an outlet `x` of the routine of `v` and any function `φ`, the expectation, under the
run on stack configurations from `v`, of `φ` of the charge of the first `n` visits on the event that
the run returns by `x` within them is the sum over the derivations of the outcome skeleton from
`(v, x)` of size at most `n` of the products of their weights times `φ` of their charges, a node at
a pair of the vertex `w` charged `γ w`. -/
theorem lintegral_stackRun_returnedBy (γ : V → ℝ≥0) (n : ℕ) {v x : V}
    (hx : x ∈ 𝔠.outlets (𝔠.routine v)) (φ : ℝ≥0∞ → ℝ≥0∞) :
    ∫⁻ ω, returnedBy γ x n 0 φ ω ∂𝔠.stackRun v =
      ∑' τ : 𝔠.outcomeSkeleton.Derivation (𝔠.pair v (some x)),
        𝔠.outcomeSkeleton.derivMass 𝔠.outcomeTable τ *
          if τ.nodeCount ≤ n then φ (τ.accumulatedCharge fun R _ => γ R.1.1) else 0 := by
  classical
  have h := expectedReturnedBy_eq_stackOutletSum (𝔠 := 𝔠) γ hx.1 n v [] 0 φ
  rw [stackOutletSum, if_pos hx] at h
  refine h.trans ?_
  rw [pairRuns, emptyWithin_singleton fun R p => 𝔠.toMultiset_outcomeMult _ _ _]
  simp only [zero_add]

/-- **The charge the run pays on the event that it returns by `x`**: for an outlet `x` of the
routine of `v`, the integral over that event of the total charge of the visits is the sum over the
derivations of the outcome skeleton from `(v, x)` of weight times charge. -/
theorem setLIntegral_stackRun_returnPathsBy (γ : V → ℝ≥0) {v x : V}
    (hx : x ∈ 𝔠.outlets (𝔠.routine v)) :
    ∫⁻ ω in returnPathsBy x, ∑' n, (ω n).elim 0 (fun a => (γ a.2 : ℝ≥0∞)) ∂𝔠.stackRun v =
      ∑' τ : 𝔠.outcomeSkeleton.Derivation (𝔠.pair v (some x)),
        𝔠.outcomeSkeleton.derivMass 𝔠.outcomeTable τ *
          τ.accumulatedCharge fun R _ => γ R.1.1 := by
  classical
  have hmono : Monotone fun (n : ℕ) (ω : ℕ → Option (List V × V)) =>
      returnedBy γ x n 0 (fun g => g) ω := fun n m hnm ω => by
    simp only [returnedBy]
    split_ifs with h1 h2
    · gcongr
    · exact absurd (h1.imp fun i hi => ⟨hi.1.trans_le hnm, hi.2⟩) h2
    · exact zero_le
    · exact le_rfl
  have hsup : ∀ ω : ℕ → Option (List V × V), ⨆ n, returnedBy γ x n 0 (fun g => g) ω =
      (returnPathsBy x).indicator
        (fun ω => ∑' n, (ω n).elim 0 fun a => (γ a.2 : ℝ≥0∞)) ω := fun ω => by
    by_cases hω : ω ∈ returnPathsBy x
    · rw [Set.indicator_of_mem hω, ENNReal.tsum_eq_iSup_nat]
      obtain ⟨m, hm⟩ := hω
      refine le_antisymm (iSup_mono fun n => ?_) (iSup_le fun n => ?_)
      · rw [returnedBy, zero_add]
        split_ifs
        · exact le_rfl
        · exact zero_le
      · refine le_iSup_of_le (n + (m + 1)) ?_
        rw [returnedBy, if_pos ⟨m, by omega, hm⟩, zero_add]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    · rw [Set.indicator_of_notMem hω]
      refine ENNReal.iSup_eq_zero.mpr fun n => ?_
      rw [returnedBy, if_neg fun ⟨i, _, hi⟩ => hω ⟨i, hi⟩]
  rw [← lintegral_indicator (measurableSet_returnPathsBy x), ← lintegral_congr hsup,
    lintegral_iSup (fun n => measurable_returnedBy γ x n 0 _) hmono,
    tsum_eq_iSup_tsum_ite_nodeCount_le]
  refine iSup_congr fun n => ?_
  rw [lintegral_stackRun_returnedBy γ n hx fun g => g]
  exact tsum_congr fun τ => by split_ifs <;> simp

/-- **Total charge and number of visits of the run, given that it returns by `x`**: for an outlet
`x` of the routine of `v` with `ot(v, x) > 0` and a charge `γ` on the vertices, the expected total
charge of the visits of the run from `v`, given that it returns by `x`, is the expected charge at
`(v, x)` of the chain conditioned on its outlet; and its expected number of visits, given that it
returns by `x`, is the expected size of that law at `(v, x)`. -/
theorem setLIntegral_stackRun_returnPathsBy_div (γ : V → ℝ≥0) {v x : V}
    (hx : x ∈ 𝔠.outlets (𝔠.routine v)) (hpos : 0 < 𝔠.outcomeTotal (𝔠.pair v (some x))) :
    (∫⁻ ω in returnPathsBy x, ∑' n, (ω n).elim 0 (fun a => (γ a.2 : ℝ≥0∞)) ∂𝔠.stackRun v) /
          𝔠.stackRun v (returnPathsBy x) =
        (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).expectedCharge
          (fun R _ => γ R.1.1.1) 𝔠.outletConditionedLaw.rows ⟨𝔠.pair v (some x), hpos⟩ ∧
      (∫⁻ ω in returnPathsBy x, ∑' n, (ω n).elim 0 (fun _ => 1) ∂𝔠.stackRun v) /
          𝔠.stackRun v (returnPathsBy x) =
        (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).expectedSize
          𝔠.outletConditionedLaw.rows ⟨𝔠.pair v (some x), hpos⟩ := by
  have hc := outletConditionedLaw_expectedCharge (𝔠 := 𝔠) (fun R _ => γ R.1.1.1)
    ⟨𝔠.pair v (some x), hpos⟩
  have hp : 𝔠.stackRun v (returnPathsBy x) = 𝔠.outcomeProb (𝔠.pair v (some x)) := by
    rw [stackRun_returnPathsBy hx, outcomeProb_some (pair_snd_some hx)]
  rw [hp]
  constructor
  · rw [setLIntegral_stackRun_returnPathsBy γ hx, hc.1]
    congr 1
    exact (tsum_derivMass_cutTable_mul_accumulatedCharge 𝔠.outcomeTable (fun R _ => γ R.1.1)
      ⟨𝔠.pair v (some x), hpos⟩).symm
  · have h1 := setLIntegral_stackRun_returnPathsBy (𝔠 := 𝔠) (fun _ => 1) hx
    simp only [ENNReal.coe_one] at h1
    rw [h1, hc.2]
    congr 1
    refine ((tsum_derivMass_cutTable_mul_nodeCount 𝔠.outcomeTable
      ⟨𝔠.pair v (some x), hpos⟩).trans (tsum_congr fun τ => ?_)).symm
    rw [← Derivation.accumulatedCharge_unitCharge]
    rfl

end RecursiveMarkovChain

end PricedGrammars

end

end
