/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainOutcomes
public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairChart
public import PricedGrammars.Countable.RecursiveMarkovChainReturnRun
import PricedGrammars.Classical.NonnegKernel.AvoidedStates
import PricedGrammars.Countable.RecursiveMarkovChainStackRunCharge

/-!
# The total charge of a returning run

Let `𝔠` be a recursive Markov chain on countably many vertices, run on its stack configurations. The
total charge of a run from `v` that returns by `x` is the accumulated charge of the derivation from
the returnable pair `(v, x)` that the run is. This gives a run a total charge at every charge on the
returnable pairs, and its expectation, given that the run returns by `x`, is the expected charge of
the pair law. At a charge of the steps it is the sum of the charges of the steps along the path.

## Main definitions

* `RecursiveMarkovChain.returnCharge` — the total charge of a run that returns by `x`, at a charge
  on the returnable pairs.
* `RecursiveMarkovChain.configStepCharge`, `RecursiveMarkovChain.stackRunCharge` — the charge of one
  step of the run and the sum along its path, at a charge of the steps.

## Main results

* `RecursiveMarkovChain.setLIntegral_returnCharge_div` — the expected total charge given the outlet
  is the expected charge of the pair law, at every charge on the returnable pairs.
* `RecursiveMarkovChain.setLIntegral_stackRunCharge_div` — the same for the sum along the path, at a
  charge of the steps.
* `RecursiveMarkovChain.ae_returnCharge_eq_stackRunCharge` — the two total charges agree on almost
  every returning run.
* `RecursiveMarkovChain.setLIntegral_returnPaths_stackRunCharge` — the returning charge at `v` is
  the total charge of the run integrated over the runs that return.
* `RecursiveMarkovChain.expectedCharge_pairLaw_eq_outletConditionedLaw` — at a charge on the
  vertices the pair law and the chain conditioned on its outlet have the same expected charge.

## Modeling decisions

* A charge of the steps is a charge on the vertex skeleton `RecursiveMarkovChain.vertexSkeleton`: an
  ordinary vertex may charge each of its steps differently, an outlet and a call vertex have one
  charge. It is read on the returnable pairs by `RecursiveMarkovChain.pairCharge`.
* The visit of the outlet by which the run returns is charged; nothing is charged after the run has
  stopped.
* A conditional expectation is written as the integral over the runs that return by `x` divided by
  the probability of returning by `x`, which is positive at a returnable pair.

## Scope

The vertices are countable, with any number of outlets; the chain need not return with probability
one, the charges are finite at each production, and the expectations may be infinite. The charge of
the runs that never return is not treated here.

## Tags

recursive Markov chain, returnable pair, pair law, total charge, expected charge, conditional
expectation
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton NonnegKernel

universe u

variable {V : Type u} {Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}

/-! ### The charge along the path of a run -/

open scoped Classical in
/-- **The charge of one step of the run**, read on two consecutive values of its path: at an
ordinary vertex the charge of the step to the vertex it reaches, at an outlet or a call vertex the
charge of its only production, and nothing once the run has stopped. -/
def configStepCharge (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) :
    Option (List V × V) → Option (List V × V) → ℝ≥0∞
  | none, _ => 0
  | some a, o =>
    if hv : 𝔠.kind a.2 = .ordinary then
      o.elim 0 fun b => if h : 𝔠.IsVertexStep a.2 b.2 then (γ a.2 ⟨b.2, h⟩ : ℝ≥0∞) else 0
    else γ a.2 ⟨a.2, Or.inr ⟨hv, rfl⟩⟩

/-- **The total charge of a path** at a charge of the steps: the charges of its steps, summed over
all times. -/
def stackRunCharge (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) (ω : ℕ → Option (List V × V)) :
    ℝ≥0∞ := ∑' n, configStepCharge γ (ω n) (ω (n + 1))

/-- A sum over the times of a function of two consecutive values, along the configurations of a
finished run, is the accumulated charge of the derivation, when the function reads the charge of the
step taken. -/
theorem tsum_consecutive_runConfigs {F : Option (List V × V) → Option (List V × V) → ℝ≥0∞}
    {γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0}
    (hord : ∀ {v w x : V} (hk : 𝔠.kind v = .ordinary) (ht : 𝔠.transition v w ≠ 0)
      (hw : 𝔠.CanReturnBy w x) (σ : List V), F (some (σ, v)) (some (σ, w)) =
        γ _ (returnStep (.ordinary hk ht hw) (some w) (Or.inl ⟨hk, ht, hw⟩)))
    (hrest : ∀ (r : 𝔠.ReturnPair) (p : 𝔠.returnPairSkeleton.Production r),
      𝔠.kind r.1.1 ≠ .ordinary → ∀ (σ : List V) (o), F (some (σ, r.1.1)) o = γ r p)
    {r : 𝔠.ReturnPair} (τ : 𝔠.returnPairSkeleton.Derivation r) :
    ∀ (σ : List V) (l : List (List V × V)),
      ∑' n : ℕ, F (runConfigs τ σ ++ l)[n]? (runConfigs τ σ ++ l)[n + 1]? =
        τ.accumulatedCharge γ + ∑' n : ℕ, F l[n]? l[n + 1]? := by
  have hc : ∀ (a : List V × V) (l : List (List V × V)),
      ∑' n : ℕ, F (a :: l)[n]? (a :: l)[n + 1]? =
        F (some a) l.head? + ∑' n : ℕ, F l[n]? l[n + 1]? := fun a l => by
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp [List.head?_eq_getElem?]
  simp_rw [← Derivation.statisticSum_charge]
  induction τ using returnDerivation_induction with
  | outlet hk =>
    intro σ l
    rw [runConfigs_outletRun, outletRun, Derivation.statisticSum_leafNode]
    exact (hc _ _).trans (congrArg (· + _)
      (hrest ⟨(_, _), .outlet hk⟩ _ (by rw [hk]; exact nofun) σ _))
  | step hk ht hw τ ih =>
    intro σ l
    rw [runConfigs_stepRun, List.cons_append, hc, ih, runConfigs_head?, ← add_assoc, stepRun,
      Derivation.statisticSum_singleNode]
    exact congrArg (· + _) (congrArg (· + _) (hord hk ht hw σ))
  | call hk hm hy hr τ₁ τ₂ ih₁ ih₂ =>
    intro σ l
    rw [runConfigs_callRun, List.cons_append, List.append_assoc, hc, ih₁, ih₂, ← add_assoc,
      ← add_assoc, callRun, Derivation.statisticSum_pairNode, ← add_assoc]
    exact congrArg (· + _) (congrArg (· + _) (congrArg (· + _)
      (hrest ⟨(_, _), .call hk hm hy hr⟩ _ (by rw [hk]; exact nofun) σ _)))

/-- **The total charge of the path of a finished run** is the accumulated charge of the derivation,
at the charge of the steps read on the returnable pairs. -/
theorem stackRunCharge_runPath (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0)
    {r : 𝔠.ReturnPair} (τ : 𝔠.returnPairSkeleton.Derivation r) :
    stackRunCharge γ (runPath τ) = τ.accumulatedCharge (𝔠.pairCharge γ) := by
  have h := tsum_consecutive_runConfigs (F := configStepCharge γ) (γ := 𝔠.pairCharge γ)
    (fun hk ht hw σ => by
      unfold pairCharge
      rw [dif_pos hk]
      exact (dif_pos hk).trans (dif_pos (Or.inl ⟨hk, ht⟩)))
    (fun r p hk σ o => by
      unfold pairCharge
      rw [dif_neg hk]
      exact dif_neg hk) τ [] []
  simp only [List.append_nil] at h
  exact h.trans (by simp [configStepCharge])

/-- The sum over the visits of the path of a finished run of a charge on the vertices is the
accumulated charge of the derivation. -/
theorem tsum_visits_runPath (γ : V → ℝ≥0) {r : 𝔠.ReturnPair}
    (τ : 𝔠.returnPairSkeleton.Derivation r) :
    ∑' n, (runPath τ n).elim 0 (fun a => (γ a.2 : ℝ≥0∞)) =
      τ.accumulatedCharge (fun r _ => γ r.1.1) := by
  have h := tsum_consecutive_runConfigs
    (F := fun o _ => o.elim 0 (fun a : List V × V => (γ a.2 : ℝ≥0∞)))
    (γ := fun (r : 𝔠.ReturnPair) (_ : 𝔠.returnPairSkeleton.Production r) => γ r.1.1)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) τ [] []
  simp only [List.append_nil] at h
  exact h.trans (by simp)

/-! ### The total charge at a charge on the returnable pairs -/

open scoped Classical in
/-- **The total charge of a run that returns by `x`**, at any charge on the returnable pairs: the
charge of the derivation from `(v, x)` that the run is, and `0` at a path that is no finished run
from `v` by `x`. Such a charge may read the outlets by which the pending calls will return, which
the path shows only later; the derivation has them at its nodes. One derivation at most has a given
path, so the sum has one term at most that is not zero. -/
def returnCharge {v x : V} (h : 𝔠.CanReturnBy v x)
    (γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0) (ω : ℕ → Option (List V × V)) : ℝ≥0∞ :=
  ∑' τ : 𝔠.returnPairSkeleton.Derivation ⟨(v, x), h⟩,
    if runPath τ = ω then τ.accumulatedCharge γ else 0

/-- The total charge of a finished run is the accumulated charge of its derivation. -/
theorem returnCharge_runPath {v x : V} (h : 𝔠.CanReturnBy v x)
    (γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0)
    (τ : 𝔠.returnPairSkeleton.Derivation ⟨(v, x), h⟩) :
    returnCharge h γ (runPath τ) = τ.accumulatedCharge γ := by
  classical
  unfold returnCharge
  rw [tsum_eq_single τ fun τ' hne => if_neg fun h' => hne (runPath_injective _ h'), if_pos rfl]

/-- **The expected charge of the run given its outlet**: at every charge on the returnable pairs,
the expected total charge of the run from `v` given that it returns by `x` is the expected charge at
`(v, x)` of the pair law, finite or not. -/
theorem setLIntegral_returnCharge_div {v x : V} (h : 𝔠.CanReturnBy v x)
    (γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0) :
    (∫⁻ ω in returnPathsBy x, returnCharge h γ ω ∂𝔠.stackRun v) / 𝔠.stackRun v (returnPathsBy x) =
      𝔠.returnPairSkeleton.expectedCharge γ 𝔠.pairLaw.rows ⟨(v, x), h⟩ := by
  rw [setLIntegral_stackRun_returnPathsBy_eq_tsum h, expectedCharge_pairLaw,
    stackRun_returnPathsBy_eq_returnProb (mem_outlets_of_canReturnBy h)]
  simp_rw [returnCharge_runPath]

/-- **At a charge of the steps the total charge is the sum along the path**, on almost every run
that returns by `x`. -/
theorem ae_returnCharge_eq_stackRunCharge {v x : V} (h : 𝔠.CanReturnBy v x)
    (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) :
    ∀ᵐ ω ∂(𝔠.stackRun v).restrict (returnPathsBy x),
      returnCharge h (𝔠.pairCharge γ) ω = stackRunCharge γ ω := by
  rw [restrict_stackRun_returnPathsBy h, Measure.ae_sum_iff]
  refine fun τ => Measure.ae_smul_measure ?_ _
  rw [ae_dirac_eq]
  exact (returnCharge_runPath h _ τ).trans (stackRunCharge_runPath γ τ).symm

/-- **The expected charge of the steps given the outlet**: at a charge of the steps, the expected
sum of the charges along the path of the run from `v`, given that it returns by `x`, is the expected
charge at `(v, x)` of the pair law. -/
theorem setLIntegral_stackRunCharge_div {v x : V} (h : 𝔠.CanReturnBy v x)
    (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) :
    (∫⁻ ω in returnPathsBy x, stackRunCharge γ ω ∂𝔠.stackRun v) / 𝔠.stackRun v (returnPathsBy x) =
      𝔠.returnPairSkeleton.expectedCharge (𝔠.pairCharge γ) 𝔠.pairLaw.rows ⟨(v, x), h⟩ := by
  rw [setLIntegral_stackRun_returnPathsBy_eq_tsum h, expectedCharge_pairLaw,
    stackRun_returnPathsBy_eq_returnProb (mem_outlets_of_canReturnBy h)]
  simp_rw [stackRunCharge_runPath]

/-- **The conditioned chain and the pair law have the same expected charge**, at a charge on the
vertices and at every returnable pair: both are the expected charge of the visits of the run from
`v` given that it returns by `x`. -/
theorem expectedCharge_pairLaw_eq_outletConditionedLaw {v x : V} (h : 𝔠.CanReturnBy v x)
    (hpos : 0 < 𝔠.outcomeTotal (𝔠.pair v (some x))) (γ : V → ℝ≥0) :
    𝔠.returnPairSkeleton.expectedCharge (fun r _ => γ r.1.1) 𝔠.pairLaw.rows ⟨(v, x), h⟩ =
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).expectedCharge
          (fun R _ => γ R.1.1.1) 𝔠.outletConditionedLaw.rows ⟨𝔠.pair v (some x), hpos⟩ := by
  rw [← (setLIntegral_stackRun_returnPathsBy_div γ (mem_outlets_of_canReturnBy h) hpos).1,
    setLIntegral_stackRun_returnPathsBy_eq_tsum h, expectedCharge_pairLaw,
    stackRun_returnPathsBy_eq_returnProb (mem_outlets_of_canReturnBy h)]
  simp_rw [tsum_visits_runPath]

/-! ### The runs that return, by any outlet -/

/-- Almost no run returns by two outlets. -/
theorem aedisjoint_returnPathsBy (v : V) {x y : V} (hx : 𝔠.kind x = .outlet)
    (hy : 𝔠.kind y = .outlet) (hne : x ≠ y) :
    AEDisjoint (𝔠.stackRun v) (returnPathsBy x) (returnPathsBy y) := by
  have hrow : ∀ {z : V}, 𝔠.kind z = .outlet → ∀ j, 𝔠.stackKernel ([], z) j = 0 := fun hz j => by
    simp [stackKernel, hz]
  have h1 := ae_pathLaw_eq_none_of_row_eq_zero (isSubstochastic_stackKernel (𝔠 := 𝔠)) ([], v)
    (hrow hx)
  have h2 := ae_pathLaw_eq_none_of_row_eq_zero (isSubstochastic_stackKernel (𝔠 := 𝔠)) ([], v)
    (hrow hy)
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (h1.and h2))
  rintro ⟨h1, h2⟩
  obtain ⟨⟨n, hn⟩, m, hm⟩ := hω
  rcases lt_trichotomy n m with h | rfl | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have := h1 n hn k
    rw [show n + 1 + k = n + k + 1 by omega, hm] at this
    cases this
  · rw [hn] at hm
    exact hne (congrArg Prod.snd (Option.some.inj hm))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have := h2 m hm k
    rw [show m + 1 + k = m + k + 1 by omega, hn] at this
    cases this

/-- An integral over the returning runs is the sum over the outlets of the integrals over the runs
that return by each. -/
theorem setLIntegral_returnPaths_eq_tsum_outlet (v : V) (F : (ℕ → Option (List V × V)) → ℝ≥0∞) :
    ∫⁻ ω in 𝔠.returnPaths, F ω ∂𝔠.stackRun v =
      ∑' x : {x // 𝔠.kind x = .outlet}, ∫⁻ ω in returnPathsBy x.1, F ω ∂𝔠.stackRun v := by
  have hd : Pairwise fun x y : {x // 𝔠.kind x = .outlet} =>
      AEDisjoint (𝔠.stackRun v) (returnPathsBy x.1) (returnPathsBy y.1) :=
    fun x y hne => aedisjoint_returnPathsBy v x.2 y.2 fun h => hne (Subtype.ext h)
  have hm : ∀ x : {x // 𝔠.kind x = .outlet},
      NullMeasurableSet (returnPathsBy x.1 : Set (ℕ → Option (List V × V))) (𝔠.stackRun v) :=
    fun x => (measurableSet_returnPathsBy x.1).nullMeasurableSet
  rw [returnPaths_eq_iUnion]
  exact lintegral_iUnion₀ hm hd F

/-- An integral over the returning runs from `v` is the sum of the integrals over the runs that
return by each outlet returnable from `v`. -/
theorem setLIntegral_returnPaths_eq_tsum (v : V) (F : (ℕ → Option (List V × V)) → ℝ≥0∞) :
    ∫⁻ ω in 𝔠.returnPaths, F ω ∂𝔠.stackRun v =
      ∑' x : {x // 𝔠.CanReturnBy v x}, ∫⁻ ω in returnPathsBy x.1, F ω ∂𝔠.stackRun v := by
  classical
  rw [setLIntegral_returnPaths_eq_tsum_outlet]
  have h0 : ∀ x, 𝔠.kind x = .outlet → ¬𝔠.CanReturnBy v x →
      ∫⁻ ω in returnPathsBy x, F ω ∂𝔠.stackRun v = 0 := fun x hx h =>
    setLIntegral_measure_zero _ _ (by rw [stackRun_returnPathsBy_of_kind hx, returnProb_eq_zero h])
  let g : V → ℝ≥0∞ := fun x =>
    if 𝔠.CanReturnBy v x then ∫⁻ ω in returnPathsBy x, F ω ∂𝔠.stackRun v else 0
  have h1 : ∑' x : {x // 𝔠.kind x = .outlet}, ∫⁻ ω in returnPathsBy x.1, F ω ∂𝔠.stackRun v =
      ∑' x : {x // 𝔠.kind x = .outlet}, g x.1 := tsum_congr fun x => by
    by_cases h : 𝔠.CanReturnBy v x.1
    · exact (if_pos h).symm
    · exact (h0 x.1 x.2 h).trans (if_neg h).symm
  have h2 : ∑' x : {x // 𝔠.CanReturnBy v x}, ∫⁻ ω in returnPathsBy x.1, F ω ∂𝔠.stackRun v =
      ∑' x : {x // 𝔠.CanReturnBy v x}, g x.1 := tsum_congr fun x => (if_pos x.2).symm
  have hg : ∀ x, g x ≠ 0 → 𝔠.CanReturnBy v x := fun x hx => by
    by_contra h; exact hx (if_neg h)
  rw [h1, h2]
  exact (tsum_subtype_eq_of_support_subset (s := {x | 𝔠.kind x = .outlet})
    fun x hx => (hg x hx).kind).trans (tsum_subtype_eq_of_support_subset
      (s := {x | 𝔠.CanReturnBy v x}) hg).symm

/-- **The returning charge is the expected charge of the runs that return**: at every chain and
every charge of the steps, the total charge of the run from `v`, integrated over the runs that
return, is the returning charge at `v`. A run that never returns contributes nothing to it. -/
theorem setLIntegral_returnPaths_stackRunCharge (v : V)
    (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) :
    ∫⁻ ω in 𝔠.returnPaths, stackRunCharge γ ω ∂𝔠.stackRun v =
      𝔠.returningCharge (𝔠.pairCharge γ) v := by
  rw [setLIntegral_returnPaths_eq_tsum, returningCharge_eq]
  refine tsum_congr fun x => ?_
  rw [setLIntegral_stackRun_returnPathsBy_eq_tsum x.2]
  simp_rw [stackRunCharge_runPath]

end RecursiveMarkovChain

end PricedGrammars
