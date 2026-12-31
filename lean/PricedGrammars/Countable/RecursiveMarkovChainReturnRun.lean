/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainFittedRuns
import PricedGrammars.Countable.DerivationConstructorMasses
import PricedGrammars.Countable.Finishing

/-!
# The returning runs of a recursive Markov chain are the derivations on its returnable pairs

Let `𝔠` be a recursive Markov chain on countably many vertices, run on its stack configurations. A
derivation from the returnable pair `(v, x)` is a finished run from `v` that returns by `x`: read
depth first, over the list of pending calls, its nodes are the configurations of the run. Different
derivations have different paths, the path of a derivation has the probability of the derivation's
mass, and these masses sum to the probability of returning by `x`. So on the event that it returns
by `x` the run is carried by the paths of the derivations from `(v, x)`, and given that event it is
the derivation drawn by the pair law.

## Main definitions

* `RecursiveMarkovChain.runConfigs` — the stack configurations of a finished run, over a list of
  pending calls.
* `RecursiveMarkovChain.runPath` — the path of a finished run.

## Main results

* `RecursiveMarkovChain.restrict_stackRun_returnPathsBy` — the law of the run restricted to the
  paths that return by `x`, as a sum over the derivations from `(v, x)`.
* `RecursiveMarkovChain.cond_stackRun_returnPathsBy` — the run given that it returns by `x`: the
  derivation from `(v, x)` drawn by the pair law.
* `RecursiveMarkovChain.setLIntegral_stackRun_returnPathsBy_eq_tsum` — the integral of any function
  over the runs that return by `x`.
* `RecursiveMarkovChain.length_runConfigs` — a finished run has one configuration for each node of
  its derivation.
* `RecursiveMarkovChain.runPath_injective` — a finished run is determined by its path.
* `RecursiveMarkovChain.stackRun_singleton_runPath` — the probability of one finished run.
* `RecursiveMarkovChain.returnDerivation_induction` — every derivation on the returnable pairs is
  built from outlets by steps and calls.

## Modeling decisions

* A path is a function `ℕ → Option (List V × V)`, `none` once the run has stopped, as in
  `RecursiveMarkovChain.stackRun`; the first component is the list of pending calls, the innermost
  first.
* At a call the two derivations below it are read in the order of the run: the called run with the
  call pending, then the run from the return vertex. Where the two pairs are the same rule the
  first of the two references is the called run.
* The mass of a derivation is its mass under the chain's weights,
  `RecursiveMarkovChain.returnWeightTable`: the product of the probabilities of its steps, a call
  and an outlet counting one.

## Scope

The vertices are countable, with any number of outlets; the chain need not return with probability
one. The runs that never return are not described here.

## Tags

recursive Markov chain, stack configuration, path law, returnable pair, derivation, pair law
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton NonnegKernel

universe u

variable {V : Type u} {Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}

/-! ### Every derivation is a finished run built step by step -/

/-- The production of a step of an ordinary vertex references the pair of the vertex it reaches. -/
theorem mult_returnStep_ordinary {v w x : V} (hk : 𝔠.kind v = .ordinary)
    (ht : 𝔠.transition v w ≠ 0) (hw : 𝔠.CanReturnBy w x) :
    𝔠.returnPairSkeleton.mult ⟨(v, x), .ordinary hk ht hw⟩
      (returnStep (.ordinary hk ht hw) (some w) (Or.inl ⟨hk, ht, hw⟩)) =
        Finsupp.single ⟨(w, x), hw⟩ 1 := by
  classical
  refine Finsupp.ext fun q => (mult_returnStep _ _ _ q).trans ?_
  rw [returnMult_ordinary hk, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Subtype.ext_iff]

/-- The production of a call references the pair of its inlet and that of its return vertex. -/
theorem mult_returnStep_call {c y x : V} (hk : 𝔠.kind c = .call)
    (hm : y ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c)))
    (hy : 𝔠.CanReturnBy (𝔠.inlet c) y) (hr : 𝔠.CanReturnBy (𝔠.returnVertex c y) x) :
    𝔠.returnPairSkeleton.mult ⟨(c, x), .call hk hm hy hr⟩
      (returnStep (.call hk hm hy hr) (some y) (Or.inr ⟨hk, hm, hy, hr⟩)) =
        Finsupp.single ⟨(𝔠.inlet c, y), hy⟩ 1 + Finsupp.single ⟨(𝔠.returnVertex c y, x), hr⟩ 1 := by
  classical
  refine Finsupp.ext fun q => (mult_returnStep _ _ _ q).trans ?_
  rw [returnMult_call hk, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply,
    Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Subtype.ext_iff]

/-- **Every derivation on the returnable pairs is a finished run built step by step**: what holds at
an outlet, passes through a step of an ordinary vertex and through a call, holds of every
derivation. -/
theorem returnDerivation_induction {C : ∀ r, 𝔠.returnPairSkeleton.Derivation r → Prop}
    (outlet : ∀ {x : V} (hk : 𝔠.kind x = .outlet), C _ (outletRun hk))
    (step : ∀ {v w x : V} (hk : 𝔠.kind v = .ordinary) (ht : 𝔠.transition v w ≠ 0)
      (hw : 𝔠.CanReturnBy w x) (τ : 𝔠.returnPairSkeleton.Derivation ⟨(w, x), hw⟩),
      C _ τ → C _ (stepRun hk ht hw τ))
    (call : ∀ {c y x : V} (hk : 𝔠.kind c = .call)
      (hm : y ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c))) (hy : 𝔠.CanReturnBy (𝔠.inlet c) y)
      (hr : 𝔠.CanReturnBy (𝔠.returnVertex c y) x)
      (τ₁ : 𝔠.returnPairSkeleton.Derivation ⟨(𝔠.inlet c, y), hy⟩)
      (τ₂ : 𝔠.returnPairSkeleton.Derivation ⟨(𝔠.returnVertex c y, x), hr⟩),
      C _ τ₁ → C _ τ₂ → C _ (callRun hk hm hy hr τ₁ τ₂))
    {r : 𝔠.ReturnPair} (τ : 𝔠.returnPairSkeleton.Derivation r) : C r τ := by
  induction τ with
  | @node r p ch ih =>
    obtain ⟨⟨v, x⟩, hx⟩ := r
    obtain ⟨s, hs⟩ := p
    cases s with
    | none =>
      have hk : 𝔠.kind v = .outlet := hs
      have e : x = v := (canReturnBy_outlet_iff hk).1 hx
      subst e
      exact Eq.mpr (congrArg (C _) (Derivation.node_eq_leafNode _
        (Finsupp.ext fun q => mult_returnStep (.outlet hk) none hk q) ch)) (outlet hk)
    | some w =>
      rcases hs with ⟨hk, ht, hw⟩ | ⟨hk, hm, hy, hr⟩
      · exact Eq.mpr (congrArg (C _) (Derivation.node_eq_singleNode _
          (mult_returnStep_ordinary hk ht hw) ch)) (step hk ht hw _ (ih _ _))
      · exact Eq.mpr (congrArg (C _) (Derivation.node_eq_pairNode _
          (mult_returnStep_call hk hm hy hr) ch)) (call hk hm hy hr _ _ (ih _ _) (ih _ _))

/-! ### The configurations of a finished run -/

open scoped Classical in
/-- **The stack configurations of a finished run**, in the order of the run, over a list `σ` of
pending calls: first the vertex of the run over `σ`; then nothing at an outlet, the configurations
of the rest of the run over `σ` at an ordinary vertex, and at a call `c` those of the called run
over `c :: σ` and then those of the run from the return vertex over `σ`. There is one configuration
for each node of the derivation (`RecursiveMarkovChain.length_runConfigs`). -/
def runConfigs : ∀ {r : 𝔠.ReturnPair}, 𝔠.returnPairSkeleton.Derivation r → List V →
    List (List V × V)
  | r, .node p ch, σ => (σ, r.1.1) ::
    match p.1 with
    | none => []
    | some w =>
      if 𝔠.kind r.1.1 = .ordinary then
        if hw : 𝔠.CanReturnBy w r.1.2 then
          if h : 0 < 𝔠.returnPairSkeleton.mult r p ⟨(w, r.1.2), hw⟩ then
            runConfigs (ch ⟨(w, r.1.2), hw⟩ ⟨0, h⟩) σ else [] else []
      else
        (if hy : 𝔠.CanReturnBy (𝔠.inlet r.1.1) w then
          if h : 0 < 𝔠.returnPairSkeleton.mult r p ⟨(𝔠.inlet r.1.1, w), hy⟩ then
            runConfigs (ch ⟨(𝔠.inlet r.1.1, w), hy⟩ ⟨0, h⟩) (r.1.1 :: σ) else [] else []) ++
        if hr : 𝔠.CanReturnBy (𝔠.returnVertex r.1.1 w) r.1.2 then
          if h : 0 < 𝔠.returnPairSkeleton.mult r p ⟨(𝔠.returnVertex r.1.1 w, r.1.2), hr⟩ then
            runConfigs (ch ⟨(𝔠.returnVertex r.1.1 w, r.1.2), hr⟩
              ⟨𝔠.returnPairSkeleton.mult r p ⟨(𝔠.returnVertex r.1.1 w, r.1.2), hr⟩ - 1,
                Nat.sub_lt h Nat.one_pos⟩) σ else [] else []

theorem runConfigs_outletRun {x : V} (hk : 𝔠.kind x = .outlet) (σ : List V) :
    runConfigs (outletRun hk) σ = [(σ, x)] := rfl

theorem runConfigs_stepRun {v w x : V} (hk : 𝔠.kind v = .ordinary)
    (ht : 𝔠.transition v w ≠ 0) (hw : 𝔠.CanReturnBy w x)
    (τ : 𝔠.returnPairSkeleton.Derivation ⟨(w, x), hw⟩) (σ : List V) :
    runConfigs (stepRun hk ht hw τ) σ = (σ, v) :: runConfigs τ σ := by
  classical
  have h1 : 0 < 𝔠.returnPairSkeleton.mult ⟨(v, x), .ordinary hk ht hw⟩
      (returnStep (.ordinary hk ht hw) (some w) (Or.inl ⟨hk, ht, hw⟩)) ⟨(w, x), hw⟩ := by
    rw [mult_returnStep_ordinary hk ht hw, Finsupp.single_eq_same]
    exact one_pos
  unfold stepRun Derivation.singleNode
  rw [runConfigs]
  simp only [returnStep]
  rw [if_pos hk, dif_pos hw]
  exact congrArg ((σ, v) :: ·) ((dif_pos h1).trans (congrArg (runConfigs · σ) (dif_pos trivial)))

theorem runConfigs_callRun {c y x : V} (hk : 𝔠.kind c = .call)
    (hm : y ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c)))
    (hy : 𝔠.CanReturnBy (𝔠.inlet c) y) (hr : 𝔠.CanReturnBy (𝔠.returnVertex c y) x)
    (τ₁ : 𝔠.returnPairSkeleton.Derivation ⟨(𝔠.inlet c, y), hy⟩)
    (τ₂ : 𝔠.returnPairSkeleton.Derivation ⟨(𝔠.returnVertex c y, x), hr⟩) (σ : List V) :
    runConfigs (callRun hk hm hy hr τ₁ τ₂) σ =
      (σ, c) :: (runConfigs τ₁ (c :: σ) ++ runConfigs τ₂ σ) := by
  classical
  have h1 : 𝔠.returnPairSkeleton.mult ⟨(c, x), .call hk hm hy hr⟩
      (returnStep (.call hk hm hy hr) (some y) (Or.inr ⟨hk, hm, hy, hr⟩)) ⟨(𝔠.inlet c, y), hy⟩ =
      1 + if (⟨(𝔠.returnVertex c y, x), hr⟩ : 𝔠.ReturnPair) = ⟨(𝔠.inlet c, y), hy⟩
        then 1 else 0 := by
    rw [mult_returnStep_call hk hm hy hr, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_apply]
  have h2 : 𝔠.returnPairSkeleton.mult ⟨(c, x), .call hk hm hy hr⟩
      (returnStep (.call hk hm hy hr) (some y) (Or.inr ⟨hk, hm, hy, hr⟩))
        ⟨(𝔠.returnVertex c y, x), hr⟩ =
      (if (⟨(𝔠.inlet c, y), hy⟩ : 𝔠.ReturnPair) = ⟨(𝔠.returnVertex c y, x), hr⟩
        then 1 else 0) + 1 := by
    rw [mult_returnStep_call hk hm hy hr, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_apply]
  have h1' := (Nat.lt_add_right _ Nat.one_pos).trans_eq h1.symm
  have h2' := (Nat.lt_add_left _ Nat.one_pos).trans_eq h2.symm
  unfold callRun Derivation.pairNode
  rw [runConfigs]
  simp only [returnStep]
  have hk' : ¬𝔠.kind c = .ordinary := by rw [hk]; exact nofun
  rw [if_neg hk', dif_pos hy, dif_pos hr]
  refine congrArg ((σ, c) :: ·) (congrArg₂ (· ++ ·)
    ((dif_pos (h1' : 0 < 𝔠.returnPairSkeleton.mult _ _ _)).trans
      (congrArg (runConfigs · (c :: σ)) (dif_pos ⟨trivial, trivial⟩)))
    ((dif_pos (h2' : 0 < 𝔠.returnPairSkeleton.mult _ _ _)).trans
      (congrArg (runConfigs · σ) ((dif_neg ?_).trans (dif_pos trivial)))))
  rintro ⟨h3, h4⟩
  rw [if_pos h3] at h2
  have h5 : 𝔠.returnPairSkeleton.mult _ _ _ - 1 = 0 := h4
  exact absurd ((congrArg (· - 1) h2).symm.trans h5) (by decide)

/-- **A finished run has one configuration for each node** of its derivation. -/
theorem length_runConfigs {r : 𝔠.ReturnPair} (τ : 𝔠.returnPairSkeleton.Derivation r) (σ : List V) :
    (runConfigs τ σ).length = τ.nodeCount := by
  suffices h : ((runConfigs τ σ).length : ℝ≥0∞) = τ.nodeCount from Nat.cast_injective h
  rw [← Derivation.accumulatedCharge_unitCharge, ← Derivation.statisticSum_charge]
  induction τ using returnDerivation_induction generalizing σ with
  | outlet hk =>
    rw [runConfigs_outletRun, outletRun, Derivation.statisticSum_leafNode]
    simp [unitCharge]
  | step hk ht hw τ ih =>
    rw [runConfigs_stepRun, stepRun, Derivation.statisticSum_singleNode, ← ih σ]
    simp [unitCharge, add_comm]
  | @call c _ _ hk hm hy hr τ₁ τ₂ ih₁ ih₂ =>
    rw [runConfigs_callRun, callRun, Derivation.statisticSum_pairNode, ← ih₁ (c :: σ), ← ih₂ σ]
    simp [unitCharge, add_comm]

/-! ### The masses of the finished runs -/

theorem derivMass_outletRun {x : V} (hk : 𝔠.kind x = .outlet) :
    𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable (outletRun hk) = 1 :=
  derivMass_leafNode _ _ _

theorem derivMass_stepRun {v w x : V} (hk : 𝔠.kind v = .ordinary)
    (ht : 𝔠.transition v w ≠ 0) (hw : 𝔠.CanReturnBy w x)
    (τ : 𝔠.returnPairSkeleton.Derivation ⟨(w, x), hw⟩) :
    𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable (stepRun hk ht hw τ) =
      𝔠.transition v w * 𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable τ := by
  rw [stepRun, derivMass_singleNode]
  exact congrArg (· * _) (if_pos hk)

theorem derivMass_callRun {c y x : V} (hk : 𝔠.kind c = .call)
    (hm : y ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c)))
    (hy : 𝔠.CanReturnBy (𝔠.inlet c) y) (hr : 𝔠.CanReturnBy (𝔠.returnVertex c y) x)
    (τ₁ : 𝔠.returnPairSkeleton.Derivation ⟨(𝔠.inlet c, y), hy⟩)
    (τ₂ : 𝔠.returnPairSkeleton.Derivation ⟨(𝔠.returnVertex c y, x), hr⟩) :
    𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable (callRun hk hm hy hr τ₁ τ₂) =
      𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable τ₁ *
        𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable τ₂ := by
  rw [callRun, derivMass_pairNode]
  exact (congrArg (· * _) (if_neg (by rw [hk]; exact nofun))).trans (one_mul _)

/-! ### The path of a finished run and its probability -/

theorem runConfigs_head? {r : 𝔠.ReturnPair} (τ : 𝔠.returnPairSkeleton.Derivation r) (σ : List V)
    (l : List (List V × V)) : (runConfigs τ σ ++ l).head? = some (σ, r.1.1) := by
  cases τ; rw [runConfigs]; rfl

/-- **The path of a finished run**: the stack configuration at each time, and `none` once the run
has returned. It is a point of the space on which `RecursiveMarkovChain.stackRun` is a measure. -/
def runPath {r : 𝔠.ReturnPair} (τ : 𝔠.returnPairSkeleton.Derivation r) (n : ℕ) :
    Option (List V × V) := (runConfigs τ [])[n]?

variable (𝔠) in
/-- The product of the one-step probabilities of the run along a list of configurations, the step
that stops after the last one included. -/
def stackStepProduct (l : List (List V × V)) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range l.length,
    stepKernel 𝔠.stackKernel isSubstochastic_stackKernel l[i]? {l[i + 1]?}

omit [Countable V] in
theorem stackStepProduct_cons (a : List V × V) (l : List (List V × V)) :
    𝔠.stackStepProduct (a :: l) =
      stepKernel 𝔠.stackKernel isSubstochastic_stackKernel (some a) {l.head?} *
        𝔠.stackStepProduct l := by
  unfold stackStepProduct
  rw [List.length_cons, Finset.prod_range_succ', mul_comm]
  simp [List.head?_eq_getElem?]

/-- The product of the one-step probabilities along the configurations of a finished run is the mass
of the run, times the step after its last configuration. -/
theorem stackStepProduct_runConfigs {r : 𝔠.ReturnPair} (τ : 𝔠.returnPairSkeleton.Derivation r) :
    ∀ (σ : List V) (l : List (List V × V)), 𝔠.stackStepProduct (runConfigs τ σ ++ l) =
      𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable τ *
        (stepKernel 𝔠.stackKernel isSubstochastic_stackKernel (some (σ, r.1.2)) {l.head?} *
          𝔠.stackStepProduct l) := by
  classical
  induction τ using returnDerivation_induction with
  | outlet hk =>
    intro σ l
    rw [runConfigs_outletRun, derivMass_outletRun, one_mul]
    exact stackStepProduct_cons _ _
  | step hk ht hw τ ih =>
    intro σ l
    rw [runConfigs_stepRun, List.cons_append, stackStepProduct_cons, ih, derivMass_stepRun,
      runConfigs_head?, stepKernel_some_apply_some, ← mul_assoc]
    congr 2
    simp [stackKernel, hk]
  | call hk hm hy hr τ₁ τ₂ ih₁ ih₂ =>
    intro σ l
    rw [runConfigs_callRun, List.cons_append, stackStepProduct_cons, List.append_assoc, ih₁, ih₂,
      derivMass_callRun, runConfigs_head?, runConfigs_head?, stepKernel_some_apply_some,
      stepKernel_some_apply_some]
    simp only [stackKernel, hk, hm.1, if_true, one_mul]
    ring

/-- **The configurations of a finished run determine it**, and determine where it ends in a longer
list: over the same pending calls no finished run is a proper beginning of another. -/
theorem runConfigs_append_inj {r : 𝔠.ReturnPair} (τ : 𝔠.returnPairSkeleton.Derivation r) :
    ∀ (σ : List V) {r' : 𝔠.ReturnPair} (τ' : 𝔠.returnPairSkeleton.Derivation r')
      (l l' : List (List V × V)), runConfigs τ σ ++ l = runConfigs τ' σ ++ l' →
      (⟨r, τ⟩ : Σ r, 𝔠.returnPairSkeleton.Derivation r) = ⟨r', τ'⟩ ∧ l = l' := by
  have hkind : ∀ {r r' : 𝔠.ReturnPair} (τ : 𝔠.returnPairSkeleton.Derivation r)
      (τ' : 𝔠.returnPairSkeleton.Derivation r') {σ : List V} {l l' : List (List V × V)},
      runConfigs τ σ ++ l = runConfigs τ' σ ++ l' → 𝔠.kind r.1.1 = 𝔠.kind r'.1.1 :=
    fun τ τ' σ l l' h => by
      have h1 := congrArg List.head? h
      rw [runConfigs_head?, runConfigs_head?] at h1
      exact congrArg (fun a => 𝔠.kind a.2) (Option.some.inj h1)
  induction τ using returnDerivation_induction with
  | outlet hk =>
    intro σ r' τ' l l' h
    have hv := hk.symm.trans (hkind _ _ h)
    cases τ' using returnDerivation_induction with
    | outlet hk' =>
      simp only [runConfigs_outletRun, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨-, rfl⟩, h⟩ := h
      exact ⟨rfl, h⟩
    | step hk' _ _ _ _ => exact absurd (hv.trans hk') nofun
    | call hk' _ _ _ _ _ _ _ => exact absurd (hv.trans hk') nofun
  | step hk ht hw τ ih =>
    intro σ r' τ' l l' h
    have hv := hk.symm.trans (hkind _ _ h)
    cases τ' using returnDerivation_induction with
    | outlet hk' => exact absurd (hv.trans hk') nofun
    | step hk' ht' hw' τ' _ =>
      simp only [runConfigs_stepRun, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨-, rfl⟩, h⟩ := h
      obtain ⟨h1, h2⟩ := ih σ τ' l l' h
      cases h1
      exact ⟨rfl, h2⟩
    | call hk' _ _ _ _ _ _ _ => exact absurd (hv.trans hk') nofun
  | call hk hm hy hr τ₁ τ₂ ih₁ ih₂ =>
    intro σ r' τ' l l' h
    have hv := hk.symm.trans (hkind _ _ h)
    cases τ' using returnDerivation_induction with
    | outlet hk' => exact absurd (hv.trans hk') nofun
    | step hk' _ _ _ _ => exact absurd (hv.trans hk') nofun
    | call hk' hm' hy' hr' τ₁' τ₂' _ _ =>
      simp only [runConfigs_callRun, List.cons_append, List.cons.injEq, Prod.mk.injEq,
        List.append_assoc] at h
      obtain ⟨⟨-, rfl⟩, h⟩ := h
      obtain ⟨h1, h2⟩ := ih₁ _ τ₁' _ _ h
      cases h1
      obtain ⟨h1, h3⟩ := ih₂ _ τ₂' _ _ h2
      cases h1
      exact ⟨rfl, h3⟩

/-- Two finished runs from the same pair with the same path are the same. -/
theorem runPath_injective (r : 𝔠.ReturnPair) :
    Function.Injective (runPath : 𝔠.returnPairSkeleton.Derivation r → _) := by
  intro τ τ' h
  have h1 : runConfigs τ [] = runConfigs τ' [] := List.ext_getElem? fun n => congrFun h n
  have h2 := (runConfigs_append_inj τ [] τ' [] [] (by rw [h1])).1
  cases h2
  rfl

theorem runPath_eq_none {r : 𝔠.ReturnPair} (τ : 𝔠.returnPairSkeleton.Derivation r) {n : ℕ}
    (hn : (runConfigs τ []).length ≤ n) : runPath τ n = none := List.getElem?_eq_none hn

/-- The last configuration of a finished run is its outlet, over the calls pending at its start. -/
theorem runConfigs_getLast? {r : 𝔠.ReturnPair} (τ : 𝔠.returnPairSkeleton.Derivation r) :
    ∀ σ, (runConfigs τ σ).getLast? = some (σ, r.1.2) := by
  induction τ using returnDerivation_induction with
  | outlet hk => intro σ; rfl
  | step hk ht hw τ ih => intro σ; rw [runConfigs_stepRun, List.getLast?_cons, ih]; rfl
  | call hk hm hy hr τ₁ τ₂ ih₁ ih₂ =>
    intro σ
    rw [runConfigs_callRun, List.getLast?_cons, List.getLast?_append, ih₂]; rfl

theorem runPath_mem_returnPathsBy {r : 𝔠.ReturnPair}
    (τ : 𝔠.returnPairSkeleton.Derivation r) : runPath τ ∈ returnPathsBy r.1.2 := by
  have h := runConfigs_getLast? τ []
  rw [List.getLast?_eq_getElem?] at h
  exact ⟨_, h⟩

/-- **The probability of one finished run** from `v` is its mass, the product of the probabilities
of its steps. -/
theorem stackRun_singleton_runPath {v x : V} (h : 𝔠.CanReturnBy v x)
    (τ : 𝔠.returnPairSkeleton.Derivation ⟨(v, x), h⟩) :
    𝔠.stackRun v {runPath τ} = 𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable τ := by
  have h1 := stackStepProduct_runConfigs τ [] []
  rw [List.append_nil] at h1
  have h2 : stepKernel 𝔠.stackKernel isSubstochastic_stackKernel (some ([], x))
      {([] : List (List V × V)).head?} = 1 := by
    rw [List.head?_nil, stepKernel_some_apply_none, (𝔠.tsum_stackKernel ([], x)).1 ⟨rfl, h.kind⟩,
      tsub_zero]
  have h3 : 𝔠.stackStepProduct [] = 1 := rfl
  rw [show ((⟨(v, x), h⟩ : 𝔠.ReturnPair).1.2) = x from rfl, h2, h3, mul_one, mul_one] at h1
  rw [← h1]
  have h4 := pathLaw_setOf_forall_le_eq isSubstochastic_stackKernel
    (K := 𝔠.stackKernel) (Measure.dirac (some ([], v))) (runConfigs τ []).length (runPath τ)
  have h5 : runPath τ 0 = some ([], v) := by
    have := runConfigs_head? τ [] []
    rwa [List.append_nil, List.head?_eq_getElem?] at this
  rw [h5, Measure.dirac_apply' _ .of_discrete, Set.indicator_of_mem (Set.mem_singleton _),
    Pi.one_apply, one_mul] at h4
  refine Eq.trans ?_ h4
  refine measure_congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [ae_pathLaw_eval_succ_eq_none isSubstochastic_stackKernel
    (K := 𝔠.stackKernel) (Measure.dirac (some ([], v)))] with ω hω
  refine ⟨fun h i _ => congrFun h i, fun h => funext fun i => ?_⟩
  by_cases hi : i ≤ (runConfigs τ []).length
  · exact h i hi
  · push Not at hi
    rw [runPath_eq_none τ hi.le]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
    have h0 : ω (runConfigs τ []).length = none := (h _ le_rfl).trans (runPath_eq_none τ le_rfl)
    have : ∀ j, ω ((runConfigs τ []).length + j) = none := fun j => by
      induction j with
      | zero => exact h0
      | succ j ih => exact hω _ ih
    exact this (k + 1)

/-- **The returning run is a finished run drawn by its mass**: on the event that it returns by `x`,
the run from `v` has the paths of the derivations from `(v, x)`, each with the mass of the
derivation. -/
theorem restrict_stackRun_returnPathsBy {v x : V} (h : 𝔠.CanReturnBy v x) :
    (𝔠.stackRun v).restrict (returnPathsBy x) =
      Measure.sum fun τ : 𝔠.returnPairSkeleton.Derivation ⟨(v, x), h⟩ =>
        𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable τ • Measure.dirac (runPath τ) := by
  classical
  set P : Set (ℕ → Option (List V × V)) :=
    ⋃ τ : 𝔠.returnPairSkeleton.Derivation ⟨(v, x), h⟩, {runPath τ} with hP
  have hPm : MeasurableSet P := MeasurableSet.iUnion fun τ => measurableSet_singleton _
  have hd : Pairwise (Function.onFun Disjoint
      fun τ : 𝔠.returnPairSkeleton.Derivation ⟨(v, x), h⟩ => ({runPath τ} : Set _)) :=
    fun τ τ' hne => Set.disjoint_singleton.2 fun h' => hne (runPath_injective _ h')
  have hsub : P ⊆ returnPathsBy x :=
    Set.iUnion_subset fun τ => Set.singleton_subset_iff.2 (runPath_mem_returnPathsBy τ)
  have hval : 𝔠.stackRun v P = 𝔠.stackRun v (returnPathsBy x) := by
    rw [hP, measure_iUnion hd fun τ => measurableSet_singleton _,
      stackRun_returnPathsBy_eq_returnProb (mem_outlets_of_canReturnBy h)]
    simp_rw [stackRun_singleton_runPath h]
    rw [tsum_derivMass, extinctionVector_returnWeightTable]
  have hae : (returnPathsBy x : Set _) =ᵐ[𝔠.stackRun v] P :=
    (ae_eq_of_subset_of_measure_ge hsub hval.ge hPm.nullMeasurableSet (measure_ne_top _ _)).symm
  rw [Measure.restrict_congr_set hae]
  ext A hA
  rw [Measure.restrict_apply hA, Measure.sum_apply _ hA, hP, Set.inter_iUnion,
    measure_iUnion (fun τ τ' hne => (hd hne).mono Set.inter_subset_right Set.inter_subset_right)
      fun τ => hA.inter (measurableSet_singleton _)]
  refine tsum_congr fun τ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases hτ : runPath τ ∈ A
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hτ), Set.indicator_of_mem hτ,
      stackRun_singleton_runPath h, Pi.one_apply, mul_one]
  · rw [Set.inter_singleton_eq_empty.2 hτ, Set.indicator_of_notMem hτ, measure_empty, mul_zero]

/-- **The integral of any function over the runs that return by `x`** is a sum over the derivations
from `(v, x)`. -/
theorem setLIntegral_stackRun_returnPathsBy_eq_tsum {v x : V} (h : 𝔠.CanReturnBy v x)
    (F : (ℕ → Option (List V × V)) → ℝ≥0∞) :
    ∫⁻ ω in returnPathsBy x, F ω ∂𝔠.stackRun v =
      ∑' τ : 𝔠.returnPairSkeleton.Derivation ⟨(v, x), h⟩,
        𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable τ * F (runPath τ) := by
  rw [restrict_stackRun_returnPathsBy h, lintegral_sum_measure]
  exact tsum_congr fun τ => by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- **The run from `v` given that it returns by `x`** is the derivation from `(v, x)` drawn by the
pair law, read as a path. -/
theorem cond_stackRun_returnPathsBy {v x : V} (h : 𝔠.CanReturnBy v x) :
    ProbabilityTheory.cond (𝔠.stackRun v) (returnPathsBy x) =
      Measure.sum fun τ : 𝔠.returnPairSkeleton.Derivation ⟨(v, x), h⟩ =>
        𝔠.returnPairSkeleton.derivMass 𝔠.pairLaw.rows τ • Measure.dirac (runPath τ) := by
  rw [ProbabilityTheory.cond, restrict_stackRun_returnPathsBy h,
    stackRun_returnPathsBy_eq_returnProb (mem_outlets_of_canReturnBy h)]
  ext A hA
  rw [Measure.smul_apply, Measure.sum_apply _ hA, Measure.sum_apply _ hA, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun τ => ?_
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, derivMass_pairLaw,
    ENNReal.div_eq_inv_mul, mul_assoc]

end RecursiveMarkovChain

end PricedGrammars
