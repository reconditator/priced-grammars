/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainRuns
public import PricedGrammars.Countable.RecursiveMarkovChainStackRun
import PricedGrammars.Classical.MeasureTheory.CountableSelection

/-!
# The depth-first reading of a tree of vertices as a path of stack configurations

Let `𝔠` be a recursive Markov chain. A tree of vertices (`RecursiveMarkovChain.VertexTree`) carries
at a node the child of an ordinary vertex, or the inlet child and the return child of a call vertex.
Read depth first it is a path of stack configurations: an ordinary vertex goes to its child; a call
vertex is pushed, its return subtree set aside, and the reading goes to the inlet child; an outlet
pops the innermost pending call and the reading goes to that call's return child. This module
defines the reading and proves a transfer principle: a random tree whose integrals move along the
reading as the run moves on stack configurations is read as a path with the law of the run.

## Main definitions

* `RecursiveMarkovChain.depthFirstRun` — the depth-first reading of a tree of vertices, a path of
  stack configurations.
* `RecursiveMarkovChain.IsCarried` — a family of integrals over sequences of trees, one for every
  configuration, that one step of the reading moves as one step of the run.

## Main results

* `RecursiveMarkovChain.map_depthFirstRun_of_isCarried` — the transfer principle, at countably many
  vertices: the depth-first reading of a random tree whose integrals start a carried family has the
  law `RecursiveMarkovChain.stackRun`.
* `RecursiveMarkovChain.measurable_depthFirstRun` — the reading is measurable.
* `RecursiveMarkovChain.exists_not_finite_depthFirstRun_mem_returnPaths`,
  `RecursiveMarkovChain.depthFirstRun_node_notMem_returnPaths` — at an outlet an infinite tree whose
  reading returns; at any other vertex a finite tree whose reading does not.

## Modeling decisions

* **The state of the reading** is the list of the pending calls and a sequence of trees: the tree
  being read, then the return subtrees of the pending calls, innermost first.
* **Every tree is read.** The reading is defined at every tree of vertices, also at one that no run
  has, such as an ordinary vertex with no child; it ends (`none`) at an empty tree.
* **What lies below an outlet is not read.** Nor is the return subtree of a call whose inlet subtree
  the reading does not leave.

## Scope

* The reading is a map from trees to paths; no map from paths back to trees is given here.
* That a tree is finite and that its reading returns are different conditions on a single tree: the
  last two results show both differences. No statement here compares them under a law.
* The transfer principle and the measurability take countably many vertices.

## Tags

recursive Markov chain, stack configuration, depth first, tree of vertices, coupling
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace PricedGrammars

namespace RecursiveMarkovChain

open NonnegKernel VertexTree

universe u

variable {V : Type u} {Rt : Type*} (𝔠 : RecursiveMarkovChain V Rt)

/-! ### Sequences of trees -/

/-- A **sequence of trees of vertices**: the tree being read, then the return subtrees of the
pending calls, innermost first. -/
abbrev TreeSeq (V : Type u) : Type u := ℕ → VertexTree V

/-- The sequence with the tree `t` in front of `r`. -/
def treeCons (t : VertexTree V) (r : TreeSeq V) : TreeSeq V := fun n => Nat.casesOn n t r

/-- The sequence of empty trees. -/
def treeNil : TreeSeq V := fun _ => VertexTree.empty

/-- The sequence without its first tree. -/
def treeTail (τ : TreeSeq V) : TreeSeq V := fun n => τ (n + 1)

@[simp] theorem treeCons_zero (t : VertexTree V) (r : TreeSeq V) : treeCons t r 0 = t := rfl
@[simp] theorem treeCons_succ (t : VertexTree V) (r : TreeSeq V) (n : ℕ) :
    treeCons t r (n + 1) = r n := rfl
@[simp] theorem treeTail_treeCons (t : VertexTree V) (r : TreeSeq V) :
    treeTail (treeCons t r) = r := rfl
theorem treeCons_empty_treeNil : treeCons VertexTree.empty (treeNil : TreeSeq V) = treeNil := by
  funext n; cases n <;> rfl

theorem measurable_treeCons {α : Type*} [MeasurableSpace α] {f : α → VertexTree V}
    {g : α → TreeSeq V} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => treeCons (f a) (g a) := by
  refine measurable_pi_lambda _ fun n => ?_
  cases n with
  | zero => exact hf
  | succ n => exact (measurable_pi_apply n).comp hg

theorem measurable_treeTail : Measurable (treeTail : TreeSeq V → TreeSeq V) :=
  measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1)

/-- **One step of the depth-first reading** when the root of the tree being read is `v`: an ordinary
vertex goes to its child's subtree; a call vertex is pushed, its return subtree set aside, and the
reading goes to the inlet's subtree; an outlet pops the innermost pending call and the reading goes
to that call's return subtree; an outlet with no call pending ends the reading. -/
def depthFirstStepAt (v : V) (σ : List V) (τ : TreeSeq V) : Option (List V × TreeSeq V) :=
  match 𝔠.kind v with
  | .ordinary => some (σ, treeCons (subtree false (τ 0)) (treeTail τ))
  | .call => some (v :: σ, treeCons (subtree false (τ 0))
      (treeCons (subtree true (τ 0)) (treeTail τ)))
  | .outlet => match σ with
    | [] => none
    | _ :: σ' => some (σ', treeTail τ)

/-- One step of the depth-first reading, read at the root of the first tree; the reading ends at an
empty tree. -/
def depthFirstStep (a : List V × TreeSeq V) : Option (List V × TreeSeq V) :=
  (a.2 0 []).bind fun v => 𝔠.depthFirstStepAt v a.1 a.2

/-- The step on optional states, `none` once the reading has ended. -/
def depthFirstStepOption (o : Option (List V × TreeSeq V)) : Option (List V × TreeSeq V) :=
  o.bind 𝔠.depthFirstStep

/-- The **stack configuration** of a state: the pending calls and the root of the tree being
read. -/
def configuration (o : Option (List V × TreeSeq V)) : Option (List V × V) :=
  o.bind fun a => (a.2 0 []).map fun v => (a.1, v)

/-- **The depth-first reading of a tree of vertices**, as a path of stack configurations: it starts
at the root with no call pending. -/
def depthFirstRun (t : VertexTree V) : ℕ → Option (List V × V) := fun n =>
  configuration (𝔠.depthFirstStepOption^[n] (some ([], treeCons t treeNil)))

section Steps

variable {𝔠}

/-- One step of the reading at an ordinary root. -/
theorem depthFirstStepOption_ordinary {v : V} (h : 𝔠.kind v = .ordinary) (σ : List V)
    (l r : VertexTree V) (ρ : TreeSeq V) :
    𝔠.depthFirstStepOption (some (σ, treeCons (VertexTree.mk (some v) l r) ρ)) =
      some (σ, treeCons l ρ) := by
  simp [depthFirstStepOption, depthFirstStep, depthFirstStepAt, h]

/-- One step of the reading at a call root. -/
theorem depthFirstStepOption_call {c : V} (h : 𝔠.kind c = .call) (σ : List V)
    (l r : VertexTree V) (ρ : TreeSeq V) :
    𝔠.depthFirstStepOption (some (σ, treeCons (VertexTree.mk (some c) l r) ρ)) =
      some (c :: σ, treeCons l (treeCons r ρ)) := by
  simp [depthFirstStepOption, depthFirstStep, depthFirstStepAt, h]

/-- One step of the reading at an outlet, with a call pending. -/
theorem depthFirstStepOption_outlet_cons {x : V} (h : 𝔠.kind x = .outlet) (c : V) (σ : List V)
    (l r : VertexTree V) (ρ : TreeSeq V) :
    𝔠.depthFirstStepOption (some (c :: σ, treeCons (VertexTree.mk (some x) l r) ρ)) =
      some (σ, ρ) := by
  simp [depthFirstStepOption, depthFirstStep, depthFirstStepAt, h]

/-- The reading ends at an outlet with no call pending. -/
theorem depthFirstStepOption_outlet_nil {x : V} (h : 𝔠.kind x = .outlet) (l r : VertexTree V)
    (ρ : TreeSeq V) :
    𝔠.depthFirstStepOption (some ([], treeCons (VertexTree.mk (some x) l r) ρ)) = none := by
  simp [depthFirstStepOption, depthFirstStep, depthFirstStepAt, h]

end Steps

/-- The reading from the state `o` **follows the path** `p` up to time `m`. -/
def FollowsPath (m : ℕ) (p : ℕ → Option (List V × V)) (o : Option (List V × TreeSeq V)) : Prop :=
  ∀ i ≤ m, configuration (𝔠.depthFirstStepOption^[i] o) = p i

variable {𝔠}

theorem followsPath_zero {p : ℕ → Option (List V × V)} {o : Option (List V × TreeSeq V)} :
    𝔠.FollowsPath 0 p o ↔ configuration o = p 0 := by simp [FollowsPath]

theorem followsPath_succ {m : ℕ} {p : ℕ → Option (List V × V)} {o : Option (List V × TreeSeq V)} :
    𝔠.FollowsPath (m + 1) p o ↔
      configuration o = p 0 ∧ 𝔠.FollowsPath m (fun i => p (i + 1)) (𝔠.depthFirstStepOption o) := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_le _), fun i hi => h (i + 1) (Nat.succ_le_succ hi)⟩
  · rintro ⟨h0, h1⟩ i hi
    cases i with
    | zero => exact h0
    | succ i => exact h1 i (Nat.le_of_succ_le_succ hi)

/-- A function of optional states is **measurable in the trees** when it is, at every stack, a
measurable function of the sequence of trees. -/
def MeasurableInTrees (g : Option (List V × TreeSeq V) → ℝ≥0∞) : Prop :=
  ∀ σ, Measurable fun τ => g (some (σ, τ))

theorem MeasurableInTrees.depthFirstStepAt {g : Option (List V × TreeSeq V) → ℝ≥0∞}
    (hg : MeasurableInTrees g) (v : V) (σ : List V) :
    Measurable fun τ => g (𝔠.depthFirstStepAt v σ τ) := by
  have h0 : Measurable fun τ : TreeSeq V => τ 0 := measurable_pi_apply 0
  unfold RecursiveMarkovChain.depthFirstStepAt
  rcases 𝔠.kind v with _ | _ | _
  · cases σ with
    | nil => exact (measurable_const : Measurable fun _ : TreeSeq V => g none)
    | cons c σ => exact (hg σ).comp measurable_treeTail
  · exact (hg σ).comp (measurable_treeCons ((measurable_subtree false).comp h0) measurable_treeTail)
  · exact (hg (v :: σ)).comp (measurable_treeCons ((measurable_subtree false).comp h0)
      (measurable_treeCons ((measurable_subtree true).comp h0) measurable_treeTail))

/-- A function of a sequence of trees chosen by the root of the first tree among measurable
functions is measurable. -/
theorem measurable_apply_root [Countable V] {G : Option V → TreeSeq V → ℝ≥0∞}
    (hG : ∀ o, Measurable (G o)) : Measurable fun τ : TreeSeq V => G (τ 0 []) τ :=
  measurable_apply_of_measurableSet_fiber (e := fun τ : TreeSeq V => τ 0 [])
    (fun o => (measurable_pi_apply 0 : Measurable fun τ : TreeSeq V => τ 0)
      (measurableSet_apply_mem [] {o})) hG

theorem MeasurableInTrees.depthFirstStep [Countable V] {g : Option (List V × TreeSeq V) → ℝ≥0∞}
    (hg : MeasurableInTrees g) :
    MeasurableInTrees fun o => g (𝔠.depthFirstStepOption o) := by
  intro σ
  refine measurable_apply_root (G := fun o τ => g (o.bind fun v => 𝔠.depthFirstStepAt v σ τ))
    fun o => ?_
  cases o with
  | none => exact (measurable_const : Measurable fun _ : TreeSeq V => g none)
  | some v => exact hg.depthFirstStepAt v σ

open scoped Classical in
/-- The indicator of the states whose reading follows `p` up to time `m`. -/
def followIndicator (𝔠 : RecursiveMarkovChain V Rt) (m : ℕ) (p : ℕ → Option (List V × V))
    (o : Option (List V × TreeSeq V)) : ℝ≥0∞ := if 𝔠.FollowsPath m p o then 1 else 0

theorem measurableInTrees_followIndicator [Countable V] (m : ℕ) :
    ∀ p, MeasurableInTrees (𝔠.followIndicator m p) := by
  classical
  have hc : ∀ q : Option (List V × V), ∀ g, MeasurableInTrees g →
      MeasurableInTrees fun o => (if configuration o = q then 1 else 0) * g o := by
    intro q g hg σ
    exact measurable_apply_root (G := fun o τ =>
      (if o.map (fun v => (σ, v)) = q then 1 else 0) * g (some (σ, τ)))
      fun o => (hg σ).const_mul _
  induction m with
  | zero =>
    intro p
    have := hc (p 0) (fun _ => 1) (fun _ => measurable_const)
    refine (funext fun o => ?_ : 𝔠.followIndicator 0 p = _) ▸ this
    simp [followIndicator, followsPath_zero]
  | succ m ih =>
    intro p
    have := hc (p 0) _ ((ih fun i => p (i + 1)).depthFirstStep (𝔠 := 𝔠))
    refine (funext fun o => ?_ : 𝔠.followIndicator (m + 1) p = _) ▸ this
    simp only [followIndicator, followsPath_succ]
    by_cases h : configuration o = p 0 <;> simp [h]

/-- The value of a family `J` of integrals at an optional configuration, for a function `g` of the
optional states: `J` at the configuration, `g none` at `none`. -/
def configurationValue (J : List V → V → (TreeSeq V → ℝ≥0∞) → ℝ≥0∞)
    (g : Option (List V × TreeSeq V) → ℝ≥0∞) : Option (List V × V) → ℝ≥0∞
  | none => g none
  | some b => J b.1 b.2 fun τ => g (some (b.1, τ))

/-- A family `J σ v` of integrals over sequences of trees, one for every configuration, is **carried
by the depth-first step** when the step sends the integral at a configuration to the mixture of the
integrals at the next configurations given by the kernel of the run. Each integral has total mass
one, the integral of zero is zero, and the integral at a configuration at `v` depends on the
integrand only where the tree being read has root `v`. -/
structure IsCarried (𝔠 : RecursiveMarkovChain V Rt)
    (J : List V → V → (TreeSeq V → ℝ≥0∞) → ℝ≥0∞) : Prop where
  /-- The integrals are of total mass one. -/
  one : ∀ σ v, J σ v (fun _ => 1) = 1
  /-- The integral of zero is zero. -/
  zero : ∀ σ v, J σ v (fun _ => 0) = 0
  /-- The root of the tree being read is the vertex of the configuration. -/
  root : ∀ σ v f f', (∀ τ, τ 0 [] = some v → f τ = f' τ) → J σ v f = J σ v f'
  /-- One step of the reading is one step of the run. -/
  step : ∀ σ v g, MeasurableInTrees g → J σ v (fun τ => g (𝔠.depthFirstStepAt v σ τ)) =
    ∫⁻ o, configurationValue J g o ∂stepKernel 𝔠.stackKernel isSubstochastic_stackKernel
        (some (σ, v))

open scoped Classical in
theorem configurationValue_followIndicator [Countable V]
    {J : List V → V → (TreeSeq V → ℝ≥0∞) → ℝ≥0∞}
    (hJ : 𝔠.IsCarried J) (m : ℕ) : ∀ (p : ℕ → Option (List V × V)) (o : Option (List V × V)),
    configurationValue J (𝔠.followIndicator m p) o = (if o = p 0 then 1 else 0) *
      ∏ i ∈ Finset.range m,
        stepKernel 𝔠.stackKernel isSubstochastic_stackKernel (p i) {p (i + 1)} := by
  induction m with
  | zero =>
    intro p o
    cases o with
    | none => simp [configurationValue, followIndicator, followsPath_zero, configuration]
    | some b =>
      obtain ⟨σ, v⟩ := b
      simp only [configurationValue, Finset.range_zero, Finset.prod_empty, mul_one]
      rw [hJ.root σ v _ (fun _ => if some (σ, v) = p 0 then 1 else 0)
        (fun τ hτ => by simp [followIndicator, followsPath_zero, configuration, hτ])]
      by_cases h : some (σ, v) = p 0
      · simp only [if_pos h]; exact hJ.one σ v
      · simp only [if_neg h]; exact hJ.zero σ v
  | succ m ih =>
    intro p o
    rw [Finset.prod_range_succ']
    set Q := ∏ i ∈ Finset.range m,
      stepKernel 𝔠.stackKernel isSubstochastic_stackKernel (p (i + 1)) {p (i + 1 + 1)} with hQ
    cases o with
    | none =>
      have := ih (fun i => p (i + 1)) none
      simp only [configurationValue] at this ⊢
      have h1 : 𝔠.followIndicator (m + 1) p none = (if none = p 0 then 1 else 0) *
          𝔠.followIndicator m (fun i => p (i + 1)) none := by
        simp only [followIndicator, followsPath_succ]
        by_cases h : none = p 0 <;> simp [h, configuration, depthFirstStepOption]
      rw [h1, this]
      by_cases h : none = p 0
      · rw [← h, stepKernel_none, Measure.dirac_apply]
        simp only [Set.indicator, Set.mem_singleton_iff, Pi.one_apply, zero_add]
        rw [mul_comm (∏ i ∈ _, _)]
      · simp [h]
    | some b =>
      obtain ⟨σ, v⟩ := b
      by_cases h : some (σ, v) = p 0
      · simp only [configurationValue, if_pos h, one_mul]
        rw [hJ.root σ v _ (fun τ => 𝔠.followIndicator m (fun i => p (i + 1))
            (𝔠.depthFirstStepAt v σ τ))
          (fun τ hτ => by
            simp only [followIndicator, followsPath_succ]
            simp [configuration, hτ, ← h, depthFirstStepOption, depthFirstStep]),
          hJ.step σ v _ (measurableInTrees_followIndicator m _)]
        simp_rw [ih (fun i => p (i + 1))]
        rw [lintegral_mul_const _ Measurable.of_discrete, ← h, zero_add, mul_comm]
        congr 1
        rw [← lintegral_indicator_one (MeasurableSet.of_discrete)]
        refine lintegral_congr fun o => ?_
        simp [Set.indicator]
      · simp only [configurationValue, if_neg h, zero_mul]
        rw [hJ.root σ v _ (fun _ => 0)
          (fun τ hτ => by
            simp only [followIndicator, followsPath_succ]
            simp [configuration, hτ, h])]
        exact hJ.zero σ v

/-- The depth-first reading is measurable. -/
theorem measurable_depthFirstRun [Countable V] : Measurable (𝔠.depthFirstRun) := by
  refine measurable_pi_lambda _ fun n => ?_
  classical
  refine measurable_to_countable' fun o => ?_
  have h : ∀ n, ∀ q : Option (List V × V),
      MeasurableInTrees fun s =>
        if configuration (𝔠.depthFirstStepOption^[n] s) = q then (1 : ℝ≥0∞) else 0 := by
    intro n
    induction n with
    | zero =>
      intro q σ
      exact measurable_apply_root (G := fun o _ =>
        (if o.map (fun v => (σ, v)) = q then 1 else 0)) fun o => measurable_const
    | succ n ih => exact fun q => (ih q).depthFirstStep (𝔠 := 𝔠)
  have h1 := (h n o []).comp (measurable_treeCons measurable_id measurable_const :
    Measurable fun t : VertexTree V => treeCons t treeNil)
  have h2 := h1 (measurableSet_singleton 1)
  convert h2 using 1
  ext t
  simp only [Set.mem_preimage, Set.mem_singleton_iff, depthFirstRun, Function.comp]
  by_cases h : configuration (𝔠.depthFirstStepOption^[n] (some ([], treeCons t treeNil))) =
      o <;> simp [h]

/-- **The transfer principle**: let `ν` be a probability law on a space and `T` a random tree on it.
If the integrals over `T` start a family carried by the depth-first step, the depth-first reading of
`T` has the law of the run. -/
theorem map_depthFirstRun_of_isCarried [Countable V] {J : List V → V → (TreeSeq V → ℝ≥0∞) → ℝ≥0∞}
    (hJ : 𝔠.IsCarried J) {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {T : Ω → VertexTree V} (hT : Measurable T) (v : V)
    (hν : ∀ f, Measurable f → J [] v f = ∫⁻ ω, f (treeCons (T ω) treeNil) ∂ν) :
    ν.map (fun ω => 𝔠.depthFirstRun (T ω)) = 𝔠.stackRun v := by
  classical
  have hm : Measurable fun ω => 𝔠.depthFirstRun (T ω) := measurable_depthFirstRun.comp hT
  have := Measure.isProbabilityMeasure_map (μ := ν) hm.aemeasurable
  refine ext_of_setOf_forall_le_eq fun m p => ?_
  rw [Measure.map_apply hm (measurableSet_setOf_forall_le_eq m p), stackRun,
    pathLaw_setOf_forall_le_eq, Measure.dirac_apply]
  have h1 := configurationValue_followIndicator hJ m p (some ([], v))
  simp only [configurationValue] at h1
  rw [hν _ (measurableInTrees_followIndicator m p [])] at h1
  have h2 : (Set.indicator {p 0} (1 : Option (List V × V) → ℝ≥0∞) (some ([], v))) =
      if some ([], v) = p 0 then 1 else 0 := by simp [Set.indicator]
  rw [h2, ← h1, ← lintegral_indicator_one (hm (measurableSet_setOf_forall_le_eq m p))]
  refine lintegral_congr fun ω => ?_
  simp only [Set.indicator, followIndicator, FollowsPath, depthFirstRun, Set.mem_preimage,
      Set.mem_ofPred_eq,
    Pi.one_apply]
  congr

/-! ### Integrals of one step of the run, by the kind of the vertex -/

theorem lintegral_stepKernel_stackKernel (σ : List V) (v : V) (G : Option (List V × V) → ℝ≥0∞) :
    ∫⁻ o, G o ∂stepKernel 𝔠.stackKernel isSubstochastic_stackKernel (some (σ, v)) =
      (𝔠.stackKernel • fun j => G (some j)) (σ, v) +
        (1 - (𝔠.stackKernel • (fun _ => 1 : List V × V → ℝ≥0∞)) (σ, v)) * G none := by
  rw [lintegral_stepKernel_some, NonnegKernel.smul_apply, NonnegKernel.smul_apply]
  simp

theorem lintegral_stepKernel_stackKernel_ordinary {v : V} (h : 𝔠.kind v = .ordinary) (σ : List V)
    (G : Option (List V × V) → ℝ≥0∞) :
    ∫⁻ o, G o ∂stepKernel 𝔠.stackKernel isSubstochastic_stackKernel (some (σ, v)) =
      ∑' w, 𝔠.transition v w * G (some (σ, w)) := by
  rw [lintegral_stepKernel_stackKernel, stackKernel_smul_ordinary h, stackKernel_smul_ordinary h]
  simp [(𝔠.transition v).tsum_coe]

theorem lintegral_stepKernel_stackKernel_call {c : V} (h : 𝔠.kind c = .call) (σ : List V)
    (G : Option (List V × V) → ℝ≥0∞) :
    ∫⁻ o, G o ∂stepKernel 𝔠.stackKernel isSubstochastic_stackKernel (some (σ, c)) =
      G (some (c :: σ, 𝔠.inlet c)) := by
  rw [lintegral_stepKernel_stackKernel, stackKernel_smul_call h, stackKernel_smul_call h]
  simp

theorem lintegral_stepKernel_stackKernel_outlet_nil {x : V} (h : 𝔠.kind x = .outlet)
    (G : Option (List V × V) → ℝ≥0∞) :
    ∫⁻ o, G o ∂stepKernel 𝔠.stackKernel isSubstochastic_stackKernel (some ([], x)) =
      G none := by
  rw [lintegral_stepKernel_stackKernel, stackKernel_smul_outlet_nil h,
      stackKernel_smul_outlet_nil h]
  simp

theorem lintegral_stepKernel_stackKernel_outlet_cons {x : V} (h : 𝔠.kind x = .outlet) (c : V)
    (σ : List V)
    (G : Option (List V × V) → ℝ≥0∞) :
    ∫⁻ o, G o ∂stepKernel 𝔠.stackKernel isSubstochastic_stackKernel (some (c :: σ, x)) =
      G (some (σ, 𝔠.returnVertex c x)) := by
  rw [lintegral_stepKernel_stackKernel, stackKernel_smul_outlet_cons h,
      stackKernel_smul_outlet_cons h]
  simp

/-! ### Trees at which finite and returning differ -/

/-- The reading of a tree whose root is an outlet returns by it at once, whatever lies below the
root. -/
theorem depthFirstRun_mk_outlet_mem_returnPathsBy (x : V) (l r : VertexTree V) :
    𝔠.depthFirstRun (VertexTree.mk (some x) l r) ∈ returnPathsBy x :=
  ⟨0, rfl⟩

/-- **An infinite tree whose reading returns**: at an outlet `x` some tree of vertices with root `x`
is not finite, and its depth-first reading returns. -/
theorem exists_not_finite_depthFirstRun_mem_returnPaths {x : V} (hx : 𝔠.kind x = .outlet) :
    ∃ t : VertexTree V, t [] = some x ∧ t ∉ Set.range FiniteVertexTree.toVertexTree ∧
      𝔠.depthFirstRun t ∈ 𝔠.returnPaths := by
  let t : VertexTree V := fun _ => some x
  have ht : t = VertexTree.mk (some x) t t := by
    funext a; rcases a with _ | ⟨_ | _, a⟩ <;> rfl
  refine ⟨t, rfl, ?_, x, hx, 0, rfl⟩
  rintro ⟨σ, hσ⟩
  induction σ with
  | empty => exact absurd (congrFun hσ []) (by simp [VertexTree.empty, t])
  | node w l r ihl _ =>
    rw [ht, FiniteVertexTree.toVertexTree_node, VertexTree.mk_inj] at hσ
    exact ihl hσ.2.1

/-- **A finite tree whose reading does not return**: at a vertex `v` that is not an outlet the tree
of the single node `v` is finite, and its depth-first reading does not return. -/
theorem depthFirstRun_node_notMem_returnPaths {v : V} (hv : 𝔠.kind v ≠ .outlet) :
    𝔠.depthFirstRun (FiniteVertexTree.node v .empty .empty).toVertexTree ∉ 𝔠.returnPaths := by
  have hnone : ∀ n, 𝔠.depthFirstStepOption^[n] none = none := fun n =>
    Function.iterate_fixed rfl n
  rintro ⟨x, hx, n, hn⟩
  have hempty : ∀ (σ : List V) (r : TreeSeq V), 𝔠.depthFirstStepOption
      (some (σ, treeCons VertexTree.empty r)) = none := fun σ r => by
    simp [depthFirstStepOption, depthFirstStep, VertexTree.empty]
  rcases n with _ | _ | n
  · have h : v = x := by simpa [depthFirstRun, configuration] using hn
    exact hv (h ▸ hx)
  · rcases hk : 𝔠.kind v with _ | _ | _
    · exact hv hk
    all_goals
      simp [depthFirstRun, configuration, depthFirstStepOption, depthFirstStep, depthFirstStepAt,
          hk,
        VertexTree.empty] at hn
  · rcases hk : 𝔠.kind v with _ | _ | _
    · exact hv hk
    all_goals
      rw [depthFirstRun, Function.iterate_succ_apply, Function.iterate_succ_apply] at hn
      have h1 : ∃ σ r, 𝔠.depthFirstStepOption (some ([], treeCons
          (FiniteVertexTree.node v .empty .empty).toVertexTree treeNil)) =
          some (σ, treeCons VertexTree.empty r) := by
        simp [depthFirstStepOption, depthFirstStep, depthFirstStepAt, hk]
      obtain ⟨σ, r, h1⟩ := h1
      rw [h1, hempty, hnone] at hn
      simp [configuration] at hn

end RecursiveMarkovChain

end PricedGrammars
