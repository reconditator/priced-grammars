/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainDepthFirst
public import PricedGrammars.Countable.RecursiveMarkovChainRunLaw
import PricedGrammars.Classical.MeasureTheory.CountableSelection

/-!
# The run on stack configurations is the depth-first reading of the outcome tree

Let `𝔠` be a recursive Markov chain on countably many vertices, with any number of outlets in its
routines. The outcome tree law from a vertex `v` (`RecursiveMarkovChain.outcomeVertexTreeLaw`) is a
law on trees of vertices, built from the outcome table with no stack. This module proves that its
image under the depth-first reading is the law of the run on stack configurations, and that on this
one space, almost surely, the run returns exactly when the tree is finite, and returns by the outlet
`x` exactly when the tree is finite with last vertex `x`.

## Main definitions

* `RecursiveMarkovChain.ReadsTo` — the complete finite trees, with the outlet each ends at.
* `RecursiveMarkovChain.FiniteVertexTree.nodeCount` — the number of nodes of a finite tree.

## Main results

* `RecursiveMarkovChain.map_depthFirstRun_outcomeVertexTreeLaw` — the image of the outcome tree law
  from `v` under the depth-first reading is the law of the run from `v`.
* `RecursiveMarkovChain.ae_depthFirstRun_mem_returnPaths_iff` — for almost every outcome tree the
  reading returns if and only if the tree is finite.
* `RecursiveMarkovChain.ae_depthFirstRun_mem_returnPathsBy_iff` — for almost every outcome tree, at
  every outlet `x` of the routine of `v`, the reading returns by `x` if and only if the tree is
  finite with last vertex `x`.
* `RecursiveMarkovChain.ae_depthFirstRun_ne_none_iff` — for almost every outcome tree, the reading
  has one configuration for each node of a finite tree, and never stops at an infinite one.
* `RecursiveMarkovChain.stackRun_returnPaths_eq_finite`,
  `RecursiveMarkovChain.stackRun_returnPathsBy_eq_endsAt` — the two equalities of probabilities.

## Modeling decisions

* **A coupling.** The tree and the run are on one space, that of the trees with the outcome tree
  law; the run is a function of the tree.
* **Almost surely.** The two equivalences hold off an event of probability zero and not at every
  tree: `RecursiveMarkovChain.exists_not_finite_depthFirstRun_mem_returnPaths` and
  `RecursiveMarkovChain.depthFirstRun_node_notMem_returnPaths` give trees at which they fail.
* **The trees of an infinite call.** Under the outcome tree law a call whose inlet subtree is
  infinite has no return subtree; the pending subtrees of such a state are empty.

## Scope

* The vertices are countable. No hypothesis is made on the outlets.
* The coupling is a function from trees to runs; that the tree is a function of the run is not
  proved here.

## Tags

recursive Markov chain, stack configuration, depth first, outcome tree, coupling, return
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace PricedGrammars

namespace RecursiveMarkovChain

open NonnegKernel VertexTree

universe u

variable {V : Type u} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt}

/-! ### The last vertex of a tree and of its two subtrees -/

theorem FiniteVertexTree.last_ne_none {σ : FiniteVertexTree V} (h : σ ≠ .empty) :
    σ.last ≠ none := by
  cases σ with
  | empty => exact absurd rfl h
  | node v l r =>
    simp only [FiniteVertexTree.last]
    cases r.last <;> cases l.last <;> simp

theorem VertexTree.mk_mem_range_iff {v : V} {l r : VertexTree V} :
    VertexTree.mk (some v) l r ∈ Set.range FiniteVertexTree.toVertexTree ↔
      l ∈ Set.range FiniteVertexTree.toVertexTree ∧
        r ∈ Set.range FiniteVertexTree.toVertexTree := by
  constructor
  · rintro ⟨σ, hσ⟩
    cases σ with
    | empty => exact absurd (congrFun hσ []) (by simp
        [FiniteVertexTree.toVertexTree, VertexTree.empty])
    | node w l' r' =>
      rw [FiniteVertexTree.toVertexTree_node, VertexTree.mk_inj] at hσ
      exact ⟨⟨l', hσ.2.1⟩, ⟨r', hσ.2.2⟩⟩
  · rintro ⟨⟨l', rfl⟩, ⟨r', rfl⟩⟩
    exact ⟨.node v l' r', rfl⟩

theorem VertexTree.endOf_toVertexTree (σ : FiniteVertexTree V) : σ.toVertexTree.endOf = σ.last := by
  cases h : σ.last with
  | some x => exact endOf_of_mem_endsAt (toVertexTree_mem_endsAt_iff.2 h)
  | none =>
    have hr : σ.toVertexTree ∈ Set.range FiniteVertexTree.toVertexTree := ⟨σ, rfl⟩
    rw [VertexTree.endOf, dif_pos hr, FiniteVertexTree.toVertexTree_injective hr.choose_spec, h]

theorem VertexTree.endOf_eq_some_iff {t : VertexTree V} {x : V} : t.endOf = some x ↔
    t ∈ EndsAt x := by
  refine ⟨fun h => ?_, endOf_of_mem_endsAt⟩
  by_cases hr : t ∈ Set.range FiniteVertexTree.toVertexTree
  · obtain ⟨σ, rfl⟩ := hr
    rw [endOf_toVertexTree] at h
    exact toVertexTree_mem_endsAt_iff.2 h
  · rw [endOf_of_notMem_range hr] at h; cases h

theorem FiniteVertexTree.ne_empty_of_apply_nil {σ : FiniteVertexTree V} {w : V}
    (h : σ.toVertexTree [] = some w) :
    σ ≠ .empty := by
  rintro rfl; simp [VertexTree.empty] at h

/-- With a nonempty first subtree and an empty second subtree the last vertex is the first
subtree's. -/
theorem VertexTree.endOf_mk_left {v w : V} {l : VertexTree V} (hl : l [] = some w) :
    (VertexTree.mk (some v) l VertexTree.empty).endOf = l.endOf := by
  by_cases hr : l ∈ Set.range FiniteVertexTree.toVertexTree
  · obtain ⟨σ, rfl⟩ := hr
    have h := FiniteVertexTree.last_ne_none (FiniteVertexTree.ne_empty_of_apply_nil hl)
    have := endOf_toVertexTree (.node v σ .empty)
    rw [FiniteVertexTree.toVertexTree_node, FiniteVertexTree.toVertexTree_empty] at this
    rw [this, endOf_toVertexTree]
    simp only [FiniteVertexTree.last]
    cases h' : σ.last with
    | none => exact absurd h' h
    | some x => rfl
  · rw [endOf_of_notMem_range hr, endOf_of_notMem_range fun h => hr
      (VertexTree.mk_mem_range_iff.1 h).1]

/-- With a finite first subtree and a nonempty second subtree the last vertex is the second
subtree's. -/
theorem VertexTree.endOf_mk_right {v w : V} {l r : VertexTree V}
    (hl : l ∈ Set.range FiniteVertexTree.toVertexTree) (hr : r [] = some w) :
    (VertexTree.mk (some v) l r).endOf = r.endOf := by
  by_cases h : r ∈ Set.range FiniteVertexTree.toVertexTree
  · obtain ⟨σ, rfl⟩ := h
    obtain ⟨ρ, rfl⟩ := hl
    have h := FiniteVertexTree.last_ne_none (FiniteVertexTree.ne_empty_of_apply_nil hr)
    have := endOf_toVertexTree (.node v ρ σ)
    rw [FiniteVertexTree.toVertexTree_node] at this
    rw [this, endOf_toVertexTree]
    simp only [FiniteVertexTree.last]
    cases h' : σ.last with
    | none => exact absurd h' h
    | some x => rfl
  · rw [endOf_of_notMem_range h, endOf_of_notMem_range fun h' => h
      (VertexTree.mk_mem_range_iff.1 h').2]

theorem VertexTree.measurableSet_endOf_eq [Countable V] (o : Option V) :
    MeasurableSet {t : VertexTree V | t.endOf = o} := by
  cases o with
  | some x =>
    simp_rw [endOf_eq_some_iff]
    exact measurableSet_endsAt x
  | none =>
    have : {t : VertexTree V | t.endOf = none} = (⋃ x, EndsAt x)ᶜ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, ← endOf_eq_some_iff]
      cases t.endOf <;> simp
    rw [this]
    exact (MeasurableSet.iUnion fun x => measurableSet_endsAt x).compl

/-! ### Integration over the pending return subtrees -/

variable (𝔠) in
/-- Integration over the pending return subtrees of the stack `σ`, given the last vertex `o` of the
tree being read: when it is `x` the innermost return subtree has the law from `rv(c, x)`, and so on
down the stack; when the tree is infinite (`o = none`) the pending subtrees are empty. -/
def pendingIntegral (μ : V → Measure (VertexTree V)) :
    List V → Option V → (TreeSeq V → ℝ≥0∞) → ℝ≥0∞
  | [], _, f => f treeNil
  | _ :: _, none, f => f treeNil
  | c :: σ, some x, f =>
    ∫⁻ t, pendingIntegral μ σ t.endOf (fun r => f (treeCons t r)) ∂μ (𝔠.returnVertex c x)

theorem pendingIntegral_none (μ : V → Measure (VertexTree V)) (σ : List V) (f : TreeSeq V → ℝ≥0∞) :
    𝔠.pendingIntegral μ σ none f = f treeNil := by cases σ <;> rfl

theorem pendingIntegral_const (μ : V → Measure (VertexTree V))
    (hμ : ∀ v, IsProbabilityMeasure (μ v))
    (a : ℝ≥0∞) (σ : List V) : ∀ o, 𝔠.pendingIntegral μ σ o (fun _ => a) = a := by
  induction σ with
  | nil => intro o; rfl
  | cons c σ ih =>
    intro o
    cases o with
    | none => rfl
    | some x => simp [pendingIntegral, ih]

theorem measurable_pendingIntegral [Countable V] {μ : V → Measure (VertexTree V)}
    (hμ : ∀ v, IsProbabilityMeasure (μ v)) (σ : List V) :
    ∀ {β : Type u} [MeasurableSpace β] {F : β → TreeSeq V → ℝ≥0∞}
      (_ : Measurable fun x : β × TreeSeq V => F x.1 x.2) (o : Option V),
      Measurable fun b => 𝔠.pendingIntegral μ σ o (F b) := by
  induction σ with
  | nil => exact fun hF o => hF.comp (measurable_id.prodMk measurable_const)
  | cons c σ ih =>
    intro β _ F hF o
    cases o with
    | none => exact hF.comp (measurable_id.prodMk measurable_const)
    | some x =>
      simp only [pendingIntegral]
      have h1 : Measurable fun y : β × VertexTree V =>
          𝔠.pendingIntegral μ σ y.2.endOf (fun r => F y.1 (treeCons y.2 r)) := by
        refine measurable_apply_of_measurableSet_fiber (e := fun y : β × VertexTree V => y.2.endOf)
          (H := fun o y => 𝔠.pendingIntegral μ σ o (fun r => F y.1 (treeCons y.2 r)))
          (fun o => measurable_snd (measurableSet_endOf_eq o)) fun o => ?_
        refine ih (β := β × VertexTree V) (F := fun y r => F y.1 (treeCons y.2 r)) ?_ o
        exact hF.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_treeCons (measurable_snd.comp measurable_fst) measurable_snd))
      exact h1.lintegral_prod_right'

variable (𝔠) in
/-- Integration over the trees of the configuration `(σ, v)`: the tree being read has the law from
`v`, and the pending return subtrees follow from its last vertex. -/
def treesIntegral (μ : V → Measure (VertexTree V)) (σ : List V) (v : V) (f : TreeSeq V → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∫⁻ t, 𝔠.pendingIntegral μ σ t.endOf (fun r => f (treeCons t r)) ∂μ v

theorem measurable_treesIntegral [Countable V] {μ : V → Measure (VertexTree V)}
    (hμ : ∀ v, IsProbabilityMeasure (μ v)) (σ : List V) {f : TreeSeq V → ℝ≥0∞}
    (hf : Measurable f) : Measurable fun t => 𝔠.pendingIntegral μ σ t.endOf
        (fun r => f (treeCons t r)) :=
  measurable_apply_of_measurableSet_fiber (e := fun t : VertexTree V => t.endOf)
    (H := fun o t => 𝔠.pendingIntegral μ σ o (fun r => f (treeCons t r)))
    measurableSet_endOf_eq fun o => measurable_pendingIntegral hμ σ
      (hf.comp (measurable_treeCons measurable_fst measurable_snd)) o

/-- Almost surely under the outcome tree law from `v`, a finite tree ends at an outlet of the
routine of `v`. -/
theorem ae_endsAtOutlet_of_finite [Countable V] (v : V) : ∀ᵐ t ∂𝔠.outcomeVertexTreeLaw v,
    t ∈ Set.range FiniteVertexTree.toVertexTree → t ∈ 𝔠.endsAtOutlet (𝔠.routine v) := by
  have hE : MeasurableSet (Set.range (FiniteVertexTree.toVertexTree : FiniteVertexTree V → _) \
      𝔠.endsAtOutlet (𝔠.routine v)) :=
    (Set.countable_range _).measurableSet.diff (measurableSet_endsAtOutlet _)
  have h0 : 𝔠.outcomeVertexTreeLaw v (Set.range FiniteVertexTree.toVertexTree \
      𝔠.endsAtOutlet (𝔠.routine v)) = 0 := by
    rw [outcomeVertexTreeLaw_apply_eq_add v hE,
      childWeight_eq_zero_of_subset_range (by simp) Set.sdiff_subset, zero_add,
      ENNReal.tsum_eq_zero]
    intro x
    refine childWeight_eq_zero_of_subset (pair_snd_some x.2) fun t ht hx => ht.2 ?_
    exact Set.mem_iUnion.2 ⟨x, hx⟩
  rw [ae_iff]
  convert h0 using 2
  ext t; simp

/-- **At a call vertex**, integrating over the two subtrees under the outcome tree law: the inlet's
subtree is drawn from `il(c)`, the return subtree is drawn from `rv(c, x)` when the inlet's subtree
ends at `x`, and is empty when it is infinite. -/
theorem lintegral_outcomeVertexTreeLaw_call [Countable V] {c : V} (h : 𝔠.kind c = .call)
    {Ψ : VertexTree V → VertexTree V → ℝ≥0∞}
    (hΨ : Measurable fun x : VertexTree V × VertexTree V => Ψ x.1 x.2) :
    ∫⁻ t, Ψ (subtree false t) (subtree true t) ∂𝔠.outcomeVertexTreeLaw c =
      ∫⁻ l, (match l.endOf with
        | some x => ∫⁻ r, Ψ l r ∂𝔠.outcomeVertexTreeLaw (𝔠.returnVertex c x)
        | none => Ψ l VertexTree.empty) ∂𝔠.outcomeVertexTreeLaw (𝔠.inlet c) := by
  have hR := isRunFamily_outcomeVertexTreeLaw (𝔠 := 𝔠)
  have hP := hR.isProbabilityMeasure
  set μ := 𝔠.outcomeVertexTreeLaw
  set ρ := 𝔠.routine (𝔠.inlet c)
  have hl : Measurable (subtree false : VertexTree V → VertexTree V) := measurable_subtree false
  have hr : Measurable (subtree true : VertexTree V → VertexTree V) := measurable_subtree true
  have hEm : MeasurableSet (𝔠.endsAtOutlet ρ) := measurableSet_endsAtOutlet ρ
  have hdis : Pairwise (Function.onFun Disjoint fun x : 𝔠.outlets ρ =>
      (EndsAt x.1 : Set (VertexTree V))) := fun x y hxy =>
    disjoint_endsAt fun e => hxy (Subtype.ext e)
  rw [← lintegral_add_compl _ (hl hEm), ← lintegral_add_compl (μ := μ (𝔠.inlet c)) _ hEm]
  congr 1
  · have hpre : subtree false ⁻¹' 𝔠.endsAtOutlet ρ =
        ⋃ x : 𝔠.outlets ρ, subtree false ⁻¹' (EndsAt x.1 : Set (VertexTree V)) := by
      rw [endsAtOutlet, Set.preimage_iUnion]
    rw [hpre, lintegral_iUnion (fun x => hl (measurableSet_endsAt x.1))
      (fun x y hxy => (hdis hxy).preimage _), endsAtOutlet,
      lintegral_iUnion (s := fun x : 𝔠.outlets ρ => (EndsAt x.1 : Set (VertexTree V)))
        (fun x => measurableSet_endsAt x.1) hdis]
    refine tsum_congr fun x => ?_
    have hjoint : ((μ c).restrict (subtree false ⁻¹' (EndsAt x.1))).map
        (fun t => (subtree false t, subtree true t)) =
        ((μ (𝔠.inlet c)).restrict (EndsAt x.1)).prod (μ (𝔠.returnVertex c x.1)) := by
      symm
      refine Measure.prod_eq fun A B hA hB => ?_
      rw [Measure.map_apply (hl.prodMk hr) (hA.prod hB),
        Measure.restrict_apply ((hl.prodMk hr) (hA.prod hB)), Measure.restrict_apply hA,
        ← hR.call_return c h x.1 x.2 A B hA hB]
      congr 1
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
      tauto
    have h1 := lintegral_map (μ := (μ c).restrict (subtree false ⁻¹' (EndsAt x.1))) hΨ
      (hl.prodMk hr)
    rw [hjoint, lintegral_prod _ hΨ.aemeasurable] at h1
    rw [← h1]
    refine setLIntegral_congr_fun (measurableSet_endsAt x.1) fun l hlx => ?_
    simp only [endOf_of_mem_endsAt hlx]
  · have hmap := hR.call_inlet c h
    have h2 : ∫⁻ t in (subtree false ⁻¹' 𝔠.endsAtOutlet ρ)ᶜ,
        Ψ (subtree false t) (subtree true t) ∂μ c =
        ∫⁻ t in subtree false ⁻¹' (𝔠.endsAtOutlet ρ)ᶜ,
          (fun l => Ψ l VertexTree.empty) (subtree false t) ∂μ c := by
      rw [Set.preimage_compl]
      refine setLIntegral_congr_fun_ae (hl hEm).compl ?_
      filter_upwards [hR.call_noReturn c h] with t ht hmem
      rw [ht fun x hx hmem' => hmem (Set.mem_iUnion.2 ⟨⟨x, hx⟩, hmem'⟩)]
    have hΨ0 : Measurable fun l => Ψ l VertexTree.empty :=
      hΨ.comp (measurable_id.prodMk measurable_const)
    rw [h2, ← setLIntegral_map hEm.compl hΨ0 hl, hmap]
    refine setLIntegral_congr_fun_ae hEm.compl ?_
    filter_upwards [ae_endsAtOutlet_of_finite (𝔠 := 𝔠) (𝔠.inlet c)] with l hfin hmem
    rw [endOf_of_notMem_range fun hr => hmem (hfin hr)]

/-- **The outcome tree carries the run**: one step of the depth-first reading moves the integrals
over the outcome tree and the pending return subtrees as one step of the run. -/
theorem isCarried_treesIntegral [Countable V] : 𝔠.IsCarried
    (𝔠.treesIntegral 𝔠.outcomeVertexTreeLaw) := by
  have hR := isRunFamily_outcomeVertexTreeLaw (𝔠 := 𝔠)
  have hP := hR.isProbabilityMeasure
  constructor
  · intro σ v; simp [treesIntegral, pendingIntegral_const _ hP]
  · intro σ v; simp [treesIntegral, pendingIntegral_const _ hP]
  · intro σ v f f' hff
    refine lintegral_congr_ae ?_
    filter_upwards [hR.root v] with t ht
    have : (fun r => f (treeCons t r)) = fun r => f' (treeCons t r) := funext fun r => hff _ ht
    rw [this]
  · intro σ v g hg
    rcases h : 𝔠.kind v with _ | _ | _
    · -- an outlet
      have hend : ∀ᵐ t ∂𝔠.outcomeVertexTreeLaw v, t.endOf = some v := by
        filter_upwards [hR.root v, hR.outlet v h] with t h0 h1
        rw [eq_mk t, h0, h1.1, h1.2]
        exact endOf_toVertexTree (.node v .empty .empty)
      cases σ with
      | nil =>
        rw [lintegral_stepKernel_stackKernel_outlet_nil h]
        simp [treesIntegral, pendingIntegral, depthFirstStepAt, h, configurationValue]
      | cons c σ =>
        rw [lintegral_stepKernel_stackKernel_outlet_cons h]
        simp only [treesIntegral, configurationValue, depthFirstStepAt, h, treeTail_treeCons]
        rw [lintegral_congr_ae (g := fun _ => 𝔠.pendingIntegral 𝔠.outcomeVertexTreeLaw (c :: σ)
            (some v)
          fun r => g (some (σ, r))) (by filter_upwards [hend] with t ht; rw [ht])]
        simp [pendingIntegral]
    · -- an ordinary vertex
      rw [lintegral_stepKernel_stackKernel_ordinary h]
      simp only [treesIntegral, configurationValue, depthFirstStepAt, h, treeTail_treeCons,
          treeCons_zero]
      have hm := measurable_treesIntegral (𝔠 := 𝔠) hP σ (hg σ)
      have hroot : ∀ᵐ t ∂𝔠.outcomeVertexTreeLaw v, ∃ w, subtree false t [] = some w := by
        have h1 : ∀ᵐ l ∂(𝔠.outcomeVertexTreeLaw v).map (subtree false), ∃ w, l [] = some w := by
          rw [hR.ordinary_child v h, Measure.ae_sum_iff]
          intro w
          refine Measure.ae_smul_measure ?_ _
          filter_upwards [hR.root w] with l hl using ⟨w, hl⟩
        exact ae_of_ae_map (measurable_subtree false).aemeasurable h1
      rw [lintegral_congr_ae (g := fun t => (fun l => 𝔠.pendingIntegral 𝔠.outcomeVertexTreeLaw σ
          l.endOf
        fun r => g (some (σ, treeCons l r))) (subtree false t)) ?_,
        ← lintegral_map hm (measurable_subtree false), hR.ordinary_child v h,
        lintegral_sum_measure]
      · exact tsum_congr fun w => by rw [lintegral_smul_measure, smul_eq_mul]
      · filter_upwards [hR.root v, hR.ordinary_noReturn v h, hroot] with t h0 h1 ⟨w, h2⟩
        have : t.endOf = (subtree false t).endOf := by
          conv_lhs => rw [eq_mk t, h0, h1]
          exact endOf_mk_left h2
        simp only [this]
    · -- a call vertex
      rw [lintegral_stepKernel_stackKernel_call h]
      simp only [treesIntegral, configurationValue, depthFirstStepAt, h, treeTail_treeCons,
          treeCons_zero]
      set μ := 𝔠.outcomeVertexTreeLaw
      let Ψ : VertexTree V → VertexTree V → ℝ≥0∞ := fun l r =>
        𝔠.pendingIntegral μ σ (VertexTree.mk (some v) l r).endOf
          fun ρ => g (some (v :: σ, treeCons l (treeCons r ρ)))
      have hmk : Measurable fun x : VertexTree V × VertexTree V =>
          VertexTree.mk (some v) x.1 x.2 := by
        refine measurable_of_apply fun a B => ?_
        rcases a with _ | ⟨_ | _, a⟩
        · exact (MeasurableSet.const (some v ∈ B) :
            MeasurableSet {_x : VertexTree V × VertexTree V | some v ∈ B})
        · exact measurable_fst (measurableSet_apply_mem a B)
        · exact measurable_snd (measurableSet_apply_mem a B)
      have hΨ : Measurable fun x : VertexTree V × VertexTree V => Ψ x.1 x.2 := by
        refine measurable_apply_of_measurableSet_fiber
          (e := fun x : VertexTree V × VertexTree V => (VertexTree.mk (some v) x.1 x.2).endOf)
          (H := fun o x => 𝔠.pendingIntegral μ σ o fun ρ => g
              (some (v :: σ, treeCons x.1 (treeCons x.2 ρ))))
          (fun o => hmk (measurableSet_endOf_eq o)) fun o => ?_
        refine measurable_pendingIntegral hP σ (β := VertexTree V × VertexTree V)
          (F := fun x ρ => g (some (v :: σ, treeCons x.1 (treeCons x.2 ρ)))) ?_ o
        exact (hg (v :: σ)).comp (measurable_treeCons (measurable_fst.comp measurable_fst)
          (measurable_treeCons (measurable_snd.comp measurable_fst) measurable_snd))
      rw [lintegral_congr_ae (g := fun t => Ψ (subtree false t) (subtree true t)) ?_,
        lintegral_outcomeVertexTreeLaw_call h hΨ]
      · refine lintegral_congr_ae ?_
        filter_upwards [hR.root (𝔠.inlet v)] with l hroot
        cases hl : l.endOf with
        | none =>
          have hinf : l ∉ Set.range FiniteVertexTree.toVertexTree := by
            rintro ⟨τ, rfl⟩
            rw [endOf_toVertexTree] at hl
            exact FiniteVertexTree.last_ne_none (FiniteVertexTree.ne_empty_of_apply_nil hroot) hl
          have h1 : (VertexTree.mk (some v) l VertexTree.empty).endOf = none :=
            endOf_of_notMem_range fun h => hinf (VertexTree.mk_mem_range_iff.1 h).1
          simp only [Ψ, h1, pendingIntegral_none, treeCons_empty_treeNil]
        | some x =>
          simp only [pendingIntegral]
          refine lintegral_congr_ae ?_
          filter_upwards [hR.root (𝔠.returnVertex v x)] with r hr
          have hfin := endsAt_subset_range x (endOf_eq_some_iff.1 hl)
          simp only [Ψ, endOf_mk_right hfin hr]
      · filter_upwards [hR.root v] with t h0
        have : t.endOf = (VertexTree.mk (some v) (subtree false t) (subtree true t)).endOf := by
          conv_lhs => rw [eq_mk t, h0]
        simp only [Ψ, ← this]

/-- **The run is the depth-first reading of the outcome tree**: the law of the run on stack
configurations from `v` is the image of the outcome tree law from `v` under the depth-first
reading. -/
theorem map_depthFirstRun_outcomeVertexTreeLaw [Countable V] (v : V) :
    (𝔠.outcomeVertexTreeLaw v).map 𝔠.depthFirstRun = 𝔠.stackRun v := by
  have hP := (isRunFamily_outcomeVertexTreeLaw (𝔠 := 𝔠)).isProbabilityMeasure v
  exact map_depthFirstRun_of_isCarried isCarried_treesIntegral (𝔠.outcomeVertexTreeLaw v) (T := id)
    measurable_id v fun f _ => rfl

/-! ### The probabilities of returning, read on the outcome tree -/

/-- The outcome tree from `v` is finite and ends at an outlet `x` of the routine of `v` with the
outcome probability. -/
theorem outcomeVertexTreeLaw_endsAt [Countable V] {v x : V} (hx : x ∈ 𝔠.outlets (𝔠.routine v)) :
    𝔠.outcomeVertexTreeLaw v (VertexTree.EndsAt x) = 𝔠.outcomeTotal (𝔠.pair v (some x)) := by
  rw [outcomeVertexTreeLaw_apply_eq_add v (VertexTree.measurableSet_endsAt x),
    childWeight_eq_zero_of_subset_range (by simp) (VertexTree.endsAt_subset_range x), zero_add,
    tsum_eq_single ⟨x, hx⟩]
  · rw [← outcomeProb_pair_some hx, childWeight]
    by_cases h0 : 0 < 𝔠.outcomeProb (𝔠.pair v (some x))
    · have h1 := pairVertexTreeLaw_univ h0
      rw [← measure_add_measure_compl (VertexTree.measurableSet_endsAt x),
        pairVertexTreeLaw_compl_endsAt (pair_snd_some hx), add_zero] at h1
      rw [h1, mul_one]
    · rw [nonpos_iff_eq_zero.1 (not_lt.1 h0), zero_mul]
  · intro y hy
    refine childWeight_eq_zero_of_subset (pair_snd_some y.2) ?_
    exact Set.subset_compl_iff_disjoint_right.2
      (VertexTree.disjoint_endsAt fun h => hy (Subtype.ext h.symm))

/-- **The run from `v` returns by an outlet `x` of the routine of `v` with the probability that the
outcome tree from `v` is finite and ends at `x`.** -/
theorem stackRun_returnPathsBy_eq_endsAt [Countable V] {v x : V} (hx : x ∈ 𝔠.outlets (𝔠.routine v))
    :
    𝔠.stackRun v (returnPathsBy x) =
      𝔠.outcomeVertexTreeLaw v (VertexTree.EndsAt x) := by
  rw [stackRun_returnPathsBy hx, outcomeVertexTreeLaw_endsAt hx]

/-- **The run returns with the probability that the outcome tree is finite.** -/
theorem stackRun_returnPaths_eq_finite [Countable V] (v : V) :
    𝔠.stackRun v 𝔠.returnPaths =
      𝔠.outcomeVertexTreeLaw v (Set.range FiniteVertexTree.toVertexTree) := by
  rw [stackRun_returnPaths, outcomeVertexTreeLaw_apply_eq_add v
      (Set.countable_range _).measurableSet,
    childWeight_eq_zero_of_subset_range (by simp) subset_rfl, zero_add]
  refine tsum_congr fun x => ?_
  rw [← outcomeProb_pair_some x.2, childWeight]
  by_cases h0 : 0 < 𝔠.outcomeProb (𝔠.pair v (some x.1))
  · have h1 := pairVertexTreeLaw_univ h0
    rw [← measure_add_measure_compl (VertexTree.measurableSet_endsAt x.1),
      pairVertexTreeLaw_compl_endsAt (pair_snd_some x.2), add_zero] at h1
    have h2 : 𝔠.pairVertexTreeLaw (𝔠.pair v (some x.1))
        (Set.range FiniteVertexTree.toVertexTree) = 1 :=
      le_antisymm (pairVertexTreeLaw_le_one _ _)
        (h1 ▸ measure_mono (VertexTree.endsAt_subset_range x.1))
    rw [h2, mul_one]
  · rw [nonpos_iff_eq_zero.1 (not_lt.1 h0), zero_mul]

/-! ### Complete finite trees -/

variable (𝔠) in
/-- `σ` is a **complete finite tree** of vertices whose reading ends at the outlet `x`: an outlet is
a leaf, an ordinary vertex has one child, the first, with a complete tree, and a call vertex has two
children with complete trees, the tree at the second ending at `x`. -/
inductive ReadsTo : FiniteVertexTree V → V → Prop
  /-- An outlet, with no child. -/
  | outlet {x : V} : 𝔠.kind x = .outlet → ReadsTo (.node x .empty .empty) x
  /-- An ordinary vertex, with a complete tree at its child. -/
  | ordinary {v x : V} {l : FiniteVertexTree V} : 𝔠.kind v = .ordinary → ReadsTo l x →
      ReadsTo (.node v l .empty) x
  /-- A call vertex, with complete trees at both children. -/
  | call {c x y : V} {l r : FiniteVertexTree V} : 𝔠.kind c = .call → ReadsTo l y →
      ReadsTo r x → ReadsTo (.node c l r) x

theorem ReadsTo.kind_eq {σ : FiniteVertexTree V} {x : V} (h : 𝔠.ReadsTo σ x) :
    𝔠.kind x = .outlet := by
  induction h with
  | outlet h => exact h
  | ordinary _ _ ih => exact ih
  | call _ _ _ _ ih => exact ih

theorem ReadsTo.last_eq {σ : FiniteVertexTree V} {x : V} (h : 𝔠.ReadsTo σ x) :
    σ.last = some x := by
  induction h with
  | outlet h => rfl
  | ordinary _ _ ih => simp [FiniteVertexTree.last, ih]
  | call _ _ _ _ ih => simp [FiniteVertexTree.last, ih]

/-- The number of nodes of a finite tree of vertices. -/
def FiniteVertexTree.nodeCount : FiniteVertexTree V → ℕ
  | .empty => 0
  | .node _ l r => l.nodeCount + r.nodeCount + 1

/-- The depth-first reading of a complete finite tree of `n + 1` nodes, on any stack, comes in `n`
steps to its last outlet with the same stack; until then the stack is at least as long and the tree
being read is not empty. -/
theorem ReadsTo.reaches {σ : FiniteVertexTree V} {x : V} (h : 𝔠.ReadsTo σ x) :
    ∀ (s : List V) (ρ : TreeSeq V), ∃ n, n + 1 = σ.nodeCount ∧
      𝔠.depthFirstStepOption^[n] (some (s, treeCons σ.toVertexTree ρ)) =
        some (s, treeCons (FiniteVertexTree.node x .empty .empty).toVertexTree ρ) ∧
      ∀ j ≤ n, ∃ s' τ' w, 𝔠.depthFirstStepOption^[j] (some (s, treeCons σ.toVertexTree ρ)) =
        some (s', τ') ∧ s.length ≤ s'.length ∧ τ' 0 [] = some w := by
  induction h with
  | @outlet x h =>
    refine fun s ρ => ⟨0, rfl, rfl, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact ⟨s, _, x, rfl, le_rfl, by simp⟩
  | @ordinary v x l hk _ ih =>
    intro s ρ
    obtain ⟨n, hc, hn, hb⟩ := ih s ρ
    have h1 := depthFirstStepOption_ordinary hk s l.toVertexTree .empty ρ
    refine ⟨n + 1, by simp [FiniteVertexTree.nodeCount, hc], ?_, fun j hj => ?_⟩
    · rw [Function.iterate_succ_apply, FiniteVertexTree.toVertexTree_node]
      exact (congrArg _ h1).trans hn
    · cases j with
      | zero => exact ⟨s, _, v, rfl, le_rfl, by simp⟩
      | succ j =>
        rw [Function.iterate_succ_apply, FiniteVertexTree.toVertexTree_node]
        obtain ⟨s', τ', w, h, hw⟩ := hb j (by omega)
        exact ⟨s', τ', w, (congrArg _ h1).trans h, hw⟩
  | @call c x y l r hk hl _ ihl ihr =>
    intro s ρ
    obtain ⟨n, hcl, hn, hbl⟩ := ihl (c :: s) (treeCons r.toVertexTree ρ)
    obtain ⟨m, hcr, hm, hbr⟩ := ihr s ρ
    have h1 := depthFirstStepOption_call hk s l.toVertexTree r.toVertexTree ρ
    have h2 := depthFirstStepOption_outlet_cons hl.kind_eq c s .empty .empty
      (treeCons r.toVertexTree ρ)
    rw [FiniteVertexTree.toVertexTree_node] at hn ⊢
    refine ⟨m + 1 + n + 1, by simp only [FiniteVertexTree.nodeCount]; omega, ?_, fun j hj => ?_⟩
    · rw [Function.iterate_succ_apply, h1, Function.iterate_add_apply, hn,
        Function.iterate_succ_apply]
      exact (congrArg _ h2).trans hm
    · cases j with
      | zero => exact ⟨s, _, c, rfl, le_rfl, by simp⟩
      | succ j =>
        rw [Function.iterate_succ_apply, h1]
        by_cases hjn : j ≤ n
        · obtain ⟨s', τ', w, h, hlen, hw⟩ := hbl j hjn
          exact ⟨s', τ', w, h, by simp at hlen; omega, hw⟩
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 hjn)
          rw [show n + k + 1 = k + 1 + n by omega, Function.iterate_add_apply, hn,
            Function.iterate_succ_apply]
          obtain ⟨s', τ', w, h, hw⟩ := hbr k (by omega)
          exact ⟨s', τ', w, (congrArg _ h2).trans h, hw⟩

/-- The depth-first reading of a complete finite tree returns by its last outlet. -/
theorem ReadsTo.depthFirstRun_mem_returnPathsBy {σ : FiniteVertexTree V} {x : V}
    (h : 𝔠.ReadsTo σ x) :
    𝔠.depthFirstRun σ.toVertexTree ∈ returnPathsBy x := by
  obtain ⟨n, -, hn, -⟩ := h.reaches [] treeNil
  exact ⟨n, by simp [depthFirstRun, hn, configuration]⟩

/-- **The depth-first reading of a complete finite tree has one configuration for each node**: it is
at a configuration at the times below the number of nodes, and stopped from then on. -/
theorem ReadsTo.depthFirstRun_ne_none_iff {σ : FiniteVertexTree V} {x : V}
    (h : 𝔠.ReadsTo σ x) (n : ℕ) :
    𝔠.depthFirstRun σ.toVertexTree n ≠ none ↔ n < σ.nodeCount := by
  obtain ⟨m, hm, hs, hb⟩ := h.reaches [] treeNil
  rw [← hm, depthFirstRun]
  constructor
  · intro hne
    by_contra hlt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
    refine hne ?_
    have hlast : 𝔠.depthFirstStepOption (some (([] : List V),
        treeCons (FiniteVertexTree.node x .empty .empty).toVertexTree treeNil)) = none :=
      depthFirstStepOption_outlet_nil h.kind_eq _ _ _
    rw [Nat.add_comm (m + 1) k, Function.iterate_add_apply, Function.iterate_succ_apply', hs,
      hlast, Function.iterate_fixed rfl k]
    rfl
  · intro hlt
    obtain ⟨s', τ', w, h', -, hw⟩ := hb n (by omega)
    rw [h']; simp [configuration, hw]

/-- A finite tree of positive probability under the outcome tree law is complete. -/
theorem exists_readsTo_of_outcomeVertexTreeLaw_ne_zero [Countable V] (σ : FiniteVertexTree V) :
    ∀ v, 𝔠.outcomeVertexTreeLaw v {σ.toVertexTree} ≠ 0 → ∃ x, 𝔠.ReadsTo σ x := by
  have hR := isRunFamily_outcomeVertexTreeLaw (𝔠 := 𝔠)
  have use : ∀ {v : V} {τ : VertexTree V} {p : VertexTree V → Prop},
      𝔠.outcomeVertexTreeLaw v {τ} ≠ 0 → (∀ᵐ t ∂𝔠.outcomeVertexTreeLaw v, p t) → p τ := by
    intro v τ p h hp
    by_contra hn
    exact h (measure_mono_null (Set.singleton_subset_iff.2 hn) (ae_iff.1 hp))
  induction σ with
  | empty =>
    intro v h
    have := use h (hR.root v)
    simp [VertexTree.empty] at this
  | node w l r ihl ihr =>
    intro v h
    have h0 := use h (hR.root v)
    simp only [FiniteVertexTree.toVertexTree_node, mk_nil, Option.some.injEq] at h0
    subst h0
    have hsub : ({(FiniteVertexTree.node w l r).toVertexTree} : Set (VertexTree V)) ⊆
        subtree false ⁻¹' {l.toVertexTree} := by
      rintro _ rfl; simp
    rcases hk : 𝔠.kind w with _ | _ | _
    · have h1 := use h (hR.outlet w hk)
      simp only [FiniteVertexTree.toVertexTree_node, subtree_mk] at h1
      have hl : l = .empty := FiniteVertexTree.toVertexTree_injective (by simpa using h1.1)
      have hr : r = .empty := FiniteVertexTree.toVertexTree_injective (by simpa using h1.2)
      subst hl hr
      exact ⟨w, .outlet hk⟩
    · have h1 := use h (hR.ordinary_noReturn w hk)
      simp only [FiniteVertexTree.toVertexTree_node, subtree_mk] at h1
      have hr : r = .empty := FiniteVertexTree.toVertexTree_injective (by simpa using h1)
      subst hr
      have h2 : (𝔠.outcomeVertexTreeLaw w).map (subtree false) {l.toVertexTree} ≠ 0 := by
        rw [Measure.map_apply (measurable_subtree false) (measurableSet_singleton _)]
        exact fun h3 => h (measure_mono_null hsub h3)
      rw [hR.ordinary_child w hk, Measure.sum_apply _ (measurableSet_singleton _)] at h2
      obtain ⟨u, hu⟩ := not_forall.1 fun h3 => h2 (ENNReal.tsum_eq_zero.2 h3)
      obtain ⟨x, hx⟩ := ihl u fun h3 => hu (by rw [Measure.smul_apply, h3, smul_zero])
      exact ⟨x, .ordinary hk hx⟩
    · have h2 : 𝔠.outcomeVertexTreeLaw (𝔠.inlet w) {l.toVertexTree} ≠ 0 := by
        rw [← hR.call_inlet w hk,
          Measure.map_apply (measurable_subtree false) (measurableSet_singleton _)]
        exact fun h3 => h (measure_mono_null hsub h3)
      obtain ⟨y, hy⟩ := ihl _ h2
      have h3 := use h2 (ae_endsAtOutlet_of_finite (𝔠 := 𝔠) (𝔠.inlet w)) ⟨l, rfl⟩
      obtain ⟨z, hz⟩ := Set.mem_iUnion.1 h3
      have hzy : z.1 = y := by
        have := toVertexTree_mem_endsAt_iff.1 hz
        rw [hy.last_eq] at this
        exact (Option.some.inj this).symm
      have h4 := hR.call_return w hk z.1 z.2 {l.toVertexTree} {r.toVertexTree}
        (measurableSet_singleton _) (measurableSet_singleton _)
      have h5 : 𝔠.outcomeVertexTreeLaw (𝔠.returnVertex w y) {r.toVertexTree} ≠ 0 := by
        intro h6
        rw [hzy, h6, mul_zero] at h4
        refine h (measure_mono_null ?_ h4)
        rintro _ rfl
        refine ⟨⟨by simp, ?_⟩, by simp⟩
        rw [← hzy]; simpa using hz
      obtain ⟨x, hx⟩ := ihr _ h5
      exact ⟨x, .call hk hy hx⟩

/-- Almost surely under the outcome tree law, the tree is complete if it is finite. -/
theorem ae_exists_readsTo [Countable V] (v : V) : ∀ᵐ t ∂𝔠.outcomeVertexTreeLaw v,
    ∀ σ : FiniteVertexTree V, t = σ.toVertexTree → ∃ x, 𝔠.ReadsTo σ x := by
  rw [ae_all_iff]
  intro σ
  by_cases h : 𝔠.outcomeVertexTreeLaw v {σ.toVertexTree} = 0
  · rw [ae_iff]
    refine measure_mono_null ?_ h
    intro t ht
    by_contra hne
    exact ht fun h => absurd h hne
  · exact Filter.Eventually.of_forall fun _ _ => exists_readsTo_of_outcomeVertexTreeLaw_ne_zero σ v
      h

/-! ### The run returns exactly when the outcome tree is finite, almost surely -/

/-- **The run returns by `x` exactly when the outcome tree is finite and ends at `x`**, almost
surely: for almost every tree `t` of the outcome tree law from `v`, at every outlet `x` of the
routine of `v`, the depth-first reading of `t` returns by `x` if and only if `t` is finite with last
vertex `x`. -/
theorem ae_depthFirstRun_mem_returnPathsBy_iff [Countable V] (v : V) :
    ∀ᵐ t ∂𝔠.outcomeVertexTreeLaw v, ∀ x ∈ 𝔠.outlets (𝔠.routine v),
      𝔠.depthFirstRun t ∈ returnPathsBy x ↔ t ∈ EndsAt x := by
  have hP := (isRunFamily_outcomeVertexTreeLaw (𝔠 := 𝔠)).isProbabilityMeasure v
  have key : ∀ x : 𝔠.outlets (𝔠.routine v), ∀ᵐ t ∂𝔠.outcomeVertexTreeLaw v,
      𝔠.depthFirstRun t ∈ returnPathsBy x.1 ↔ t ∈ EndsAt x.1 := by
    intro x
    have hsub : ∀ᵐ t ∂𝔠.outcomeVertexTreeLaw v,
        t ∈ EndsAt x.1 → t ∈ 𝔠.depthFirstRun ⁻¹' returnPathsBy x.1 := by
      filter_upwards [ae_exists_readsTo (𝔠 := 𝔠) v] with t ht
      rintro ⟨σ, hσ, rfl⟩
      obtain ⟨y, hy⟩ := ht σ rfl
      have hσ : σ.last = some x.1 := hσ
      rw [hy.last_eq] at hσ
      rw [← Option.some.inj hσ]
      exact hy.depthFirstRun_mem_returnPathsBy
    have heq : 𝔠.outcomeVertexTreeLaw v (𝔠.depthFirstRun ⁻¹' returnPathsBy x.1) =
        𝔠.outcomeVertexTreeLaw v (EndsAt x.1) := by
      rw [← Measure.map_apply measurable_depthFirstRun (measurableSet_returnPathsBy x.1),
        map_depthFirstRun_outcomeVertexTreeLaw, stackRun_returnPathsBy_eq_endsAt x.2]
    exact (ae_eq_of_ae_subset_of_measure_ge hsub heq.le
      (measurableSet_endsAt x.1).nullMeasurableSet (measure_ne_top _ _)).mono
        fun t ht => (Iff.of_eq ht).symm
  filter_upwards [ae_all_iff.2 key] with t ht x hx using ht ⟨x, hx⟩

/-- **The run returns exactly when the outcome tree is finite**, almost surely: for almost every
tree of the outcome tree law from `v`, the depth-first reading returns if and only if the tree is
finite. -/
theorem ae_depthFirstRun_mem_returnPaths_iff [Countable V] (v : V) :
    ∀ᵐ t ∂𝔠.outcomeVertexTreeLaw v,
      𝔠.depthFirstRun t ∈ 𝔠.returnPaths ↔ t ∈ Set.range FiniteVertexTree.toVertexTree := by
  have hP := (isRunFamily_outcomeVertexTreeLaw (𝔠 := 𝔠)).isProbabilityMeasure v
  have hsub : ∀ᵐ t ∂𝔠.outcomeVertexTreeLaw v, t ∈ Set.range FiniteVertexTree.toVertexTree →
      t ∈ 𝔠.depthFirstRun ⁻¹' 𝔠.returnPaths := by
    filter_upwards [ae_exists_readsTo (𝔠 := 𝔠) v] with t ht
    rintro ⟨σ, rfl⟩
    obtain ⟨x, hx⟩ := ht σ rfl
    exact ⟨x, hx.kind_eq, hx.depthFirstRun_mem_returnPathsBy⟩
  have heq : 𝔠.outcomeVertexTreeLaw v (𝔠.depthFirstRun ⁻¹' 𝔠.returnPaths) =
      𝔠.outcomeVertexTreeLaw v (Set.range FiniteVertexTree.toVertexTree) := by
    rw [← Measure.map_apply measurable_depthFirstRun measurableSet_returnPaths,
      map_depthFirstRun_outcomeVertexTreeLaw, stackRun_returnPaths_eq_finite]
  exact (ae_eq_of_ae_subset_of_measure_ge hsub heq.le
    (Set.countable_range _).measurableSet.nullMeasurableSet (measure_ne_top _ _)).mono
      fun t ht => (Iff.of_eq ht).symm

/-- **The run has as many configurations as the outcome tree has nodes**, almost surely: for almost
every tree of the outcome tree law from `v`, if the tree is finite with `N` nodes the depth-first
reading is at a configuration at the times `0, …, N - 1` and stopped from then on, and if the tree
is not finite it never stops. -/
theorem ae_depthFirstRun_ne_none_iff [Countable V] (v : V) :
    ∀ᵐ t ∂𝔠.outcomeVertexTreeLaw v,
      (∀ σ : FiniteVertexTree V, t = σ.toVertexTree →
        ∀ n, 𝔠.depthFirstRun t n ≠ none ↔ n < σ.nodeCount) ∧
      (t ∉ Set.range FiniteVertexTree.toVertexTree → ∀ n, 𝔠.depthFirstRun t n ≠ none) := by
  have hrun : ∀ᵐ t ∂𝔠.outcomeVertexTreeLaw v,
      𝔠.depthFirstRun t ∉ 𝔠.returnPaths → ∀ n, 𝔠.depthFirstRun t n ≠ none := by
    refine ae_of_ae_map (f := 𝔠.depthFirstRun)
      (p := fun ω => ω ∉ 𝔠.returnPaths → ∀ n, ω n ≠ none) measurable_depthFirstRun.aemeasurable ?_
    rw [map_depthFirstRun_outcomeVertexTreeLaw]
    exact ae_stackRun_ne_none v
  filter_upwards [hrun, ae_depthFirstRun_mem_returnPaths_iff (𝔠 := 𝔠) v,
    ae_exists_readsTo (𝔠 := 𝔠) v] with t h1 h2 h3
  refine ⟨?_, fun ht => h1 fun h => ht (h2.1 h)⟩
  rintro σ rfl n
  obtain ⟨x, hx⟩ := h3 σ rfl
  exact hx.depthFirstRun_ne_none_iff n

end RecursiveMarkovChain

end PricedGrammars
