/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainStackRunOutcomeTree
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.MarkArraySlots

/-!
# The run on stack configurations read from the tree of the vertex law

Let `𝔠` be a recursive Markov chain on countably many vertices. The vertex law
(`RecursiveMarkovChain.vertexLaw`) draws a production at every vertex of a tree, independently: a
call vertex has the inlet of its call and the return vertex as its two references. Such an array of
draws is read as a tree of calls, and the tree depth first as a path of stack configurations. This
module proves that at every array of draws the tree of calls is finite exactly when the tree of the
vertex law dies out, and that the path returns exactly then, whatever the number of outlets in a
routine; and that with at most one outlet in every routine the path has the law of the run.

## Main definitions

* `RecursiveMarkovChain.callTree` — the tree of calls read from an array of draws of the vertex law.
* `RecursiveMarkovChain.callTreeLaw` — its law.

## Main results

* `RecursiveMarkovChain.map_depthFirstRun_callTree` — with at most one outlet in every routine, the
  depth-first reading of the tree of calls has the law of the run on stack configurations.
* `RecursiveMarkovChain.callTree_mem_range_iff` — at every array of draws, the tree of calls is
  finite if and only if the tree of the vertex law dies out.
* `RecursiveMarkovChain.depthFirstRun_callTree_mem_returnPaths_iff` — at every array of draws, the
  reading of the tree of calls returns if and only if that tree is finite.
* `RecursiveMarkovChain.depthFirstRun_callTree_ne_none_iff` — at every array of draws, the reading
  has one configuration for each node of a finite tree of calls, and never stops at an infinite one.
* `RecursiveMarkovChain.callTreeLaw_subtrees` — the two subtrees of the root are independent given
  the production there, with the laws from its two references.

## Modeling decisions

* **A coupling.** The tree and its reading are on the space of the draws of the vertex law; the
  reading is a function of the draws.
* **The chosen outlet.** The second child of a call vertex is the return vertex for one outlet of
  the called routine, chosen once, whatever outlet the inlet subtree ends at. So the reading of a
  finite tree of calls goes on after every call, at any number of outlets.
* **First and second reference.** The production of a call vertex refers to the inlet and to the
  return vertex. When these are the same vertex the draws at its two copies are told apart by the
  copy number (`RecursiveMarkovChain.callRef`), the inlet's first.
* **The return subtree after an infinite call.** The draws give a return subtree also below a call
  whose inlet subtree is infinite. The reading never comes to it.

## Scope

* `RecursiveMarkovChain.AtMostOneOutlet` is assumed for the law of the reading only. Without it the
  reading need not have the law of the run:
  `RecursiveMarkovChain.ChosenOutletWitness.exists_map_depthFirstRun_callTree_ne`.
* The two results on when the reading returns and on its configurations are about the reading of the
  tree of calls. They speak of the run of the chain where the reading has its law.
* The vertices are countable.

## Tags

recursive Markov chain, stack configuration, depth first, vertex law, extinction, coupling
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace PricedGrammars

namespace RecursiveMarkovChain

open NonnegKernel VertexTree CountableSkeleton
open MarkedGaltonWatson (Sample shift Extinct generation IsNode typeAt slots markArrayLaw)
open scoped CountableSkeleton.ProductionSpace

universe u

variable {V : Type u} {Rt : Type*} (𝔠 : RecursiveMarkovChain V Rt)

/-! ### The tree of calls read from the draws of the vertex law -/

open scoped Classical in
/-- The return vertex of `c` for the chosen outlet of the routine `ρ`; `none` when `ρ` has no
outlet. -/
def returnReference (c : V) (ρ : Rt) : Option V :=
  if h : (𝔠.outlets ρ).Nonempty then some (𝔠.returnVertex c h.some) else none

/-- The first reference of the production `w` at `v`: `w` at an ordinary vertex, the inlet at a call
vertex, `none` at an outlet. -/
def firstReference (v w : V) : Option V :=
  match 𝔠.kind v with
  | .ordinary => some w
  | .outlet => none
  | .call => some (𝔠.inlet v)

/-- The second reference of a production at `v`: the return vertex at a call vertex whose called
routine has an outlet, `none` otherwise. -/
def secondReference (v : V) : Option V :=
  match 𝔠.kind v with
  | .call => 𝔠.returnReference v (𝔠.routine (𝔠.inlet v))
  | _ => none

variable {𝔠}

/-- The references of a production of the vertex skeleton are its first and its second reference. -/
theorem vertexMult_eq_optSingle (v w : V) :
    𝔠.vertexMult v w = optSingle (𝔠.firstReference v w) + optSingle (𝔠.secondReference v) := by
  unfold vertexMult firstReference secondReference
  rcases 𝔠.kind v with _ | _ | _
  · simp [optSingle]
  · simp [optSingle]
  · simp only [optSingle, callReturnMult, returnReference]
    split_ifs <;> simp

variable (𝔠)

/-- The child of the tree of the vertex law that carries the first (`false`) or the second (`true`)
reference of the production `w` at `v`: the referenced vertex and the copy number. -/
def callRef (v w : V) : Bool → Option (V × ℕ)
  | false => (𝔠.firstReference v w).map fun S => (S, 0)
  | true => (𝔠.secondReference v).map fun S => (S, secondIndex (𝔠.firstReference v w)
      (𝔠.secondReference v))

variable {𝔠} in
theorem callRef_ne {v w : V} {s t : V × ℕ} (hs : 𝔠.callRef v w false = some s)
    (ht : 𝔠.callRef v w true = some t) : s ≠ t := by
  rintro rfl
  simp only [callRef, Option.map_eq_some_iff] at hs ht
  obtain ⟨S, hS, rfl⟩ := hs
  obtain ⟨T, hT, he⟩ := ht
  rw [Prod.mk.injEq] at he
  obtain ⟨rfl, h2⟩ := he
  rw [hS, hT, secondIndex_self] at h2
  exact one_ne_zero h2

variable [Countable V]

variable {𝔠} in
theorem mem_slots_iff_callRef (v : V) (p : 𝔠.vertexSkeleton.Production v) (s : V × ℕ) :
    s ∈ slots (𝔠.vertexSkeleton.mult v p) ↔
      𝔠.callRef v p.1 false = some s ∨ 𝔠.callRef v p.1 true = some s := by
  classical
  rw [MarkedGaltonWatson.mem_slots, vertexSkeleton_mult, vertexMult_eq_optSingle]
  obtain ⟨S, i⟩ := s
  simp only [callRef, Finsupp.coe_add, Pi.add_apply]
  rcases 𝔠.firstReference v p.1 with _ | T <;> rcases 𝔠.secondReference v with _ | U
  · simp [optSingle]
  · simp only [optSingle, secondIndex, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply,
      Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq]
    grind
  · simp only [optSingle, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply,
      Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq]
    grind
  · simp only [optSingle, secondIndex, Finsupp.single_apply, Option.map_some, Option.some.injEq,
      Prod.mk.injEq]
    grind

/-- The label at an address of the tree of calls read from an array of draws of the vertex law. -/
def callTreeAt : List Bool → Sample 𝔠.vertexSkeleton.Production → V → Option V
  | [], _, v => some v
  | b :: a, ω, v => match 𝔠.callRef v (ω [] v).1 b with
    | none => none
    | some s => callTreeAt a (shift [s] ω) s.1

/-- **The tree of calls read from an array of draws of the vertex law**: the vertex `v` at the root,
the subtree of the first reference of its production at the first child and that of the second at
the second child. Both subtrees of a call vertex are read, the return subtree also when the inlet
subtree is infinite. -/
def callTree (ω : Sample 𝔠.vertexSkeleton.Production) (v : V) : VertexTree V :=
  fun a => 𝔠.callTreeAt a ω v

/-- The subtree of the tree of calls at a child of the root. -/
def callChild (ω : Sample 𝔠.vertexSkeleton.Production) (v : V) (b : Bool) : VertexTree V :=
  match 𝔠.callRef v (ω [] v).1 b with
  | none => VertexTree.empty
  | some s => 𝔠.callTree (shift [s] ω) s.1

variable {𝔠}

theorem callTree_eq_mk (ω : Sample 𝔠.vertexSkeleton.Production) (v : V) :
    𝔠.callTree ω v = VertexTree.mk (some v) (𝔠.callChild ω v false) (𝔠.callChild ω v true) := by
  funext a
  rcases a with _ | ⟨_ | _, a⟩
  · rfl
  all_goals
    simp only [callTree, callTreeAt, VertexTree.mk, callChild]
    split <;> rename_i h <;> simp only [h] <;> rfl

theorem subtree_callTree (ω : Sample 𝔠.vertexSkeleton.Production) (v : V) (b : Bool) :
    subtree b (𝔠.callTree ω v) = 𝔠.callChild ω v b := by
  rw [callTree_eq_mk, subtree_mk]; cases b <;> rfl

theorem measurable_callTreeAt (a : List Bool) (v : V) :
    @Measurable _ _ _ ⊤ (fun ω => 𝔠.callTreeAt a ω v) := by
  let _ : MeasurableSpace (Option V) := ⊤
  induction a generalizing v with
  | nil => exact measurable_const
  | cons b a ih =>
    let g : Sample 𝔠.vertexSkeleton.Production × 𝔠.vertexSkeleton.Production v → Option V :=
      fun x => match 𝔠.callRef v x.2.1 b with
        | none => none
        | some s => 𝔠.callTreeAt a (shift [s] x.1) s.1
    have hg : Measurable g := by
      refine measurable_from_prod_countable_left fun p => ?_
      simp only [g]
      split
      · exact measurable_const
      · exact (ih _).comp (MarkedGaltonWatson.measurable_shift _)
    exact hg.comp (measurable_id.prodMk ((measurable_pi_apply v).comp (measurable_pi_apply [])))

theorem measurable_callTree (v : V) : Measurable fun ω => 𝔠.callTree ω v :=
  measurable_of_apply fun a _ => measurable_callTreeAt a v (MeasurableSpace.measurableSet_top)

/-- **The tree of calls is finite exactly when the tree of the vertex law dies out**, at every array
of draws. -/
theorem callTree_mem_range_iff {ω : Sample 𝔠.vertexSkeleton.Production} {v : V} :
    𝔠.callTree ω v ∈ Set.range FiniteVertexTree.toVertexTree ↔
      ω ∈ Extinct 𝔠.vertexSkeleton.mult v := by
  constructor
  · rintro ⟨σ, hσ⟩
    induction σ generalizing ω v with
    | empty =>
      have := congrFun hσ []
      simp [VertexTree.empty, callTree, callTreeAt] at this
    | node w l r ihl ihr =>
      rw [callTree_eq_mk, FiniteVertexTree.toVertexTree_node, VertexTree.mk_inj] at hσ
      rw [MarkedGaltonWatson.mem_extinct_iff_slots]
      intro s hs
      rcases (mem_slots_iff_callRef v (ω [] v) s).1 hs with h | h
      · exact ihl (by rw [hσ.2.1, callChild, h])
      · exact ihr (by rw [hσ.2.2, callChild, h])
  · rintro ⟨N, hN⟩
    induction N generalizing ω v with
    | zero =>
      have : ([] : MarkedGaltonWatson.Address V) ∈
          generation 𝔠.vertexSkeleton.mult 0 v ω := by simp
      rw [hN] at this
      simp at this
    | succ N ih =>
      rw [callTree_eq_mk, VertexTree.mk_mem_range_iff]
      have key : ∀ b, 𝔠.callChild ω v b ∈ Set.range FiniteVertexTree.toVertexTree := by
        intro b
        unfold callChild
        cases h : 𝔠.callRef v (ω [] v).1 b with
        | none => exact ⟨.empty, rfl⟩
        | some s =>
          have hs : s ∈ slots (𝔠.vertexSkeleton.mult v (ω [] v)) :=
            (mem_slots_iff_callRef v (ω [] v) s).2 (by cases b <;> simp [h])
          refine ih (Finset.eq_empty_of_forall_notMem fun u hu => ?_)
          obtain ⟨hl, hn⟩ := MarkedGaltonWatson.mem_generation.1 hu
          have : s :: u ∈ generation 𝔠.vertexSkeleton.mult (N + 1) v ω := by
            obtain ⟨S, i⟩ := s
            rw [MarkedGaltonWatson.mem_generation, List.length_cons, hl,
              MarkedGaltonWatson.isNode_cons]
            exact ⟨rfl, MarkedGaltonWatson.mem_slots.1 hs, hn⟩
          rw [hN] at this
          simp at this
      exact ⟨key false, key true⟩

variable (𝔠)

/-- The law of the tree of calls read from the draws of the vertex law, from `v`. -/
def callTreeLaw (v : V) : Measure (VertexTree V) :=
  𝔠.vertexLaw.productionArrayLaw.map fun ω => 𝔠.callTree ω v

/-- The law of the tree of calls at an optional reference, the empty tree at `none`. -/
def callTreeLawOption : Option V → Measure (VertexTree V)
  | none => Measure.dirac VertexTree.empty
  | some w => 𝔠.callTreeLaw w

variable {𝔠}

/-- The law of the tree of calls from `v` is a probability law. -/
instance isProbabilityMeasure_callTreeLaw (v : V) : IsProbabilityMeasure (𝔠.callTreeLaw v) :=
  Measure.isProbabilityMeasure_map (measurable_callTree v).aemeasurable

/-- The law of the tree of calls at an optional reference is a probability law. -/
instance isProbabilityMeasure_callTreeLawOption (o : Option V) :
    IsProbabilityMeasure (𝔠.callTreeLawOption o) := by
  cases o <;> unfold callTreeLawOption <;> infer_instance

/-- **The first step of the tree of calls**: given the production `p` at the root, the two
subtrees are independent, with the laws from the two references of `p`. -/
theorem callTreeLaw_subtrees (v : V) {E₁ E₂ : Set (VertexTree V)}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    𝔠.callTreeLaw v (subtree false ⁻¹' E₁ ∩ subtree true ⁻¹' E₂) =
      ∑' p : 𝔠.vertexSkeleton.Production v, 𝔠.vertexLaw.rows v p *
        (𝔠.callTreeLawOption (𝔠.firstReference v p.1) E₁ *
            𝔠.callTreeLawOption (𝔠.secondReference v) E₂) := by
  classical
  have hS := ((measurable_subtree false) hE₁).inter ((measurable_subtree true) hE₂)
  rw [callTreeLaw, Measure.map_apply (measurable_callTree v) hS]
  set X := (fun ω => 𝔠.callTree ω v) ⁻¹' (subtree false ⁻¹' E₁ ∩ subtree true ⁻¹' E₂) with hXd
  have hX : MeasurableSet X := measurable_callTree v hS
  have hroot : ∀ p, MeasurableSet {ω : Sample 𝔠.vertexSkeleton.Production | ω [] v = p} :=
    fun p => (measurable_pi_apply v).comp (measurable_pi_apply []) (measurableSet_singleton p)
  have hU : X = ⋃ p, {ω | ω [] v = p} ∩ X := by ext ω; simp
  rw [hU, measure_iUnion]
  · refine tsum_congr fun p => ?_
    -- the reference and event of a child, with a reference of its own when there is no such child
    let D : Bool → Set (VertexTree V) → (V × ℕ) × Set (Sample 𝔠.vertexSkeleton.Production) :=
      fun b E => match 𝔠.callRef v p.1 b with
        | none => ((v, 5 + b.toNat), {_ω | VertexTree.empty ∈ E})
        | some s => (s, (fun ω => 𝔠.callTree ω s.1) ⁻¹' E)
    have hDm : ∀ b E, MeasurableSet E → MeasurableSet (D b E).2 := by
      intro b E hE
      simp only [D]
      split
      · exact MeasurableSet.const _
      · exact measurable_callTree _ hE
    have hiff : ∀ b E ω, ω [] v = p → (𝔠.callChild ω v b ∈ E ↔
        shift [(D b E).1] ω ∈ (D b E).2) := by
      intro b E ω hω
      simp only [D, callChild, hω]
      split <;> rfl
    have hval : ∀ b E, MeasurableSet E → 𝔠.vertexLaw.productionArrayLaw (D b E).2 =
        𝔠.callTreeLawOption ((𝔠.callRef v p.1 b).map Prod.fst) E := by
      intro b E hE
      simp only [D]
      split
      · rename_i h
        rw [h, Option.map_none, callTreeLawOption, Measure.dirac_apply' _ hE]
        by_cases he : VertexTree.empty ∈ E <;> simp [he]
      · rename_i s h
        rw [h, Option.map_some, callTreeLawOption, callTreeLaw,
            Measure.map_apply (measurable_callTree _) hE]
    have hidx : ∀ b s, 𝔠.callRef v p.1 b = some s → s.2 ≤ 1 := by
      intro b s h
      cases b <;> simp only [callRef, Option.map_eq_some_iff] at h <;> obtain ⟨S, -, rfl⟩ := h
      · exact Nat.zero_le _
      · exact secondIndex_le_one _ _
    have hne : (D false E₁).1 ≠ (D true E₂).1 := by
      simp only [D]
      split <;> split
      · simp
      · rename_i s h; intro he
        have h1 := hidx _ _ h
        have h2 : 5 + false.toNat = s.2 := congrArg Prod.snd he
        simp at h2; omega
      · rename_i s h _ _; intro he
        have h1 := hidx _ _ h
        have h2 : s.2 = 5 + true.toNat := congrArg Prod.snd he
        simp at h2; omega
      · rename_i s h _ t h'; exact callRef_ne h h'
    let B : V × ℕ → Set (Sample 𝔠.vertexSkeleton.Production) := fun s =>
      if s = (D false E₁).1 then (D false E₁).2 else (D true E₂).2
    have hB : ∀ s, MeasurableSet (B s) := by
      intro s; simp only [B]; split_ifs
      · exact hDm _ _ hE₁
      · exact hDm _ _ hE₂
    have hT : MeasurableSet {x : ∀ R, 𝔠.vertexSkeleton.Production R | x v = p} :=
      measurable_pi_apply v (measurableSet_singleton p)
    have hset : {ω | ω [] v = p} ∩ X =
        {ω | ω [] ∈ {x : ∀ R, 𝔠.vertexSkeleton.Production R | x v = p} ∧
          ∀ s ∈ ({(D false E₁).1, (D true E₂).1} : Finset _), shift [s] ω ∈ B s} := by
      ext ω
      simp only [hXd, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq, B, if_neg hne.symm, if_true,
        Set.mem_preimage, subtree_callTree]
      refine and_congr_right fun hω => ?_
      rw [hiff false E₁ ω hω, hiff true E₂ ω hω]
    rw [hset, MarkedGaltonWatson.markArrayLaw_root_mem_forall_shift_mem _ hT _ hB,
      Finset.prod_pair hne]
    simp only [B, if_true, if_neg hne.symm]
    have hp : Measure.infinitePi 𝔠.vertexLaw.productionMeasure
        {x : ∀ R, 𝔠.vertexSkeleton.Production R | x v = p} = 𝔠.vertexLaw.rows v p := by
      rw [← ProperLaw.productionMeasure_singleton]
      exact (measurePreserving_eval_infinitePi 𝔠.vertexLaw.productionMeasure v).measure_preimage
        (measurableSet_singleton p).nullMeasurableSet
    rw [hval _ _ hE₁, hval _ _ hE₂, hp]
    simp [callRef, Option.map_map, Function.comp_def]
  · intro p q hpq
    refine Disjoint.mono Set.inter_subset_left Set.inter_subset_left ?_
    rw [Set.disjoint_left]
    exact fun ω hp hq => hpq (hp.symm.trans hq)
  · exact fun p => (hroot p).inter hX

/-- The joint law of the two subtrees of the tree of calls from `v`, as a measure. -/
theorem map_subtrees_callTreeLaw (v : V) :
    (𝔠.callTreeLaw v).map (fun t => (subtree false t, subtree true t)) =
      Measure.sum fun p : 𝔠.vertexSkeleton.Production v => 𝔠.vertexLaw.rows v p •
        (𝔠.callTreeLawOption (𝔠.firstReference v p.1)).prod
            (𝔠.callTreeLawOption (𝔠.secondReference v)) := by
  have hm : Measurable fun t : VertexTree V => (subtree false t, subtree true t) :=
    (measurable_subtree false).prodMk (measurable_subtree true)
  have := Measure.isProbabilityMeasure_map (μ := 𝔠.callTreeLaw v) hm.aemeasurable
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply hm (hA.prod hB), Measure.sum_apply _ (hA.prod hB)]
  refine (callTreeLaw_subtrees v hA hB).trans (tsum_congr fun p => ?_)
  rw [Measure.smul_apply, Measure.prod_prod, smul_eq_mul]

/-- The joint law of the two subtrees of the tree of calls from `v`, at `v` an outlet or a call
vertex, which has one production. -/
theorem map_subtrees_callTreeLaw_of_not_ordinary {v : V} (h : 𝔠.kind v ≠ .ordinary) :
    (𝔠.callTreeLaw v).map (fun t => (subtree false t, subtree true t)) =
      (𝔠.callTreeLawOption (𝔠.firstReference v v)).prod
          (𝔠.callTreeLawOption (𝔠.secondReference v)) := by
  rw [map_subtrees_callTreeLaw]
  have hu : ∀ p : 𝔠.vertexSkeleton.Production v, p = ⟨v, Or.inr ⟨h, rfl⟩⟩ := by
    rintro ⟨w, hw⟩
    rcases hw with hw | ⟨_, rfl⟩
    · exact absurd hw.1 h
    · rfl
  ext E hE
  rw [Measure.sum_apply _ hE, tsum_eq_single ⟨v, Or.inr ⟨h, rfl⟩⟩ fun p hp => absurd (hu p) hp,
    Measure.smul_apply]
  have h1 := vertexLaw_rows_of_not_ordinary h (⟨v, Or.inr ⟨h, rfl⟩⟩ : 𝔠.vertexSkeleton.Production v)
  exact (congrArg (· • _) h1).trans (one_smul _ _)

/-- The root of the tree of calls is almost surely its start vertex. -/
theorem callTreeLaw_root (v : V) : ∀ᵐ t ∂𝔠.callTreeLaw v, t [] = some v := by
  rw [callTreeLaw]
  refine (ae_map_iff (measurable_callTree v).aemeasurable
    (p := fun t : VertexTree V => t [] = some v) (measurableSet_apply_mem [] {some v})).2 ?_
  exact Filter.Eventually.of_forall fun ω => rfl

/-- At an ordinary vertex `v` the child of the root of the tree of calls from `v` is `w` with
probability `tr(v, w)`, its subtree having the law of the tree of calls from `w`. -/
theorem map_subtree_callTreeLaw_ordinary {v : V} (h : 𝔠.kind v = .ordinary) :
    (𝔠.callTreeLaw v).map (subtree false) = Measure.sum fun w => 𝔠.transition v w • 𝔠.callTreeLaw
        w := by
  ext E hE
  rw [Measure.map_apply (measurable_subtree false) hE, Measure.sum_apply _ hE]
  have := callTreeLaw_subtrees (𝔠 := 𝔠) v hE MeasurableSet.univ
  simp only [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at this
  rw [this]
  have h1 : ∀ p : 𝔠.vertexSkeleton.Production v, 𝔠.vertexLaw.rows v p *
      𝔠.callTreeLawOption (𝔠.firstReference v p.1) E =
          (fun w => 𝔠.transition v w * 𝔠.callTreeLaw w E) p.1 := by
    intro p
    rw [vertexLaw_rows_ordinary h]
    simp [firstReference, h, callTreeLawOption]
  simp_rw [h1, Measure.smul_apply, smul_eq_mul]
  exact tsum_subtype_eq_of_support_subset (s := {w | 𝔠.IsVertexStep v w})
    (f := fun w => 𝔠.transition v w * 𝔠.callTreeLaw w E)
    fun w hw => Or.inl ⟨h, left_ne_zero_of_mul hw⟩

/-- At an ordinary vertex `v` the second subtree of the tree of calls from `v` is almost surely
empty. -/
theorem callTreeLaw_ordinary_noReturn {v : V} (h : 𝔠.kind v = .ordinary) :
    ∀ᵐ t ∂𝔠.callTreeLaw v, subtree true t = VertexTree.empty := by
  have h1 := callTreeLaw_subtrees (𝔠 := 𝔠) v MeasurableSet.univ
    (measurableSet_singleton (VertexTree.empty : VertexTree V)).compl
  simp only [Set.preimage_univ, Set.univ_inter, secondReference, h, callTreeLawOption,
    Measure.dirac_apply' _ (measurableSet_singleton (VertexTree.empty : VertexTree V)).compl] at h1
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false, not_false_eq_true,
    Set.indicator_of_notMem, mul_zero, tsum_zero] at h1
  rw [ae_iff]; exact h1

/-! ### The tree of the vertex law carries the run -/

variable (𝔠) in
open scoped Classical in
/-- Integration over the pending return subtrees of the stack `σ`, the current vertex lying in the
routine `ρ`: independent trees of calls from the return vertices of the chosen outlets, whatever the
tree being read is, and the empty tree where the routine has no outlet. -/
def vertexPendingIntegral : List V → Rt → (TreeSeq V → ℝ≥0∞) → ℝ≥0∞
  | [], _, f => f treeNil
  | c :: σ, ρ, f =>
    if h : (𝔠.outlets ρ).Nonempty then
      ∫⁻ t, vertexPendingIntegral σ (𝔠.routine (𝔠.returnVertex c h.some))
          (fun r => f (treeCons t r))
        ∂𝔠.callTreeLaw (𝔠.returnVertex c h.some)
    else vertexPendingIntegral σ (𝔠.routine c) (fun r => f (treeCons VertexTree.empty r))

theorem vertexPendingIntegral_const (a : ℝ≥0∞) (σ : List V) : ∀ ρ,
    𝔠.vertexPendingIntegral σ ρ (fun _ => a) = a := by
  induction σ with
  | nil => intro ρ; rfl
  | cons c σ ih => intro ρ; simp only [vertexPendingIntegral, ih]; split_ifs <;> simp

theorem measurable_vertexPendingIntegral (σ : List V) :
    ∀ {β : Type u} [MeasurableSpace β] {F : β → TreeSeq V → ℝ≥0∞}
      (_ : Measurable fun x : β × TreeSeq V => F x.1 x.2) (ρ : Rt),
      Measurable fun b => 𝔠.vertexPendingIntegral σ ρ (F b) := by
  induction σ with
  | nil => exact fun hF ρ => hF.comp (measurable_id.prodMk measurable_const)
  | cons c σ ih =>
    intro β _ F hF ρ
    simp only [vertexPendingIntegral]
    split_ifs with h
    · refine Measurable.lintegral_prod_right' (f := fun y : β × VertexTree V =>
        𝔠.vertexPendingIntegral σ (𝔠.routine (𝔠.returnVertex c h.some))
            (fun r => F y.1 (treeCons y.2 r))) ?_
      refine ih (β := β × VertexTree V) (F := fun y r => F y.1 (treeCons y.2 r)) ?_ _
      exact hF.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_treeCons (measurable_snd.comp measurable_fst) measurable_snd))
    · refine ih (F := fun b r => F b (treeCons VertexTree.empty r)) ?_ _
      exact hF.comp (measurable_fst.prodMk (measurable_treeCons measurable_const measurable_snd))

variable (𝔠) in
/-- Integration over the trees of the configuration `(σ, v)` under the vertex law: the tree of calls
from `v` and, independent of it, the pending return subtrees. -/
def vertexTreesIntegral (σ : List V) (v : V) (f : TreeSeq V → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t, 𝔠.vertexPendingIntegral σ (𝔠.routine v) (fun r => f (treeCons t r)) ∂𝔠.callTreeLaw v

/-- **The tree of the vertex law carries the run**, with at most one outlet in every routine: one
step of the depth-first reading moves the integrals over the trees as one step of the run. -/
theorem isCarried_vertexTreesIntegral (h1 : 𝔠.AtMostOneOutlet) :
    𝔠.IsCarried 𝔠.vertexTreesIntegral := by
  constructor
  · intro σ v; simp [vertexTreesIntegral, vertexPendingIntegral_const]
  · intro σ v; simp [vertexTreesIntegral, vertexPendingIntegral_const]
  · intro σ v f f' hff
    refine lintegral_congr_ae ?_
    filter_upwards [callTreeLaw_root v] with t ht
    have : (fun r => f (treeCons t r)) = fun r => f' (treeCons t r) := funext fun r => hff _ ht
    rw [this]
  · intro σ v g hg
    rcases h : 𝔠.kind v with _ | _ | _
    · cases σ with
      | nil =>
        rw [lintegral_stepKernel_stackKernel_outlet_nil h]
        simp [vertexTreesIntegral, vertexPendingIntegral, depthFirstStepAt, h, configurationValue]
      | cons c σ =>
        rw [lintegral_stepKernel_stackKernel_outlet_cons h]
        have hne : (𝔠.outlets (𝔠.routine v)).Nonempty := ⟨v, h, rfl⟩
        have hv : hne.some = v := h1 _ hne.some_mem ⟨h, rfl⟩
        simp only [vertexTreesIntegral, configurationValue, depthFirstStepAt, h, treeTail_treeCons,
            vertexPendingIntegral, dif_pos hne, hv,
          lintegral_const, measure_univ, mul_one]
    · rw [lintegral_stepKernel_stackKernel_ordinary h]
      simp only [vertexTreesIntegral, configurationValue, depthFirstStepAt, h, treeTail_treeCons,
          treeCons_zero]
      have hm : Measurable fun l => 𝔠.vertexPendingIntegral σ (𝔠.routine v) fun r => g
          (some (σ, treeCons l r)) :=
        measurable_vertexPendingIntegral σ (F := fun l r => g (some (σ, treeCons l r)))
          ((hg σ).comp (measurable_treeCons measurable_fst measurable_snd)) _
      rw [← lintegral_map hm (measurable_subtree false), map_subtree_callTreeLaw_ordinary h,
        lintegral_sum_measure]
      refine tsum_congr fun w => ?_
      rw [lintegral_smul_measure, smul_eq_mul]
      by_cases hw : 𝔠.transition v w = 0
      · simp [hw]
      · rw [𝔠.transition_routine v h w hw]
    · rw [lintegral_stepKernel_stackKernel_call h]
      simp only [vertexTreesIntegral, configurationValue, depthFirstStepAt, h, treeTail_treeCons,
          treeCons_zero]
      have hF : Measurable fun x : VertexTree V × VertexTree V =>
          𝔠.vertexPendingIntegral σ (𝔠.routine v) fun ρ => g
              (some (v :: σ, treeCons x.1 (treeCons x.2 ρ))) := by
        refine measurable_vertexPendingIntegral σ (β := VertexTree V × VertexTree V)
          (F := fun x ρ => g (some (v :: σ, treeCons x.1 (treeCons x.2 ρ)))) ?_ _
        exact (hg (v :: σ)).comp (measurable_treeCons (measurable_fst.comp measurable_fst)
          (measurable_treeCons (measurable_snd.comp measurable_fst) measurable_snd))
      have hj := lintegral_map (μ := 𝔠.callTreeLaw v) hF
        ((measurable_subtree false).prodMk (measurable_subtree true))
      rw [map_subtrees_callTreeLaw_of_not_ordinary (by rw [h]; simp),
        lintegral_prod _ hF.aemeasurable] at hj
      rw [← hj]
      have hf : 𝔠.firstReference v v = some (𝔠.inlet v) := by simp [firstReference, h]
      rw [hf]
      refine lintegral_congr fun l => ?_
      simp only [vertexPendingIntegral, secondReference, h, returnReference]
      split_ifs with hne
      · have hr : 𝔠.routine (𝔠.returnVertex v hne.some) = 𝔠.routine v :=
          routine_returnVertex h hne.some_mem
        rw [hr]; rfl
      · have hm2 : Measurable fun y => 𝔠.vertexPendingIntegral σ (𝔠.routine v)
            fun ρ => g (some (v :: σ, treeCons l (treeCons y ρ))) :=
          hF.comp (measurable_const.prodMk measurable_id)
        simp only [callTreeLawOption]
        exact lintegral_dirac' _ hm2

/-- **The run is the depth-first reading of the tree of the vertex law**, with at most one outlet in
every routine: the law of the run on stack configurations from `v` is the image of the draws of the
vertex law under the depth-first reading of the tree of calls. -/
theorem map_depthFirstRun_callTree (h1 : 𝔠.AtMostOneOutlet) (v : V) :
    𝔠.vertexLaw.productionArrayLaw.map (fun ω => 𝔠.depthFirstRun (𝔠.callTree ω v)) =
      𝔠.stackRun v := by
  have hm := measurable_callTree (𝔠 := 𝔠) v
  refine map_depthFirstRun_of_isCarried (isCarried_vertexTreesIntegral h1) _ hm v fun f hf => ?_
  have hf' : Measurable fun t : VertexTree V => f (treeCons t treeNil) :=
    hf.comp (measurable_treeCons measurable_id measurable_const)
  exact lintegral_map hf' hm

/-! ### The reading returns exactly when the tree of calls is finite, at every array of draws -/

/-- **A finite tree of calls is complete**, at every array of draws, and it ends at an outlet of the
routine of its root. -/
theorem exists_readsTo_of_callTree_eq (σ : FiniteVertexTree V) :
    ∀ (ω : Sample 𝔠.vertexSkeleton.Production) (v : V), 𝔠.callTree ω v = σ.toVertexTree →
      ∃ x ∈ 𝔠.outlets (𝔠.routine v), 𝔠.ReadsTo σ x := by
  induction σ with
  | empty =>
    intro ω v h
    have := congrFun h []
    simp [VertexTree.empty, callTree, callTreeAt] at this
  | node w l r ihl ihr =>
    intro ω v h
    rw [callTree_eq_mk, FiniteVertexTree.toVertexTree_node, VertexTree.mk_inj] at h
    obtain ⟨h0, hl, hr⟩ := h
    obtain rfl : v = w := by simpa using h0
    have hstep := (ω [] v).2
    rcases hk : 𝔠.kind v with _ | _ | _
    · have h1 : l = .empty := FiniteVertexTree.toVertexTree_injective
        (by rw [← hl]; simp [callChild, callRef, firstReference, hk])
      have h2 : r = .empty := FiniteVertexTree.toVertexTree_injective
        (by rw [← hr]; simp [callChild, callRef, secondReference, hk])
      subst h1 h2
      exact ⟨v, ⟨hk, rfl⟩, .outlet hk⟩
    · have h2 : r = .empty := FiniteVertexTree.toVertexTree_injective
        (by rw [← hr]; simp [callChild, callRef, secondReference, hk])
      subst h2
      have hs : 𝔠.callRef v (ω [] v).1 false = some ((ω [] v).1, 0) := by
        simp [callRef, firstReference, hk]
      rw [callChild, hs] at hl
      obtain ⟨x, hx, hc⟩ := ihl _ _ hl
      refine ⟨x, ?_, .ordinary hk hc⟩
      rcases hstep with h | h
      · rwa [𝔠.transition_routine v hk _ h.2] at hx
      · exact absurd hk h.1
    · have hs : 𝔠.callRef v (ω [] v).1 false = some (𝔠.inlet v, 0) := by
        simp [callRef, firstReference, hk]
      rw [callChild, hs] at hl
      obtain ⟨y, hy, hcl⟩ := ihl _ _ hl
      have hne : (𝔠.outlets (𝔠.routine (𝔠.inlet v))).Nonempty := ⟨y, hy⟩
      obtain ⟨i, hs2⟩ : ∃ i, 𝔠.callRef v (ω [] v).1 true = some (𝔠.returnVertex v hne.some, i) :=
        ⟨_, by simp [callRef, secondReference, hk, returnReference, hne]; rfl⟩
      rw [callChild, hs2] at hr
      obtain ⟨x, hx, hcr⟩ := ihr _ _ hr
      rw [routine_returnVertex hk hne.some_mem] at hx
      exact ⟨x, hx, .call hk hcl hcr⟩

/-- The reading of an infinite tree of calls, on any stack: at every time it is at a state whose
stack is at least as long and whose tree is not empty, and where the stack has the length it had at
the start the vertex read is not an outlet. -/
theorem exists_state_of_callTree_notMem_range (n : ℕ) : ∀ (s : List V) (ρ : TreeSeq V)
    (ω : Sample 𝔠.vertexSkeleton.Production) (v : V),
    𝔠.callTree ω v ∉ Set.range FiniteVertexTree.toVertexTree →
    ∃ s' τ' w,
      𝔠.depthFirstStepOption^[n] (some (s, treeCons (𝔠.callTree ω v) ρ)) = some (s', τ') ∧
      s.length ≤ s'.length ∧ τ' 0 [] = some w ∧ (s'.length = s.length → 𝔠.kind w ≠ .outlet) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s ρ ω v hinf
  have hmk := callTree_eq_mk (𝔠 := 𝔠) ω v
  have hnil : VertexTree.empty ∈
      Set.range (FiniteVertexTree.toVertexTree : FiniteVertexTree V → _) := ⟨.empty, rfl⟩
  have hvo : 𝔠.kind v ≠ .outlet := by
    intro hk
    refine hinf ?_
    rw [hmk, VertexTree.mk_mem_range_iff]
    constructor <;> simp [callChild, callRef, firstReference, secondReference, hk, hnil]
  cases n with
  | zero => exact ⟨s, _, v, rfl, le_rfl, rfl, fun _ => hvo⟩
  | succ n =>
  rw [Function.iterate_succ_apply]
  rcases hk : 𝔠.kind v with _ | _ | _
  · exact absurd hk hvo
  · -- an ordinary vertex: the reading goes on to the first subtree, which is infinite
    have hs : 𝔠.callRef v (ω [] v).1 false = some ((ω [] v).1, 0) := by
      simp [callRef, firstReference, hk]
    have hr : 𝔠.callChild ω v true = VertexTree.empty := by
      simp [callChild, callRef, secondReference, hk]
    have hl : 𝔠.callChild ω v false = 𝔠.callTree (shift [((ω [] v).1, 0)] ω) (ω [] v).1 := by
      rw [callChild, hs]
    rw [hmk, VertexTree.mk_mem_range_iff, hr] at hinf
    rw [hmk, depthFirstStepOption_ordinary hk, hl]
    exact ih n (by omega) s ρ _ _ fun h => hinf ⟨hl ▸ h, hnil⟩
  · have hs : 𝔠.callRef v (ω [] v).1 false = some (𝔠.inlet v, 0) := by
      simp [callRef, firstReference, hk]
    have hl : 𝔠.callChild ω v false = 𝔠.callTree (shift [(𝔠.inlet v, 0)] ω) (𝔠.inlet v) := by
      rw [callChild, hs]
    rw [hmk, VertexTree.mk_mem_range_iff] at hinf
    rw [hmk, depthFirstStepOption_call hk]
    by_cases hlf : 𝔠.callChild ω v false ∈ Set.range FiniteVertexTree.toVertexTree
    · -- the inlet subtree is finite: the reading comes home from it to the return subtree
      have hrinf : 𝔠.callChild ω v true ∉ Set.range FiniteVertexTree.toVertexTree :=
        fun h => hinf ⟨hlf, h⟩
      obtain ⟨σ, hσ⟩ := hlf
      obtain ⟨y, -, hy⟩ := exists_readsTo_of_callTree_eq σ _ _ (hl ▸ hσ.symm)
      obtain ⟨m, -, hm, hb⟩ := hy.reaches (v :: s) (treeCons (𝔠.callChild ω v true) ρ)
      rw [← hσ]
      by_cases hnm : n ≤ m
      · obtain ⟨s', τ', w, h, hlen, hw⟩ := hb n hnm
        simp only [List.length_cons] at hlen
        exact ⟨s', τ', w, h, by omega, hw, fun h => by omega⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 hnm)
        rw [show m + k + 1 = k + 1 + m by omega, Function.iterate_add_apply, hm,
          Function.iterate_succ_apply, FiniteVertexTree.toVertexTree_node,
          depthFirstStepOption_outlet_cons hy.kind_eq]
        rcases hs2 : 𝔠.callRef v (ω [] v).1 true with _ | t
        · exact absurd (by simp [callChild, hs2, hnil]) hrinf
        · have hr : 𝔠.callChild ω v true = 𝔠.callTree (shift [t] ω) t.1 := by rw [callChild, hs2]
          rw [hr]
          exact ih k (by omega) s ρ _ _ (hr ▸ hrinf)
    · -- the inlet subtree is infinite: the reading never leaves it
      obtain ⟨s', τ', w, h, hlen, hw, -⟩ := ih n (by omega) (v :: s)
        (treeCons (𝔠.callChild ω v true) ρ) _ _ (hl ▸ hlf)
      simp only [List.length_cons] at hlen
      exact ⟨s', τ', w, by rw [hl]; exact h, by omega, hw, fun h => by omega⟩

/-- **The reading returns exactly when the tree of calls is finite**, at every array of draws and
any number of outlets in a routine. -/
theorem depthFirstRun_callTree_mem_returnPaths_iff (ω : Sample 𝔠.vertexSkeleton.Production)
    (v : V) : 𝔠.depthFirstRun (𝔠.callTree ω v) ∈ 𝔠.returnPaths ↔
      𝔠.callTree ω v ∈ Set.range FiniteVertexTree.toVertexTree := by
  constructor
  · intro h
    by_contra hinf
    obtain ⟨x, hx, n, hn⟩ := h
    obtain ⟨s', τ', w, h, -, hw, hk⟩ :=
      exists_state_of_callTree_notMem_range n [] treeNil ω v hinf
    rw [depthFirstRun, h] at hn
    simp only [configuration, Option.bind_some, hw, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact hk rfl hx
  · rintro ⟨σ, hσ⟩
    obtain ⟨x, -, hx⟩ := exists_readsTo_of_callTree_eq σ ω v hσ.symm
    exact ⟨x, hx.kind_eq, hσ ▸ hx.depthFirstRun_mem_returnPathsBy⟩

/-- **The reading has as many configurations as the tree of calls has nodes**, at every array of
draws and any number of outlets in a routine: if the tree of calls from `v` is finite with `N` nodes
its depth-first reading is at a configuration at the times `0, …, N - 1` and stopped from then on,
and if that tree is not finite the reading never stops. -/
theorem depthFirstRun_callTree_ne_none_iff (ω : Sample 𝔠.vertexSkeleton.Production) (v : V) :
    (∀ σ : FiniteVertexTree V, 𝔠.callTree ω v = σ.toVertexTree →
      ∀ n, 𝔠.depthFirstRun (𝔠.callTree ω v) n ≠ none ↔ n < σ.nodeCount) ∧
    (𝔠.callTree ω v ∉ Set.range FiniteVertexTree.toVertexTree →
      ∀ n, 𝔠.depthFirstRun (𝔠.callTree ω v) n ≠ none) := by
  constructor
  · intro σ hσ n
    obtain ⟨x, -, hx⟩ := exists_readsTo_of_callTree_eq σ ω v hσ
    rw [hσ]
    exact hx.depthFirstRun_ne_none_iff n
  · intro hinf n
    obtain ⟨s', τ', w, h, -, hw, -⟩ :=
      exists_state_of_callTree_notMem_range n [] treeNil ω v hinf
    rw [depthFirstRun, h]; simp [configuration, hw]

end RecursiveMarkovChain

end PricedGrammars
