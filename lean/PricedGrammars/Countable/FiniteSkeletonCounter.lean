/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.SkeletonRuleIso
public import PricedGrammars.Countable.UntruncatedCounter
public import PricedGrammars.StructureChange.CounterAutomata
public import PricedGrammars.Sweep.Ramp.CounterSkeleton
import PricedGrammars.Countable.FiniteSkeletonMasses
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# The finite counter skeleton as the countable constrained grammar of the capped node counter

Let `G` be a finite skeleton, `s` a productive start and `J ≥ 1`. The finite library
builds the counter skeleton (`Skeleton.counterSkeleton`): the replicating duplication of `G` by the
class indices `Fin J` of the node counter saturating at `J` (`Skeleton.nodeCounter`; the index `k`
stands for the size class `k + 1`) with a fresh start per class, restricted along its
transitions to the copies the fresh start reaches by productions whose copies derive within them;
and the law of a class factor `f` on it (`Skeleton.counterLaw`). The countable library builds
the rooted labelled copy of the countable skeleton of `G` by the node counts `ℕ`, the transition of
the node count capped at `J` (`CountableSkeleton.LabeledCopy.cappedSizeStep`, the state
`min(|τ|, J)`), its masked table with a start weight, the live part of its productive table
(`LabeledCopy.constrainedGrammar`) and the law on it (`LabeledCopy.constrainedLaw`). This module
proves that the two are the same: the label `k ↦ k + 1` carries the copies, the class arithmetic
`min(Σ(c + 1), J − 1) + 1 = min(1 + Σ(c + 1), J)` carries the transitions, and the law of the
class factor is the countable constrained law with the start weight `f`.

## Main definitions

* `Skeleton.counterLabel` — the copy `⟨R, k⟩` of the finite counter as the copy `⟨R, k + 1⟩`.
* `Skeleton.counterProduction` — a kept production of the finite counter on the countable copy.
* `Skeleton.counterRuleEquiv` — the rules of the counter skeleton against the live copies.
* `Skeleton.counterSkeletonIso` — the isomorphism of the counter skeleton (read as a countable
  skeleton) with the countable constrained grammar.

## Main results

* `Skeleton.extinctionVector_cappedSizeStep_ne_zero_iff` — at a row function with no zero entry,
  the countable tree total at `⟨S, b⟩` is nonzero exactly when `b = k + 1` with `⟨S, k⟩` deriving
  within the transitions of the finite node counter.
* `Skeleton.mult_counterProduction`, `Skeleton.productiveTable_counterProduction_ne_zero`,
  `Skeleton.exists_counterProduction_eq` — the kept productions of the finite counter are, with
  their references, the productions of nonzero productive masked table at the labels, at a row
  function with no zero entry and a start weight nonzero at every attained class.
* `Skeleton.isLive_counterLabel_of_mem_reachSet`, `Skeleton.exists_mem_reachSet_of_isLive` — the
  reach of the finite counter from its fresh start is the live part, through the labels, at such a
  row function and start weight.
* `Skeleton.counterSkeletonIso` — the counter skeleton is the countable constrained grammar of the
  capped node count, at a productive start, every row function with no zero entry and every start
  weight nonzero at the capped size `min(|τ|, J)` of every derivation `τ` from the start.
* `Skeleton.ofReal_evalProb_nodeCounter` — at a proper subcritical law the evaluation probability
  of the class index `k` is the countable evaluation probability of the class `k + 1`.
* `Skeleton.counterLaw_toCountableSkeleton` — at a proper subcritical law with no zero entry and a
  factor positive at the capped size of every derivation from the start, the law of the class
  factor is the countable constrained law with the start weight `f`, through `counterSkeletonIso`.

## Modeling decisions

* **The label offset and the cap.** The finite counter's state is the index `k : Fin J` of the size
  class `k + 1`, its transition `min(Σ_x (c_x + 1), J − 1)`; the countable state is the capped node
  count `min(|τ|, J)` in `ℕ`, its transition `min(1 + Σ_z c_z, J)`. They correspond under
  `k ↦ k + 1` (`cappedSizeStep_counterProduction`): the same cap, the label shifted by one. The
  countable copy has copies `⟨R, 0⟩` and `⟨R, b⟩`, `b > J`, which no derivation reaches; they have
  tree total `0` and are not live.
* **Deletion against weight zero.** The finite counter deletes the productions with a
  non-productive child; the countable copy keeps them with weight `0` in the productive table and
  its live part drops them. The structural isomorphism is therefore stated at a row function with
  no zero entry and a start weight nonzero at every attained class, the capped size of a derivation
  from the start (a production of weight `0` is not live; a class no derivation attains is cut on
  both sides, so the start weight is free there).
* **Where both sides speak.** The structure holds at every row function in `[0, ∞]` with no zero
  entry and every start weight nonzero at the attained classes; the law bridge reads the finite
  evaluation probabilities (a Kleene supremum) through the derivation measure, so it is stated at a
  proper subcritical law, with no zero entry, and a factor positive at the attained classes (the
  countable start weight is `ofReal ∘ f`).

## Scope

The bridges are stated on finite skeletons, at a productive start (which supplies the
proof that the constraint is not refused, under which the counter skeleton is formed); laws with
zero entries, factors vanishing at an
attained class (the finite counter keeps such a start production with probability `0`, the
countable live part deletes it), and laws that are not subcritical stay on the finite road. The
chart theorems of the two sides (`counterLaw_existsUnique_chart_eq` and
`LabeledCopy.existsUnique_chart_eq_constrainedLaw_sizeStep`, the latter for the uncapped counter)
are not joined here, nor is the untruncated size family of the countable side.
Both proofs of every fact about the two counters stand; this module joins the objects.

## Tags

counter skeleton, node counter, size class, capped node count, labelled copy, masked table, live
part, constrained law, finite skeleton, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

open CountableSkeleton CountableSkeleton.LabeledCopy ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

open Classical in
/-- **The capped node counter's tree total at a copy is nonzero exactly at the attainable
classes**: under a row function with no zero entry, the tree total of the masked table of the
node count capped at `J` at the copy `⟨S, b⟩` is nonzero exactly when `b = k + 1` for an index
`k` at which the copy `⟨S, k⟩` of the product skeleton of the node counter with the fresh start
derives within the transitions. -/
theorem extinctionVector_cappedSizeStep_ne_zero_iff (s : V) (J : ℕ) [NeZero J]
    {P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞} (hP : ∀ R p, P R p ≠ 0)
    (π : ℕ → ℝ≥0∞) (S : V) (b : ℕ) :
    (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).extinctionVector
        (maskedTable (G.toCountableSkeleton) (fun _ => ℕ) P (cappedSizeStep _ J) s π)
        (some ⟨S, b⟩) ≠ 0 ↔
      ∃ k : Fin J, b = k + 1 ∧ (TreeAutomaton.productStart G (Fin J) s).IsMaskProductive
        ((G.nodeCounter J).constraintKept s) (some ⟨S, k⟩) := by
  rw [extinctionVector_maskedTable_some, evalProb, Ne, ENNReal.tsum_eq_zero]
  simp_rw [evalState_cappedSizeStep]
  push Not
  have hJ := NeZero.pos J
  constructor
  · rintro ⟨τ', hτ'⟩
    have hb : min τ'.nodeCount J = b := by
      by_contra h
      exact hτ' (if_neg h)
    obtain ⟨τ, rfl⟩ := (G.toCountableDerivation S).surjective τ'
    rw [toCountableDerivation_apply, nodeCount_toCountable] at hb
    have h1 := Derivation.one_le_nodeCount (τ.toCountable)
    rw [nodeCount_toCountable] at h1
    refine ⟨⟨b - 1, by omega⟩, by simp only; omega, ?_⟩
    refine ((G.nodeCounter J).isMaskProductive_productStart_some_iff_exists s S _).mpr ⟨τ, ?_⟩
    rw [nodeCounter_evalState_eq_some_iff J]
    simp only
    omega
  · rintro ⟨k, rfl, hgen⟩
    obtain ⟨τ, hτ⟩ :=
      ((G.nodeCounter J).isMaskProductive_productStart_some_iff_exists s S k).mp hgen
    have h1 := (nodeCounter_evalState_eq_some_iff J τ k).mp hτ
    refine ⟨τ.toCountable, ?_⟩
    rw [nodeCount_toCountable, h1, if_pos rfl]
    exact derivMass_ne_zero hP _

/-- **The class label of the counter**: the copy `⟨R, k⟩` of the finite counter (index `k`, class
`k + 1`) is the copy `⟨R, k + 1⟩` of the countable copy by the node count; the fresh start is the
root. -/
def counterLabel (J : ℕ) : Option (Σ _ : V, Fin J) → Option (Σ _ : V, ℕ)
  | none => none
  | some x => some ⟨x.1, (x.2 : ℕ) + 1⟩

omit [Fintype V] [DecidableEq V] in
theorem counterLabel_injective (J : ℕ) : Function.Injective (counterLabel (V := V) J) := by
  rintro (_ | ⟨R, k⟩) (_ | ⟨R', k'⟩) h
  · rfl
  · exact absurd h (by simp [counterLabel])
  · exact absurd h (by simp [counterLabel])
  · simp only [counterLabel, Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq,
      Nat.add_right_cancel_iff] at h
    obtain ⟨rfl, h⟩ := h
    rw [Fin.val_inj] at h
    rw [h]

/-- The kept productions of a copy of the finite counter: the productions of the product skeleton
with the fresh start kept by the transitions whose referenced copies derive within them. -/
private abbrev KeptProduction (G : Skeleton V) (s : V) (J : ℕ) [NeZero J]
    (x : Option (Σ _ : V, Fin J)) : Type :=
  {p : (TreeAutomaton.productStart G (Fin J) s).Production x //
    p ∈ (TreeAutomaton.productStart G (Fin J) s).keptProductiveMask
      ((G.nodeCounter J).constraintKept s) x}

variable (s : V) (J : ℕ) [NeZero J]

/-- **The productions of the finite counter on the countable copy**: a fresh production of the
class index `k` is the root production of the class `k + 1`; a kept production `⟨p, c⟩` of a copy
is `⟨p, c + 1⟩`, its class indices read as classes on the references of the countable skeleton. -/
private def counterProductionMask : ∀ x,
    KeptProduction G s J x →
      (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).Production (counterLabel J x)
  | none, e => ULift.up (Fin.val e.1 + 1)
  | some x, e => (⟨e.1.1, fun z => ((e.1.2 ⟨z.1.1, z.2⟩ : Fin J) : ℕ) + 1⟩ :
      ReplicatedProduction (G.toCountableSkeleton) (fun _ => ℕ) x.1)

open Classical in
/-- **The reference multisets agree**: the reference multiset of the image of a kept production of
the finite counter, at the label of a copy, is the multiplicity of the finite production at that
copy. -/
private theorem mult_counterProductionMask (x : Option (Σ _ : V, Fin J))
    (e : KeptProduction G s J x)
    (x' : Option (Σ _ : V, Fin J)) :
    (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).mult (counterLabel J x)
        (counterProductionMask s J x e) (counterLabel J x') =
      (TreeAutomaton.productStart G (Fin J) s).mult x e.1 x' := by
  cases x with
  | none =>
    change (Finsupp.single (some ⟨s, Fin.val e.1 + 1⟩) 1 :
      Option (Σ _ : V, ℕ) →₀ ℕ) (counterLabel J x') = if x' = some ⟨s, e.1⟩ then 1 else 0
    rw [Finsupp.single_apply]
    refine if_congr ⟨fun h => counterLabel_injective J (h.symm.trans rfl), fun h => ?_⟩ rfl rfl
    subst h
    rfl
  | some x =>
    obtain ⟨R, j⟩ := x
    cases x' with
    | none =>
      change copyMult (G.toCountableSkeleton) (fun _ => ℕ)
        (⟨e.1.1, fun z => ((e.1.2 ⟨z.1.1, z.2⟩ : Fin J) : ℕ) + 1⟩ :
        ReplicatedProduction (G.toCountableSkeleton) (fun _ => ℕ) R) none = 0
      rw [copyMult_apply]
      exact Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun z _ => Option.some_ne_none _)
    | some x' =>
      obtain ⟨S, k'⟩ := x'
      change copyMult (G.toCountableSkeleton) (fun _ => ℕ)
        (⟨e.1.1, fun z => ((e.1.2 ⟨z.1.1, z.2⟩ : Fin J) : ℕ) + 1⟩ :
        ReplicatedProduction (G.toCountableSkeleton) (fun _ => ℕ) R) (some ⟨S, (k' : ℕ) + 1⟩) =
        (Finset.univ.filter fun i : Fin (G.mult R e.1.1 S) => e.1.2 ⟨S, i⟩ = k').card
      rw [copyMult_apply, ← card_labelFiber G (fun _ => Fin J) e.1.1 e.1.2 S k',
        ← Fintype.card_subtype]
      refine Fintype.card_congr ((G.toCountableRefEquiv _).symm.subtypeEquiv fun z => ?_)
      change some (⟨z.1.1, ((e.1.2 ⟨z.1.1, z.2⟩ : Fin J) : ℕ) + 1⟩ : Σ _ : V, ℕ) =
          some ⟨S, (k' : ℕ) + 1⟩ ↔
        (⟨z.1.1, e.1.2 ⟨z.1.1, z.2⟩⟩ : Σ _ : V, Fin J) = ⟨S, k'⟩
      simp only [Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq, Nat.add_right_cancel_iff,
        Fin.val_inj]

/-- **A reference of the image of a kept production is a label**: every copy the image of a kept
production of the finite counter references is the label of a copy of the finite counter. -/
private theorem exists_counterLabel_of_mult_ne_zero_mask (x : Option (Σ _ : V, Fin J))
    (e : KeptProduction G s J x)
    (y : Option (Σ _ : V, ℕ))
    (hy : (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).mult (counterLabel J x)
      (counterProductionMask s J x e) y ≠ 0) :
    ∃ x', y = counterLabel J x' := by
  cases x with
  | none =>
    refine ⟨some ⟨s, e.1⟩, ?_⟩
    change (Finsupp.single (some ⟨s, Fin.val e.1 + 1⟩) 1 :
      Option (Σ _ : V, ℕ) →₀ ℕ) y ≠ 0 at hy
    rw [Finsupp.single_apply] at hy
    by_contra h
    exact hy (if_neg fun h' => h h'.symm)
  | some x =>
    obtain ⟨R, j⟩ := x
    change copyMult (G.toCountableSkeleton) (fun _ => ℕ)
        (⟨e.1.1, fun z => ((e.1.2 ⟨z.1.1, z.2⟩ : Fin J) : ℕ) + 1⟩ :
          ReplicatedProduction (G.toCountableSkeleton) (fun _ => ℕ) R) y ≠ 0 at hy
    rw [copyMult_apply, Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty] at hy
    obtain ⟨z, hz⟩ := hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact ⟨some ⟨z.1.1, e.1.2 ⟨z.1.1, z.2⟩⟩, hz.symm⟩

/-- **The images of kept productions are distinct.** -/
private theorem counterProductionMask_injective (x : Option (Σ _ : V, Fin J)) :
    Function.Injective (counterProductionMask (G := G) s J x) := by
  cases x with
  | none =>
    intro e₁ e₂ h
    have h' : Fin.val e₁.1 + 1 = Fin.val e₂.1 + 1 := congrArg ULift.down h
    exact Subtype.ext (Fin.ext (Nat.add_right_cancel h'))
  | some x =>
    intro e₁ e₂ h
    obtain ⟨hp, hc⟩ := Sigma.mk.inj_iff.mp h
    refine Subtype.ext (Sigma.ext hp ?_)
    obtain ⟨⟨p₁, c₁⟩, _⟩ := e₁
    obtain ⟨⟨p₂, c₂⟩, _⟩ := e₂
    change p₁ = p₂ at hp
    subst hp
    exact heq_of_eq (funext fun o => Fin.ext
      (Nat.add_right_cancel (congrFun (eq_of_heq hc) (G.toCountableRefEquiv p₁ o))))

/-- A production of the finite constrained grammar references no fresh start. -/
theorem nodeCounter_productStart_mult_none (x : Option (Σ _ : V, Fin J))
    (e : (TreeAutomaton.productStart G (Fin J) s).Production x) :
    (TreeAutomaton.productStart G (Fin J) s).mult x e none = 0 := by
  cases x with
  | none =>
    change (if (none : Option (Σ _ : V, Fin J)) = some ⟨s, e⟩ then 1 else 0) = 0
    exact if_neg (Option.some_ne_none _).symm
  | some x => rfl

/-- **The capped node count of the image of a kept production is its class**: the image of a kept
production of the copy `⟨R, k⟩` of the finite counter is counted in the class `k + 1`. -/
private theorem cappedSizeStep_counterProductionMask (R : V) (k : Fin J)
    (e : KeptProduction G s J (some ⟨R, k⟩)) :
    cappedSizeStep (G.toCountableSkeleton) J R e.1.1
      (fun z : (Σ S : ((G.toCountableSkeleton).mult R e.1.1).support,
        Fin ((G.toCountableSkeleton).mult R e.1.1 S)) =>
          ((e.1.2 ⟨z.1.1, z.2⟩ : Fin J) : ℕ) + 1) = (k : ℕ) + 1 := by
  have hstep : (G.nodeCounter J).step R e.1.1 e.1.2 = k :=
    ((G.nodeCounter J).mem_transitionMask R k e.1.1 e.1.2).1
      (((TreeAutomaton.productStart G (Fin J) s).mem_keptProductiveMask _).1 e.2).1
  have hval := congrArg Fin.val hstep
  rw [nodeCounter_step_val] at hval
  have hsum : ∑ z : (Σ S : ((G.toCountableSkeleton).mult R e.1.1).support,
      Fin ((G.toCountableSkeleton).mult R e.1.1 S)),
        (((e.1.2 ⟨z.1.1, z.2⟩ : Fin J) : ℕ) + 1) = ∑ o, (((e.1.2 o : Fin J) : ℕ) + 1) :=
    Fintype.sum_equiv (G.toCountableRefEquiv _).symm _ _ fun _ => rfl
  change min (1 + ∑ z : (Σ S : ((G.toCountableSkeleton).mult R e.1.1).support,
      Fin ((G.toCountableSkeleton).mult R e.1.1 S)),
        (((e.1.2 ⟨z.1.1, z.2⟩ : Fin J) : ℕ) + 1)) J = (k : ℕ) + 1
  have := NeZero.pos J
  rw [hsum]
  generalize (∑ o, (((e.1.2 o : Fin J) : ℕ) + 1)) = n at hval ⊢
  omega

variable {s J} in
/-- **A property of the capped size of every derivation from the start holds at every attained
class**: if every derivation from `s` has its capped size `min(|τ|, J)` in a set, then so has the
class `k + 1` of every index `k` whose copy `⟨s, k⟩` derives within the transitions. -/
theorem counterClass_of_isMaskProductive {p : ℕ → Prop}
    (h : ∀ τ : G.Derivation s, p (min (DerivationLaw.nodeCount τ) J)) {k : Fin J}
    (hk : (TreeAutomaton.productStart G (Fin J) s).IsMaskProductive
        ((G.nodeCounter J).constraintKept s) (some ⟨s, k⟩)) : p ((k : ℕ) + 1) := by
  obtain ⟨τ, hτ⟩ := ((G.nodeCounter J).isMaskProductive_productStart_some_iff_exists s s k).mp hk
  rw [← (nodeCounter_evalState_eq_some_iff J τ k).mp hτ]
  exact h τ

/-- A fresh production of the finite counter references the copy of the start at its class. -/
theorem productStart_mult_none_ne_zero
    (e : (TreeAutomaton.productStart G (Fin J) s).Production none) :
    (TreeAutomaton.productStart G (Fin J) s).mult none e (some ⟨s, e⟩) ≠ 0 := by
  change (if (some ⟨s, e⟩ : Option (Σ _ : V, Fin J)) = some ⟨s, e⟩ then 1 else 0) ≠ 0
  rw [if_pos rfl]
  exact one_ne_zero

variable {s J} in
/-- **The images of kept productions carry nonzero weight**: under a row function with no zero
entry and a start weight nonzero at the capped size of every derivation from the start (the
attained classes), the productive masked table of the node
count capped at `J` is nonzero at the image of every kept production of the finite counter. -/
private theorem productiveTable_counterProductionMask_ne_zero
    {P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞} (hP : ∀ R p, P R p ≠ 0)
    {π : ℕ → ℝ≥0∞} (hπ : ∀ τ : G.Derivation s, π (min (DerivationLaw.nodeCount τ) J) ≠ 0)
    (x : Option (Σ _ : V, Fin J))
    (e : KeptProduction G s J x) :
    (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).productiveTable
        (maskedTable (G.toCountableSkeleton) (fun _ => ℕ) P (cappedSizeStep _ J) s π)
        (counterLabel J x) (counterProductionMask s J x e) ≠ 0 := by
  unfold CountableSkeleton.productiveTable
  rw [if_neg]
  · cases x with
    | none =>
      exact counterClass_of_isMaskProductive (p := fun n => π n ≠ 0) hπ
        (((TreeAutomaton.productStart G (Fin J) s).mem_keptProductiveMask _).1 e.2 |>.2 _
          (productStart_mult_none_ne_zero s J e.1))
    | some x =>
      obtain ⟨R, k⟩ := x
      have hc := cappedSizeStep_counterProductionMask s J R k e
      intro h0
      exact hP R e.1.1 (h0 ▸ (if_pos hc).symm)
  · rw [Finsupp.prod, Finset.prod_eq_zero_iff]
    rintro ⟨y, hy, hy0⟩
    have hy' := Finsupp.mem_support_iff.mp hy
    obtain ⟨x', rfl⟩ := exists_counterLabel_of_mult_ne_zero_mask s J x e y hy'
    rw [mult_counterProductionMask] at hy'
    have hgen :=
      (((TreeAutomaton.productStart G (Fin J) s).mem_keptProductiveMask _).1 e.2).2 x' hy'
    cases x' with
    | none => exact hy' (nodeCounter_productStart_mult_none s J x e.1)
    | some x' =>
      exact pow_ne_zero _
        ((extinctionVector_cappedSizeStep_ne_zero_iff s J hP π x'.1 _).mpr
          ⟨x'.2, rfl, hgen⟩) hy0

variable {s J}

/-- **A root production kept by the productive table is a derivable class**: under a row
function with no zero entry, the root production of a start value `a` with nonzero productive
masked table has `a = k + 1` for an index `k` whose copy `⟨s, k⟩` derives within the
transitions. -/
theorem exists_eq_of_productiveTable_none_ne_zero
    {P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞} (hP : ∀ R p, P R p ≠ 0)
    {π : ℕ → ℝ≥0∞} (a : ℕ)
    (h : (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).productiveTable
      (maskedTable (G.toCountableSkeleton) (fun _ => ℕ) P (cappedSizeStep _ J) s π) none
      (ULift.up a) ≠ 0) :
    ∃ k : Fin J, a = k + 1 ∧ (TreeAutomaton.productStart G (Fin J) s).IsMaskProductive
        ((G.nodeCounter J).constraintKept s) (some ⟨s, k⟩) :=
  (extinctionVector_cappedSizeStep_ne_zero_iff s J hP π s a).mp
    (extinctionVector_ne_zero_of_productiveTable_ne_zero h
      (by rw [rootedCopy_mult_none, Finsupp.single_eq_same]; exact one_ne_zero))

/-- **A replicated production kept by the productive table is the image of a kept production**:
under a row function with no zero entry, a production of the copy `⟨R, k + 1⟩` with nonzero
productive masked table is the image of a kept production of the copy `⟨R, k⟩` of the finite
counter. -/
private theorem exists_counterProductionMask_some_eq
    {P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞} (hP : ∀ R p, P R p ≠ 0)
    {π : ℕ → ℝ≥0∞} (R : V) (k : Fin J)
    (e' : ReplicatedProduction (G.toCountableSkeleton) (fun _ => ℕ) R)
    (h : (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).productiveTable
      (maskedTable (G.toCountableSkeleton) (fun _ => ℕ) P (cappedSizeStep _ J) s π)
      (some ⟨R, (k : ℕ) + 1⟩) e' ≠ 0) :
    ∃ e : KeptProduction G s J (some ⟨R, k⟩),
      counterProductionMask s J (some ⟨R, k⟩) e = e' := by
  obtain ⟨p, c'⟩ := e'
  have hz : ∀ z, ∃ kz : Fin J, c' z = kz + 1 ∧
      (TreeAutomaton.productStart G (Fin J) s).IsMaskProductive
        ((G.nodeCounter J).constraintKept s) (some ⟨z.1.1, kz⟩) := fun z =>
    (extinctionVector_cappedSizeStep_ne_zero_iff s J hP π z.1.1 (c' z)).mp
      (extinctionVector_ne_zero_of_productiveTable_ne_zero h
        (Finsupp.mem_support_iff.mp (refTarget_mem_support (⟨p, c'⟩ :
          ReplicatedProduction (G.toCountableSkeleton) (fun _ => ℕ) R) z)))
  choose kz hkz hgen using hz
  have hc : min (1 + ∑ z, c' z) J = (k : ℕ) + 1 := by
    by_contra hne
    apply h
    unfold CountableSkeleton.productiveTable
    split_ifs
    · rfl
    · exact if_neg hne
  let c : ValueTuple G (fun _ => Fin J) p := fun o => kz (G.toCountableRefEquiv p o)
  have hsum : ∑ o, ((c o : ℕ) + 1) = ∑ z, c' z :=
    Fintype.sum_equiv (G.toCountableRefEquiv p) _ _ fun o => (hkz _).symm
  have hstep : (G.nodeCounter J).step R p c = k := by
    apply Fin.ext
    rw [nodeCounter_step_val, hsum]
    have := NeZero.pos J
    generalize ∑ z, c' z = n at hc ⊢
    omega
  refine ⟨⟨⟨p, c⟩, ((TreeAutomaton.productStart G (Fin J) s).mem_keptProductiveMask _).2
    ⟨((G.nodeCounter J).mem_transitionMask R k p c).2 hstep, ?_⟩⟩, ?_⟩
  · intro S' hS'
    cases S' with
    | none => exact absurd (nodeCounter_productStart_mult_none s J _ _) hS'
    | some y =>
      obtain ⟨o, ho⟩ := (replicateGraph_mult_ne_zero_iff (G := G) (Φ := fun _ => Fin J)
        ⟨R, k⟩ ⟨p, c⟩ y).mp hS'
      rw [ho]
      exact hgen (G.toCountableRefEquiv p o)
  · exact congrArg (Sigma.mk p) (funext fun z => (hkz z).symm)

/-- **A production kept by the productive table at a label is the image of a kept production**
of the finite counter; a row function with no zero entry. -/
private theorem exists_counterProductionMask_eq
    {P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞} (hP : ∀ R p, P R p ≠ 0)
    {π : ℕ → ℝ≥0∞} (x : Option (Σ _ : V, Fin J))
    (e' : (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).Production (counterLabel J x))
    (h : (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).productiveTable
      (maskedTable (G.toCountableSkeleton) (fun _ => ℕ) P (cappedSizeStep _ J) s π)
      (counterLabel J x) e' ≠ 0) :
    ∃ e, counterProductionMask s J x e = e' := by
  cases x with
  | none =>
    obtain ⟨a⟩ := e'
    obtain ⟨k, rfl, hgen⟩ := exists_eq_of_productiveTable_none_ne_zero hP a h
    refine ⟨⟨k,
      ((TreeAutomaton.productStart G (Fin J) s).mem_keptProductiveMask _).2
        ⟨Finset.mem_univ _, fun S' hS' => ?_⟩⟩, rfl⟩
    have hS : S' = some ⟨s, k⟩ := by
      by_contra hne
      exact hS' (if_neg hne)
    rw [hS]
    exact hgen
  | some x =>
    obtain ⟨R, k⟩ := x
    exact exists_counterProductionMask_some_eq hP R k e' h

variable (s J) in
/-- **The productions of the counter skeleton on the countable copy**: at a constraint that is not
refused (`hs`), a fresh production of the class index `k` is the root production of the class
`k + 1`; a production `⟨p, c⟩` of a copy is `⟨p, c + 1⟩`, its class indices read as classes on the
references of the countable skeleton. -/
def counterProduction {hs : ¬ (G.nodeCounter J).IsConstrainRefused s}
    (x : (G.nodeCounter J).ConstrainedRule s hs)
    (e : (G.counterSkeleton s J hs).Production x) :
    (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).Production (counterLabel J x.1) :=
  match x, e with
  | ⟨none, _⟩, e => ULift.up (Fin.val e.1 + 1)
  | ⟨some x, _⟩, e => (⟨e.1.1, fun z => ((e.1.2 ⟨z.1.1, z.2⟩ : Fin J) : ℕ) + 1⟩ :
      ReplicatedProduction (G.toCountableSkeleton) (fun _ => ℕ) x.1)

variable (s J) in
private theorem counterProduction_eq_mask
    {hs : ¬ (G.nodeCounter J).IsConstrainRefused s}
    (x : (G.nodeCounter J).ConstrainedRule s hs)
    (e : (G.counterSkeleton s J hs).Production x) :
    counterProduction s J x e = counterProductionMask s J x.1 e := by
  obtain ⟨_ | _, _⟩ := x <;> rfl

open Classical in
variable (s J) in
/-- **The reference multisets agree**: the reference multiset of the image of a production of the
counter skeleton, at the label of a copy, is the multiplicity of that production at the copy in
the product skeleton of the node counter with the fresh start. -/
theorem mult_counterProduction {hs : ¬ (G.nodeCounter J).IsConstrainRefused s}
    (x : (G.nodeCounter J).ConstrainedRule s hs)
    (e : (G.counterSkeleton s J hs).Production x) (x' : Option (Σ _ : V, Fin J)) :
    (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).mult (counterLabel J x.1)
        (counterProduction s J x e) (counterLabel J x') =
      (TreeAutomaton.productStart G (Fin J) s).mult x.1 e.1 x' :=
  counterProduction_eq_mask s J x e ▸ mult_counterProductionMask s J x.1 e x'

variable (s J) in
/-- **A reference of the image of a production is a label**: every copy the image of a production
of the counter skeleton references is the label of a copy of the finite counter. -/
theorem exists_counterLabel_of_mult_ne_zero
    {hs : ¬ (G.nodeCounter J).IsConstrainRefused s}
    (x : (G.nodeCounter J).ConstrainedRule s hs)
    (e : (G.counterSkeleton s J hs).Production x) (y : Option (Σ _ : V, ℕ))
    (hy : (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).mult (counterLabel J x.1)
      (counterProduction s J x e) y ≠ 0) :
    ∃ x', y = counterLabel J x' :=
  exists_counterLabel_of_mult_ne_zero_mask s J x.1 e y
    (counterProduction_eq_mask s J x e ▸ hy)

variable (s J) in
/-- **The images of the productions of the counter skeleton are distinct.** -/
theorem counterProduction_injective {hs : ¬ (G.nodeCounter J).IsConstrainRefused s}
    (x : (G.nodeCounter J).ConstrainedRule s hs) :
    Function.Injective (counterProduction s J x) :=
  fun e₁ e₂ h => counterProductionMask_injective s J x.1
    ((counterProduction_eq_mask s J x e₁).symm.trans
      (h.trans (counterProduction_eq_mask s J x e₂)))

variable (s J) in
/-- **The capped node count of the image of a production is its class**: the image of a
production of the copy `⟨R, k⟩` of the counter skeleton is counted in the class `k + 1`. -/
theorem cappedSizeStep_counterProduction
    {hs : ¬ (G.nodeCounter J).IsConstrainRefused s} (R : V) (k : Fin J)
    (hx : some ⟨R, k⟩ ∈ (TreeAutomaton.productStart G (Fin J) s).keptReachSet
      ((G.nodeCounter J).constraintKept s) none
      ((G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused hs))
    (e : (G.counterSkeleton s J hs).Production ⟨some ⟨R, k⟩, hx⟩) :
    cappedSizeStep (G.toCountableSkeleton) J R e.1.1
      (fun z : (Σ S : ((G.toCountableSkeleton).mult R e.1.1).support,
        Fin ((G.toCountableSkeleton).mult R e.1.1 S)) =>
          ((e.1.2 ⟨z.1.1, z.2⟩ : Fin J) : ℕ) + 1) = (k : ℕ) + 1 :=
  cappedSizeStep_counterProductionMask s J R k e

/-- **The images of the productions carry nonzero weight**: under a row function with no zero
entry and a start weight nonzero at the capped size of every derivation from the start (the
attained classes), the productive masked table of the node count capped at `J` is nonzero at the
image of every production of the counter skeleton. -/
theorem productiveTable_counterProduction_ne_zero
    {P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞} (hP : ∀ R p, P R p ≠ 0)
    {π : ℕ → ℝ≥0∞} (hπ : ∀ τ : G.Derivation s, π (min (DerivationLaw.nodeCount τ) J) ≠ 0)
    {hs : ¬ (G.nodeCounter J).IsConstrainRefused s}
    (x : (G.nodeCounter J).ConstrainedRule s hs)
    (e : (G.counterSkeleton s J hs).Production x) :
    (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).productiveTable
        (maskedTable (G.toCountableSkeleton) (fun _ => ℕ) P (cappedSizeStep _ J) s π)
        (counterLabel J x.1) (counterProduction s J x e) ≠ 0 :=
  counterProduction_eq_mask s J x e ▸ productiveTable_counterProductionMask_ne_zero hP hπ x.1 e

/-- **A replicated production kept by the productive table is the image of a production**: under
a row function with no zero entry, a production of the copy `⟨R, k + 1⟩` with nonzero productive
masked table is the image of a production of the copy `⟨R, k⟩` of the counter skeleton. -/
theorem exists_counterProduction_some_eq
    {P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞} (hP : ∀ R p, P R p ≠ 0)
    {π : ℕ → ℝ≥0∞} {hs : ¬ (G.nodeCounter J).IsConstrainRefused s} (R : V)
    (k : Fin J)
    (hx : some ⟨R, k⟩ ∈ (TreeAutomaton.productStart G (Fin J) s).keptReachSet
      ((G.nodeCounter J).constraintKept s) none
      ((G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused hs))
    (e' : ReplicatedProduction (G.toCountableSkeleton) (fun _ => ℕ) R)
    (h : (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).productiveTable
      (maskedTable (G.toCountableSkeleton) (fun _ => ℕ) P (cappedSizeStep _ J) s π)
      (some ⟨R, (k : ℕ) + 1⟩) e' ≠ 0) :
    ∃ e : (G.counterSkeleton s J hs).Production ⟨some ⟨R, k⟩, hx⟩,
      counterProduction s J ⟨some ⟨R, k⟩, hx⟩ e = e' :=
  (exists_counterProductionMask_some_eq hP R k e' h).imp fun _ he => he

/-- **A production kept by the productive table at a label is the image of a production** of the
counter skeleton; a row function with no zero entry. -/
theorem exists_counterProduction_eq
    {P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞} (hP : ∀ R p, P R p ≠ 0)
    {π : ℕ → ℝ≥0∞} {hs : ¬ (G.nodeCounter J).IsConstrainRefused s}
    (x : (G.nodeCounter J).ConstrainedRule s hs)
    (e' : (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).Production (counterLabel J x.1))
    (h : (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).productiveTable
      (maskedTable (G.toCountableSkeleton) (fun _ => ℕ) P (cappedSizeStep _ J) s π)
      (counterLabel J x.1) e' ≠ 0) :
    ∃ e, counterProduction s J x e = e' :=
  (exists_counterProductionMask_eq hP x.1 e' h).imp fun e he =>
    (counterProduction_eq_mask s J x e).trans he

/-- **The labels of the reach are live**: every copy of the finite counter reached from the fresh
start along kept productions has a live label in the productive masked table; a constraint that is
not refused, a row function with no zero entry and a start weight nonzero at every attained class.
-/
theorem isLive_counterLabel_of_mem_reachSet
    {P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞} (hP : ∀ R p, P R p ≠ 0)
    {π : ℕ → ℝ≥0∞} (hπ : ∀ τ : G.Derivation s, π (min (DerivationLaw.nodeCount τ) J) ≠ 0)
    {hs : ¬ (G.nodeCounter J).IsConstrainRefused s} {x : Option (Σ _ : V, Fin J)}
    (hx : x ∈ (TreeAutomaton.productStart G (Fin J) s).keptReachSet
      ((G.nodeCounter J).constraintKept s) none
      ((G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused hs)) :
    (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).IsLive
      ((rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).productiveTable
        (maskedTable (G.toCountableSkeleton) (fun _ => ℕ) P (cappedSizeStep _ J) s π))
      none (counterLabel J x) := by
  rw [mem_keptReachSet] at hx
  induction hx with
  | refl => exact isLive_self _ _
  | step _ q hq hm ih =>
    exact ih.of_mult (productiveTable_counterProductionMask_ne_zero hP hπ _ ⟨q, hq⟩)
      ((mult_counterProductionMask s J _ ⟨q, hq⟩ _).trans_ne hm)

/-- **The live copies are the labels of the reach**: every copy live from the root in the
productive masked table is the label of a copy of the finite counter reached from its fresh
start; a row function with no zero entry. -/
theorem exists_mem_reachSet_of_isLive (hs : ¬ (G.nodeCounter J).IsConstrainRefused s)
    {P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞} (hP : ∀ R p, P R p ≠ 0)
    {π : ℕ → ℝ≥0∞} {y : Option (Σ _ : V, ℕ)}
    (hy : (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).IsLive
      ((rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).productiveTable
        (maskedTable (G.toCountableSkeleton) (fun _ => ℕ) P (cappedSizeStep _ J) s π))
      none y) :
    ∃ x ∈ (TreeAutomaton.productStart G (Fin J) s).keptReachSet
      ((G.nodeCounter J).constraintKept s) none
      ((G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused hs),
      counterLabel J x = y := by
  induction hy with
  | refl => exact ⟨none, ((G.nodeCounter J).constrainedStart s hs).2, rfl⟩
  | tail _ hedge ih =>
    obtain ⟨x, hx, rfl⟩ := ih
    obtain ⟨e', hω, hb⟩ := hedge
    obtain ⟨e, rfl⟩ := exists_counterProductionMask_eq hP x e' hω
    obtain ⟨x', rfl⟩ := exists_counterLabel_of_mult_ne_zero_mask s J x e _ hb
    rw [mult_counterProductionMask] at hb
    exact ⟨x', ((TreeAutomaton.productStart G (Fin J) s).mem_keptReachSet _ _).2
      (((TreeAutomaton.productStart G (Fin J) s).mem_keptReachSet _ _).1 hx |>.step e.1 e.2 hb),
      rfl⟩

variable (J)

omit [DecidableEq V] in
/-- **The root of the capped node counter has nonzero tree total** when the start is productive,
under a row function with no zero entry and a start weight nonzero at every attained class. -/
theorem extinctionVector_cappedSizeStep_none_ne_zero (hprod : G.IsProductive s)
    {P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞} (hP : ∀ R p, P R p ≠ 0)
    {π : ℕ → ℝ≥0∞} (hπ : ∀ τ : G.Derivation s, π (min (DerivationLaw.nodeCount τ) J) ≠ 0) :
    (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).extinctionVector
      (maskedTable (G.toCountableSkeleton) (fun _ => ℕ) P (cappedSizeStep _ J) s π) none ≠
        0 := by
  classical
  have hgen := (G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused
    (nodeCounter_not_isConstrainRefused hprod J)
  obtain ⟨k, hk⟩ : ∃ k : Fin J, (TreeAutomaton.productStart G (Fin J) s).IsMaskProductive
        ((G.nodeCounter J).constraintKept s) (some ⟨s, k⟩) := by
    cases hgen with
    | step q _ h =>
      refine ⟨q, h _ ?_⟩
      change (if (some ⟨s, q⟩ : Option (Σ _ : V, Fin J)) = some ⟨s, q⟩ then 1 else 0) ≠ 0
      rw [if_pos rfl]
      exact one_ne_zero
  have hz := (extinctionVector_cappedSizeStep_ne_zero_iff s J hP π s ((k : ℕ) + 1)).mpr
    ⟨k, rfl, hk⟩
  rw [extinctionVector_maskedTable_some] at hz
  rw [extinctionVector_maskedTable_none, Ne, ENNReal.tsum_eq_zero]
  push Not
  exact ⟨(k : ℕ) + 1,
    mul_ne_zero (counterClass_of_isMaskProductive (p := fun n => π n ≠ 0) hπ hk)
      hz⟩

/-- **The rules of the counter skeleton against the live copies**: a copy of the finite counter
reached from its fresh start goes to its label, a copy of the rooted labelled copy by the node count
live in the productive masked table; at a constraint that is not refused (`hs`), under a row
function with no zero entry and a start weight nonzero at every attained class. -/
def counterRuleEquiv (hs : ¬ (G.nodeCounter J).IsConstrainRefused s)
    {P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞}
    (hP : ∀ R p, P R p ≠ 0) {π : ℕ → ℝ≥0∞}
    (hπ : ∀ τ : G.Derivation s, π (min (DerivationLaw.nodeCount τ) J) ≠ 0) :
    (G.nodeCounter J).ConstrainedRule s hs ≃
      {y // (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).IsLive
        ((rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).productiveTable
          (maskedTable (G.toCountableSkeleton) (fun _ => ℕ) P (cappedSizeStep _ J) s π))
        none y} where
  toFun x := ⟨counterLabel J x.1, isLive_counterLabel_of_mem_reachSet (hs := hs) hP hπ x.2⟩
  invFun y := ⟨(exists_mem_reachSet_of_isLive hs hP y.2).choose,
    (exists_mem_reachSet_of_isLive hs hP y.2).choose_spec.1⟩
  left_inv x := Subtype.ext (counterLabel_injective J
    (exists_mem_reachSet_of_isLive hs hP
      (isLive_counterLabel_of_mem_reachSet (hs := hs) hP hπ x.2)).choose_spec.2)
  right_inv y := Subtype.ext (exists_mem_reachSet_of_isLive hs hP y.2).choose_spec.2

/-- **The counter skeleton is the countable constrained grammar of the capped node counter**: on a
finite skeleton, at a productive start, the counter skeleton with bound `J` (the
finite constraint by the node counter saturating at `J`: the product skeleton with the fresh
start restricted along the transitions), read as a countable skeleton, is isomorphic to the
constrained grammar of the countable skeleton of `G` by the node count capped at `J`, for every
row function with no zero entry and every start weight nonzero at the capped size of every
derivation from the start. The copy `⟨R, k⟩` (index `k`, class `k + 1`) goes to the copy
`⟨R, k + 1⟩` (`counterLabel`). -/
def counterSkeletonIso (hprod : G.IsProductive s)
    {P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞} (hP : ∀ R p, P R p ≠ 0)
    {π : ℕ → ℝ≥0∞} (hπ : ∀ τ : G.Derivation s, π (min (DerivationLaw.nodeCount τ) J) ≠ 0) :
    SkeletonRuleIso
      ((G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hprod J)).toCountableSkeleton)
      (constrainedGrammar P (cappedSizeStep (G.toCountableSkeleton) J) s π
        (extinctionVector_cappedSizeStep_none_ne_zero J hprod hP hπ)) :=
  SkeletonRuleIso.ofMultEq (counterRuleEquiv J _ hP hπ)
    (fun x => Equiv.ofBijective
      (fun e => ⟨counterProduction s J x e,
        productiveTable_counterProduction_ne_zero hP hπ x e⟩)
      ⟨fun _ _ h => counterProduction_injective s J x (congrArg Subtype.val h),
        fun e' => (exists_counterProduction_eq hP x e'.1 e'.2).imp fun _ he => Subtype.ext he⟩)
    fun x e x' => mult_counterProduction s J x e x'.1

/-! ### The law of a class factor -/

variable {J}

/-- **The evaluation probabilities of the node counter are the countable ones**: at a proper
subcritical law `P` of a finite skeleton, the probability `P_𝒜(R, k)` that a
derivation from `R` has the size class of index `k` is the countable evaluation probability of the
capped node count at the class `k + 1`, under the rows of `P` on the countable skeleton. -/
theorem ofReal_evalProb_nodeCounter {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (R : V) (k : Fin J) :
    ENNReal.ofReal ((G.nodeCounter J).evalProb P R k) =
      evalProb (G.toProperLaw P hP).rows (cappedSizeStep (G.toCountableSkeleton) J) R
        ((k : ℕ) + 1) := by
  have hsub' := isSubcritical_rowsLaw hP hsub
  have h1 := extinctionVector_toProperLaw_eq_one hP hsub' R
  have hmap := derivationMeasure_map_toCountable hP hsub' h1
  have hA : G.derivationMeasure P hP R
      {τ | min (DerivationLaw.nodeCount τ) J = (k : ℕ) + 1} =
      ((G.toCountableSkeleton).derivPMF _ h1).toMeasure
        {τ' | min τ'.nodeCount J = (k : ℕ) + 1} := by
    rw [← hmap, MeasurableEquiv.map_apply]
    congr 1
    ext τ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, toCountableMeasurableEquiv_apply,
      nodeCount_toCountable]
  rw [nodeCounter_evalProb_eq J hP hsub R k, hA,
    ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _),
    PMF.toMeasure_apply _ (MeasurableSet.of_discrete), evalProb]
  refine tsum_congr fun τ' => ?_
  by_cases h : min τ'.nodeCount J = (k : ℕ) + 1
  · rw [Set.indicator_of_mem (show τ' ∈ {τ' | min τ'.nodeCount J = (k : ℕ) + 1} from h),
      if_pos (by rw [evalState_cappedSizeStep]; exact h), derivPMF_apply]
  · rw [Set.indicator_of_notMem (show τ' ∉ {τ' | min τ'.nodeCount J = (k : ℕ) + 1} from h),
      if_neg (by rw [evalState_cappedSizeStep]; exact h)]

omit [DecidableEq V] in
/-- The capped node count has evaluation probability `0` off the classes `1, …, J`. -/
theorem evalProb_cappedSizeStep_eq_zero (P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞)
    (R : V) {a : ℕ} (ha : ∀ k : Fin J, a ≠ (k : ℕ) + 1) :
    evalProb P (cappedSizeStep (G.toCountableSkeleton) J) R a = 0 := by
  have := NeZero.pos J
  refine ENNReal.tsum_eq_zero.mpr fun τ => if_neg ?_
  rw [evalState_cappedSizeStep]
  intro h
  have h' : min τ.nodeCount J = a := h
  have h1 := Derivation.one_le_nodeCount τ
  exact ha ⟨a - 1, by omega⟩ (by simp only; omega)

/-- **The start-law sum of the capped node count is a finite sum over the classes**: at a proper
subcritical law, `Σ_b π(b)·P_δ(R, b) = Σ_k π(k + 1)·P_𝒜(R, k)` over the class indices of the
finite node counter. -/
theorem tsum_mul_evalProb_cappedSizeStep {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (π : ℕ → ℝ≥0∞) (R : V) :
    ∑' b, π b * evalProb (G.toProperLaw P hP).rows (cappedSizeStep (G.toCountableSkeleton) J)
      R b = ∑ k : Fin J, π ((k : ℕ) + 1) * ENNReal.ofReal ((G.nodeCounter J).evalProb P R k) := by
  rw [tsum_eq_sum (s := Finset.univ.image fun k : Fin J => (k : ℕ) + 1), Finset.sum_image]
  · exact Finset.sum_congr rfl fun k _ => by rw [ofReal_evalProb_nodeCounter hP hsub]
  · intro k _ k' _ h
    exact Fin.ext (by simpa using h)
  · intro b hb
    rw [evalProb_cappedSizeStep_eq_zero, mul_zero]
    intro k hk
    exact hb (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk.symm⟩)

/-- **The root of the capped node counter has finite tree total** at a proper subcritical law
and a real start weight. -/
theorem extinctionVector_cappedSizeStep_none_ne_top {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (s : V) (f : ℕ → ℝ) :
    (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).extinctionVector
      (maskedTable (G.toCountableSkeleton) (fun _ => ℕ) (G.toProperLaw P hP).rows
        (cappedSizeStep _ J) s fun n => ENNReal.ofReal (f n)) none ≠ ⊤ := by
  rw [extinctionVector_maskedTable_none, tsum_mul_evalProb_cappedSizeStep hP hsub]
  exact ENNReal.sum_ne_top.mpr fun k _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

variable (J) in
/-- **The law of a class factor is the countable constrained law of the capped node counter**: on a
finite skeleton, at a productive start, a proper subcritical law `P` with no zero entry and a factor
`f` positive at the capped size of every derivation from the start, the law of the class factor on
the counter skeleton (`counterLaw`) is, through `counterSkeletonIso`, the law of the countable
constrained grammar of the node count capped at `J` with the start weight `f` (`constrainedLaw`),
read in `[0, ∞]`. -/
theorem counterLaw_toCountableSkeleton (hprod : G.IsProductive s) {P : G.ProdFun}
    (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P) (hpos : G.IsPositiveLaw P)
    {f : ℕ → ℝ} (hf : ∀ τ : G.Derivation s, 0 < f (min (DerivationLaw.nodeCount τ) J))
    (x : (G.nodeCounter J).ConstrainedRule s (nodeCounter_not_isConstrainRefused hprod J))
    (e : (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hprod J)).Production x) :
    (constrainedLaw (G.toProperLaw P hP) (cappedSizeStep (G.toCountableSkeleton) J) s
        (fun n => ENNReal.ofReal (f n))
        (extinctionVector_cappedSizeStep_none_ne_zero J hprod
          (toProperLaw_rows_ne_zero hP hpos) fun τ => (ENNReal.ofReal_pos.mpr (hf τ)).ne')
        (extinctionVector_cappedSizeStep_none_ne_top hP hsub s f)).rows
      ((counterSkeletonIso J hprod (toProperLaw_rows_ne_zero hP hpos)
        fun τ => (ENNReal.ofReal_pos.mpr (hf τ)).ne').ruleEquiv x)
      ((counterSkeletonIso J hprod (toProperLaw_rows_ne_zero hP hpos)
        fun τ => (ENNReal.ofReal_pos.mpr (hf τ)).ne').productionEquiv x e) =
      ENNReal.ofReal
        (G.counterLaw s J (nodeCounter_not_isConstrainRefused hprod J) P f x e) := by
  obtain ⟨x, hx⟩ := x
  rw [liveLaw_rows_apply, extinctionDualRows_productiveTable]
  change (rootedCopy (G.toCountableSkeleton) (fun _ => ℕ) s).extinctionDualRows
    (maskedTable (G.toCountableSkeleton) (fun _ => ℕ) (G.toProperLaw P hP).rows
      (cappedSizeStep _ J) s fun n => ENNReal.ofReal (f n))
    (counterLabel J x) (counterProduction s J ⟨x, hx⟩ e) = _
  have hnn : ∀ R q, 0 ≤ (G.nodeCounter J).evalProb P R q :=
    (G.nodeCounter J).zero_le_evalProb P
  cases x with
  | none =>
    refine (extinctionDualRows_maskedTable_none _ _ _ _ _).trans ?_
    let q₀ : Fin J := e.1
    change ENNReal.ofReal (f ((q₀ : ℕ) + 1)) *
        evalProb (G.toProperLaw P hP).rows (cappedSizeStep _ J) s ((q₀ : ℕ) + 1) /
        ∑' b, ENNReal.ofReal (f b) *
          evalProb (G.toProperLaw P hP).rows (cappedSizeStep _ J) s b =
      ENNReal.ofReal ((G.nodeCounter J).evalProb P s q₀ * f ((q₀ : ℕ) + 1) /
        ∑ q' ∈ (G.nodeCounter J).accepting,
          (G.nodeCounter J).evalProb P s q' * f ((q' : ℕ) + 1))
    have hmem : some ⟨s, e.1⟩ ∈
        (TreeAutomaton.productStart G (Fin J) s).keptReachSet
          ((G.nodeCounter J).constraintKept s) none
          ((G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused
            (nodeCounter_not_isConstrainRefused hprod J)) :=
      ((TreeAutomaton.productStart G (Fin J) s).mem_keptReachSet _ _).2
        (CountFlow.UsedReaches.step CountFlow.UsedReaches.refl e.1 e.2
          (productStart_mult_none_ne_zero s J e.1))
    have hterm : ∀ q : Fin J, 0 ≤ (G.nodeCounter J).evalProb P s q * f ((q : ℕ) + 1) := by
      intro q
      by_cases hq : (TreeAutomaton.productStart G (Fin J) s).IsMaskProductive
        ((G.nodeCounter J).constraintKept s) (some ⟨s, q⟩)
      · exact mul_nonneg (hnn s q)
          (counterClass_of_isMaskProductive (p := fun n => 0 < f n) hf hq).le
      · rw [(G.nodeCounter J).evalProb_eq_zero_of_not_isMaskProductive_productStart s P hq,
          zero_mul]
    have hpos' := (G.nodeCounter J).evalProb_pos_of_mem_keptReachSet hP hsub
      (nodeCounter_not_isConstrainRefused hprod J) hpos hmem
    have hden : 0 < ∑ q' ∈ (G.nodeCounter J).accepting,
        (G.nodeCounter J).evalProb P s q' * f ((q' : ℕ) + 1) :=
      Finset.sum_pos' (fun q _ => hterm q)
        ⟨e.1, Finset.mem_univ _, mul_pos hpos'
          (counterClass_of_isMaskProductive (p := fun n => 0 < f n) hf
          (((TreeAutomaton.productStart G (Fin J) s).mem_keptProductiveMask _).1 e.2 |>.2 _
            (productStart_mult_none_ne_zero s J e.1)))⟩
    rw [tsum_mul_evalProb_cappedSizeStep hP hsub,
      ← ofReal_evalProb_nodeCounter (J := J) hP hsub,
      ENNReal.ofReal_div_of_pos hden, ENNReal.ofReal_sum_of_nonneg
        fun q _ => hterm q, ENNReal.ofReal_mul (hnn s _), mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by rw [ENNReal.ofReal_mul (hnn s q), mul_comm]
  | some x =>
    obtain ⟨R, k⟩ := x
    refine (extinctionDualRows_maskedTable_some _ _ _ _ _ _).trans ?_
    split_ifs with hc
    · rw [counterLaw_copy]
      have hpos' := (G.nodeCounter J).evalProb_pos_of_mem_keptReachSet hP hsub
        (nodeCounter_not_isConstrainRefused hprod J) hpos hx
      rw [ENNReal.ofReal_div_of_pos hpos', ENNReal.ofReal_mul (hP.1 _ _),
        ENNReal.ofReal_prod_of_nonneg fun y _ => hnn _ _]
      change ENNReal.ofReal (P R e.1.1) * (∏ z : (Σ S : ((G.toCountableSkeleton).mult R
          e.1.1).support, Fin ((G.toCountableSkeleton).mult R e.1.1 S)),
            evalProb (G.toProperLaw P hP).rows (cappedSizeStep _ J) z.1.1
              (((e.1.2 ⟨z.1.1, z.2⟩ : Fin J) : ℕ) + 1)) /
          evalProb (G.toProperLaw P hP).rows (cappedSizeStep _ J) R ((k : ℕ) + 1) = _
      simp_rw [← ofReal_evalProb_nodeCounter hP hsub]
      congr 2
      exact Fintype.prod_equiv (G.toCountableRefEquiv _).symm _ _ fun _ => rfl
    · exact absurd (cappedSizeStep_counterProductionMask s J R k e) hc

end Skeleton

end PricedGrammars

end
