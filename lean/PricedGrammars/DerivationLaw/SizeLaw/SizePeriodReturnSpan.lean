/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Enumeration.ComponentReturnSpan
public import PricedGrammars.DerivationLaw.SizeLaw.ConditionedSystem
public import PricedGrammars.DerivationLaw.SizeLaw.ContextSizes
public import PricedGrammars.Skeleton.NodeSubtree
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeights
import PricedGrammars.Skeleton.FragmentCut

/-!
# The size period of a critical class is its return span

Let `C` be a critical class that finishes surely, at a proper law positive at every production. The
size period of a rule of `C` is the return span of `C` at that rule, the greatest common divisor of
the sizes of its completed returns. The size period is read on whole derivations and the span on
returns, which never leave the class along their path; the two integers agree.

## Main results

* `PricedGrammars.Skeleton.sizePeriod_eq_returnSpan_of_isFinishingCriticalClass` — the two integers
  are equal.
* `PricedGrammars.Skeleton.sizePeriod_eq_componentReturnSpan_of_isFinishingCriticalClass` — both are
  the span of the class with no rule named.
* `PricedGrammars.Skeleton.sizePeriod_dvd_returnSpan` — at a positive law the size period of a rule
  that has a derivation divides its return span, for every set of rules.
* `PricedGrammars.Skeleton.mem_returnSizes_of_isStrictContextSize` — the sizes of the nonempty
  contexts of the conditioned system from a rule of the class to itself are return sizes.
* `PricedGrammars.DerivationNodes.Node.exists_completedReturn` — the part of a derivation above a
  node with the rule of its root is a completed return, when the class holds every rule between the
  two.

## Modeling decisions

* The class is a `Finset`, as the return span asks;
  `PricedGrammars.Skeleton.IsFinishingCriticalClass` is read at its coercion.
* A return is read off the skeleton, so `PricedGrammars.Skeleton.IsPositiveLaw` is asked: every
  return then gives sizes of positive probability, and the references of the skeleton are those of
  the mean matrix.

## Scope

* Finite grammars. The equality is stated for a critical class that finishes surely; for any other
  set of rules only the divisibility `PricedGrammars.Skeleton.sizePeriod_dvd_returnSpan` is.
* The positive law cannot be dropped from the equality:
  `PricedGrammars.SizePeriodBelowWitness.sizePeriod_besideLaw_zero` and
  `PricedGrammars.SizePeriodBelowWitness.returnSpan_branchBeside` give a size period `2` and a
  return span `1`.

## Tags

size period, return span, completed return, critical class
-/

@[expose] public section

open Matrix PricedGrammars.DepthTail

noncomputable section

namespace PricedGrammars

open BlockLift DerivationNodes

/-- **The part of a derivation above a node with the rule of its root** is a completed return, when
every rule that `R` reaches and that reaches `R` lies in `C`: its size is the size of the derivation
less the size of the sub-derivation at the node. -/
theorem DerivationNodes.Node.exists_completedReturn {V : Type*} [Fintype V] {G : Skeleton V}
    {C : Finset V} {R : V} (hC : ∀ W, Relation.ReflTransGen (Condensation.Refs G) R W →
      Relation.ReflTransGen (Condensation.Refs G) W R → W ∈ C)
    {τ : G.Derivation R} (ν : Node τ) (hν : ν.rule = R) :
    ∃ ρ : G.CompletedReturn C R,
      ρ.size + DerivationLaw.nodeCount ν.subtree = DerivationLaw.nodeCount τ := by
  obtain ⟨β, u, -, -, -, h3, h4, -⟩ := ν.exists_cut_split fun _ _ => 0
  generalize DerivationLaw.nodeCount ν.subtree = n at h4 ⊢
  generalize ν.rule = T at β u h3 hν
  subst hν
  exact ⟨⟨β, u, h3, fun W hW => (β.pathRules_reach u W hW).elim (hC W)⟩, h4⟩

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun}

/-- **At a positive law the size period of a rule divides its return span**, when the rule has a
derivation: that derivation and the same one put under a return differ in size by the size of the
return. -/
theorem sizePeriod_dvd_returnSpan (hQ : G.IsPositiveLaw Q) {R : V} (σ : G.Derivation R)
    (C : Finset V) : sizePeriod (G.sizeSupport Q R) ∣ G.returnSpan C R := by
  refine Nat.dvd_setGcd_iff.2 fun n hn => ?_
  obtain ⟨ρ, rfl⟩ := mem_returnSizes.1 hn
  have key : ∀ τ : G.Derivation R, DerivationLaw.nodeCount τ ∈ G.sizeSupport Q R := fun τ =>
    mem_sizeSupport_iff.2 ⟨τ, rfl, RootConditioning.prob_pos hQ τ⟩
  have h := (dvd_sizePeriod_iff _ _).1 dvd_rfl _ (key (ρ.splice σ)) _ (key σ)
  rw [ρ.nodeCount_splice, Nat.cast_add, add_sub_cancel_right] at h
  exact_mod_cast h

variable [DecidableEq V]

/-- **The contexts from a rule of a critical class that finishes surely to itself have return
sizes**, at a law positive on every production: the size of a nonempty context of the conditioned
system from `R` to `R` is the size of a completed return at `R` inside the class. Here `Q` is a
proper law. -/
theorem mem_returnSizes_of_isStrictContextSize (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    {C : Finset V} (hC : G.IsFinishingCriticalClass Q (C : Set V)) {R : V} (hR : R ∈ C)
      {i i' : ZMod 1}
    {t : ℕ} (ht : (G.conditionedSystem Q hQ).IsStrictContextSize (R, i) (R, i') t) :
    t ∈ G.returnSizes C R := by
  have hq : 0 < G.extinctionVector Q R := by rw [hC.2 R hR]; exact one_pos
  obtain ⟨n, hn⟩ := MonotonePolySystem.sizes_nonempty (leastSolution_conditionedSystem hQ) (R, i)
  obtain ⟨σ, -, hσ⟩ := (mem_sizes_conditionedSystem_iff hQ hq i).1 hn
  obtain ⟨τ, -, h2, ν, hν, hs⟩ := exists_derivation_of_isContextSize hQ ht.isContextSize σ hσ
  have hM := meanMatrix_nonneg_of_isProperLaw hQ
  have hreach : ∀ {S T : V}, Relation.ReflTransGen (Condensation.Refs G) S T →
      S = T ∨ Reachable (G.meanMatrix Q) S T := fun h => by
    induction h with
    | refl => exact Or.inl rfl
    | tail _ h ih =>
      obtain ⟨p, hp⟩ := h
      have he := reachable_of_apply_pos ((meanMatrix_pos_iff _ hQ.1 _ _).2 ⟨p, hpos _ p, hp⟩)
      rcases ih with rfl | ih
      exacts [Or.inr he, Or.inr (ih.trans hM he)]
  obtain ⟨ρ, hρ⟩ := ν.exists_completedReturn (C := C) (fun W h1 h2 => by
    rcases hreach h1 with rfl | h1
    · exact hR
    · rcases hreach h2 with rfl | h2
      · exact hR
      · exact hC.1.1.maximal W ⟨R, hR, h2⟩ ⟨R, hR, h1⟩) hν
  have hsub : DerivationLaw.nodeCount ν.subtree = DerivationLaw.nodeCount σ := by
    clear hρ ρ
    generalize ν.subtree = σ' at hs
    generalize ν.rule = T at σ' hν hs
    subst hν
    rw [eq_of_heq hs]
  exact mem_returnSizes.2 ⟨ρ, by omega⟩

/-- **The size period of a critical class that finishes surely is its return span**, at a law
positive on every production: for every rule `R` of the class, the size period of the derivations
from `R` is the greatest common divisor of the sizes of the completed returns at `R` inside the
class. Here `Q` is a proper law. -/
theorem sizePeriod_eq_returnSpan_of_isFinishingCriticalClass (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) {C : Finset V} (hC : G.IsFinishingCriticalClass Q (C : Set V))
      {R : V}
    (hR : R ∈ C) : sizePeriod (G.sizeSupport Q R) = G.returnSpan C R := by
  have hq : 0 < G.extinctionVector Q R := by rw [hC.2 R hR]; exact one_pos
  obtain ⟨n, hn⟩ := MonotonePolySystem.sizes_nonempty (leastSolution_conditionedSystem hQ) (R, 0)
  obtain ⟨σ, -, -⟩ := (mem_sizes_conditionedSystem_iff hQ hq 0).1 hn
  refine Nat.dvd_antisymm (sizePeriod_dvd_returnSpan hpos σ C) ?_
  rw [← classSizePeriod_conditionedSystem hQ hC hR]
  set d := (G.conditionedSystem Q hQ).classSizePeriod (Prod.fst ⁻¹' (C : Set V)) with hd
  obtain ⟨N, -, hN⟩ := MonotonePolySystem.exists_forall_dvd_isStrictContextSize
    (leastSolution_conditionedSystem hQ) ((isCriticalClass_conditionedSystem_iff hQ).2 hC)
      (T := (R, 0)) hR
  have hd0 : 0 < d := MonotonePolySystem.classSizePeriod_pos (leastSolution_conditionedSystem hQ)
    ((isCriticalClass_conditionedSystem_iff hQ).2 hC).1
  have key : ∀ n, N ≤ n → G.returnSpan C R ∣ n * d := fun n hn =>
    Nat.setGcd_dvd_of_mem (mem_returnSizes_of_isStrictContextSize hQ hpos hC hR
      (hN _ (hn.trans (Nat.le_mul_of_pos_right n hd0)) (dvd_mul_left d n)))
  have h := (Nat.dvd_add_right (key N le_rfl)).1 (by
    simpa [add_mul] using key (N + 1) (Nat.le_succ N))
  exact h

/-- **The size period of a critical class that finishes surely is its rule-free span**, at a law
positive on every production: the greatest common divisor of the sizes of the completed returns at
all the rules of the class together. Here `Q` is a proper law. -/
theorem sizePeriod_eq_componentReturnSpan_of_isFinishingCriticalClass (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) {C : Finset V} (hC : G.IsFinishingCriticalClass Q (C : Set V))
    {R : V} (hR : R ∈ C) : sizePeriod (G.sizeSupport Q R) = G.componentReturnSpan C := by
  have hs : ∀ T ∈ C, G.returnSpan C T = sizePeriod (G.sizeSupport Q R) := fun T hT => by
    rw [← sizePeriod_eq_returnSpan_of_isFinishingCriticalClass hQ hpos hC hT,
      ← classSizePeriod_conditionedSystem hQ hC hT, ← classSizePeriod_conditionedSystem hQ hC hR]
  refine Nat.dvd_antisymm ?_ (hs R hR ▸ componentReturnSpan_dvd_returnSpan hR)
  rw [componentReturnSpan_eq]
  refine Nat.dvd_setGcd_iff.mpr fun n hn => ?_
  obtain ⟨T, hT, hnT⟩ := Set.mem_iUnion₂.mp hn
  obtain ⟨ρ, rfl⟩ := mem_returnSizes.1 hnT
  exact hs T hT ▸ returnSpan_dvd ρ

end Skeleton

end PricedGrammars
