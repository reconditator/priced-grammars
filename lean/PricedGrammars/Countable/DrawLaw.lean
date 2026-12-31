/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LabeledCopy

/-!
# Forgetting at the root of the rooted labelled copy

Let `ω` be a table on the rooted labelled copy of a countable skeleton `G`
(`CountableSkeleton.LabeledCopy.rootedCopy`). A production of the root has exactly one reference, to
the copy `⟨s, a⟩`, so a derivation from the root is one node above a derivation from that copy, and
forgetting the labels drops the root and keeps every other node. The draw law of a table on the copy
is stated on the narrowed part (module `NarrowDrawLaw`).

## Main results

* `CountableSkeleton.LabeledCopy.nodeCount_forget` — forgetting keeps the size below the root and
  drops the root.
* `CountableSkeleton.LabeledCopy.tsum_fiber_none_eq` — the fibre of forgetting from the root has
  mass `Σ_a ω(root → ⟨s, a⟩)·(fibre mass at a)`; any table.

## Modeling decisions

* **One reference at the root.** The two lemmas read the root's single reference
  (`CountableSkeleton.LabeledCopy.eq_rootRef`); they hold for any table, with no hypothesis on
  its tree totals.

## Scope

No draw law is defined here: the draw law of a table is `CountableSkeleton.LabeledCopy.drawLawN`
in `PricedGrammars.Countable.NarrowDrawLaw`.

## Tags

forgetting, rooted labelled copy, fibre sum, node count
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

universe u v w

namespace PricedGrammars

namespace CountableSkeleton

/-- The size of a derivation at a node, written over the references. -/
theorem Derivation.nodeCount_node_eq_sum_ref {V : Type*} {G : CountableSkeleton V} {R : V}
    (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).nodeCount = 1 + ∑ x, (G.childrenEquiv p ch x).nodeCount := by
  rw [Derivation.nodeCount_node, Fintype.sum_sigma, ← Finset.sum_coe_sort]
  rfl

namespace LabeledCopy

variable {V : Type u} {G : CountableSkeleton.{u, v} V} {Φ : V → Type w}
  [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)]

/-! ### Forgetting at the root -/

/-- A production of the root has exactly one reference, to the copy `⟨s, a⟩`. -/
theorem eq_rootRef (s : V) (a : Φ s)
    (y : Σ x : ((rootedCopy G Φ s).mult none (ULift.up a)).support,
      Fin ((rootedCopy G Φ s).mult none (ULift.up a) x)) :
    y = ⟨⟨some ⟨s, a⟩, by simp⟩,
      ⟨0, zero_lt_rootedCopy_mult_none s (ULift.up a)⟩⟩ := by
  classical
  obtain ⟨⟨x, hx⟩, k⟩ := y
  have hxe : x = some ⟨s, a⟩ := by
    rw [rootedCopy_mult_none, Finsupp.mem_support_iff, Finsupp.single_apply] at hx
    by_contra hne
    exact hx (if_neg fun h => hne h.symm)
  subst hxe
  have hk : k.1 = 0 := by
    have h1 := k.2
    change (k : ℕ) < (Finsupp.single (some ⟨s, a⟩) 1 : Option (Σ R : V, Φ R) →₀ ℕ)
      (some ⟨s, a⟩) at h1
    have h2 : (k : ℕ) < 1 := lt_of_lt_of_eq h1 Finsupp.single_eq_same
    omega
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hk))

open Classical in
/-- **The fibre of forgetting from the root**: under any table `ω` on the rooted labelled copy,
the derivations from the root that forget to `τ` have total mass `Σ_a ω(root → ⟨s, a⟩)` times the
fibre mass of `τ` at `a`. -/
theorem tsum_fiber_none_eq (s : V) (ω : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞)
    (τ : G.Derivation s) :
    ∑' τ' : (rootedCopy G Φ s).Derivation none,
        (if forget s τ' = τ then (rootedCopy G Φ s).derivMass ω τ' else 0) =
      ∑' a : Φ s, ω none (ULift.up a) * fiberMass s ω τ a := by
  classical
  rw [tsum_derivation_eq (G := rootedCopy G Φ s) none,
    ← (Equiv.ulift (α := Φ s)).symm.tsum_eq]
  refine tsum_congr fun a => ?_
  change ∑' c : (∀ y : Σ x : ((rootedCopy G Φ s).mult none (ULift.up a)).support,
      Fin ((rootedCopy G Φ s).mult none (ULift.up a) x), (rootedCopy G Φ s).Derivation y.1.1),
    (if forget s (Derivation.node (G := rootedCopy G Φ s) (R := none) (ULift.up a)
        (((rootedCopy G Φ s).childrenEquiv (R := none) (ULift.up a)).symm c)) = τ then
      (rootedCopy G Φ s).derivMass ω (Derivation.node (G := rootedCopy G Φ s) (R := none)
        (ULift.up a) (((rootedCopy G Φ s).childrenEquiv (R := none) (ULift.up a)).symm c))
      else 0) = _
  let y0 : Σ x : ((rootedCopy G Φ s).mult none (ULift.up a)).support,
      Fin ((rootedCopy G Φ s).mult none (ULift.up a) x) :=
    ⟨⟨some ⟨s, a⟩, by simp⟩, ⟨0, zero_lt_rootedCopy_mult_none s (ULift.up a)⟩⟩
  let _ : Unique (Σ x : ((rootedCopy G Φ s).mult none (ULift.up a)).support,
      Fin ((rootedCopy G Φ s).mult none (ULift.up a) x)) := ⟨⟨y0⟩, eq_rootRef s a⟩
  have hterm : ∀ c : (∀ y : Σ x : ((rootedCopy G Φ s).mult none (ULift.up a)).support,
      Fin ((rootedCopy G Φ s).mult none (ULift.up a) x), (rootedCopy G Φ s).Derivation y.1.1),
      (if forget s (Derivation.node (G := rootedCopy G Φ s) (R := none) (ULift.up a)
          (((rootedCopy G Φ s).childrenEquiv (R := none) (ULift.up a)).symm c)) = τ then
        (rootedCopy G Φ s).derivMass ω (Derivation.node (G := rootedCopy G Φ s) (R := none)
          (ULift.up a) (((rootedCopy G Φ s).childrenEquiv (R := none) (ULift.up a)).symm c))
        else 0) =
      ω none (ULift.up a) * (if forget s (c y0) = τ then (rootedCopy G Φ s).derivMass ω (c y0)
        else 0) := by
    intro c
    have hf : forget s (Derivation.node (G := rootedCopy G Φ s) (R := none) (ULift.up a)
        (((rootedCopy G Φ s).childrenEquiv (R := none) (ULift.up a)).symm c)) =
        forget s (c y0) :=
      congrArg (forget s)
        (congrFun (((rootedCopy G Φ s).childrenEquiv (R := none) (ULift.up a)).apply_symm_apply c)
          y0)
    have hm : (rootedCopy G Φ s).derivMass ω (Derivation.node (G := rootedCopy G Φ s) (R := none)
        (ULift.up a) (((rootedCopy G Φ s).childrenEquiv (R := none) (ULift.up a)).symm c)) =
        ω none (ULift.up a) * (rootedCopy G Φ s).derivMass ω (c y0) := by
      rw [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply, Fintype.prod_unique]
      rfl
    rw [hf, hm]
    split_ifs
    · rfl
    · rw [mul_zero]
  rw [tsum_congr hterm, ENNReal.tsum_mul_left]
  congr 1
  exact ((Equiv.piUnique (fun y : Σ x : ((rootedCopy G Φ s).mult none (ULift.up a)).support,
      Fin ((rootedCopy G Φ s).mult none (ULift.up a) x) =>
        (rootedCopy G Φ s).Derivation y.1.1)).tsum_eq
    (fun d => if forget s d = τ then (rootedCopy G Φ s).derivMass ω d else 0)).trans
    (tsum_fiber_eq_fiberMass s ω τ a)

/-- **Forgetting keeps the size below the root and drops the root**: a derivation of the copy from a
copy `⟨R, a⟩` has as many nodes as its image, and one from the root has one node more. -/
theorem nodeCount_forget (s : V) {x : Option (Σ R : V, Φ R)}
    (τ' : (rootedCopy G Φ s).Derivation x) :
    τ'.nodeCount = (forget s τ').nodeCount + (if x.isNone then 1 else 0) := by
  induction τ' with
  | @node x e ch ih =>
    cases x with
    | none =>
      cases e with
      | up a =>
        rw [Derivation.nodeCount_node_eq_sum_ref, Fintype.sum_eq_single
          ⟨⟨some ⟨s, a⟩, by simp⟩, ⟨0, zero_lt_rootedCopy_mult_none s (ULift.up a)⟩⟩
          (fun y hy => absurd (eq_rootRef s a y) hy)]
        have := ih (some ⟨s, a⟩) ⟨0, zero_lt_rootedCopy_mult_none s (ULift.up a)⟩
        simp only [Option.isNone_some, Bool.false_eq_true, if_false, add_zero] at this
        simp only [Option.isNone_none, if_true]
        rw [add_comm]
        exact congrArg (· + 1) this
    | some x =>
      rw [Derivation.nodeCount_node_eq_sum_ref]
      simp only [Option.isNone_some, Bool.false_eq_true, if_false, add_zero]
      change 1 + _ = (Derivation.node (e : ReplicatedProduction G Φ x.1).1
        ((G.childrenEquiv _).symm fun z =>
          forget s (ch (refToCopy (e : ReplicatedProduction G Φ x.1) z).1.1
            (refToCopy (e : ReplicatedProduction G Φ x.1) z).2))).nodeCount
      rw [Derivation.nodeCount_node_eq_sum_ref, Equiv.apply_symm_apply,
        ← Equiv.sum_comp (refEquiv (e : ReplicatedProduction G Φ x.1))]
      refine congrArg (1 + ·) (Finset.sum_congr rfl fun z _ => ?_)
      have := ih (refToCopy (e : ReplicatedProduction G Φ x.1) z).1.1
        (refToCopy (e : ReplicatedProduction G Φ x.1) z).2
      simp only [Option.isNone_some, Bool.false_eq_true, if_false, add_zero] at this
      exact this

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end
