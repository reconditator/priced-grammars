/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.StructureChange.LiftKeepsStructure
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.StructureChange.LiftBaseLawDivergence

/-!
# Witnesses on the closed-block lift of S → a⟨S⟩ | b: the two directions of the lift divergence
  differ, and the expanded lifted law is the law of no base pricing

On the one-rule skeleton `S → a⟨S⟩ | b` (`BlockLift.stayWitness`), lift the closed block `S → ab`
(the self-reference at the root, the terminal production at its child; no hole). The lifted
skeleton has three productions at its one rule: `S → a⟨S⟩`, `S → b` and the new `S → ab`. The
derivations of the base skeleton are the words `aⁿb` (`BlockLift.chainDeriv`); those of the lift
are `aⁿb` and `aⁿ(ab)` (`BlockLift.liftChain`), which expand to `aⁿb` and `aⁿ⁺¹b`. This module
establishes two witnesses on this lift.

**The divergence directions differ.** Take the base rows `(1/2, 1/2)` and the lifted rows
`(9/10, 1/20, 1/20)`. With `P` the base derivation law and `μ` the lifted one, `U` the expand map
and `ι` the block-free embedding:

* `3.99 < KL(U_* μ ‖ P) < 4`, and
* `1.71 < KL(ι_* P ‖ μ) < 1.72`,

so the divergence read in the reverse direction and pushed to the base is not bounded by the
divergence on the lift. The exact values are `ln(1/10)/20 + (19/20)·ln(19/50) + (171/20)·ln(9/5)`
(`BlockLift.closedBlock_forward_divergence_eq`) and `ln(50/9)`
(`BlockLift.closedBlock_backward_divergence_eq`).

**The expanded lifted law is no base law.** Push the lifted law at the rows `(9/10, 1/20, 1/20)`
forward along the expand map `BlockLift.unfold`. The result gives `b` the mass `1/20` and `ab` the
mass `9/200 + 1/20 = 19/200`. A proper law `Q` on the base, subcritical or not, gives `aᵏb` the
mass `Q(a)ᵏ·Q(b)`; matching the two masses forces `Q(b) = 1/20` and `Q(a) = 19/10`, which no proper
row can carry.

## Main definitions

* `BlockLift.closedBlock`, `BlockLift.closedBlocks` — the block `S → ab` and its block set.
* `BlockLift.chainDeriv`, `BlockLift.liftChain` — the derivations of the base skeleton and of
  the lift, enumerated.

## Main results

The derivations of the base and of the lift:

* `BlockLift.chainDeriv_bijective`, `BlockLift.liftChain_bijective` — the enumerations.
* `BlockLift.height_chainDeriv`, `BlockLift.nodeCount_chainDeriv`,
  `BlockLift.visitCount_chainDeriv` — the base derivation `aⁿb` has height `n + 1`, `n + 1`
  production applications, and `n + 1` nodes labelled by the rule.

The two directions of the lift divergence (base rows `(1/2, 1/2)`, lifted rows
`(9/10, 1/20, 1/20)`):

* `BlockLift.closedBlock_divergence_witness` — the four numerical bounds.

The expanded lifted law (lifted rows `(9/10, 1/20, 1/20)`):

* `BlockLift.closedBlock_pushforward_singleton` — its mass at every derivation.
* `BlockLift.closedBlock_pushforward_not_singleton_eq_prob` — the rows are proper, and the expanded
  lifted law has the masses of no proper law `Q` of the base skeleton, subcritical or not.

## Modeling decisions

* Both laws are written as hypotheses on arbitrary assignments with the stated values. Both are
  proper, strictly positive and subcritical (properness and subcriticality are proved here), so by
  the chart bijection (`ChargedChartBijection.bijOn_chart`) each is the pricing output of exactly
  one share vector at every positive charge. Nothing edits a probability: the values are data of
  the witness. The expanded lifted law is only read, never installed.
* The divergence is `InformationTheory.discDiv` of point-mass tables.
* "No pricing" is stated in the stronger form "no proper law": every pricing output of a charge and
  a share vector that is a proper law is such a `Q`, so the conclusion covers every charge and share
  vector whose pricing output is a proper law.
* The law of a proper `Q` on the base is read by its masses, `ENNReal.ofReal (τ.prob Q)` at every
  derivation `τ`, so no convention for rows that are not subcritical enters.

## Scope

This is one concrete skeleton with one block and two fixed laws. It shows that `KL(U_* μ ‖ P)` is
not in general at most `KL(ι_* P ‖ μ)`, and that the expand map can carry a lifted law outside the
derivation laws of the base; nothing more about divergences or about other lifts. For the second
witness only the masses of `b` and `ab` are compared. The height and count lemmas are facts about
the derivations of this one skeleton. Tokens are not modelled.

## Tags

block lift, witness, relative entropy, data processing, geometric series, expand map,
derivation law
-/

@[expose] public section
section ClosedBlockDivergence

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace BlockLift

open Skeleton DataProcessing

/-! ### The skeleton, the block and the lift -/

/-- **The closed block `S → ab`** of the one-rule skeleton `S → a⟨S⟩ | b`: the self-reference at
the root and the terminal production at its child; it has no hole. -/
def closedBlock : Fragment stayWitness () :=
  .node true fun _ _ => .node false fun _ j => j.elim0

/-- **The block set holding only the closed block** `S → ab`, on the one-rule skeleton
`S → a⟨S⟩ | b`. The lift by it is the closed-block lift: one rule with the productions `S → a⟨S⟩`,
`S → b` and `S → ab`. -/
def closedBlocks : BlockSet stayWitness :=
  {⟨(), closedBlock⟩}

/-- On the one-rule skeleton, the closed block is a block of the block set `closedBlocks`. -/
theorem closedBlock_mem : closedBlock ∈ blocksAt stayWitness closedBlocks () :=
  (mem_blocksAt _).2 ⟨Finset.mem_singleton_self _, of_decide_eq_true rfl⟩

/-- On the one-rule skeleton, every block of the block set `closedBlocks` is the closed block. -/
theorem eq_closedBlock (b : blocksAt stayWitness closedBlocks ()) : b.1 = closedBlock := by
  have h := ((mem_blocksAt _).1 b.2).1
  simp only [closedBlocks, Finset.mem_singleton] at h
  exact eq_of_heq (Sigma.mk.inj_iff.1 h).2

/-- **The lifted production** `S → ab` of the closed-block lift. -/
def closedProduction : blocksAt stayWitness closedBlocks () :=
  ⟨closedBlock, closedBlock_mem⟩

/-- On the one-rule skeleton, the block set `closedBlocks` has exactly one block at the rule. -/
theorem eq_closedProduction (b : blocksAt stayWitness closedBlocks ()) : b = closedProduction :=
  Subtype.ext (eq_closedBlock b)

/-! ### The derivations, enumerated -/

/-- **The base derivation `aⁿb`**: `n` self-references of the one-rule skeleton, then its terminal
production. -/
def chainDeriv : ℕ → stayWitness.Derivation ()
  | 0 => .node false fun _ j => j.elim0
  | n + 1 => .node true fun _ _ => chainDeriv n

/-- **The derivations of the closed-block lift**: `liftChain n false` is `aⁿb`, `liftChain n true`
is `aⁿ(ab)`, ending with the lifted production. -/
noncomputable def liftChain : ℕ → Bool → (liftGraph stayWitness closedBlocks).Derivation ()
  | 0, false => .node (Sum.inl false) fun _ j => j.elim0
  | 0, true => .node (Sum.inr closedProduction) fun _ j =>
      Fin.elim0 (Fin.cast (Eq.symm (Nat.eq_of_beq_eq_true rfl)) j)
  | n + 1, c => .node (Sum.inl true) fun _ _ => liftChain n c

/-- Every derivation of the one-rule skeleton is some `aⁿb`. -/
theorem exists_chainDeriv_eq {R : Unit} (t : stayWitness.Derivation R) :
    ∃ n, t = chainDeriv n := by
  induction t with
  | @node R p ch ih =>
    cases R
    cases p with
    | false =>
      refine ⟨0, congrArg (Derivation.node (G := stayWitness) (R := ()) false)
        (funext fun S => funext fun j => ?_)⟩
      exact absurd j.isLt (by simp [stayWitness])
    | true =>
      obtain ⟨n, hn⟩ := ih () ⟨0, by simp [stayWitness]⟩
      refine ⟨n + 1, congrArg (Derivation.node (G := stayWitness) (R := ()) true)
        (funext fun S => funext fun j => ?_)⟩
      have hj : j = ⟨0, by simp [stayWitness]⟩ := Fin.ext (by
        have := j.isLt
        simp [stayWitness] at this
        omega)
      rw [hj]
      exact hn

/-- The enumeration `n ↦ aⁿb` of the derivations of the one-rule skeleton is injective. -/
theorem chainDeriv_injective : Function.Injective chainDeriv := by
  intro m
  induction m with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ n => cases h
  | succ m ih =>
    intro n h
    cases n with
    | zero => cases h
    | succ n =>
      have hf := eq_of_heq (Derivation.node.inj h).2
      exact congrArg (· + 1) (ih (congrFun (congrFun hf ())
        (⟨0, by simp [stayWitness]⟩ : Fin (stayWitness.mult () true ()))))

/-- **The base enumeration is a bijection** `n ↦ aⁿb` from `ℕ` onto the derivations of the one-rule
skeleton. -/
theorem chainDeriv_bijective : Function.Bijective chainDeriv :=
  ⟨chainDeriv_injective, fun t => (exists_chainDeriv_eq t).imp fun _ h => h.symm⟩

/-- Every derivation of the closed-block lift is some `aⁿb` or `aⁿ(ab)`. -/
theorem exists_liftChain_eq {R : Unit} (t : (liftGraph stayWitness closedBlocks).Derivation R) :
    ∃ n c, t = liftChain n c := by
  induction t with
  | @node R e ch ih =>
    cases R
    rcases e with p | b
    · cases p with
      | false =>
        refine ⟨0, false, congrArg (Derivation.node (G := liftGraph stayWitness closedBlocks)
          (R := ()) (Sum.inl false)) (funext fun S => funext fun j => ?_)⟩
        exact j.elim0
      | true =>
        obtain ⟨n, c, hn⟩ := ih () ⟨0, Nat.zero_lt_one⟩
        refine ⟨n + 1, c, congrArg (Derivation.node (G := liftGraph stayWitness closedBlocks)
          (R := ()) (Sum.inl true)) (funext fun S => funext fun j => ?_)⟩
        have hj : j = ⟨0, Nat.zero_lt_one⟩ :=
          Fin.ext (Nat.lt_one_iff.mp (j.isLt : j.val < 1))
        rw [hj]
        exact hn
    · obtain rfl := eq_closedProduction b
      exact ⟨0, true, congrArg (Derivation.node (G := liftGraph stayWitness closedBlocks)
        (R := ()) (Sum.inr closedProduction))
        (funext fun _ => funext fun j =>
          Fin.elim0 (Fin.cast (Eq.symm (Nat.eq_of_beq_eq_true rfl)) j))⟩

/-! ### Expanding and embedding the enumerated derivations -/

/-- The expand map reads `aⁿb` on the closed-block lift as `aⁿb` on the one-rule skeleton. -/
theorem unfold_liftChain_false (n : ℕ) :
    unfold stayWitness closedBlocks (liftChain n false) = chainDeriv n := by
  induction n with
  | zero =>
    exact congrArg (Derivation.node (G := stayWitness) (R := ()) false)
      (funext fun S => funext fun j => j.elim0)
  | succ n ih =>
    exact congrArg (Derivation.node (G := stayWitness) (R := ()) true)
      (funext fun S => funext fun _ => ih)

/-- The expand map reads `aⁿ(ab)` on the closed-block lift as `aⁿ⁺¹b` on the one-rule skeleton. -/
theorem unfold_liftChain_true (n : ℕ) :
    unfold stayWitness closedBlocks (liftChain n true) = chainDeriv (n + 1) := by
  induction n with
  | zero =>
    exact congrArg (Derivation.node (G := stayWitness) (R := ()) true)
      (funext fun S => funext fun _ =>
        congrArg (Derivation.node (G := stayWitness) (R := ()) false)
          (funext fun T => funext fun j => j.elim0))
  | succ n ih =>
    exact congrArg (Derivation.node (G := stayWitness) (R := ()) true)
      (funext fun S => funext fun _ => ih)

/-- The block-free embedding reads `aⁿb` on the one-rule skeleton as `aⁿb` on the closed-block lift.
-/
theorem embed_chainDeriv (n : ℕ) :
    embed stayWitness closedBlocks (chainDeriv n) = liftChain n false := by
  induction n with
  | zero =>
    exact congrArg (Derivation.node (G := liftGraph stayWitness closedBlocks) (R := ())
      (Sum.inl false)) (funext fun S => funext fun j => j.elim0)
  | succ n ih =>
    exact congrArg (Derivation.node (G := liftGraph stayWitness closedBlocks) (R := ())
      (Sum.inl true)) (funext fun S => funext fun _ => ih)

/-- On the closed-block lift, `aⁿ(ab)` uses the lifted production. -/
theorem not_isBlockFree_liftChain_true (n : ℕ) :
    ¬ IsBlockFree stayWitness closedBlocks (liftChain n true) := by
  induction n with
  | zero => exact not_isBlockFree_inr _ _ closedProduction _
  | succ n ih => exact fun h => ih (h () ⟨0, Nat.zero_lt_one⟩)

/-- **The lifted enumeration is a bijection** from `ℕ × Bool` onto the derivations of the
closed-block lift. -/
theorem liftChain_bijective :
    Function.Bijective fun q : ℕ × Bool => liftChain q.1 q.2 := by
  refine ⟨fun ⟨n, c⟩ ⟨n', c'⟩ h => ?_, fun t => ?_⟩
  · simp only at h
    cases c <;> cases c'
    · have := congrArg (unfold stayWitness closedBlocks) h
      rw [unfold_liftChain_false, unfold_liftChain_false] at this
      rw [chainDeriv_injective this]
    · exact absurd (h ▸ embed_chainDeriv n ▸ isBlockFree_embed _ _ (chainDeriv n))
        (not_isBlockFree_liftChain_true n')
    · exact absurd (h.symm ▸ embed_chainDeriv n' ▸ isBlockFree_embed _ _ (chainDeriv n'))
        (not_isBlockFree_liftChain_true n)
    · have := congrArg (unfold stayWitness closedBlocks) h
      rw [unfold_liftChain_true, unfold_liftChain_true] at this
      rw [Nat.succ_injective (chainDeriv_injective this)]
  · obtain ⟨n, c, h⟩ := exists_liftChain_eq t
    exact ⟨(n, c), h.symm⟩

/-! ### Derivation probabilities -/

/-- The self-reference of the one-rule skeleton has one child occurrence, so a product over its
child occurrences is the value at that one. -/
theorem prod_offspring_stayWitness_true (f : (Σ S : Unit, Fin (stayWitness.mult () true S)) → ℝ) :
    ∏ c, f c = f ⟨(), ⟨0, Nat.zero_lt_one⟩⟩ := by
  refine Finset.prod_eq_single _ (fun b _ hb => absurd ?_ hb)
    (fun h => absurd (Finset.mem_univ _) h)
  obtain ⟨S, i⟩ := b
  cases S
  have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp (i.isLt : i.val < 1))
  rw [hi]

/-- The self-reference of the closed-block lift has one child occurrence, so a product over its
child occurrences is the value at that one. -/
theorem prod_offspring_closedBlocks_true
    (f : (Σ S : Unit, Fin ((liftGraph stayWitness closedBlocks).mult () (Sum.inl true) S)) → ℝ) :
    ∏ c, f c = f ⟨(), ⟨0, Nat.zero_lt_one⟩⟩ := by
  refine Finset.prod_eq_single _ (fun b _ hb => absurd ?_ hb)
    (fun h => absurd (Finset.mem_univ _) h)
  obtain ⟨S, i⟩ := b
  cases S
  have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp (i.isLt : i.val < 1))
  rw [hi]

/-- **The probability of `aⁿb`** under rows `Q` of the one-rule skeleton is `Q(a)ⁿ·Q(b)`. -/
theorem prob_chainDeriv (Q : stayWitness.ProdFun) (n : ℕ) :
    (chainDeriv n).prob Q = Q () true ^ n * Q () false := by
  induction n with
  | zero =>
    refine (Derivation.prob_node (G := stayWitness) Q (R := ()) false _).trans ?_
    rw [Finset.prod_eq_one fun c _ => c.2.elim0]
    ring
  | succ n ih =>
    refine (Derivation.prob_node (G := stayWitness) Q (R := ()) true _).trans ?_
    rw [prod_offspring_stayWitness_true, ih, pow_succ]
    ring

/-- **The probability of `aⁿb` on the closed-block lift** under rows `Q` of it is `Q(a)ⁿ·Q(b)`. -/
theorem prob_liftChain_false (Q : (liftGraph stayWitness closedBlocks).ProdFun) (n : ℕ) :
    (liftChain n false).prob Q = Q () (Sum.inl true) ^ n * Q () (Sum.inl false) := by
  induction n with
  | zero =>
    refine (Derivation.prob_node (G := liftGraph stayWitness closedBlocks) Q (R := ())
      (Sum.inl false) _).trans ?_
    rw [Finset.prod_eq_one fun c _ => c.2.elim0]
    ring
  | succ n ih =>
    refine (Derivation.prob_node (G := liftGraph stayWitness closedBlocks) Q (R := ())
      (Sum.inl true) _).trans ?_
    rw [prod_offspring_closedBlocks_true, ih, pow_succ]
    ring

/-- **The probability of `aⁿ(ab)` on the closed-block lift** under rows `Q` of it is `Q(a)ⁿ·Q(ab)`.
-/
theorem prob_liftChain_true (Q : (liftGraph stayWitness closedBlocks).ProdFun) (n : ℕ) :
    (liftChain n true).prob Q = Q () (Sum.inl true) ^ n * Q () (Sum.inr closedProduction) := by
  induction n with
  | zero =>
    refine (Derivation.prob_node (G := liftGraph stayWitness closedBlocks) Q (R := ())
      (Sum.inr closedProduction) _).trans ?_
    rw [Finset.prod_eq_one fun c _ =>
      Fin.elim0 (Fin.cast (Eq.symm (Nat.eq_of_beq_eq_true rfl)) c.2)]
    ring
  | succ n ih =>
    refine (Derivation.prob_node (G := liftGraph stayWitness closedBlocks) Q (R := ())
      (Sum.inl true) _).trans ?_
    rw [prod_offspring_closedBlocks_true, ih, pow_succ]
    ring

/-! ### The two laws -/

/-- The block set of the witness has exactly one block at the rule. -/
instance instUniqueClosedBlocks : Unique (blocksAt stayWitness closedBlocks ()) :=
  ⟨⟨closedProduction⟩, eq_closedProduction⟩

/-- A sum over the productions of the one-rule skeleton is the value at the self-reference plus the
value at the terminal production. -/
theorem sum_production_stayWitness (g : stayWitness.Production () → ℝ) : ∑ p, g p = g true + g false
    :=
  Fintype.sum_bool g

/-- A sum over the productions of the closed-block lift is the sum of the values at the
self-reference, at the terminal production and at the lifted production. -/
theorem sum_production_closedBlocks (g : (liftGraph stayWitness closedBlocks).Production () → ℝ) :
    ∑ e, g e = g (Sum.inl true) + g (Sum.inl false) + g (Sum.inr closedProduction) := by
  change ∑ e : stayWitness.Production () ⊕ blocksAt stayWitness closedBlocks (), g e = _
  rw [Fintype.sum_sum_type g, sum_production_stayWitness (fun p => g (Sum.inl p)),
    Fintype.sum_unique (fun b => g (Sum.inr b)), eq_closedProduction default]

/-- **The base law** `(1/2, 1/2)` of the one-rule skeleton is proper and subcritical. -/
theorem closedBlock_baseLaw {P₀ : stayWitness.ProdFun} (hP₀ : ∀ p, P₀ () p = 1 / 2) :
    stayWitness.IsProperLaw P₀ ∧ stayWitness.IsSubcriticalLaw P₀ := by
  have h0 : ∀ R (p : stayWitness.Production R), 0 ≤ P₀ R p := by
    intro R p
    cases R
    rw [hP₀]
    norm_num
  refine ⟨⟨h0, fun R => ?_⟩, ?_⟩
  · cases R
    rw [sum_production_stayWitness (fun p => P₀ () p), hP₀ true, hP₀ false]
    norm_num
  · refine isSubcriticalLaw_of_meanMatrix_mulVec_lt h0 (d := fun _ => 1) (fun _ => one_pos)
      fun R => ?_
    cases R
    change ∑ S : Unit, (∑ p : stayWitness.Production (), P₀ () p * (stayWitness.mult () p S : ℝ)) *
      1 < 1
    rw [Fintype.sum_unique (fun S : Unit =>
        (∑ p : stayWitness.Production (), P₀ () p * (stayWitness.mult () p S : ℝ)) * 1),
      sum_production_stayWitness (fun p => P₀ () p * (stayWitness.mult () p default : ℝ)), hP₀ true,
      hP₀ false]
    have h1 : stayWitness.mult () true default = 1 := rfl
    have h2 : stayWitness.mult () false default = 0 := rfl
    rw [h1, h2]
    norm_num

/-- **The lifted law** `(9/10, 1/20, 1/20)` of the closed-block lift is proper and subcritical. -/
theorem closedBlock_liftLaw {μ₀ : (liftGraph stayWitness closedBlocks).ProdFun}
    (hμ₀ : ∀ e, μ₀ () e =
      Sum.elim (fun p : Bool => if p then 9 / 10 else 1 / 20) (fun _ => 1 / 20) e) :
    (liftGraph stayWitness closedBlocks).IsProperLaw μ₀ ∧
      (liftGraph stayWitness closedBlocks).IsSubcriticalLaw μ₀ := by
  have ht : μ₀ () (Sum.inl true) = 9 / 10 := (hμ₀ _).trans rfl
  have hf : μ₀ () (Sum.inl false) = 1 / 20 := (hμ₀ _).trans rfl
  have hb : ∀ b, μ₀ () (Sum.inr b) = 1 / 20 := fun b => (hμ₀ _).trans rfl
  have h0 : ∀ R (e : (liftGraph stayWitness closedBlocks).Production R), 0 ≤ μ₀ R e := by
    intro R e
    cases R
    rcases e with p | b
    · cases p
      · rw [hf]
        norm_num
      · rw [ht]
        norm_num
    · rw [hb]
      norm_num
  refine ⟨⟨h0, fun R => ?_⟩, ?_⟩
  · cases R
    rw [sum_production_closedBlocks (fun e => μ₀ () e), ht, hf, hb]
    norm_num
  · refine isSubcriticalLaw_of_meanMatrix_mulVec_lt h0 (d := fun _ => 1) (fun _ => one_pos)
      fun R => ?_
    cases R
    change ∑ S : Unit, (∑ e : (liftGraph stayWitness closedBlocks).Production (),
      μ₀ () e * ((liftGraph stayWitness closedBlocks).mult () e S : ℝ)) * 1 < 1
    rw [Fintype.sum_unique (fun S : Unit => (∑ e : (liftGraph stayWitness closedBlocks).Production
        (),
        μ₀ () e * ((liftGraph stayWitness closedBlocks).mult () e S : ℝ)) * 1),
      sum_production_closedBlocks (fun e => μ₀ () e *
        ((liftGraph stayWitness closedBlocks).mult () e default : ℝ)), ht, hf, hb]
    have h1 : (liftGraph stayWitness closedBlocks).mult () (Sum.inl true) default = 1 := rfl
    have h2 : (liftGraph stayWitness closedBlocks).mult () (Sum.inl false) default = 0 := rfl
    have h3 : (liftGraph stayWitness closedBlocks).mult () (Sum.inr closedProduction) default = 0 :=
      Eq.symm (Nat.eq_of_beq_eq_true rfl)
    rw [h1, h2, h3]
    norm_num

/-! ### Point masses of the two laws and of their readings -/

/-- The base law `(1/2, 1/2)` of the one-rule skeleton gives `aⁿb` the mass `2^{-(n+1)}`. -/
theorem derivationMeasure_chainDeriv {P₀ : stayWitness.ProdFun} (hP₀ : ∀ p, P₀ () p = 1 / 2)
    (hP : stayWitness.IsProperLaw P₀) (n : ℕ) :
    stayWitness.derivationMeasure P₀ hP () {chainDeriv n} =
      ENNReal.ofReal ((1 / 2) ^ (n + 1)) := by
  rw [RootConditioning.derivationMeasure_singleton _ hP (closedBlock_baseLaw hP₀).2,
      prob_chainDeriv,
    hP₀ true, hP₀ false, pow_succ]

/-- The lifted law `(9/10, 1/20, 1/20)` of the closed-block lift gives `aⁿb` and `aⁿ(ab)` the mass
`(9/10)ⁿ/20` each. -/
theorem derivationMeasure_liftChain {μ₀ : (liftGraph stayWitness closedBlocks).ProdFun}
    (hμ₀ : ∀ e, μ₀ () e =
      Sum.elim (fun p : Bool => if p then 9 / 10 else 1 / 20) (fun _ => 1 / 20) e)
    (hμ : (liftGraph stayWitness closedBlocks).IsProperLaw μ₀) (n : ℕ) (c : Bool) :
    (liftGraph stayWitness closedBlocks).derivationMeasure μ₀ hμ () {liftChain n c} =
      ENNReal.ofReal ((9 / 10) ^ n * (1 / 20)) := by
  have ht : μ₀ () (Sum.inl true) = 9 / 10 := (hμ₀ _).trans rfl
  have hf : μ₀ () (Sum.inl false) = 1 / 20 := (hμ₀ _).trans rfl
  have hb : μ₀ () (Sum.inr closedProduction) = 1 / 20 := (hμ₀ _).trans rfl
  rw [RootConditioning.derivationMeasure_singleton _ hμ (closedBlock_liftLaw hμ₀).2]
  cases c
  · rw [prob_liftChain_false, ht, hf]
  · rw [prob_liftChain_true, ht, hb]

/-- The pushforward along the expand map of a measure on the derivations of the closed-block lift
gives `b` the mass of `b`, the one derivation expanding to it. -/
theorem map_unfold_chainDeriv_zero
    (ν : Measure ((liftGraph stayWitness closedBlocks).Derivation ())) :
    Measure.map (unfold stayWitness closedBlocks (R := ())) ν {chainDeriv 0} =
      ν {liftChain 0 false} := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 1
  ext τ
  obtain ⟨⟨k, c⟩, rfl⟩ := liftChain_bijective.2 τ
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  cases c
  · rw [unfold_liftChain_false]
    exact ⟨fun h => by rw [chainDeriv_injective h],
      fun h => by rw [(Prod.mk.inj (liftChain_bijective.1 h)).1]⟩
  · rw [unfold_liftChain_true]
    exact ⟨fun h => absurd (chainDeriv_injective h) (Nat.succ_ne_zero k),
      fun h => absurd (Prod.mk.inj (liftChain_bijective.1 h)).2 Bool.noConfusion⟩

/-- The pushforward along the expand map of a measure on the derivations of the closed-block lift
gives `aⁿ⁺¹b` the sum of the masses of `aⁿ⁺¹b` and `aⁿ(ab)`, the two derivations expanding to it. -/
theorem map_unfold_chainDeriv_succ
    (ν : Measure ((liftGraph stayWitness closedBlocks).Derivation ())) (n : ℕ) :
    Measure.map (unfold stayWitness closedBlocks (R := ())) ν {chainDeriv (n + 1)} =
      ν {liftChain (n + 1) false} + ν {liftChain n true} := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : unfold stayWitness closedBlocks (R := ()) ⁻¹' {chainDeriv (n + 1)} =
      {liftChain (n + 1) false} ∪ {liftChain n true} := by
    ext τ
    obtain ⟨⟨k, c⟩, rfl⟩ := liftChain_bijective.2 τ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    cases c
    · rw [unfold_liftChain_false]
      refine ⟨fun h => Or.inl (by rw [chainDeriv_injective h]), fun h => ?_⟩
      rcases h with h | h
      · rw [(Prod.mk.inj (liftChain_bijective.1 h)).1]
      · exact absurd (Prod.mk.inj (liftChain_bijective.1 h)).2 Bool.noConfusion
    · rw [unfold_liftChain_true]
      refine ⟨fun h => Or.inr (by rw [Nat.succ_injective (chainDeriv_injective h)]),
        fun h => ?_⟩
      rcases h with h | h
      · exact absurd (Prod.mk.inj (liftChain_bijective.1 h)).2 Bool.noConfusion
      · rw [(Prod.mk.inj (liftChain_bijective.1 h)).1]
  have hne : liftChain (n + 1) false ≠ liftChain n true := fun h =>
    absurd (Prod.mk.inj (liftChain_bijective.1 h)).2 Bool.noConfusion
  rw [hpre, measure_union (Set.disjoint_singleton.2 hne) (measurableSet_singleton _)]

/-- The pushforward along the block-free embedding of a measure on the derivations of the one-rule
skeleton gives `aⁿb` on the closed-block lift the mass of `aⁿb`. -/
theorem map_embed_liftChain_false (ν : Measure (stayWitness.Derivation ())) (n : ℕ) :
    Measure.map (embed stayWitness closedBlocks (R := ())) ν {liftChain n false} =
      ν {chainDeriv n} := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 1
  ext σ
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  rw [← embed_chainDeriv]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg (unfold stayWitness closedBlocks) h
  rwa [unfold_embed, unfold_embed] at this

/-! ### Numerical bounds on four logarithms -/

/-- Bounds on `log(9/10)`, `log(19/20)` and `log(4/5)` from the logarithmic series. -/
theorem log_closedBlock_bounds :
    (-0.1053606 : ℝ) < Real.log (9 / 10) ∧ Real.log (9 / 10) < -0.1053605 ∧
    (-0.0512933 : ℝ) < Real.log (19 / 20) ∧ Real.log (19 / 20) < -0.0512932 ∧
    (-0.2231436 : ℝ) < Real.log (4 / 5) ∧ Real.log (4 / 5) < -0.2231435 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (show |(1 / 10 : ℝ)| < 1 by norm_num) 8
  have h2 := Real.abs_log_sub_add_sum_range_le (show |(1 / 20 : ℝ)| < 1 by norm_num) 8
  have h3 := Real.abs_log_sub_add_sum_range_le (show |(1 / 5 : ℝ)| < 1 by norm_num) 10
  rw [abs_le] at h1 h2 h3
  norm_num [Finset.sum_range_succ] at h1 h2 h3
  refine ⟨by linarith [h1.1], by linarith [h1.2], by linarith [h2.1], by linarith [h2.2],
    by linarith [h3.1], by linarith [h3.2]⟩

/-! ### The two series -/

/-- The three geometric series of the witness, combined: `Σ (A rⁿ + B n rⁿ + C sⁿ)` at `r = 9/10`,
`s = 1/2`, for real `A`, `B`, `C`, has the sum `10A + 90B + 2C`. -/
theorem hasSum_closedBlock_series (A B C : ℝ) :
    HasSum (fun n : ℕ => A * (9 / 10 : ℝ) ^ n + B * (n * (9 / 10 : ℝ) ^ n) + C * (1 / 2 : ℝ) ^ n)
      (10 * A + 90 * B + 2 * C) := by
  have g1 := hasSum_geometric_of_lt_one (r := 9 / 10) (by norm_num) (by norm_num)
  have g2 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (9 / 10 : ℝ))
    (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
  have g3 := hasSum_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)
  have H := ((g1.mul_left A).add (g2.mul_left B)).add (g3.mul_left C)
  have hv : A * (1 - 9 / 10)⁻¹ + B * (9 / 10 / (1 - 9 / 10) ^ 2) + C * (1 - 1 / 2)⁻¹ =
      10 * A + 90 * B + 2 * C := by
    norm_num
    ring
  rw [hv] at H
  exact H

/-- **The forward series**, from its second term: the terms `u·ln(u/p) − u + p` at
`u = (19/200)(9/10)ⁿ`, `p = 2^{-(n+2)}` have the sum
`(19/20)·(ln(19/200) + 2·ln 2 − 1) + (171/20)·(ln(9/10) + ln 2) + 1/2`. -/
theorem hasSum_closedBlock_forward :
    HasSum (fun n : ℕ => 19 / 200 * (9 / 10 : ℝ) ^ n *
        Real.log (19 / 200 * (9 / 10 : ℝ) ^ n / (1 / 2) ^ (n + 2)) -
        19 / 200 * (9 / 10 : ℝ) ^ n + (1 / 2 : ℝ) ^ (n + 2))
      (19 / 20 * (Real.log (19 / 200) + 2 * Real.log 2 - 1) +
        171 / 20 * (Real.log (9 / 10) + Real.log 2) + 1 / 2) := by
  convert hasSum_closedBlock_series (19 / 200 * (Real.log (19 / 200) + 2 * Real.log 2 - 1))
    (19 / 200 * (Real.log (9 / 10) + Real.log 2)) (1 / 4) using 1
  · funext n
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, one_div, Real.log_inv, pow_add]
    push_cast
    ring
  · ring

/-- **The backward series**: the terms `p·ln(p/m) − p + 2m` at `p = 2^{-(n+1)}`, `m = (9/10)ⁿ/20`
have the sum `ln 20 − 2·ln 2 − ln(9/10)`. -/
theorem hasSum_closedBlock_backward :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) *
        Real.log ((1 / 2) ^ (n + 1) / ((9 / 10 : ℝ) ^ n * (1 / 20))) -
        (1 / 2 : ℝ) ^ (n + 1) + 2 * ((9 / 10 : ℝ) ^ n * (1 / 20)))
      (Real.log 20 - 2 * Real.log 2 - Real.log (9 / 10)) := by
  convert hasSum_closedBlock_series (1 / 10) 0 0 |>.add
    (((hasSum_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left
      (1 / 2 * (Real.log 20 - Real.log 2 - 1))).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ))
      (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)).mul_left
      (-(1 / 2) * (Real.log 2 + Real.log (9 / 10))))) using 1
  · funext n
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow, Real.log_pow, one_div, one_div, Real.log_inv, Real.log_inv, pow_succ]
    push_cast
    ring
  · norm_num
    ring

/-! ### The two divergences, in closed form -/

/-- **The expanded lifted law against the base law**, in closed form: the divergence of the
pushforward along the expand map of the lifted law `(9/10, 1/20, 1/20)` of the closed-block lift
from the base law `(1/2, 1/2)` of the one-rule skeleton is
`ln(1/10)/20 + (19/20)·ln(19/50) + (171/20)·ln(9/5)`. -/
theorem closedBlock_forward_divergence_eq {P₀ : stayWitness.ProdFun} (hP₀ : ∀ p, P₀ () p = 1 / 2)
    {μ₀ : (liftGraph stayWitness closedBlocks).ProdFun}
    (hμ₀ : ∀ e, μ₀ () e =
      Sum.elim (fun p : Bool => if p then 9 / 10 else 1 / 20) (fun _ => 1 / 20) e)
    (hP : stayWitness.IsProperLaw P₀) (hμ : (liftGraph stayWitness closedBlocks).IsProperLaw μ₀) :
    InformationTheory.discDiv
        (fun σ => Measure.map (unfold stayWitness closedBlocks (R := ()))
          ((liftGraph stayWitness closedBlocks).derivationMeasure μ₀ hμ ()) {σ})
        (fun σ => stayWitness.derivationMeasure P₀ hP () {σ}) =
      ENNReal.ofReal ((1 / 20 * Real.log (1 / 20 / (1 / 2)) - 1 / 20 + 1 / 2) +
        (19 / 20 * (Real.log (19 / 200) + 2 * Real.log 2 - 1) +
          171 / 20 * (Real.log (9 / 10) + Real.log 2) + 1 / 2)) := by
  unfold InformationTheory.discDiv
  rw [← Equiv.tsum_eq (Equiv.ofBijective chainDeriv chainDeriv_bijective),
    tsum_eq_zero_add' ENNReal.summable]
  simp only [Equiv.ofBijective_apply]
  have h0 : InformationTheory.klTerm (Measure.map (unfold stayWitness closedBlocks (R := ()))
        ((liftGraph stayWitness closedBlocks).derivationMeasure μ₀ hμ ()) {chainDeriv 0}).toReal
        (stayWitness.derivationMeasure P₀ hP () {chainDeriv 0}).toReal =
      ENNReal.ofReal (1 / 20 * Real.log (1 / 20 / (1 / 2)) - 1 / 20 + 1 / 2) := by
    rw [map_unfold_chainDeriv_zero, derivationMeasure_liftChain hμ₀ hμ,
      derivationMeasure_chainDeriv hP₀ hP, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), InformationTheory.klTerm_eq_ofReal (by positivity) (by
          positivity)]
    norm_num
  have hs : ∀ n : ℕ, InformationTheory.klTerm (Measure.map (unfold stayWitness closedBlocks (R
      := ()))
        ((liftGraph stayWitness closedBlocks).derivationMeasure μ₀ hμ ())
          {chainDeriv (n + 1)}).toReal
        (stayWitness.derivationMeasure P₀ hP () {chainDeriv (n + 1)}).toReal =
      ENNReal.ofReal (19 / 200 * (9 / 10 : ℝ) ^ n *
        Real.log (19 / 200 * (9 / 10 : ℝ) ^ n / (1 / 2) ^ (n + 2)) -
        19 / 200 * (9 / 10 : ℝ) ^ n + (1 / 2 : ℝ) ^ (n + 2)) := by
    intro n
    rw [map_unfold_chainDeriv_succ, derivationMeasure_liftChain hμ₀ hμ,
      derivationMeasure_liftChain hμ₀ hμ, ← ENNReal.ofReal_add (by positivity) (by positivity),
      derivationMeasure_chainDeriv hP₀ hP, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    have hu : (9 / 10 : ℝ) ^ (n + 1) * (1 / 20) + (9 / 10) ^ n * (1 / 20) =
        19 / 200 * (9 / 10) ^ n := by ring
    rw [hu]
    exact InformationTheory.klTerm_eq_ofReal (by positivity) (by positivity)
  have hnn : ∀ n : ℕ, 0 ≤ 19 / 200 * (9 / 10 : ℝ) ^ n *
      Real.log (19 / 200 * (9 / 10 : ℝ) ^ n / (1 / 2) ^ (n + 2)) -
      19 / 200 * (9 / 10 : ℝ) ^ n + (1 / 2 : ℝ) ^ (n + 2) :=
    fun n => InformationTheory.klReal_nonneg (by positivity) (by positivity)
  rw [h0, tsum_congr hs, ← ENNReal.ofReal_tsum_of_nonneg hnn hasSum_closedBlock_forward.summable,
    hasSum_closedBlock_forward.tsum_eq, ← ENNReal.ofReal_add (by
      have := InformationTheory.klReal_nonneg (a := (1 / 20 : ℝ)) (b := 1 / 2) (by norm_num) (by
          norm_num)
      linarith) (hasSum_closedBlock_forward.nonneg hnn)]

/-- **The embedded base law against the lifted law**, in closed form: the divergence of the
pushforward along the block-free embedding of the base law `(1/2, 1/2)` of the one-rule skeleton
from the lifted law `(9/10, 1/20, 1/20)` of the closed-block lift is `ln 20 − 2·ln 2 − ln(9/10)`. -/
theorem closedBlock_backward_divergence_eq {P₀ : stayWitness.ProdFun} (hP₀ : ∀ p, P₀ () p = 1 / 2)
    {μ₀ : (liftGraph stayWitness closedBlocks).ProdFun}
    (hμ₀ : ∀ e, μ₀ () e =
      Sum.elim (fun p : Bool => if p then 9 / 10 else 1 / 20) (fun _ => 1 / 20) e)
    (hP : stayWitness.IsProperLaw P₀) (hμ : (liftGraph stayWitness closedBlocks).IsProperLaw μ₀) :
    InformationTheory.discDiv
        (fun τ => Measure.map (embed stayWitness closedBlocks (R := ()))
          (stayWitness.derivationMeasure P₀ hP ()) {τ})
        (fun τ => (liftGraph stayWitness closedBlocks).derivationMeasure μ₀ hμ () {τ}) =
      ENNReal.ofReal (Real.log 20 - 2 * Real.log 2 - Real.log (9 / 10)) := by
  unfold InformationTheory.discDiv
  rw [← Equiv.tsum_eq (Equiv.ofBijective _ liftChain_bijective), ENNReal.tsum_prod']
  simp only [Equiv.ofBijective_apply]
  have hn : ∀ n : ℕ, ∑' c : Bool, InformationTheory.klTerm (Measure.map (embed stayWitness
      closedBlocks (R := ()))
        (stayWitness.derivationMeasure P₀ hP ()) {liftChain n c}).toReal
        ((liftGraph stayWitness closedBlocks).derivationMeasure μ₀ hμ () {liftChain n c}).toReal =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) *
        Real.log ((1 / 2) ^ (n + 1) / ((9 / 10 : ℝ) ^ n * (1 / 20))) -
        (1 / 2 : ℝ) ^ (n + 1) + 2 * ((9 / 10 : ℝ) ^ n * (1 / 20))) := by
    intro n
    rw [tsum_fintype, Fintype.sum_bool, map_embed_liftChain_false,
      map_embed_singleton_of_not_isBlockFree _ _ _ (not_isBlockFree_liftChain_true n),
      derivationMeasure_chainDeriv hP₀ hP, derivationMeasure_liftChain hμ₀ hμ,
      derivationMeasure_liftChain hμ₀ hμ, ENNReal.toReal_zero, InformationTheory.klTerm_of_nonpos
          le_rfl,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      InformationTheory.klTerm_eq_ofReal (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (InformationTheory.klReal_nonneg (by positivity) (by
          positivity))]
    congr 1
    ring
  have hnn : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (n + 1) *
      Real.log ((1 / 2) ^ (n + 1) / ((9 / 10 : ℝ) ^ n * (1 / 20))) -
      (1 / 2 : ℝ) ^ (n + 1) + 2 * ((9 / 10 : ℝ) ^ n * (1 / 20)) := by
    intro n
    have := InformationTheory.klReal_nonneg (a := (1 / 2 : ℝ) ^ (n + 1)) (b := (9 / 10 : ℝ) ^ n * (1
        / 20))
      (by positivity) (by positivity)
    have hm : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ n * (1 / 20) := by positivity
    linarith
  rw [tsum_congr hn, ← ENNReal.ofReal_tsum_of_nonneg hnn hasSum_closedBlock_backward.summable,
    hasSum_closedBlock_backward.tsum_eq]

/-! ### The witness -/

/-- **The two directions of the lift divergence differ.** With `P` the base law `(1/2, 1/2)` of the
one-rule skeleton, `μ` the lifted law `(9/10, 1/20, 1/20)` of the closed-block lift, `U` the expand
map and `ι` the block-free embedding: `3.99 < KL(U_* μ ‖ P) < 4` and `1.71 < KL(ι_* P ‖ μ) < 1.72`.
-/
theorem closedBlock_divergence_witness (P₀ : stayWitness.ProdFun) (hP₀ : ∀ p, P₀ () p = 1 / 2)
    (μ₀ : (liftGraph stayWitness closedBlocks).ProdFun)
    (hμ₀ : ∀ e, μ₀ () e =
      Sum.elim (fun p : Bool => if p then 9 / 10 else 1 / 20) (fun _ => 1 / 20) e) :
    ∃ (hP : stayWitness.IsProperLaw P₀)
      (hμ : (liftGraph stayWitness closedBlocks).IsProperLaw μ₀),
      (399 / 100 : ℝ≥0∞) < InformationTheory.discDiv
          (fun σ => Measure.map (unfold stayWitness closedBlocks (R := ()))
            ((liftGraph stayWitness closedBlocks).derivationMeasure μ₀ hμ ()) {σ})
          (fun σ => stayWitness.derivationMeasure P₀ hP () {σ}) ∧
      InformationTheory.discDiv
          (fun σ => Measure.map (unfold stayWitness closedBlocks (R := ()))
            ((liftGraph stayWitness closedBlocks).derivationMeasure μ₀ hμ ()) {σ})
          (fun σ => stayWitness.derivationMeasure P₀ hP () {σ}) < 4 ∧
      (171 / 100 : ℝ≥0∞) < InformationTheory.discDiv
          (fun τ => Measure.map (embed stayWitness closedBlocks (R := ()))
            (stayWitness.derivationMeasure P₀ hP ()) {τ})
          (fun τ => (liftGraph stayWitness closedBlocks).derivationMeasure μ₀ hμ () {τ}) ∧
      InformationTheory.discDiv
          (fun τ => Measure.map (embed stayWitness closedBlocks (R := ()))
            (stayWitness.derivationMeasure P₀ hP ()) {τ})
          (fun τ => (liftGraph stayWitness closedBlocks).derivationMeasure μ₀ hμ () {τ}) <
        172 / 100 := by
  obtain ⟨hP, -⟩ := closedBlock_baseLaw hP₀
  obtain ⟨hμ, -⟩ := closedBlock_liftLaw hμ₀
  refine ⟨hP, hμ, ?_⟩
  rw [closedBlock_forward_divergence_eq hP₀ hμ₀ hP hμ,
    closedBlock_backward_divergence_eq hP₀ hμ₀ hP hμ]
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := log_closedBlock_bounds
  have ha1 := Real.log_two_gt_d9
  have ha2 := Real.log_two_lt_d9
  have hl1 : Real.log (1 / 20 / (1 / 2)) = Real.log (4 / 5) - 3 * Real.log 2 := by
    rw [show (1 / 20 / (1 / 2) : ℝ) = 4 / 5 / 2 ^ 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  have hl2 : Real.log (19 / 200) =
      Real.log (19 / 20) + Real.log (4 / 5) - 3 * Real.log 2 := by
    rw [show (19 / 200 : ℝ) = 19 / 20 * (4 / 5) / 2 ^ 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    ring
  have hl3 : Real.log 20 = 4 * Real.log 2 - Real.log (4 / 5) := by
    rw [show (20 : ℝ) = 2 ^ 4 / (4 / 5) by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    ring
  rw [hl1, hl2, hl3]
  have e399 : (399 / 100 : ℝ≥0∞) = ENNReal.ofReal (399 / 100) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have e171 : (171 / 100 : ℝ≥0∞) = ENNReal.ofReal (171 / 100) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have e172 : (172 / 100 : ℝ≥0∞) = ENNReal.ofReal (172 / 100) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have e4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := (ENNReal.ofReal_ofNat 4).symm
  rw [e399, e171, e172, e4]
  refine ⟨(ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith),
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith),
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith),
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)⟩

open PricedGrammars.DerivationLaw in
/-- The stay of the one-rule skeleton has one child occurrence, so a sum over its child occurrences
is the value at that one. -/
theorem sum_offspring_stayWitness_true {M : Type*} [AddCommMonoid M]
    (f : (S : Unit) × Fin (PricedGrammars.BlockLift.stayWitness.mult () Bool.true S) → M) :
    ∑ c, f c = f (Sigma.mk () (Fin.mk (0 : ℕ) Nat.zero_lt_one)) := by
  refine Finset.sum_eq_single _ (fun b _ hb => absurd ?_ hb)
    (fun h => absurd (Finset.mem_univ _) h)
  obtain ⟨S, i⟩ := b
  cases S
  have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp (i.isLt : i.val < 1))
  rw [hi]

open PricedGrammars.DerivationLaw in
/-- The derivation of the one-rule skeleton with `n` stays has `n + 1` production applications. -/
theorem nodeCount_chainDeriv (n : ℕ) : PricedGrammars.DerivationLaw.nodeCount
    (PricedGrammars.BlockLift.chainDeriv n) = n + (1 : ℕ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (nodeCount_node (G := stayWitness) (R := ()) true _).trans ?_
    rw [sum_offspring_stayWitness_true, ih]
    ring

open PricedGrammars.DerivationLaw in
/-- The derivation of the one-rule skeleton with `n` stays has `n + 1` nodes labelled by the rule.
-/
theorem visitCount_chainDeriv (n : ℕ) :
    PricedGrammars.Skeleton.Derivation.visitCount ()
    (PricedGrammars.BlockLift.chainDeriv n) = n + (1 : ℕ) := by
  rw [VisitationNeumann.visitCount_eq]
  induction n with
  | zero =>
    simp only [chainDeriv, ResidualLedger.visitCount]
    rw [Finset.sum_eq_zero fun c _ => c.2.elim0]
    simp
  | succ n ih =>
    rw [chainDeriv]
    simp only [ResidualLedger.visitCount]
    rw [sum_offspring_stayWitness_true, ih]
    simp only [if_true]
    ring

open PricedGrammars.DerivationLaw in
/-- On the one-rule skeleton the count of nodes labelled by the rule is the size. -/
theorem visitCount_chainDeriv_eq_nodeCount
    (τ : PricedGrammars.BlockLift.stayWitness.Derivation ()) :
    PricedGrammars.Skeleton.Derivation.visitCount () τ =
    PricedGrammars.DerivationLaw.nodeCount τ := by
  obtain ⟨n, rfl⟩ := exists_chainDeriv_eq τ
  rw [visitCount_chainDeriv, nodeCount_chainDeriv]

open PricedGrammars.DerivationLaw in
/-- Of the derivations of the one-rule skeleton, only the one with no stay has fewer than two
production applications. -/
theorem two_le_nodeCount_iff_ne_chainDeriv
    (τ : PricedGrammars.BlockLift.stayWitness.Derivation ()) : (2 : ℕ) ≤
    PricedGrammars.DerivationLaw.nodeCount τ ↔ τ ≠
    PricedGrammars.BlockLift.chainDeriv (0 : ℕ) := by
  obtain ⟨n, rfl⟩ := exists_chainDeriv_eq τ
  rw [nodeCount_chainDeriv, Ne, chainDeriv_injective.eq_iff]
  omega

open PricedGrammars.DerivationLaw in
/-- **The derivation `aⁿb` (`chainDeriv n`) of the one-rule skeleton has height `n + 1`**: `n`
self-references above the terminal production. -/
theorem height_chainDeriv (n : ℕ) : PricedGrammars.DerivationLaw.height
    (PricedGrammars.BlockLift.chainDeriv n) = n + (1 : ℕ) := by
  induction n with
  | zero =>
    exact le_antisymm
      ((height_node_le_succ _ _ 0).2 fun c => absurd c.2.isLt (by simp [stayWitness]))
      (Nat.one_le_iff_ne_zero.2 fun h => height_node_ne_zero _ _ h.le)
  | succ n ih =>
    refine le_antisymm ((height_node_le_succ _ _ (n + 1)).2 fun _ => ih.le) ?_
    change n + 1 + 1 ≤
      1 + (Finset.univ : Finset (Σ S : Unit, Fin (stayWitness.mult () true S))).sup
        fun _ => height (BlockLift.chainDeriv n)
    rw [Finset.sup_const ⟨⟨(), ⟨0, by simp [stayWitness]⟩⟩, Finset.mem_univ _⟩, ih]
    omega

end BlockLift

end PricedGrammars

end ClosedBlockDivergence

section ClosedBlockPushforward

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace BlockLift

open Skeleton

/-- **The masses of the expanded lifted law.** The pushforward along the expand map of the lifted
law `(9/10, 1/20, 1/20)` of the closed-block lift gives the derivation of the one-rule skeleton with
`n` nodes the mass `1/20` when `n = 1` and `(19/200)(9/10)^(n - 2)` when `n ≥ 2`. The derivation
with `n` nodes is `aⁿ⁻¹b` (`BlockLift.nodeCount_chainDeriv`). -/
theorem closedBlock_pushforward_singleton
    {μ₀ : (liftGraph stayWitness closedBlocks).ProdFun}
    (hμ₀ : ∀ e, μ₀ () e =
      Sum.elim (fun p : Bool => if p then 9 / 10 else 1 / 20) (fun _ => 1 / 20) e)
    (hμ : (liftGraph stayWitness closedBlocks).IsProperLaw μ₀) (τ : stayWitness.Derivation ()) :
    Measure.map (unfold stayWitness closedBlocks (R := ()))
        ((liftGraph stayWitness closedBlocks).derivationMeasure μ₀ hμ ()) {τ} =
      ENNReal.ofReal (if PricedGrammars.DerivationLaw.nodeCount τ = 1 then 1 / 20
        else 19 / 200 * (9 / 10) ^ (PricedGrammars.DerivationLaw.nodeCount τ - 2)) := by
  obtain ⟨n, rfl⟩ := chainDeriv_bijective.2 τ
  rw [nodeCount_chainDeriv]
  cases n with
  | zero =>
    rw [map_unfold_chainDeriv_zero, derivationMeasure_liftChain hμ₀]
    norm_num
  | succ n =>
    rw [map_unfold_chainDeriv_succ, derivationMeasure_liftChain hμ₀,
      derivationMeasure_liftChain hμ₀, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [if_neg (by omega), show n + 1 + 1 - 2 = n by omega]
    congr 1
    norm_num
    ring

/-- **The expanded lifted law has no pricing form.** The lifted law `(9/10, 1/20, 1/20)` of the
closed-block lift is proper, and for all proper rows `Q` of the one-rule skeleton, subcritical or
not, some derivation has a mass under the pushforward of the lifted law along the expand map other
than its mass under `Q`. -/
theorem closedBlock_pushforward_not_singleton_eq_prob
    {μ₀ : (liftGraph stayWitness closedBlocks).ProdFun}
    (hμ₀ : ∀ e, μ₀ () e =
      Sum.elim (fun p : Bool => if p then 9 / 10 else 1 / 20) (fun _ => 1 / 20) e) :
    ∃ hμ : (liftGraph stayWitness closedBlocks).IsProperLaw μ₀,
      ∀ Q : stayWitness.ProdFun, stayWitness.IsProperLaw Q →
        ¬ ∀ τ, Measure.map (unfold stayWitness closedBlocks (R := ()))
            ((liftGraph stayWitness closedBlocks).derivationMeasure μ₀ hμ ()) {τ} =
              ENNReal.ofReal (τ.prob Q) := by
  refine ⟨(closedBlock_liftLaw hμ₀).1, fun Q hQ h => ?_⟩
  have h0 := h (chainDeriv 0)
  have h1 := h (chainDeriv 1)
  rw [map_unfold_chainDeriv_zero, derivationMeasure_liftChain hμ₀, prob_chainDeriv] at h0
  rw [map_unfold_chainDeriv_succ, derivationMeasure_liftChain hμ₀,
    derivationMeasure_liftChain hμ₀, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    prob_chainDeriv] at h1
  have hb := (ENNReal.ofReal_eq_ofReal_iff (by norm_num)
    (mul_nonneg (pow_nonneg (hQ.1 () true) _) (hQ.1 () false))).1 h0
  have ha := (ENNReal.ofReal_eq_ofReal_iff (by norm_num)
    (mul_nonneg (pow_nonneg (hQ.1 () true) _) (hQ.1 () false))).1 h1
  have hs : Q () true + Q () false = 1 := by
    rw [← sum_production_stayWitness (fun p => Q () p)]
    exact hQ.2 ()
  norm_num at hb ha
  rw [← hb] at ha hs
  linarith

end BlockLift

end PricedGrammars

end ClosedBlockPushforward
