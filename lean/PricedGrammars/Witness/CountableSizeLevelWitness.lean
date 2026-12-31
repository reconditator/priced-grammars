/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Countable.ComputablePresentation
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.PSeries
import PricedGrammars.Classical.Computability.EventSequence
import PricedGrammars.Countable.ExpectedChargeReach
import PricedGrammars.Countable.ThresholdRate
import PricedGrammars.Witness.CountableEventSizeWitness

/-!
# A spine with a loop at every rule: finite expected size where the start reaches every rule

The skeleton is `R_t → ⟨R_{t+1}⟩⟨C_t⟩ | a`, `C_t → ⟨C_t⟩ | a`: a spine that at each rule throws off
a loop. The start `R_0` reaches every rule. An event sequence `ev` sets the law and nothing else:
`R_t` is reached from `R_0` with probability `1 / (t + 1)²`, and the loop at `C_t` has expected size
`(t + 2)²` at an event and `2` otherwise. An event at `t` so adds one to the expected size from
`R_0`, and the other stages add a finite sum. The expected size is finite exactly when there are
finitely many events, and "finitely many events" is `Σ⁰₂`-complete.

## Main definitions

* `CountableSkeleton.SpineLoopWitness.spineLoops` — the skeleton.
* `CountableSkeleton.SpineLoopWitness.spineLaw` — the law of an event sequence.
* `CountableSkeleton.SpineLoopWitness.spinePresentation` — its computable presentation.

## Main results

* `SpineLoopWitness.reach_spineLoops` — the start reaches every rule.
* `SpineLoopWitness.expectedSize_spineLaw` — the expected size from the start as a sum over the
  stages.
* `SpineLoopWitness.expectedSize_spineLaw_ne_top_iff` — it is finite exactly when there are finitely
  many events.
* `SpineLoopWitness.exists_isSigmaComplete_hasFiniteExpectedSize` — finite expected size at the
  start and at every rule, safety, and finite expected charge at the unit charge are
  `Σ⁰₂`-complete.

## Modeling decisions

* **One skeleton for every program.** The program enters through the probabilities alone, which are
  rational, positive and computed exactly.
* The rules are `ℕ ⊕ ℕ`: the spine rule `R_t` is `Sum.inl t`, the loop rule `C_t` is `Sum.inr t`.

## Scope

* The expected size is computed from `R_0` only; at the other rules only its finiteness is read,
  through reachability.

## Tags

witness, countable skeleton, expected size, safe law, arithmetical hierarchy
-/

@[expose] public section

open Nat.Partrec ArithmeticalHierarchy
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SpineLoopWitness

open EventChainWitness (tsum_single_mul)

variable {α : Type*} [Primcodable α]

/-- The references of the passing productions: `R_t → ⟨R_{t+1}⟩⟨C_t⟩`, `C_t → ⟨C_t⟩`. -/
noncomputable def spineMult : ℕ ⊕ ℕ → (ℕ ⊕ ℕ) →₀ ℕ
  | Sum.inl t => Finsupp.single (Sum.inl (t + 1)) 1 + Finsupp.single (Sum.inr t) 1
  | Sum.inr t => Finsupp.single (Sum.inr t) 1

/-- **The spine with loops**: `R_t → ⟨R_{t+1}⟩⟨C_t⟩ | a`, `C_t → ⟨C_t⟩ | a`. The skeleton does
not depend on the event sequence. -/
noncomputable abbrev spineLoops : CountableSkeleton (ℕ ⊕ ℕ) where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R b := bif b then spineMult R else 0

/-- The start `R_0` reaches every rule. Here the skeleton is the spine with loops. -/
theorem reach_spineLoops (R : ℕ ⊕ ℕ) : spineLoops.Reach (Sum.inl 0) R := by
  have h : ∀ t, spineLoops.Reach (Sum.inl 0) (Sum.inl t) := fun t ↦ by
    induction t with
    | zero => exact Relation.ReflTransGen.refl
    | succ t ih => exact ih.tail ⟨true, by simp [spineMult]⟩
  rcases R with t | t
  · exact h t
  · exact (h t).tail ⟨true, by simp [spineMult]⟩

/-- Every rule is productive. Here the skeleton is the spine with loops. -/
theorem productive_spineLoops : spineLoops.Productive := fun _ ↦
  .step false fun _ h ↦ absurd rfl h

/-- Every production has at most two references. Here the skeleton is the spine with loops. -/
theorem refsBoundedBy_two_spineLoops : spineLoops.RefsBoundedBy 2 := by
  intro R b
  cases b
  · simp [refCount]
  · rcases R with t | t <;> simp [refCount, spineMult, Finsupp.degree_single]

/-- The expected size of the loop at `C_t`: `(t + 2)²` at an event, `2` otherwise. -/
def loopSize (ev : ℕ → Bool) (t : ℕ) : ℕ := bif ev t then (t + 2) * (t + 2) else 2

/-- The denominator of the passing probability at a rule. -/
def passDen (ev : ℕ → Bool) : ℕ ⊕ ℕ → ℕ
  | Sum.inl t => (t + 2) * (t + 2)
  | Sum.inr t => loopSize ev t

/-- The numerator of the passing probability at a rule. -/
def passNum (ev : ℕ → Bool) : ℕ ⊕ ℕ → ℕ
  | Sum.inl t => (t + 1) * (t + 1)
  | Sum.inr t => loopSize ev t - 1

/-- The loop has expected size at least two. -/
theorem two_le_loopSize (ev : ℕ → Bool) (t : ℕ) : 2 ≤ loopSize ev t := by
  unfold loopSize
  cases ev t
  · exact le_rfl
  · exact (by omega : 2 ≤ t + 2).trans (Nat.le_mul_of_pos_left _ (by omega))

/-- The passing probability is below one. -/
theorem passNum_lt (ev : ℕ → Bool) (R : ℕ ⊕ ℕ) : passNum ev R < passDen ev R := by
  rcases R with t | t
  · exact Nat.mul_lt_mul'' (by omega) (by omega)
  · have := two_le_loopSize ev t
    simp only [passNum, passDen]; omega

/-- The passing probability is positive. -/
theorem passNum_pos (ev : ℕ → Bool) (R : ℕ ⊕ ℕ) : 0 < passNum ev R := by
  rcases R with t | t
  · exact Nat.mul_pos (by omega) (by omega)
  · have := two_le_loopSize ev t
    simp only [passNum]; omega

/-- The rows of the law of an event sequence: pass with probability `passNum / passDen`, stop with
the rest. -/
noncomputable def spineRows (ev : ℕ → Bool) : ∀ R, spineLoops.Production R → ℝ≥0∞ := fun R b ↦
  (((bif b then passNum ev R else passDen ev R - passNum ev R) : ℕ) : ℝ≥0∞) / (passDen ev R : ℕ)

/-- The denominator is not zero. -/
theorem passDen_ne_zero (ev : ℕ → Bool) (R : ℕ ⊕ ℕ) : ((passDen ev R : ℕ) : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.2 (by have := passNum_lt ev R; omega)

/-- The rows of the law of an event sequence sum to one. -/
theorem tsum_spineRows (ev : ℕ → Bool) (R : ℕ ⊕ ℕ) : ∑' b : Bool, spineRows ev R b = 1 := by
  rw [tsum_bool]
  simp only [spineRows, cond_false, cond_true]
  rw [← ENNReal.add_div, ← Nat.cast_add, Nat.sub_add_cancel (passNum_lt ev R).le]
  exact ENNReal.div_self (passDen_ne_zero ev R) (ENNReal.natCast_ne_top _)

/-- **The law of an event sequence on the spine with loops**: `R_t` passes with probability
`((t + 1) / (t + 2))²`, and the loop at `C_t` has expected size `(t + 2)²` at an event, `2`
otherwise. -/
noncomputable def spineLaw (ev : ℕ → Bool) : spineLoops.ProperLaw where
  productionLaw R := (⟨fun b : Bool ↦ spineRows ev R b,
    ENNReal.summable.hasSum_iff.2 (tsum_spineRows ev R)⟩ : PMF Bool)

/-- The law of an event sequence on the spine with loops is strictly positive. -/
theorem isPositiveLaw_spineLaw (ev : ℕ → Bool) : IsPositiveLaw (spineLaw ev) := by
  intro R b
  change 0 < spineRows ev R b
  refine ENNReal.div_pos (Nat.cast_ne_zero.2 ?_) (ENNReal.natCast_ne_top _)
  have h1 := passNum_lt ev R
  have h2 := passNum_pos ev R
  cases b
  · simp only [cond_false]; omega
  · simp only [cond_true]; omega

/-- The mean matrix of the law of an event sequence on the spine with loops, applied to a vector
`y`: the value at `R_t` is the passing probability there times `y(R_{t+1}) + y(C_t)`, and at `C_t`
the passing probability there times `y(C_t)`. -/
theorem meanMatrix_smul_spineLaw (ev : ℕ → Bool) (y : ℕ ⊕ ℕ → ℝ≥0∞) (R : ℕ ⊕ ℕ) :
    (spineLoops.meanMatrix (spineLaw ev).rows • y) R =
      (passNum ev R : ℝ≥0∞) / (passDen ev R : ℕ) *
        Sum.elim (fun t ↦ y (Sum.inl (t + 1)) + y (Sum.inr t)) (fun t ↦ y (Sum.inr t)) R := by
  rw [meanMatrix_smul_apply_eq_tsum_tsum]
  change ∑' (b : Bool), ∑' S, spineRows ev R b *
    (((bif b then spineMult R else 0 : (ℕ ⊕ ℕ) →₀ ℕ) S : ℕ) : ℝ≥0∞) * y S = _
  rw [tsum_bool]
  simp only [cond_false, cond_true, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero,
    zero_mul, tsum_zero, zero_add, mul_assoc, ENNReal.tsum_mul_left]
  change (passNum ev R : ℝ≥0∞) / (passDen ev R : ℕ) * _ = _
  congr 1
  rcases R with t | t
  · simp only [spineMult, Finsupp.add_apply, Nat.cast_add, add_mul, ENNReal.tsum_add,
      tsum_single_mul, Sum.elim_inl]
  · simp only [spineMult, tsum_single_mul, Sum.elim_inr]

/-- The equation of the expected size at a rule. Here the law is that of an event sequence on the
spine with loops. -/
theorem expectedSize_spineLaw_eq (ev : ℕ → Bool) (R : ℕ ⊕ ℕ) :
    spineLoops.expectedSize (spineLaw ev).rows R = 1 + (passNum ev R : ℝ≥0∞) / (passDen ev R : ℕ) *
      Sum.elim (fun t ↦ spineLoops.expectedSize (spineLaw ev).rows (Sum.inl (t + 1)) +
        spineLoops.expectedSize (spineLaw ev).rows (Sum.inr t))
        (fun t ↦ spineLoops.expectedSize (spineLaw ev).rows (Sum.inr t)) R := by
  rw [← meanMatrix_smul_spineLaw]
  exact congrFun (NonnegKernel.potential_eq _ _) R

/-- The probability `1 / (t + 1)²` with which `R_t` is reached from `R_0`. -/
noncomputable def reachMass (t : ℕ) : ℝ≥0∞ := (((t + 1) * (t + 1) : ℕ) : ℝ≥0∞)⁻¹

/-- `reachMass t` is the inverse of `(t + 1)²`. -/
theorem reachMass_mul (t : ℕ) : reachMass t * (((t + 1) * (t + 1) : ℕ) : ℝ≥0∞) = 1 :=
  ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    (ENNReal.natCast_ne_top _)

/-- Passing at `R_t` takes the mass at `t` to the mass at `t + 1`. -/
theorem reachMass_mul_pass (ev : ℕ → Bool) (t : ℕ) :
    reachMass t * ((passNum ev (Sum.inl t) : ℝ≥0∞) / (passDen ev (Sum.inl t) : ℕ)) =
      reachMass (t + 1) := by
  rw [div_eq_mul_inv, ← mul_assoc]
  change reachMass t * (((t + 1) * (t + 1) : ℕ) : ℝ≥0∞) * _ = _
  rw [reachMass_mul, one_mul]
  rfl

/-- What stage `t` adds to the expected size: the visit to `R_t`, and the loop at `C_t`. -/
noncomputable def stageSize (ev : ℕ → Bool) (t : ℕ) : ℝ≥0∞ :=
  reachMass t + reachMass (t + 1) * (loopSize ev t : ℕ)

/-- The loop size solves the equation of the expected size at `C_t`. -/
theorem loop_eq (ev : ℕ → Bool) (t : ℕ) : 1 + (passNum ev (Sum.inr t) : ℝ≥0∞) /
    (passDen ev (Sum.inr t) : ℕ) * (loopSize ev t : ℕ) = (loopSize ev t : ℕ) := by
  have h := two_le_loopSize ev t
  change 1 + ((loopSize ev t - 1 : ℕ) : ℝ≥0∞) / (loopSize ev t : ℕ) * _ = _
  rw [ENNReal.div_mul_cancel (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top _),
    ← Nat.cast_one, ← Nat.cast_add]
  congr 1; omega

/-- The expected size at `C_t` is at least the loop size. Here the law is that of an event sequence
on the spine with loops. -/
theorem loopSize_le (ev : ℕ → Bool) (t : ℕ) :
    (loopSize ev t : ℝ≥0∞) ≤ spineLoops.expectedSize (spineLaw ev).rows (Sum.inr t) := by
  have h := expectedSize_spineLaw_eq ev (Sum.inr t)
  simp only [Sum.elim_inr] at h
  set e := spineLoops.expectedSize (spineLaw ev).rows (Sum.inr t)
  by_cases htop : e = ⊤
  · rw [htop]; exact le_top
  have h2 := two_le_loopSize ev t
  have hL : (0 : ℝ) < (loopSize ev t : ℕ) := by exact_mod_cast (by omega)
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top (ENNReal.div_ne_top
    (ENNReal.natCast_ne_top _) (passDen_ne_zero ev _)) htop), ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hr
  change e.toReal = 1 + ((loopSize ev t - 1 : ℕ) : ℝ) / (loopSize ev t : ℕ) * e.toReal at hr
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hr
  have he : e.toReal = (loopSize ev t : ℕ) := by
    field_simp at hr
    linarith
  rw [← ENNReal.ofReal_toReal htop, he, ENNReal.ofReal_natCast]

/-- **The expected size from the start is the sum of the stages.** Here the law is that of an event
sequence on the spine with loops. -/
theorem expectedSize_spineLaw (ev : ℕ → Bool) :
    spineLoops.expectedSize (spineLaw ev).rows (Sum.inl 0) = ∑' t, stageSize ev t := by
  apply le_antisymm
  · let y : ℕ ⊕ ℕ → ℝ≥0∞ := Sum.elim
      (fun t ↦ (((t + 1) * (t + 1) : ℕ) : ℝ≥0∞) * ∑' k, stageSize ev (t + k))
      (fun t ↦ (loopSize ev t : ℕ))
    have hy : 1 + spineLoops.meanMatrix (spineLaw ev).rows • y ≤ y := by
      intro R
      rw [Pi.add_apply, Pi.one_apply, meanMatrix_smul_spineLaw]
      rcases R with t | t
      · refine le_of_eq ?_
        simp only [y, Sum.elim_inl, Sum.elim_inr]
        have h1 : ∑' k, stageSize ev (t + k) = stageSize ev t + ∑' k, stageSize ev (t + 1 + k) := by
          rw [tsum_eq_zero_add' ENNReal.summable]
          simp only [add_zero]
          congr 1
          exact tsum_congr fun k ↦ by rw [add_assoc t 1 k, add_comm 1 k]
        have hp : (passNum ev (Sum.inl t) : ℝ≥0∞) / (passDen ev (Sum.inl t) : ℕ) =
            (((t + 1) * (t + 1) : ℕ) : ℝ≥0∞) * reachMass (t + 1) := by
          rw [← reachMass_mul_pass ev t, ← mul_assoc, mul_comm _ (reachMass t), reachMass_mul,
            one_mul]
        rw [h1, stageSize, hp]
        have hu := reachMass_mul t
        have hv := reachMass_mul (t + 1)
        generalize (((t + 1) * (t + 1) : ℕ) : ℝ≥0∞) = A at hu ⊢
        generalize (((t + 1 + 1) * (t + 1 + 1) : ℕ) : ℝ≥0∞) = B at hv ⊢
        generalize reachMass t = u at hu ⊢
        generalize reachMass (t + 1) = v at hv ⊢
        generalize ∑' k, stageSize ev (t + 1 + k) = X
        generalize ((loopSize ev t : ℕ) : ℝ≥0∞) = L
        calc 1 + A * v * (B * X + L) = 1 + A * v * L + A * X * (v * B) := by ring
          _ = u * A + A * v * L + A * X := by rw [hu, hv, mul_one]
          _ = A * (u + v * L + X) := by ring
      · exact (loop_eq ev t).le
    have := NonnegKernel.potential_le_of_le _ hy (Sum.inl 0)
    refine this.trans (le_of_eq ?_)
    simp [y]
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    suffices h : ∀ N, ∑ t ∈ Finset.range N, stageSize ev t +
        reachMass N * spineLoops.expectedSize (spineLaw ev).rows (Sum.inl N) ≤
          spineLoops.expectedSize (spineLaw ev).rows (Sum.inl 0) from le_self_add.trans (h N)
    intro N
    induction N with
    | zero => simp [reachMass]
    | succ N ih =>
      refine le_trans ?_ ih
      rw [Finset.sum_range_succ, add_assoc]
      refine add_le_add_right ?_ _
      conv_rhs => rw [expectedSize_spineLaw_eq]
      rw [Sum.elim_inl, mul_add, mul_one, ← mul_assoc, reachMass_mul_pass, stageSize, add_assoc,
        mul_add, add_comm (reachMass (N + 1) * _) (reachMass (N + 1) * _)]
      gcongr
      exact loopSize_le ev N

/-- The masses `1 / (t + 1)²` have a finite sum. -/
theorem tsum_reachMass_ne_top : ∑' t, reachMass t ≠ ⊤ := by
  have h : ∀ t, reachMass t = ENNReal.ofReal (1 / ((t + 1 : ℕ) : ℝ) ^ 2) := fun t ↦ by
    rw [reachMass, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← Nat.cast_pow,
      ENNReal.ofReal_natCast, sq]
  simp only [h]
  exact ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).tsum_ofReal_ne_top

/-- **The expected size from `R_0` is finite exactly when there are finitely many events.** Here the
law is that of an event sequence on the spine with loops. -/
theorem expectedSize_spineLaw_ne_top_iff (ev : ℕ → Bool) :
    spineLoops.expectedSize (spineLaw ev).rows (Sum.inl 0) ≠ ⊤ ↔ {t | ev t = true}.Finite := by
  rw [expectedSize_spineLaw]
  constructor
  · intro h
    by_contra hinf
    have := (show {t | ev t = true}.Infinite from hinf).to_subtype
    refine h (top_unique ?_)
    calc (⊤ : ℝ≥0∞) = ∑' _ : {t | ev t = true}, (1 : ℝ≥0∞) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ ≤ ∑' t : {t | ev t = true}, stageSize ev t := ENNReal.tsum_le_tsum fun t ↦ by
          refine le_trans (le_of_eq ?_) le_add_self
          rw [loopSize, show ev t = true from t.2, cond_true]
          exact (reachMass_mul (t + 1)).symm
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
  · intro hfin
    have hle : ∀ t, stageSize ev t ≤ (reachMass t + 2 * reachMass (t + 1)) +
        (if t ∈ hfin.toFinset then 1 else 0) := fun t ↦ by
      rw [stageSize, loopSize]
      cases ht : ev t
      · rw [cond_false, mul_comm]; exact le_self_add
      · rw [cond_true, if_pos (by simpa using ht), reachMass_mul (t + 1)]
        gcongr; exact le_self_add
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left,
      tsum_eq_sum (s := hfin.toFinset) fun k hk ↦ if_neg hk]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨tsum_reachMass_ne_top,
      ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top tsum_reachMass_ne_top
        (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1) _))⟩, ?_⟩
    exact ENNReal.sum_ne_top.2 fun k _ ↦ by split_ifs; simp

/-- The spine with loops is computably presented, over any parameter type. -/
noncomputable def spinePresentation (α : Type*) [Primcodable α] :
    ComputablePresentation fun _ : α ↦ spineLoops where
  refLists _ R := [[], Sum.elim (fun t ↦ [Sum.inl (t + 1), Sum.inr t]) (fun t ↦ [Sum.inr t]) R]
  computable_rows := by
    have hl : Computable₂ fun (_ : α × (ℕ ⊕ ℕ)) (t : ℕ) ↦ (Sum.inl (t + 1) : ℕ ⊕ ℕ) :=
      (Computable.sumInl.comp (Computable.succ.comp Computable.snd)).to₂
    have hr : Computable₂ fun (_ : α × (ℕ ⊕ ℕ)) (t : ℕ) ↦ (Sum.inr t : ℕ ⊕ ℕ) :=
      (Computable.sumInr.comp Computable.snd).to₂
    have h1 : Computable fun y : (α × (ℕ ⊕ ℕ)) × ℕ ↦ ([Sum.inr y.2] : List (ℕ ⊕ ℕ)) :=
      Computable.list_cons.comp hr (Computable.const [])
    refine (Computable.list_cons.comp (Computable.const []) (Computable.list_cons.comp
      ((Computable.sumCasesOn (f := fun x : α × (ℕ ⊕ ℕ) ↦ x.2) Computable.snd
        (Computable.list_cons.comp hl h1).to₂ h1.to₂).of_eq
          (g := fun x : α × (ℕ ⊕ ℕ) ↦ Sum.elim (fun t ↦ [Sum.inl (t + 1), Sum.inr t])
            (fun t ↦ [Sum.inr t]) x.2) fun x ↦ ?_) (Computable.const []))).to₂
    rcases x with ⟨a, t | t⟩ <;> rfl
  prodEquiv _ _ := finTwoEquiv.symm
  mult_eq _ R p := by
    rcases R with t | t <;> cases p
    · rfl
    · change spineMult (Sum.inl t) =
        ([Sum.inl (t + 1), Sum.inr t].map fun S ↦ Finsupp.single S 1).sum
      simp [spineMult]
    · rfl
    · change spineMult (Sum.inr t) = ([Sum.inr t].map fun S ↦ Finsupp.single S 1).sum
      simp [spineMult]

/-- The rows of the law of an event sequence on the spine with loops are computable, for a
computable family of event sequences. -/
theorem isComputableRow_spineLaw {ev : α → ℕ → Bool} (hev : Computable₂ ev) :
    (spinePresentation α).IsComputableRow fun a ↦ (spineLaw (ev a)).rows := by
  have hsq : ∀ k : ℕ, Computable fun t : ℕ ↦ (t + k) * (t + k) := fun k ↦
    Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const k))
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const k))
  have hL : Computable₂ fun a t ↦ loopSize (ev a) t :=
    (Computable.cond hev ((hsq 2).comp Computable.snd) (Computable.const 2)).to₂
  have hD : Computable₂ fun a R ↦ passDen (ev a) R := by
    refine (Computable.sumCasesOn (f := fun x : α × (ℕ ⊕ ℕ) ↦ x.2) Computable.snd
      ((hsq 2).comp Computable.snd).to₂
      (hL.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂).of_eq fun x ↦ ?_
    rcases x with ⟨a, t | t⟩ <;> rfl
  have hN : Computable₂ fun a R ↦ passNum (ev a) R := by
    refine (Computable.sumCasesOn (f := fun x : α × (ℕ ⊕ ℕ) ↦ x.2) Computable.snd
      ((hsq 1).comp Computable.snd).to₂
      (Primrec.nat_sub.to_comp.comp (hL.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (Computable.const 1)).to₂).of_eq fun x ↦ ?_
    rcases x with ⟨a, t | t⟩ <;> rfl
  have hD' : Computable fun x : α × ((ℕ ⊕ ℕ) × ℕ) ↦ passDen (ev x.1) x.2.1 :=
    hD.comp Computable.fst (Computable.fst.comp Computable.snd)
  have hN' : Computable fun x : α × ((ℕ ⊕ ℕ) × ℕ) ↦ passNum (ev x.1) x.2.1 :=
    hN.comp Computable.fst (Computable.fst.comp Computable.snd)
  refine ⟨fun a y ↦ some (bif decide (y.2 = 0) then passDen (ev a) y.1 - passNum (ev a) y.1 else
    passNum (ev a) y.1, passDen (ev a) y.1 - 1), (Computable.option_some.comp ((Computable.cond
      (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0))
      (Primrec.nat_sub.to_comp.comp hD' hN') hN').pair
        (Primrec.nat_sub.to_comp.comp hD' (Computable.const 1)))).to₂, fun a R b ↦ ?_⟩
  have h1 : (((passDen (ev a) R - 1 : ℕ) : ℝ≥0∞) + 1) = (passDen (ev a) R : ℕ) := by
    have := passNum_lt (ev a) R
    exact_mod_cast (by omega : passDen (ev a) R - 1 + 1 = passDen (ev a) R)
  cases b
  · change spineRows (ev a) R false = ENNReal.ofFracCode
      (some (passDen (ev a) R - passNum (ev a) R, passDen (ev a) R - 1))
    rw [ENNReal.ofFracCode_some, h1]; rfl
  · change spineRows (ev a) R true = ENNReal.ofFracCode
      (some (passNum (ev a) R, passDen (ev a) R - 1))
    rw [ENNReal.ofFracCode_some, h1]; rfl

/-- **Finite expected size and safety are `Σ⁰₂`-complete with the start reaching every rule.** The
spine with loops, a computably presented productive skeleton with at most two references per
production, whose start reaches every rule, carries a family of strictly positive proper laws with
computable rows for which "the expected size is finite at the start", "at every rule", "the law is
safe" and "the expected charge is finite at every rule", at the unit charge, are each
`Σ⁰₂`-complete. -/
theorem exists_isSigmaComplete_hasFiniteExpectedSize : ∃ Q : Code → spineLoops.ProperLaw,
    ((∀ R, spineLoops.Reach (Sum.inl 0) R) ∧ spineLoops.Productive ∧ spineLoops.RefsBoundedBy 2) ∧
    (∀ c, IsPositiveLaw (Q c)) ∧
    (spinePresentation Code).IsComputableRow (fun c ↦ (Q c).rows) ∧
    IsSigmaComplete 2 (fun c ↦ spineLoops.expectedSize (Q c).rows (Sum.inl 0) ≠ ⊤) ∧
    IsSigmaComplete 2 (fun c ↦ spineLoops.HasFiniteExpectedSize (Q c).rows) ∧
    IsSigmaComplete 2 (fun c ↦ spineLoops.IsSafeLaw (Q c)) ∧
    IsSigmaComplete 2 (fun c ↦ spineLoops.HasFiniteExpectedCharge spineLoops.unitCharge
      (Q c).rows) := by
  obtain ⟨ev, hev, he⟩ := exists_events_infinite_iff_forall_eval_dom
  have h1 := fun c ↦ expectedSize_spineLaw_ne_top_iff (ev c)
  have h2 := fun c ↦ (hasFiniteExpectedSize_iff_of_reach (isPositiveLaw_spineLaw (ev c))
    reach_spineLoops).trans (h1 c)
  refine ⟨fun c ↦ spineLaw (ev c), ⟨reach_spineLoops, productive_spineLoops,
    refsBoundedBy_two_spineLoops⟩, fun c ↦ isPositiveLaw_spineLaw _, isComputableRow_spineLaw hev,
    isSigmaComplete_of_iff_finite he h1, isSigmaComplete_of_iff_finite he h2,
    isSigmaComplete_of_iff_finite he fun c ↦
      (and_iff_right (isPositiveLaw_spineLaw _)).trans (h2 c),
    isSigmaComplete_of_iff_finite he fun c ↦ ?_⟩
  simp only [HasFiniteExpectedCharge, expectedCharge_unitCharge]
  exact h2 c

end SpineLoopWitness

end CountableSkeleton

end PricedGrammars
