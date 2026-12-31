/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import PricedGrammars.Countable.AutomatonCopy
public import PricedGrammars.Countable.Lumping
public import PricedGrammars.Witness.CountableExactnessTestWitness
import Mathlib.Algebra.Order.Ring.Star

/-!
# The capped node counter is no row-by-row lumping of the uncapped one

On `R → a | ⟨R⟩⟨R⟩` with the law `(1/2, 1/2)`, the uncapped node counter
(`CountableSkeleton.LabeledCopy.sizeTable`) has a copy `⟨R, n⟩` per size `n`, and its named-law
rows at a copy are the law's rows conditioned on the size class. Capping the sizes at `3` sends
the copies `⟨R, 3⟩` and `⟨R, 5⟩` to the same capped copy, but their rows put different mass on the
class counts "two children of size class `1`": the copy `⟨R, 3⟩` puts positive mass there (its
only children are two leaves), the copy `⟨R, 5⟩` none (its children's sizes sum to `4`, so one
has size `3`). So capping is no lumping of the uncapped counter's rows, onto any skeleton and any
rows on the capped copies (`CountableSkeleton.IsLumpingOf`); in particular not onto the capped
counter's.

## Main definitions

* `CountableSkeleton.CappedCounterWitness.binaryLoop` — the skeleton `R → a | ⟨R⟩⟨R⟩` on `Unit`.
* `CountableSkeleton.CappedCounterWitness.halfLaw` — the law `(1/2, 1/2)`.
* `CountableSkeleton.CappedCounterWitness.capThree` — the capping map on the copies.

## Main results

* `CountableSkeleton.CappedCounterWitness.lumpedRow_three_ne_zero`,
  `CountableSkeleton.CappedCounterWitness.lumpedRow_five_eq_zero` — the masses of the class counts
  "two children of class `1`" at the copies of sizes `3` and `5`.
* `CountableSkeleton.CappedCounterWitness.not_isLumpingOf_capThree` — capping at `3` is no
  lumping of the uncapped counter's rows, for any start weight.

## Modeling decisions

* Productions are `Bool` (`false` is `a`, `true` the binary production).
* The uncapped counter's rows are read on the whole rooted labelled copy
  (`CountableSkeleton.extinctionDualRows` of the size table); its constrained grammar is the live
  part of the same rows, so the failure is the same there.

## Scope

This module is a witness: one hand-built skeleton; nothing here is a result about every grammar.

## Tags

witness, node counter, capped counter, lumping, labelled copy
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace CappedCounterWitness

open LabeledCopy

/-- **The binary loop** `R → a | ⟨R⟩⟨R⟩`: production `false` is the terminal `a`, production `true`
references `R` twice; it is the skeleton `CountableSkeleton.ExactnessTestWitness.binarySkeleton`. -/
abbrev binaryLoop : CountableSkeleton Unit := ExactnessTestWitness.binarySkeleton

/-- **The law `(1/2, 1/2)`.** -/
def halfLaw : binaryLoop.ProperLaw where
  productionLaw _ := PMF.uniformOfFintype Bool

theorem halfLaw_rows (b : Bool) : halfLaw.rows () b = 2⁻¹ := by
  change PMF.uniformOfFintype Bool b = _
  rw [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]

/-- The copies of the node counter. -/
abbrev Copy := Option (Σ _ : Unit, ℕ)

/-- **Capping at `3`**: the copy `⟨R, n⟩` goes to `⟨R, min n 3⟩`, the root to the root. -/
def capThree : Copy → Copy := Option.map fun x => ⟨(), min x.2 3⟩

/-- The rooted labelled copy by the sizes. -/
abbrev counterCopy := rootedCopy binaryLoop (fun _ => ℕ) ()

/-- The size of a capped copy (`0` at the root). -/
def classSize : Copy → ℕ := fun y => y.elim 0 fun x => x.2

/-- The class counts "two children of size class `1`". -/
def twoLeaves : Copy →₀ ℕ := Finsupp.single (some ⟨(), 1⟩) 2

open Classical in
/-- **The mass of a class-count vector** at a copy: the uncapped counter's named-law rows summed
over the productions whose capped reference multiset is the vector. -/
def lumpedRow (f : ℕ → ℝ≥0∞) (x : Copy) (c : Copy →₀ ℕ) : ℝ≥0∞ :=
  ∑' e, (if (counterCopy.mult x e).mapDomain capThree = c then
    counterCopy.extinctionDualRows (sizeTable binaryLoop halfLaw.rows () f) x e else 0)

/-- A weighted sum over the reference multiset of a replicated production is a sum over its
references. -/
theorem sum_copyMult_mul {R : Unit} (e : ReplicatedProduction binaryLoop (fun _ => ℕ) R)
    (g : Copy → ℕ) :
    (copyMult binaryLoop (fun _ => ℕ) e).sum (fun y k => k * g y) =
      ∑ z, g (refTarget binaryLoop (fun _ => ℕ) e z) := by
  rw [copyMult, ← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  exact Finset.sum_congr rfl fun z _ => by rw [Finsupp.sum_single_index (zero_mul _), one_mul]

/-- **No production of the copy of size `5` has capped reference multiset "two leaves"** among those
of nonzero row. -/
theorem lumpedRow_five_eq_zero (f : ℕ → ℝ≥0∞) : lumpedRow f (some ⟨(), 5⟩) twoLeaves = 0 := by
  classical
  refine ENNReal.tsum_eq_zero.mpr fun e => ?_
  split_ifs with hc
  · rw [extinctionDualRows_maskedTable_some, if_neg]
    intro hδ
    change 1 + ∑ z, e.2 z = 5 at hδ
    have hw := congrArg (fun c : Copy →₀ ℕ => c.sum fun y k => k * classSize y) hc
    simp only at hw
    rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)] at hw
    have hw' := sum_copyMult_mul e (fun y => classSize (capThree y))
    rw [hw', twoLeaves, Finsupp.sum_single_index (zero_mul _)] at hw
    have hw2 : ∑ z, min (e.2 z) 3 = 2 := hw
    have hle : ∀ z, e.2 z ≤ 2 := by
      intro z
      by_contra hz
      have h1 : min (e.2 z) 3 ≤ ∑ z, min (e.2 z) 3 :=
        Finset.single_le_sum (f := fun z => min (e.2 z) 3) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ z)
      have h3 : 3 ≤ min (e.2 z) 3 := le_min (Nat.lt_iff_add_one_le.mp (not_le.mp hz)) le_rfl
      exact absurd (h3.trans (h1.trans hw2.le)) (by norm_num)
    have hsum : ∑ z, e.2 z = ∑ z, min (e.2 z) 3 :=
      Finset.sum_congr rfl fun z _ => (min_eq_left ((hle z).trans (by norm_num))).symm
    rw [hsum, hw2] at hδ
    exact absurd hδ (by norm_num)
  · rfl

/-- The leaf `a`. -/
def leaf : binaryLoop.Derivation () := .node false fun _ i => absurd i.2 (by simp)

theorem le_evalProb_one : 2⁻¹ ≤ evalProb halfLaw.rows (sizeStep binaryLoop) () 1 := by
  classical
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum leaf)
  rw [evalState_sizeStep]
  have h1 : leaf.nodeCount = 1 := by simp [leaf, Derivation.nodeCount_node]
  rw [if_pos h1]
  simp only [leaf, derivMass_node]
  rw [halfLaw_rows]
  simp

theorem evalProb_le_one (n : ℕ) : evalProb halfLaw.rows (sizeStep binaryLoop) () n ≤ 1 := by
  calc evalProb halfLaw.rows (sizeStep binaryLoop) () n
      ≤ ∑' a, evalProb halfLaw.rows (sizeStep binaryLoop) () a := ENNReal.le_tsum n
    _ = binaryLoop.extinctionVector halfLaw.rows () :=
        tsum_evalProb (Φ := fun _ => ℕ) halfLaw.rows (sizeStep binaryLoop) ()
    _ ≤ 1 := extinctionVector_le_one halfLaw ()

/-- The binary production with two children of size `1`. -/
def twoLeafProduction : ReplicatedProduction binaryLoop (fun _ => ℕ) () := ⟨true, fun _ => 1⟩

theorem card_ref_true :
    Fintype.card (Σ S : (binaryLoop.mult () true).support, Fin (binaryLoop.mult () true S)) =
      2 := by
  rw [Fintype.card_sigma]
  simp

theorem copyMult_twoLeafProduction :
    copyMult binaryLoop (fun _ => ℕ) twoLeafProduction = twoLeaves := by
  change ∑ _z : (Σ S : (binaryLoop.mult () true).support, Fin (binaryLoop.mult () true S)),
    Finsupp.single (some ⟨(), 1⟩ : Copy) 1 = twoLeaves
  rw [Finset.sum_const, Finset.card_univ, card_ref_true, Finsupp.smul_single, smul_eq_mul,
    mul_one]
  rfl

/-- **The copy of size `3` puts positive mass on "two leaves"**, for any start weight. -/
theorem lumpedRow_three_ne_zero (f : ℕ → ℝ≥0∞) : lumpedRow f (some ⟨(), 3⟩) twoLeaves ≠ 0 := by
  classical
  refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum twoLeafProduction))
  have hmap : (counterCopy.mult (some ⟨(), 3⟩) twoLeafProduction).mapDomain capThree =
      twoLeaves := by
    rw [rootedCopy_mult_some, copyMult_twoLeafProduction, twoLeaves, Finsupp.mapDomain_single]
    rfl
  rw [if_pos hmap, extinctionDualRows_maskedTable_some, if_pos]
  · have hp : ∀ z : (Σ S : (binaryLoop.mult () true).support, Fin (binaryLoop.mult () true S)),
        0 < evalProb halfLaw.rows (sizeStep binaryLoop) () 1 :=
      fun _ => lt_of_lt_of_le (by simp) le_evalProb_one
    refine ENNReal.div_pos (mul_ne_zero ?_ ?_) (ne_top_of_le_ne_top ENNReal.one_ne_top
      (evalProb_le_one 3))
    · change halfLaw.rows () true ≠ 0
      rw [halfLaw_rows]
      simp
    · exact Finset.prod_ne_zero_iff.mpr fun z _ => (hp z).ne'
  · change 1 + ∑ z : (Σ S : (binaryLoop.mult () true).support, Fin (binaryLoop.mult () true S)),
      (1 : ℕ) = 3
    rw [Finset.sum_const, Finset.card_univ, card_ref_true, smul_eq_mul]

/-- **Capping at `3` is no lumping of the uncapped node counter**: for any start weight `f`, there
are no skeleton on the copies and no rows on it onto which the capping map lumps the uncapped
counter's named-law rows, the copies `⟨R, 3⟩` and `⟨R, 5⟩` having the same capped copy and different
masses on "two leaves". -/
theorem not_isLumpingOf_capThree (f : ℕ → ℝ≥0∞) (G' : CountableSkeleton Copy)
    (Q' : ∀ a, G'.Production a → ℝ≥0∞) :
    ¬ counterCopy.IsLumpingOf G' capThree
      (counterCopy.extinctionDualRows (sizeTable binaryLoop halfLaw.rows () f)) Q' := by
  intro h
  have h3 := h (some ⟨(), 3⟩) twoLeaves
  have h5 := h (some ⟨(), 5⟩) twoLeaves
  have hcap : capThree (some ⟨(), 5⟩) = capThree (some ⟨(), 3⟩) := rfl
  rw [hcap, ← h3] at h5
  have h0 := lumpedRow_five_eq_zero f
  have h3' := lumpedRow_three_ne_zero f
  unfold lumpedRow at h0 h3'
  apply h3'
  rw [← h0]
  convert h5.symm

end CappedCounterWitness

end CountableSkeleton

end PricedGrammars

end
