/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.ChoiceTrie
public import PricedGrammars.Witness.CountableSparseLevelsWitness
import PricedGrammars.Countable.BinaryFormExpectedCharge
import PricedGrammars.Countable.ChoiceTrieDerivations
import PricedGrammars.Countable.FamilyOfALaw

/-!
# Counting regularity fails with at most two productions at every rule

The law of sparse levels lives on one rule with infinitely many productions, and its counting
function has lower exponent `0` and upper exponent `1/2`. Along a prefix code of finite mean length
its choice trie has at most two productions at every rule, and carries a strictly positive law of
finite expected size with the same counting function from the root. So finitely many productions at
every rule do not give counting regularity.

## Main results

* `CountableSkeleton.SparseLevelsWitness.countingRegularity_fails_finite_rows` — counting regularity
  fails with at most two productions at every rule, at a law that is the pricing output of a share
  profile at the unit charge.
* `CountableSkeleton.SparseLevelsWitness.rowEntropy_lawD_ne_top` — the row of sparse levels has
  finite entropy, so a prefix code of finite mean length exists.

## Modeling decisions

* **Counting regularity** is read as the convergence of `ln ν(x)/ln x` to the discovery exponent;
  the theorem gives its lower and its upper limit.

## Scope

* The prefix code is one that exists for the row of the law of sparse levels, not a named one.

## Tags

countable skeleton, choice trie, counting function, discovery exponent, counting regularity, witness
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SparseLevelsWitness

/-- The law of sparse levels is strictly positive. -/
theorem isPositiveLaw_lawD : IsPositiveLaw lawD := fun _ p =>
  ENNReal.ofReal_pos.mpr (levelMass_pos p.1)

/-- **The row of sparse levels has finite entropy**, at most four times its powered sum at order
`3/4` (by the first clause of `CountableSkeleton.rowEntropy_rowExponent`). -/
theorem rowEntropy_lawD_ne_top : levelSkeleton.rowEntropy lawD.rows () ≠ ⊤ := by
  have h34 := (poweredSum_lawD_ne_top_iff (β := 3 / 4)).mpr (by norm_num)
  rw [HeavyTerminalProductionsWitness.poweredSum_of_isTerminal levelSkeleton_isTerminal] at h34
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 4)) h34) ?_
  rw [rowEntropy, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  have hpos := levelMass_pos p.1
  have hle : levelMass p.1 ≤ 1 := by
    have h := (lawD.productionLaw ()).coe_le_one p
    exact ENNReal.ofReal_le_one.mp h
  rw [lawD_rows, ENNReal.toReal_ofReal hpos.le, ENNReal.ofReal_rpow_of_pos hpos,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := (Real.abs_log_mul_self_rpow_lt (levelMass p.1) (1 / 4) hpos hle (by norm_num)).le
  have h1 : -Real.log (levelMass p.1) * levelMass p.1 ^ (1 / 4 : ℝ) ≤ 4 := by
    refine le_trans ?_ (h.trans (by norm_num))
    rw [neg_mul]
    exact neg_le_abs _
  have hsplit : levelMass p.1 = levelMass p.1 ^ (1 / 4 : ℝ) * levelMass p.1 ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hpos]
    norm_num
  calc Real.negMulLog (levelMass p.1)
      = -Real.log (levelMass p.1) * levelMass p.1 := by rw [Real.negMulLog]; ring
    _ = -Real.log (levelMass p.1) * levelMass p.1 ^ (1 / 4 : ℝ) * levelMass p.1 ^ (3 / 4 : ℝ) := by
        rw [mul_assoc, ← hsplit]
    _ ≤ 4 * levelMass p.1 ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- **Counting regularity fails with at most two productions at every rule.** Some prefix code `C`
on the productions of the law of sparse levels has a choice trie, with at most two productions at
every rule, on which the strictly positive law it carries has finite expected size at every rule and
is the chart's value at a share profile at the unit charge; from the root the discovery exponent is
`1/2`, and the counting function has `liminf ln ν(x)/ln x = 0`, below the discovery exponent, and
`limsup ln ν(x)/ln x = 1/2`. -/
theorem countingRegularity_fails_finite_rows :
    ∃ C : levelSkeleton.PrefixCode,
      (∀ r, Nat.card ((choiceTrie C).Production r) ≤ 2) ∧
      ∃ Q : (choiceTrie C).ProperLaw, IsPositiveLaw Q ∧
        (∀ r, (choiceTrie C).expectedSize Q.rows r ≠ ⊤) ∧
        (∃ m, (choiceTrie C).IsShareProfile m ∧
          (choiceTrie C).chart (choiceTrie C).unitCharge m = Q.rows) ∧
        (choiceTrie C).discoveryExponent Q.rows (C.root ()) = 1 / 2 ∧
        limsup (fun x : ℝ => Real.log ((choiceTrie C).countingFunction Q.rows (C.root ()) x) /
          Real.log x) atTop = 1 / 2 ∧
        liminf (fun x : ℝ => Real.log ((choiceTrie C).countingFunction Q.rows (C.root ()) x) /
          Real.log x) atTop = 0 ∧
        liminf (fun x : ℝ => Real.log ((choiceTrie C).countingFunction Q.rows (C.root ()) x) /
          Real.log x) atTop < (choiceTrie C).discoveryExponent Q.rows (C.root ()) := by
  obtain ⟨C, hC⟩ := exists_prefixCode_meanCodeLength_le lawD
  have hlog : ENNReal.ofReal (Real.log 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne'
  have hlen : ∀ R, C.meanCodeLength lawD.rows R ≠ ⊤ := fun R htop => by
    have h := hC R
    rw [htop, ENNReal.mul_top hlog, top_le_iff] at h
    exact ENNReal.add_ne_top.mpr ⟨rowEntropy_lawD_ne_top,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top⟩ h
  set Q := C.trieLaw isPositiveLaw_lawD
  have hsize : ∀ r, (choiceTrie C).expectedSize Q.rows r ≠ ⊤ :=
    C.expectedSize_trieLaw_ne_top isPositiveLaw_lawD (fun _ _ => rfl) hlen
  have hfin : (choiceTrie C).HasFiniteExpectedCharge (choiceTrie C).unitCharge Q.rows := fun r => by
    rw [expectedCharge_unitCharge]
    exact hsize r
  have hpos : IsPositiveLaw Q := C.isPositiveLaw_trieLaw isPositiveLaw_lawD
  have hfl := (choiceTrie C).hasChargeFloor_unitCharge
  have hd : (choiceTrie C).discoveryExponent Q.rows (C.root ()) = 1 / 2 :=
    (C.discoveryExponent_choiceTrie lawD ()).trans discoveryExponent_lawD
  have hν : ∀ x, (choiceTrie C).countingFunction Q.rows (C.root ()) x =
      levelSkeleton.countingFunction lawD.rows () x := C.countingFunction_choiceTrie lawD ()
  refine ⟨C, C.natCard_production_choiceTrie_le_two, Q, hpos, hsize,
    ⟨(choiceTrie C).chartInv (choiceTrie C).unitCharge Q,
      isShareProfile_chartInv hfl.hasPerRuleChargeFloor.isPositiveCharge hpos hfin,
      chart_chartInv hfl hfin⟩, hd, ?_, ?_, ?_⟩
  · simp only [hν]
    exact limsup_log_countingFunction_div_log
  · simp only [hν]
    exact liminf_log_countingFunction_div_log
  · rw [hd]
    simp only [hν]
    rw [liminf_log_countingFunction_div_log]
    norm_num

end SparseLevelsWitness

end CountableSkeleton

end PricedGrammars

end

end
