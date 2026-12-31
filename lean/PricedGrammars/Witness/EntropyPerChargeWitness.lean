/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Entropy.EntropyPerCharge
public import PricedGrammars.Witness.PathRuleSpreadWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.TreeTotalPoweredInstances
import PricedGrammars.Witness.CensusGapOneRuleWitness

/-!
# Witness: the best entropy per unit of charge can be attained and can be missed

On a grammar with one rule `A` and the unit charge both cases of the dichotomy occur (either the
charge census is one at exactly one point above its abscissa, or the abscissa is a real number at
which it is at most one, `Skeleton.existsUnique_chargeCensus_eq_one_or_wall_le_one`), at the same
best rate `ln 2`. With one reference, `A → ⟨A⟩ | ε`, the charge census passes through one above its
abscissa and a law attains the rate. With two, `A → ⟨A⟩⟨A⟩ | ε`, the abscissa is `ln 2` itself, the
census there is at most one, and no law of finite expected charge attains the rate.

## Main results

* `EntropyPerChargeWitness.mem_entropyPerChargeRates_single` — the first case, on `A → ⟨A⟩ | ε`:
  the census is one at `ln 2`.
* `EntropyPerChargeWitness.not_mem_entropyPerChargeRates_double` — the second case, on
  `A → ⟨A⟩⟨A⟩ | ε`.
* `EntropyPerChargeWitness.chargeCensus_stayRule_eq`,
  `EntropyPerChargeWitness.chargeCensus_stayRule_le` — the census of `A → ⟨A⟩^k | ε` is the least
  solution of `Z = e^{−θ}(Z^k + 1)`.

## Modeling decisions

* The grammar is `PathRuleSpreadWitness.stayRule k`; its production `true` references `A` exactly
  `k` times and `false` stops.

## Scope

* Two grammars at the unit charge. Which case holds for `k ≥ 3` is not stated.

## Tags

witness, entropy, expected charge, charge census, abscissa of convergence
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace EntropyPerChargeWitness

open Skeleton PathRuleSpreadWitness

/-- The unit charge on `A → ⟨A⟩⟨A⟩ | ε`. -/
abbrev unitCharge : (stayRule 2).ProdFun := fun _ _ => 1

/-- The census of the rule `A → ⟨A⟩^k | ε` at the unit charge and a real `θ` solves
`Z = e^{−θ}·Z^k + e^{−θ}`. -/
theorem chargeCensus_stayRule_eq (k : ℕ) (θ : ℝ) :
    (stayRule k).chargeCensus (fun _ _ => 1) θ () = ENNReal.ofReal (Real.exp (-θ)) *
      (stayRule k).chargeCensus (fun _ _ => 1) θ () ^ k + ENNReal.ofReal (Real.exp (-θ)) := by
  have h := congrFun (TreeSystem.isLeast_treeTotal (G := stayRule k)
    (fun T p => ENNReal.ofReal (Real.exp (-(θ * 1))))).1 ()
  rw [TreeSystem.treeStep_apply] at h
  change ∑ p : Bool, _ = _ at h
  rw [Fintype.sum_bool] at h
  rw [TreeSystem.chargeCensus_eq_treeTotal]
  conv_lhs => rw [← h]
  simp

/-- The census of the rule `A → ⟨A⟩^k | ε` at the unit charge and a real `θ` is the least solution
of `Z = e^{−θ}·Z^k + e^{−θ}`: it is at most every `y` that one step does not raise. -/
theorem chargeCensus_stayRule_le (k : ℕ) (θ : ℝ) (y : ℝ≥0∞)
    (hy : ENNReal.ofReal (Real.exp (-θ)) * y ^ k + ENNReal.ofReal (Real.exp (-θ)) ≤ y) :
    (stayRule k).chargeCensus (fun _ _ => 1) θ () ≤ y := by
  rw [TreeSystem.chargeCensus_eq_treeTotal]
  refine TreeSystem.treeTotal_le_of_treeStep_le (G := stayRule k) _ (Y := fun _ => y)
    (fun R => ?_) ()
  rw [TreeSystem.treeStep_apply]
  change ∑ p : Bool, _ ≤ _
  rw [Fintype.sum_bool]
  simpa using hy

/-- **The second case occurs**: on `A → ⟨A⟩⟨A⟩ | ε` at the unit charge the abscissa is `ln 2`, the
census there is at most one, the best rate is `ln 2` and no law of finite expected charge attains
it. -/
theorem not_mem_entropyPerChargeRates_double :
    (stayRule 2).chargeCensusWall unitCharge () = ((Real.log 2 : ℝ) : EReal) ∧
    (stayRule 2).chargeCensus unitCharge (Real.log 2) () ≤ 1 ∧
    IsLUB ((stayRule 2).entropyPerChargeRates unitCharge ()) (Real.log 2) ∧
    Real.log 2 ∉ (stayRule 2).entropyPerChargeRates unitCharge () := by
  have hadm := CensusGapOneRule.isAdmissibleGrammar_stayRule 2 (γ := unitCharge) fun _ _ => one_pos
  have hx : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
  have h1 : (stayRule 2).chargeCensus unitCharge (Real.log 2) () ≤ 1 := by
    refine chargeCensus_stayRule_le 2 _ 1 ?_
    rw [hx, one_pow, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hlow : ∀ θ : ℝ, (stayRule 2).chargeCensus unitCharge θ () ≠ ⊤ → Real.log 2 ≤ θ := by
    intro θ hθ
    by_contra hlt
    have hx2 : (1 : ℝ) / 2 < Real.exp (-θ) := by
      rw [← hx]; exact Real.exp_lt_exp.2 (by linarith [not_le.1 hlt])
    have h := congrArg ENNReal.toReal (chargeCensus_stayRule_eq 2 θ)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hθ))
      ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
    set z := ((stayRule 2).chargeCensus unitCharge θ ()).toReal
    nlinarith [sq_nonneg (z - 1), sq_nonneg z]
  have hw : (stayRule 2).chargeCensusWall unitCharge () = ((Real.log 2 : ℝ) : EReal) := by
    refine le_antisymm
      (chargeCensusWall_le_of_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top h1)) ?_
    rw [chargeCensusWall_eq]
    refine le_sInf ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact EReal.coe_le_coe_iff.2 (hlow θ hθ)
  obtain ⟨θ, hθl, hθb, hiff⟩ := exists_isLeast_and_isLUB_entropyPerChargeRates hadm
  have hθ : θ = Real.log 2 := le_antisymm (hθl.2 h1)
    (hlow θ (ne_top_of_le_ne_top ENNReal.one_ne_top hθl.1))
  subst hθ
  exact ⟨hw, h1, hθb, fun h => absurd (hiff.1 h) (by rw [hw]; exact lt_irrefl _)⟩

/-- **The first case occurs**: on `A → ⟨A⟩ | ε` at the unit charge the census is one at `ln 2`,
above the abscissa, the best rate is `ln 2` too, and a law attains it. -/
theorem mem_entropyPerChargeRates_single :
    (stayRule 1).chargeCensusWall (fun _ _ => 1) () < ((Real.log 2 : ℝ) : EReal) ∧
    (stayRule 1).chargeCensus (fun _ _ => 1) (Real.log 2) () = 1 ∧
    IsLUB ((stayRule 1).entropyPerChargeRates (fun _ _ => 1) ()) (Real.log 2) ∧
    Real.log 2 ∈ (stayRule 1).entropyPerChargeRates (fun _ _ => 1) () := by
  have hadm := CensusGapOneRule.isAdmissibleGrammar_stayRule 1 (γ := fun _ _ => 1)
    fun _ _ => one_pos
  have hx : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
  have h1 : (stayRule 1).chargeCensus (fun _ _ => 1) (Real.log 2) () ≤ 1 := by
    refine chargeCensus_stayRule_le 1 _ 1 ?_
    rw [hx, one_pow, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have h2 : (stayRule 1).chargeCensus (fun _ _ => 1) (Real.log 2) () = 1 := by
    have hfin := ne_top_of_le_ne_top ENNReal.one_ne_top h1
    have h := congrArg ENNReal.toReal (chargeCensus_stayRule_eq 1 (Real.log 2))
    rw [pow_one, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
      ENNReal.ofReal_ne_top, ENNReal.toReal_mul, hx, ENNReal.toReal_ofReal (by norm_num)] at h
    rw [← ENNReal.ofReal_toReal hfin,
      show ((stayRule 1).chargeCensus (fun _ _ => 1) (Real.log 2) ()).toReal = 1 by linarith,
      ENNReal.ofReal_one]
  have hw : (stayRule 1).chargeCensusWall (fun _ _ => 1) () < ((Real.log 2 : ℝ) : EReal) := by
    refine chargeCensusWall_lt_iff.2 ⟨Real.log (3 / 2), Real.log_lt_log (by norm_num)
      (by norm_num), ne_top_of_le_ne_top (b := ENNReal.ofReal 2) ENNReal.ofReal_ne_top
        (chargeCensus_stayRule_le 1 _ _ ?_)⟩
    rw [show Real.exp (-Real.log (3 / 2)) = 2 / 3 by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, pow_one,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨θ, hθl, hθb, hiff⟩ := exists_isLeast_and_isLUB_entropyPerChargeRates hadm
  have hθ : θ = Real.log 2 := by
    refine le_antisymm (hθl.2 h1) (not_lt.1 fun hlt => ?_)
    have h3 := chargeCensus_lt_of_lt hadm (ne_top_of_le_ne_top ENNReal.one_ne_top hθl.1) hlt
    rw [h2] at h3
    exact absurd (h3.trans_le hθl.1) (lt_irrefl _)
  subst hθ
  exact ⟨hw, h2, hθb, hiff.2 hw⟩

end EntropyPerChargeWitness

end PricedGrammars

end
