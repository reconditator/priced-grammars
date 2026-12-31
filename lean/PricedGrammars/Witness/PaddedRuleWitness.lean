/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.BranchingRulePressure
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.DerivationLaw.Census.DressedCensusRadius
import PricedGrammars.DerivationLaw.Census.PaddedSelfLoopCensus
import PricedGrammars.DerivationLaw.Census.StratumRecursion

/-!
# The pressure of a rule is not read off its own rows when it references another rule

The closed forms of the pressure from one rule, `log Σ Q(p|R)^β` over the productions that reference
it when it is linear and the slope of a tangent when it is branching, read the rows of that rule
only. They ask that the rule reference no rule but itself. The two skeletons here show that they
fail without this.

**A linear rule with a pad.** `A → ⟨A⟩⟨V⟩ | ε`, `V → x | y`. The rule `A` references itself in one
production, so the formula read on its rows would give a pressure affine in the order, with zero
entropy. At the unit charge and equal shares the pressure is
`(log 2 + β log(p/2))/2` with `p = (5 − √17)/4` the output of that production, and its entropy is
`(log 2)/2` at every order: every turn through `A` also chooses between `x` and `y`, and takes two
nodes.

**A branching rule with a pad.** `A → ⟨A⟩⟨A⟩⟨V⟩ | ε`, `V → x`. At the order zero the polynomial of
`A` is `y² + 1`, whose tangent through the origin has slope `2`, so the formula read on the rows of
`A` would give `log 2`. At every strictly positive rows the pressure at the order zero is smaller:
the pads add nodes and no choice.

## Main definitions

* `PaddedRuleWitness.padded`, `PaddedRuleWitness.doublePadded` — the two skeletons.

## Main results

* `PaddedRuleWitness.padded_pressure` — the solved charges, the output, the pressure and its entropy
  from `A` in the first skeleton at the unit charge and equal shares.
* `PaddedRuleWitness.padded_shape` — the first skeleton is productive, and exactly one production of
  `A` references `A`, once.
* `PaddedRuleWitness.doublePadded_pressure_zero_lt` — the second skeleton at the order zero.

## Modeling decisions

* The rules are the elements of `Fin 2`, `A = 0` and `V = 1`. Production `0` of `A` is `⟨A⟩⟨V⟩` in
  `padded` and `⟨A⟩⟨A⟩⟨V⟩` in `doublePadded`, and production `1` of `A` is `ε`; `V` has two
  productions in `padded` and one in `doublePadded`.
* The first witness is a priced grammar. The second holds at every strictly positive rows, so at
  every pricing.

## Scope

Two labelled witnesses. The pressure of the second skeleton is bounded at one order and not
computed.

## Tags

witness
-/

@[expose] public section

open Polynomial

open scoped ENNReal

namespace PricedGrammars

namespace PaddedRuleWitness

open Skeleton

/-! ### A linear rule with a pad -/

/-- The skeleton `A → ⟨A⟩⟨V⟩ | ε`, `V → x | y`, with `A = 0` and `V = 1`. -/
@[reducible] def padded : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p _ := if R = 0 ∧ p = 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- Each of the two rules of `A → ⟨A⟩⟨V⟩ | ε`, `V → x | y` has two productions. -/
theorem padded_n (R : Fin 2) : (padded.n R : ℝ) = 2 := by
  change ((Fintype.card (Fin 2) : ℕ) : ℝ) = 2
  norm_num

/-- **The stratum sums of the rule `V → x | y`** of `A → ⟨A⟩⟨V⟩ | ε`, `V → x | y`, at nonnegative
rows: at size one the sum of the two entries of `V`, each raised to `β`, and zero at every other
size. -/
theorem strataSum_padded_pad {Q : padded.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) (β : ℝ) (m : ℕ) :
    padded.strataSum Q 1 m β =
      if m = 1 then ENNReal.ofReal (Q 1 (0 : Fin 2)) ^ β + ENNReal.ofReal (Q 1 (1 : Fin 2)) ^ β
      else 0 := by
  have hleaf : ∀ (p : padded.Production 1) (T : Fin 2), padded.mult 1 p T = 0 := by
    intro p T; simp
  rcases m with _ | _ | k
  · rw [if_neg (by decide : ¬ (0 : ℕ) = 1)]
    exact padded.strataSum_zero Q β
  · rw [if_pos rfl, SelfLoopCensus.strataSum_size_one Q hQ β 1]
    exact (Finset.sum_congr rfl fun p _ => if_pos (hleaf p)).trans (Fin.sum_univ_two _)
  · rw [if_neg (by omega : ¬ k + 1 + 1 = 1),
      SelfLoopCensus.strataSum_root_split Q hQ β (by omega : 1 ≤ k + 1 + 1)]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [SelfLoopCensus.tsum_offspring_exit (hleaf p) Q β (by omega : k + 1 + 1 - 1 ≠ 0), mul_zero]

/-- The skeleton `A → ⟨A⟩⟨V⟩ | ε`, `V → x | y` is productive, and exactly one production of `A`
references `A`, once. -/
theorem padded_shape : padded.Productive ∧ (∀ p, padded.mult 0 p 0 ≤ 1) ∧
    ∃! p, padded.mult 0 p 0 = 1 := by
  have hleaf : ∀ R, padded.mult R (1 : Fin 2) = 0 := fun R => by funext T; simp
  refine ⟨fun R => IsProductive.step (G := padded) (R := R) (1 : Fin 2) fun T h =>
    absurd (congrFun (hleaf R) T) h, fun p => ?_, (0 : Fin 2), by simp, fun p hp => ?_⟩
  · change (if (0 : Fin 2) = 0 ∧ p = (0 : Fin 2) then 1 else 0) ≤ 1
    split_ifs <;> omega
  · change (if (0 : Fin 2) = 0 ∧ p = (0 : Fin 2) then 1 else 0) = 1 at hp
    by_contra h
    rw [if_neg fun h' => h h'.2] at hp
    exact zero_ne_one hp

/-- **The pressure of a linear rule with a pad.** On `A → ⟨A⟩⟨V⟩ | ε`, `V → x | y` at the unit
charge and equal shares the solved charges are `(√17 − 1)/2` at `A` and `1` at `V`, and the output
of `⟨A⟩⟨V⟩` is `p = (5 − √17)/4`. At every real `β` the pressure from `A` is
`(log 2 + β log(p/2))/2`, and `h(β) = 𝒫(β) − β𝒫'(β)` is `(log 2)/2`. -/
theorem padded_pressure :
    ∃ P : padded.PricedGrammar, P.charge = padded.unitCharge ∧ P.shares = padded.equalShares ∧
      P.solvedCharge 0 = (Real.sqrt 17 - 1) / 2 ∧ P.solvedCharge 1 = 1 ∧
      P.output 0 (0 : Fin 2) = (5 - Real.sqrt 17) / 4 ∧
      (∀ β : ℝ, P.pressure 0 β =
        (((Real.log 2 + β * Real.log ((5 - Real.sqrt 17) / 4 / 2)) / 2 : ℝ) : EReal)) ∧
      ∀ β : ℝ, P.tangentIntercept 0 β = Real.log 2 / 2 := by
  set r := Real.sqrt 17 with hr
  have hr2 : r ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hr4 : 4 < r := by rw [hr, Real.lt_sqrt (by norm_num)]; norm_num
  have hr5 : r < 5 := by rw [hr, Real.sqrt_lt' (by norm_num)]; norm_num
  let x : Fin 2 → ℝ := fun R => if R = 0 then (r - 1) / 2 else 1
  have x0 : x 0 = (r - 1) / 2 := by simp [x]
  have x1 : x 1 = 1 := by simp [x]
  have c00 : padded.prodCharge padded.unitCharge x (R := 0) (0 : Fin 2) = (r + 3) / 2 := by
    simp only [prodCharge, Fin.sum_univ_two, x0, x1]
    norm_num [unitCharge]; ring
  have c01 : padded.prodCharge padded.unitCharge x (R := 0) (1 : Fin 2) = 1 := by
    simp [prodCharge, unitCharge]
  have c1 : ∀ p : Fin 2, padded.prodCharge padded.unitCharge x (R := 1) p = 1 := by
    intro p; simp [prodCharge, unitCharge]
  let P : padded.PricedGrammar :=
    { charge := padded.unitCharge, shares := padded.equalShares, solvedCharge := x
      charge_pos := fun _ _ => one_pos, isShareVector := isShareVector_equalShares
      isFixedPoint := by
        refine ⟨fun R => ?_, fun R => ?_⟩
        · simp only [x]; split_ifs <;> linarith
        · simp only [chargedPhiAtShares, padded_n]
          fin_cases R
          · change 2 / ∑ p : Fin 2, 1 * (padded.prodCharge padded.unitCharge x (R := 0) p)⁻¹ = x 0
            rw [Fin.sum_univ_two, c00, c01, x0]
            have : r + 3 ≠ 0 := by linarith
            rw [div_eq_iff (by positivity)]
            field_simp
            nlinarith
          · change 2 / ∑ p : Fin 2, 1 * (padded.prodCharge padded.unitCharge x (R := 1) p)⁻¹ = x 1
            rw [Fin.sum_univ_two, c1, c1, x1]; norm_num }
  have o0 : P.output 0 (0 : Fin 2) = (5 - r) / 4 := by
    change 1 * x 0 / ((padded.n 0 : ℝ) *
      padded.prodCharge padded.unitCharge x (R := 0) (0 : Fin 2)) = _
    rw [padded_n, c00, x0]
    have : r + 3 ≠ 0 := by linarith
    field_simp
    nlinarith
  have o1 : ∀ p : Fin 2, P.output 1 p = 1 / 2 := by
    intro p
    change 1 * x 1 / ((padded.n 1 : ℝ) *
      padded.prodCharge padded.unitCharge x (R := 1) p) = _
    rw [padded_n, c1, x1]; norm_num
  set q : ℝ := (5 - r) / 4 with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  have hexit := P.output_pos 0 (1 : Fin 2)
  have hval : ∀ β : ℝ, P.pressure 0 β =
      (((Real.log 2 + β * Real.log (q / 2)) / 2 : ℝ) : EReal) := by
    intro β
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hmass : (∑ p ∈ ({(0 : Fin 2)} : Finset (padded.Production 0)),
        ENNReal.ofReal (P.output 0 p) ^ β) * (ENNReal.ofReal (P.output 1 (0 : Fin 2)) ^ β +
          ENNReal.ofReal (P.output 1 (1 : Fin 2)) ^ β) =
        ENNReal.ofReal (2 * (q / 2) ^ β) := by
      rw [Finset.sum_singleton, o0, o1, o1, ENNReal.ofReal_rpow_of_pos hq0,
        ENNReal.ofReal_rpow_of_pos hhalf, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_eq_mul_one_div q 2, Real.mul_rpow hq0.le hhalf.le]
      ring
    have hpos : 0 < 2 * (q / 2) ^ β := by positivity
    rw [P.pressure_eq]
    refine PaddedSelfLoopCensus.pressure_eq_half_log P.output (Or.inl ⟨P, rfl⟩) β
      (by decide : (0 : Fin 2) ≠ 1) ({(0 : Fin 2)} : Finset (padded.Production 0))
      ({(1 : Fin 2)} : Finset (padded.Production 0)) ?_ ?_ ?_
      (strataSum_padded_pad (fun R p => (P.output_pos R p).le) β) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, fun T h0 h1 => ?_⟩
      fin_cases T
      · exact absurd rfl h0
      · exact absurd rfl h1
    · intro p hp T
      rw [Finset.mem_singleton] at hp
      subst hp
      simp
    · intro p
      change Fin 2 at p
      fin_cases p
      · left; exact Finset.mem_singleton_self _
      · right; exact Finset.mem_singleton_self _
    · rw [hmass, ENNReal.log_ofReal_of_pos hpos, Real.log_mul two_ne_zero (by positivity),
        Real.log_rpow (by positivity)]
    · rw [hmass]; exact ENNReal.ofReal_ne_zero_iff.2 hpos
    · rw [hmass]; exact ENNReal.ofReal_ne_top
    · rw [Finset.sum_singleton]; exact (ENNReal.ofReal_rpow_pos hexit β).ne'
    · rw [Finset.sum_singleton]; exact ENNReal.ofReal_rpow_ne_top hexit β
  refine ⟨P, rfl, rfl, x0, x1, o0, hval, fun β => ?_⟩
  have hfun : P.realPressure 0 = fun β => (Real.log 2 + β * Real.log (q / 2)) / 2 := by
    funext β
    rw [P.realPressure_eq]
    exact congrArg EReal.toReal ((P.pressure_eq 0 β).symm.trans (hval β))
  have hd : HasDerivAt (P.realPressure 0) (Real.log (q / 2) / 2) β := by
    rw [hfun]
    have h := (((hasDerivAt_id β).mul_const (Real.log (q / 2))).const_add
      (Real.log 2)).div_const 2
    simpa using h
  change ConvexPressure.gap (P.realPressure 0) β = _
  rw [ConvexPressure.gap_eq_of_hasDerivAt hd, hfun]
  ring

/-! ### A branching rule with a pad -/

/-- The skeleton `A → ⟨A⟩⟨A⟩⟨V⟩ | ε`, `V → x`, with `A = 0` and `V = 1`. -/
@[reducible] def doublePadded : Skeleton (Fin 2) where
  Production R := Fin (2 - R.val)
  eFin _ := inferInstance
  nonempty R := ⟨⟨0, by omega⟩⟩
  mult R p T := if R = 0 ∧ p.val = 0 then (if T = 0 then 2 else 1) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The pressure of a branching rule with a pad, at the order zero.** On `A → ⟨A⟩⟨A⟩⟨V⟩ | ε`,
`V → x`, at every strictly positive rows: the polynomial of `A` at the order zero has the value `2`
at `1` and the derivative `2` there, so that `1` solves its characteristic equation and the closed
form read on the rows of `A` would be `log 2`; and the pressure from `A` at the order zero is less
than `log 2`. -/
theorem doublePadded_pressure_zero_lt {Q : doublePadded.ProdFun} (hQ : ∀ R p, 0 < Q R p) :
    (doublePadded.selfReferencePolynomial Q 0 0).eval 1 = 2 ∧
    (derivative (doublePadded.selfReferencePolynomial Q 0 0)).eval 1 = 2 ∧
    doublePadded.pressure Q 0 0 < ((Real.log 2 : ℝ) : EReal) := by
  have hpoly : doublePadded.selfReferencePolynomial Q 0 0 = X ^ 2 + 1 := by
    simp only [selfReferencePolynomial, Real.rpow_zero]
    refine (Fin.sum_univ_two _).trans ?_
    simp
  refine ⟨by rw [hpoly]; norm_num, by rw [hpoly]; norm_num, ?_⟩
  have hz : (0 : ℝ) < 3 / 5 := by norm_num
  have h := ofReal_le_exp_neg_pressure_of_postfixed (Q := Q) (fun R p => (hQ R p).le) le_rfl hz
    (Z := fun R => if R = 0 then 1 else 3 / 5) (fun R => by split_ifs <;> norm_num)
    (fun R => by
      simp only [tiltOp, Real.rpow_zero, Fin.prod_univ_two]
      fin_cases R
      · refine ((Fin.sum_univ_two _).trans_le ?_)
        norm_num
      · refine ((Fin.sum_univ_one _).trans_le ?_)
        norm_num) 0
  have h1 : ((Real.log (3 / 5) : ℝ) : EReal) ≤ -doublePadded.pressure Q 0 0 := by
    rw [← EReal.exp_le_exp_iff, EReal.exp_coe, Real.exp_log hz]
    exact h
  have h2 : doublePadded.pressure Q 0 0 ≤ ((-Real.log (3 / 5) : ℝ) : EReal) := by
    rw [EReal.coe_neg]
    exact EReal.le_neg_of_le_neg h1
  refine h2.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
  rw [← Real.log_inv]
  exact Real.log_lt_log (by norm_num) (by norm_num)

end PaddedRuleWitness

end PricedGrammars
