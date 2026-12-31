/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.Factoring
public import PricedGrammars.Witness.DiversityStayExitWitnesses
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.DerivationLaw.Visitation.VisitationIteration
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket
import PricedGrammars.Skeleton.ChargedDerivation

/-!
# Factoring a stay can move the export: a two-rule witness

The one-rule cyclic grammar `L → a b⟨L⟩ | c` (`DiversityDivergence.stayExitGraph`) has Diversity
field `eff(L) ∈ (2.351855, 2.351865)` (`Skeleton.IsStayExit.diversityExportVector_bounds`). Routing
its stay through a fresh rule, `L → a⟨M⟩ | c`, `M → b⟨L⟩` (the factoring `Factoring.moveAll 0 0`,
which moves every reference of the stay), gives the solved charge `Γ̄_D(L) = (√17 − 1)/2`, the exit
probability `(√17 − 1)/4`, and the Diversity field `eff(L) = exp(h(P_ex)/P_ex) ∈ [1.9612, 1.9613)`,
`h` the binary entropy. The export of the rule moves although its exit ratios (one exit) are kept.

## Main results

* `StaySplitWitness.splitGraph` — the factored skeleton.
* `StaySplitWitness.diversityChargedLfp_some` — `Γ̄_D(L) = (√17 − 1)/2` at every positive field and
  equal shares.
* `StaySplitWitness.diversityExportVector_some_eq` — `eff(L) = exp(h(P)/P)` with `P = (√17 − 1)/4`.
* `StaySplitWitness.diversityExportVector_some_bounds` — `1.9612 ≤ eff(L) < 1.9613`.
* `StaySplitWitness.diversityExportVector_zero_bounds`, `StaySplitWitness.isStay_zero_zero` — the
  field before the split bracketed, and the factored production is a stay.

## Modeling decisions

* **Skeletons as multiplicities.** Tokens are not part of a skeleton; `L` is `some 0`, the fresh
  rule `M` is `none`, the stay of `L` is production `0` and its exit production `1`.
* **Pricing coordinates only.** Every probability is the pricing output at the charge of the field
  and equal shares; both rules form one component, so every charge is `1`.

## Scope

One explicit two-rule skeleton; a witness, not a general statement.

## Tags

witness, diversity, stay factoring, fresh rule, binary entropy
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace StaySplitWitness

open Skeleton DiversityDivergence

/-- The factoring of the stay of the one-rule cyclic grammar `L → a b⟨L⟩ | c` that moves every
reference to a fresh rule. -/
noncomputable abbrev splitFactoring : stayExitGraph.Factoring :=
  Factoring.moveAll (G := stayExitGraph) 0 0

/-- **The split skeleton** `L → a⟨M⟩ | c`, `M → b⟨L⟩`: `L = some 0`, `M = none`. -/
noncomputable abbrev splitGraph : Skeleton (Option (Fin 1)) := splitFactoring.graph

/-- The stay of `L` in the split skeleton. -/
noncomputable abbrev stay : splitGraph.Production (some 0) := splitFactoring.oldProduction (0 : Fin
    2)

/-- The exit of `L` in the split skeleton. -/
noncomputable abbrev exit : splitGraph.Production (some 0) := splitFactoring.oldProduction (1 : Fin
    2)

/-- The production of `M` in the split skeleton. -/
noncomputable abbrev fresh : splitGraph.Production none := splitFactoring.freshProduction

/-- A sum over the productions of `L` in the split skeleton is the stay term plus the exit term. -/
theorem sum_production_some {M : Type*} [AddCommMonoid M] (g : splitGraph.Production (some 0) → M) :
    ∑ p, g p = g stay + g exit :=
  Fin.sum_univ_two g

/-- A sum over the productions of `M` in the split skeleton is its one term. -/
theorem sum_production_none {M : Type*} [AddCommMonoid M] (g : splitGraph.Production none → M) :
    ∑ p, g p = g fresh :=
  Fintype.sum_unique (ι := Unit) g

/-- The exit of `L` in the one-rule cyclic grammar is not the factored production. -/
theorem not_isFactored_exit : ¬ splitFactoring.IsFactored 0 (1 : Fin 2) := by
  intro h
  have h1 : (1 : Fin 2) = 0 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact absurd h1 (by decide)

/-- The stay of `L` in the split skeleton references no old rule. -/
theorem mult_stay_some (S : Fin 1) : splitGraph.mult (some 0) stay (some S) = 0 :=
  splitFactoring.graph_mult_factored_some S

/-- The exit of `L` in the split skeleton references nothing. -/
theorem mult_exit (X : Option (Fin 1)) : splitGraph.mult (some 0) exit X = 0 := by
  cases X with
  | none => exact splitFactoring.graph_mult_some_none_of_not not_isFactored_exit
  | some S =>
    rw [splitFactoring.graph_mult_some_some_of_not not_isFactored_exit]
    fin_cases S
    decide

/-- The split skeleton is productive. -/
theorem splitGraph_productive : splitGraph.Productive :=
  splitFactoring.graph_productive stayExitGraph_productive

/-- The two rules form one component. -/
theorem component_eq_univ (X : Option (Fin 1)) : Condensation.component splitGraph X = Finset.univ
    := by
  have hLM : Condensation.ReachByStep splitGraph (some 0) none :=
    Condensation.reach_of_mult_ne_zero splitGraph stay (by
      rw [show splitGraph.mult (some 0) stay none = 1 from
        splitFactoring.graph_mult_factored_none]
      decide)
  have hML : Condensation.ReachByStep splitGraph none (some 0) :=
    Condensation.reach_of_mult_ne_zero splitGraph fresh (by
      rw [show splitGraph.mult none fresh (some 0) = 1 by decide]
      decide)
  refine Finset.eq_univ_of_forall fun Y => (Condensation.mem_component_iff _ _ _).2 ?_
  rcases X with _ | X <;> rcases Y with _ | Y
  · exact Or.inl rfl
  · obtain rfl : Y = 0 := Subsingleton.elim _ _
    exact Or.inr ⟨hML, hLM⟩
  · obtain rfl : X = 0 := Subsingleton.elim _ _
    exact Or.inr ⟨hLM, hML⟩
  · obtain rfl : X = 0 := Subsingleton.elim _ _
    obtain rfl : Y = 0 := Subsingleton.elim _ _
    exact Or.inl rfl

/-- Every charge of the split skeleton is `1`, at every field. -/
theorem charge_eq_one (pool : Option (Fin 1) → ℝ) (X : Option (Fin 1)) (p : splitGraph.Production X)
    :
    Condensation.charge splitGraph pool X p = 1 := by
  simp [Condensation.charge, Condensation.below, component_eq_univ]

section Pricing

variable {pool : Option (Fin 1) → ℝ} (hpool : ∀ S, 0 < pool S)
include hpool

omit hpool in
/-- The solved charge through a production of the split skeleton at equal shares and any field is
its charge `1` plus the solved charges it references. -/
theorem prodCharge_eq (X : Option (Fin 1)) (p : splitGraph.Production X) :
    splitGraph.diversityProdCharge pool splitGraph.equalShares X p =
      1 + (splitGraph.mult X p none
          * splitGraph.diversityChargedLfp pool splitGraph.equalShares none +
        splitGraph.mult X p (some 0) *
          splitGraph.diversityChargedLfp pool splitGraph.equalShares (some 0)) := by
  rw [diversityProdCharge_eq_charge_add_inSum, charge_eq_one,
      diversityInSum_apply, component_eq_univ,
    Fintype.sum_option, Fin.sum_univ_one]

/-- **The solved charge of `L`** is `(√17 − 1)/2`, at every positive field. Here the grammar is the
split skeleton at equal shares. -/
theorem diversityChargedLfp_some :
    splitGraph.diversityChargedLfp pool splitGraph.equalShares (some 0) = (Real.sqrt 17
        - 1) / 2 := by
  have hm := splitGraph.isShareVector_equalShares
  have hWpos :=
      (splitGraph.diversityChargedLfp_isNonnegFixedPoint_and_pos splitGraph_productive
    hpool hm.1).2
  have hL := splitGraph.n_div_diversityChargedLfp_eq_sum splitGraph_productive
    hpool hm (some 0)
  have hM := splitGraph.n_div_diversityChargedLfp_eq_sum splitGraph_productive
    hpool hm none
  have hnL : splitGraph.n (some 0) = 2 := rfl
  have hnM : splitGraph.n none = 1 := splitFactoring.graph_n_none
  rw [hnL, sum_production_some, prodCharge_eq, prodCharge_eq,
    show splitGraph.mult (some 0) stay none = 1 from splitFactoring.graph_mult_factored_none,
    mult_stay_some,
    mult_exit, mult_exit] at hL
  rw [hnM, sum_production_none, prodCharge_eq, splitFactoring.graph_mult_none_none fresh,
    show splitGraph.mult none fresh (some 0) = 1 by decide] at hM
  have e1 : splitGraph.equalShares (some 0) stay = 1 := rfl
  have e2 : splitGraph.equalShares (some 0) exit = 1 := rfl
  have e3 : splitGraph.equalShares none fresh = 1 := rfl
  rw [e1, e2] at hL
  rw [e3] at hM
  push_cast at hL hM
  have hWL := hWpos (some 0)
  have hWM := hWpos none
  set a := splitGraph.diversityChargedLfp pool splitGraph.equalShares (some 0)
  set b := splitGraph.diversityChargedLfp pool splitGraph.equalShares none
  have hb : b = 1 + a := by
    field_simp at hM
    linarith
  rw [hb] at hL
  have hq : a ^ 2 + a - 4 = 0 := by
    field_simp at hL
    nlinarith
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _
  have : (a - (Real.sqrt 17 - 1) / 2) * (a + (Real.sqrt 17 + 1) / 2) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · nlinarith

/-- **The exit probability of `L`** is `(√17 − 1)/4`. Here the grammar is the split skeleton at
equal shares and a positive field. -/
theorem diversityRows_exit :
    splitGraph.diversityRows pool splitGraph.equalShares (some 0) exit =
      (Real.sqrt 17 - 1) / 4 := by
  rw [diversityRows_apply, prodCharge_eq, mult_exit, mult_exit,
      diversityChargedLfp_some hpool,
    show splitGraph.equalShares (some 0) exit = 1 from rfl,
    show splitGraph.n (some 0) = 2 from rfl]
  push_cast
  ring

/-- The stay and the exit probabilities of `L` add to one. Here the grammar is the split skeleton at
equal shares and a positive field. -/
theorem diversityRows_stay_add_exit :
    splitGraph.diversityRows pool splitGraph.equalShares (some 0) stay +
      splitGraph.diversityRows pool splitGraph.equalShares (some 0) exit = 1 := by
  have hP := (splitGraph.diversityRows_isProperLaw_and_summable splitGraph_productive
    hpool splitGraph.isShareVector_equalShares).1
  have h := hP.2 (some 0)
  rwa [sum_production_some] at h

/-- The probability of the production of `M` is one. Here the grammar is the split skeleton at equal
shares and a positive field. -/
theorem diversityRows_fresh :
    splitGraph.diversityRows pool splitGraph.equalShares none fresh = 1 := by
  have hP := (splitGraph.diversityRows_isProperLaw_and_summable splitGraph_productive
    hpool splitGraph.isShareVector_equalShares).1
  have h := hP.2 none
  rwa [sum_production_none] at h

/-- **The diversity from `L`** in the split skeleton at equal shares is `exp(h(P)/P)` with
`P = (√17 − 1)/4` and `h` the binary entropy, at every positive field. -/
theorem exportMap_some :
    splitGraph.exportMap splitGraph.equalShares pool (some 0) =
      Real.exp (Real.binEntropy ((Real.sqrt 17 - 1) / 4) / ((Real.sqrt 17 - 1) / 4)) := by
  obtain ⟨hP, hPpos, hsub, -⟩ := splitGraph.diversityRows_isProperLaw_and_summable
    splitGraph_productive hpool splitGraph.isShareVector_equalShares
  set Q := splitGraph.diversityRows pool splitGraph.equalShares with hQ
  have hex : Q (some 0) exit = (Real.sqrt 17 - 1) / 4 := diversityRows_exit hpool
  have hsum : Q (some 0) stay + Q (some 0) exit = 1 :=
    diversityRows_stay_add_exit hpool
  have hfr : Q none fresh = 1 := diversityRows_fresh hpool
  set P := Q (some 0) exit with hPdef
  have hPp : 0 < P := hPpos _ _
  -- the mean matrix
  have hML : ∀ X, splitGraph.meanMatrix Q (some 0) X =
      if X = none then Q (some 0) stay else 0 := by
    intro X
    rw [meanMatrix_apply, sum_production_some, mult_exit]
    cases X with
    | none =>
      rw [show splitGraph.mult (some 0) stay none = 1 from
        splitFactoring.graph_mult_factored_none]
      simp
    | some S => rw [mult_stay_some]; simp
  have hMM : ∀ X, splitGraph.meanMatrix Q none X = if X = none then 0 else 1 := by
    intro X
    rw [meanMatrix_apply, sum_production_none, hfr]
    cases X with
    | none => rw [splitFactoring.graph_mult_none_none fresh]; simp
    | some S =>
      obtain rfl : S = 0 := Subsingleton.elim _ _
      rw [show splitGraph.mult none fresh (some 0) = 1 by decide]; simp
  -- the visits from `L`
  have hvis : CriticalVisits.visits splitGraph Q (some 0) =
      fun T => if T = none then Q (some 0) stay / P else 1 / P := by
    symm
    refine CriticalVisits.eq_visits_of_eq_single_add_transpose hP.1 (fun R => hP.2 R) hsub
      (some 0) ?_
    funext T
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fintype.sum_option, Fin.sum_univ_one, hML, hMM]
    rcases T with _ | S
    · simp [div_eq_mul_inv]
    · fin_cases S
      simp only [reduceCtorEq, if_false, if_true, Fin.zero_eta]
      field_simp
      linarith
  rw [exportMap_apply, derivationDiversity_eq,
    EntropyLedger.derivationEntropy_eq_sum_visits_mul splitGraph hP hsub, hvis]
  congr 1
  rw [Fintype.sum_option, Fin.sum_univ_one, DerivationLaw.ruleEntropy_def,
    DerivationLaw.ruleEntropy_def, sum_production_none, hfr, sum_production_some,
    Real.negMulLog_one, ← hex]
  simp only [if_true, reduceCtorEq, if_false, mul_zero, zero_add]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1 - P = Q (some 0) stay by linarith]
  field_simp
  ring

end Pricing

/-- **The Diversity field at `L`** of the split skeleton is `exp(h(P)/P)` with `P = (√17 − 1)/4` and
`h` the binary entropy. -/
theorem diversityExportVector_some_eq :
    splitGraph.diversityExportVector (some 0) =
      Real.exp (Real.binEntropy ((Real.sqrt 17 - 1) / 4) / ((Real.sqrt 17 - 1) / 4)) := by
  have hfix : splitGraph.exportMap splitGraph.equalShares splitGraph.diversityExportVector (some 0)
      =
      splitGraph.diversityExportVector (some 0) :=
    congrFun (splitGraph.isDiversityExportVector_diversityExportVectorAt splitGraph.equalShares).2 _
  rw [← hfix]
  exact exportMap_some splitGraph.diversityExportVector_pos

/-! ### Numerics -/

/-- Two-sided bound on `−log(1 − x)` for `x ∈ [0.2192235, 0.2192237]`, from ten terms of the
logarithmic series and its remainder. -/
theorem neg_log_one_sub_bounds_split (x : ℝ) (h0 : 0.2192235 ≤ x) (h1 : x ≤ 0.2192237) :
    0.2474662 ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ 0.2474667 := by
  have hx : |x| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 10
  rw [abs_of_pos (show (0:ℝ) < x by linarith), abs_le] at h
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∑ i ∈ Finset.range 10, a ^ (i + 1) / (i + 1) ≤
        ∑ i ∈ Finset.range 10, b ^ (i + 1) / (i + 1) := by
    intro a b ha hab
    refine Finset.sum_le_sum fun i _ => ?_
    gcongr
  have hlo := hmono _ _ (by norm_num) h0
  have hhi := hmono _ _ (by linarith) h1
  have herr : x ^ (10 + 1) / (1 - x) ≤ (0.2192237 : ℝ) ^ 11 / (1 - 0.2192237) := by
    gcongr
  generalize ∑ i ∈ Finset.range 10, x ^ (i + 1) / ((i : ℝ) + 1) = S at h hlo hhi
  generalize x ^ (10 + 1) / (1 - x) = E at h herr
  norm_num [Finset.sum_range_succ] at hlo hhi herr
  constructor <;> linarith [h.1, h.2]

/-- Two-sided bound on `−log(1 − y)` for `y ∈ [0.10961175, 0.10961185]`, from ten terms of the
logarithmic series and its remainder. -/
theorem neg_log_one_sub_bounds_half (y : ℝ) (h0 : 0.10961175 ≤ y) (h1 : y ≤ 0.10961185) :
    0.1160975 ≤ -Real.log (1 - y) ∧ -Real.log (1 - y) ≤ 0.1160979 := by
  have hx : |y| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 10
  rw [abs_of_pos (show (0:ℝ) < y by linarith), abs_le] at h
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∑ i ∈ Finset.range 10, a ^ (i + 1) / (i + 1) ≤
        ∑ i ∈ Finset.range 10, b ^ (i + 1) / (i + 1) := by
    intro a b ha hab
    refine Finset.sum_le_sum fun i _ => ?_
    gcongr
  have hlo := hmono _ _ (by norm_num) h0
  have hhi := hmono _ _ (by linarith) h1
  have herr : y ^ (10 + 1) / (1 - y) ≤ (0.10961185 : ℝ) ^ 11 / (1 - 0.10961185) := by
    gcongr
  generalize ∑ i ∈ Finset.range 10, y ^ (i + 1) / ((i : ℝ) + 1) = S at h hlo hhi
  generalize y ^ (10 + 1) / (1 - y) = E at h herr
  norm_num [Finset.sum_range_succ] at hlo hhi herr
  constructor <;> linarith [h.1, h.2]

/-- **The split diversity, numerically**: with `P = (√17 − 1)/4` and `h` the binary entropy,
`1.9612 ≤ exp(h(P)/P) < 1.9613`. -/
theorem exp_binEntropy_split_bounds :
    (1.9612 : ℝ) ≤ Real.exp (Real.binEntropy ((Real.sqrt 17 - 1) / 4) /
      ((Real.sqrt 17 - 1) / 4)) ∧
    Real.exp (Real.binEntropy ((Real.sqrt 17 - 1) / 4) / ((Real.sqrt 17 - 1) / 4)) <
      1.9613 := by
  set r := Real.sqrt 17 with hr
  have hr2 : r ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hrlo : (4.1231056 : ℝ) < r := by rw [hr, Real.lt_sqrt (by norm_num)]; norm_num
  have hrhi : r < 4.1231057 := by rw [hr, Real.sqrt_lt' (by norm_num)]; norm_num
  set L := Real.log 2 with hL
  have hLlo := Real.log_two_gt_d9
  have hLhi := Real.log_two_lt_d9
  set x := (5 - r) / 4 with hx
  obtain ⟨hAlo, hAhi⟩ := neg_log_one_sub_bounds_split x (by linarith) (by linarith)
  obtain ⟨hBlo, hBhi⟩ := neg_log_one_sub_bounds_half (x / 2) (by linarith) (by linarith)
  set A := -Real.log (1 - x) with hA
  set B := -Real.log (1 - x / 2) with hB
  have hP : (r - 1) / 4 = 1 - x := by rw [hx]; ring
  have hPpos : 0 < 1 - x := by linarith
  have hxpos : 0 < x := by linarith
  -- `x = P / (2 (1 + P))` and `1 + P = 2 (1 - x/2)`
  have hy : 0 < 1 - x / 2 := by linarith
  have hxP : x = (1 - x) / 2 / (2 * (1 - x / 2)) := by
    rw [eq_div_iff (by positivity), hx]
    linear_combination (-1 / 16 : ℝ) * hr2
  have hlogx : Real.log x = -A - 2 * L + B := by
    have e : Real.log x =
        Real.log (1 - x) - Real.log 2 - (Real.log 2 + Real.log (1 - x / 2)) := by
      conv_lhs => rw [hxP]
      rw [Real.log_div (div_ne_zero hPpos.ne' two_ne_zero) (mul_ne_zero two_ne_zero hy.ne'),
        Real.log_div hPpos.ne' two_ne_zero, Real.log_mul two_ne_zero hy.ne']
    rw [e, hA, hB, hL]
    ring
  have hA' : Real.log (1 - x) = -A := by rw [hA]; ring
  have hE : Real.binEntropy ((r - 1) / 4) / ((r - 1) / 4) =
      (A + x * (2 * L - B)) / (1 - x) := by
    rw [hP, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    rw [show 1 - (1 - x) = x by ring, hlogx, hA']
    field_simp
    ring
  rw [hE]
  have h1 : (0.67358 : ℝ) < (A + x * (2 * L - B)) / (1 - x) := by
    rw [lt_div_iff₀ hPpos]
    nlinarith
  have h2 : (A + x * (2 * L - B)) / (1 - x) < 0.6736 := by
    rw [div_lt_iff₀ hPpos]
    nlinarith
  constructor
  · have h := Real.exp_bound (x := (0.67358 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (n := 14) (by norm_num)
    rw [abs_sub_le_iff] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith [h.2, Real.exp_lt_exp.mpr h1]
  · have h := Real.exp_bound (x := (0.6736 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (n := 14) (by norm_num)
    rw [abs_sub_le_iff] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith [h.1, Real.exp_lt_exp.mpr h2]

/-- **The field of the split skeleton at `L`** lies in `[1.9612, 1.9613)`. -/
theorem diversityExportVector_some_bounds :
    1.9612 ≤ splitGraph.diversityExportVector (some 0) ∧ splitGraph.diversityExportVector (some 0)
        < 1.9613 := by
  rw [diversityExportVector_some_eq]
  exact exp_binEntropy_split_bounds

/-- **The one-rule cyclic grammar `L → a b⟨L⟩ | c` has `eff(L) ∈ [2.3518, 2.3519)`.** -/
theorem diversityExportVector_zero_bounds :
    2.3518 ≤ stayExitGraph.diversityExportVector 0 ∧ stayExitGraph.diversityExportVector 0 < 2.3519
        := by
  obtain ⟨hlo, hhi⟩ := stayExitGraph_isStayExit.diversityExportVector_bounds
      stayExitGraph_productive
  exact ⟨by linarith, by linarith⟩

/-- **Production `0` of the one-rule cyclic grammar is a stay.** -/
theorem isStay_zero_zero : Condensation.IsStay stayExitGraph 0 0 :=
  ⟨0, Condensation.mem_component_self _ _, by decide⟩

end StaySplitWitness

end PricedGrammars
