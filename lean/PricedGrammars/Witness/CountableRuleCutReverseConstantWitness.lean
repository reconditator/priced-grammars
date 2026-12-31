/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ProductOfSmallSteps
import PricedGrammars.Witness.CountableRuleCutSharpConstantWitness

/-!
# The constant `e^{θ−1}` of the rule cut is sharp from a lower bound to an upper one

A lower cut-output bound `θ` at a solved charge of the rule cut gives the upper cut-output bound
`e^{θ−1}` at the partner solved charge of the grammar. No smaller function of `θ` does. On
`M_i → a | ⟨M_{i+1}⟩⟨B_i⟩`, `B_i → b | b′` cut the second production of `M_i` at the first `n`
levels, and `b′` where `θ(B_i) > 1`. At every rule `B_i` the cut raises the value by exactly
`θ(B_i)`, and `B_i` is dear beside `M_{i+1}`, so the dropped production of `M_i` was cheaper before
the cut by nearly the whole factor `θ(B_i)`. A step that costs `θ` the factor `q` then costs an
upper bound the factor `1 + (q − 1)θ(B_i)`, nearly. The product approaches `e^{t−1}` as the levels
are refined.

## Main results

* `CountableSkeleton.RuleCutReverseConstantWitness.exists_isLowerCutOutputBound_lt` — for every
  `t > 1` and every `b < e^{t−1}` there are a positive charge, unnormalised shares and kept sets on
  this skeleton, a solved charge `x` of the grammar and one `y` of the rule cut, and a lower
  cut-output bound `θ` at `y`, finite and tending to one along the rules, with `x ≤ y ≤ θ·x` and
  `θ(M_0) = t`, such that every upper cut-output bound at `x` exceeds `b` at `M_0`.

## Modeling decisions

* The rules are `ℕ × Bool`: `(i, false)` is `M_i` and `(i, true)` is `B_i`; at `M_i` the production
  `false` is `a`, at `B_i` it is `b`. Values are functions of the number `n − i` of levels left
  before the cut ends, in `ℝ≥0`, read in `[0, ∞]`; past level `n` every production is kept.
* The terminal productions of `B_i` are charged `β = 2tn`, large beside the other values.

## Scope

* That `e^{θ−1}` is an upper cut-output bound at `x` is
  `CountableSkeleton.isUpperCutOutputBound_of_isLowerCutOutputBound`.

## Tags

countable skeleton, rule cut, cut-output bound, sharp constant, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace RuleCutReverseConstantWitness

open RuleCutSharpConstantWitness (level_cases)

/-- **The skeleton** `M_i → a | ⟨M_{i+1}⟩⟨B_i⟩`, `B_i → b | b′`. -/
abbrev sideChain : CountableSkeleton (ℕ × Bool) where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult v b := match v with
    | (i, false) => if b then Finsupp.single (i + 1, false) 1 + Finsupp.single (i, true) 1 else 0
    | (_, true) => 0

/-- The production charge of `a` is its charge. -/
theorem prodCharge_main_false (γ : ∀ v, sideChain.Production v → ℝ≥0) (x : ℕ × Bool → ℝ≥0∞)
    (i : ℕ) : sideChain.prodCharge γ x (R := (i, false)) false = γ (i, false) false := by
  simp [prodCharge]

/-- The production charge of `⟨M_{i+1}⟩⟨B_i⟩`. -/
theorem prodCharge_main_true (γ : ∀ v, sideChain.Production v → ℝ≥0) (x : ℕ × Bool → ℝ≥0∞)
    (i : ℕ) : sideChain.prodCharge γ x (R := (i, false)) true =
      γ (i, false) true + (x (i + 1, false) + x (i, true)) := by
  have h := Finsupp.sum_add_index' (f := Finsupp.single ((i + 1, false) : ℕ × Bool) 1)
    (g := Finsupp.single ((i, true) : ℕ × Bool) 1) (h := fun S (k : ℕ) => (k : ℝ≥0∞) * x S)
    (by simp) (by intros; push_cast; ring)
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
  simp only [Nat.cast_one, one_mul] at h
  rw [prodCharge]
  exact congrArg _ h

/-- The production charge of either production of `B_i` is its charge. -/
theorem prodCharge_side (γ : ∀ v, sideChain.Production v → ℝ≥0) (x : ℕ × Bool → ℝ≥0∞) (i : ℕ)
    (b : Bool) : sideChain.prodCharge γ x (R := (i, true)) b = γ (i, true) b := by
  simp [prodCharge]

/-- A sum over the two productions of a rule. -/
theorem tsum_rule {v : ℕ × Bool} (f : sideChain.Production v → ℝ≥0∞) :
    ∑' b, f b = f false + f true := by
  change ∑' b : Bool, f b = _
  rw [tsum_bool]

/-! ### The family -/

variable (q β : ℝ≥0) (n : ℕ)

/-- The grammar's value at `M` with `j` cut levels ahead. -/
def gVal (q β : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 1
  | j + 1 => (1 + (q - 1) * (2 + β) / (1 + (gVal q β j + β / q ^ j)))⁻¹

/-- The charge: `β` at `B_i`; at `M_i` the pass `1`, the stop `1` on the cut and `2` past it. -/
def charge : ∀ v, sideChain.Production v → ℝ≥0 := fun v b =>
  if v.2 then β else if b then 1 else if n ≤ v.1 then 2 else 1

/-- The shares, in `ℝ≥0`. -/
def share : ∀ v, sideChain.Production v → ℝ≥0 := fun v b =>
  if v.2 then
    (if n ≤ v.1 + 1 then 1 / 2 else if b then q ^ (n - (v.1 + 1)) - 1 else 1)
  else if n ≤ v.1 then (if b then (2 + β) / 2 else 1)
  else if b then (q - 1) * (2 + β) else 1

/-- The kept sets: past the cut everything, on it the first production. -/
def keep : ∀ v, Set (sideChain.Production v) := fun v =>
  {b | n ≤ (if v.2 then v.1 + 1 else v.1) ∨ b = false}

/-- The lower bound: `q` to the number of cut levels ahead, one level later at `B_i`. -/
def bound : ℕ × Bool → ℝ≥0 := fun v => q ^ (n - (if v.2 then v.1 + 1 else v.1))

/-- The grammar's solved charge. -/
def gSol : ℕ × Bool → ℝ≥0 := fun v =>
  if v.2 then β / q ^ (n - (v.1 + 1)) else gVal q β (n - v.1)

/-- The rule cut's solved charge: `1` at `M_i`, `β` at `B_i`. -/
def cSol : ℕ × Bool → ℝ≥0 := fun v => if v.2 then β else 1

variable {q β n}

/-- The grammar's value at `M` is positive and at most one. -/
theorem gVal_pos_le (j : ℕ) : 0 < gVal q β j ∧ gVal q β j ≤ 1 := by
  cases j with
  | zero => exact ⟨one_pos, le_rfl⟩
  | succ j => exact ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ le_self_add⟩

/-- The dropped production's gain: at most `q^j`. Here `q > 1` and the grammar's value is at least
`q^{−j}`. -/
theorem div_le_pow (hq : 1 < q) (j : ℕ) (h : (q ^ j)⁻¹ ≤ gVal q β j) :
    (2 + β) / (1 + (gVal q β j + β / q ^ j)) ≤ q ^ j := by
  have hqj : 0 < q ^ j := pow_pos (zero_lt_one.trans hq) j
  have h1 : (q ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hq.le)
  rw [div_le_iff₀ (by positivity)]
  calc 2 + β = q ^ j * ((q ^ j)⁻¹ + ((q ^ j)⁻¹ + β / q ^ j)) := by field_simp; ring
    _ ≤ q ^ j * (1 + (gVal q β j + β / q ^ j)) := by gcongr

/-- The rule cut's value `1` at `M` is at most `q^j` times the grammar's. Here `q > 1`. -/
theorem inv_pow_le_gVal (hq : 1 < q) (j : ℕ) : (q ^ j)⁻¹ ≤ gVal q β j := by
  induction j with
  | zero => simp [gVal]
  | succ j ih =>
    have hq0 : 0 < q := zero_lt_one.trans hq
    rw [gVal]
    refine inv_anti₀ (by positivity) ?_
    calc 1 + (q - 1) * (2 + β) / (1 + (gVal q β j + β / q ^ j))
        = 1 + (q - 1) * ((2 + β) / (1 + (gVal q β j + β / q ^ j))) := by rw [mul_div_assoc]
      _ ≤ q ^ j + (q - 1) * q ^ j := by
          gcongr
          · exact one_le_pow₀ hq.le
          · exact div_le_pow hq j ih
      _ = (1 + (q - 1)) * q ^ j := by ring
      _ = q ^ (j + 1) := by rw [add_tsub_cancel_of_le hq.le, pow_succ, mul_comm]

/-- The charge is positive. Here `β > 0`. -/
theorem isPositiveCharge_charge (hβ : 0 < β) : sideChain.IsPositiveCharge (charge β n) := by
  rintro ⟨i, c⟩ b
  simp only [charge]
  split_ifs <;> positivity

/-- The shares are positive. Here `q > 1`. -/
theorem share_pos (hq : 1 < q) : ∀ v b, 0 < share q β n v b := by
  rintro ⟨i, c⟩ b
  have hq1 : 0 < q - 1 := tsub_pos_of_lt hq
  simp only [share]
  split_ifs with h1 h2 h3 h4 h5 h6
  · positivity
  · exact tsub_pos_of_lt (one_lt_pow₀ hq (by omega))
  all_goals positivity

/-- The shares are unnormalised shares. Here `q > 1`. -/
theorem isUnnormalizedShares_share (hq : 1 < q) :
    sideChain.IsUnnormalizedShares fun v b => (share q β n v b : ℝ≥0∞) :=
  fun v b => ⟨ENNReal.coe_pos.mpr (share_pos hq v b), ENNReal.coe_ne_top⟩

/-- The charged operator at `M_i`, at values in `ℝ≥0`, is `z` if `z ≠ 0` and
`z⁻¹ = m(a)/γ(a) + m(pass)/(1 + x(M_{i+1}) + x(B_i))`. Here `β > 0`. -/
theorem chargedPhiAtShares_main (hβ : 0 < β) (m : ∀ v, sideChain.Production v → ℝ≥0)
    (x : ℕ × Bool → ℝ≥0) (i : ℕ) {z : ℝ≥0} (hz : z ≠ 0)
    (h : m (i, false) false / charge β n (i, false) false +
      m (i, false) true / (1 + (x (i + 1, false) + x (i, true))) = z⁻¹) :
    sideChain.chargedPhiAtShares (charge β n) (fun v b => (m v b : ℝ≥0∞))
      (fun v => (x v : ℝ≥0∞)) (i, false) = z := by
  have h1 : charge β n (i, false) true = 1 := by simp [charge]
  have h0 : charge β n (i, false) false ≠ 0 := (isPositiveCharge_charge hβ _ _).ne'
  rw [chargedPhiAtShares_apply, tsum_rule, prodCharge_main_false, prodCharge_main_true, h1,
    ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_div h0,
    ← ENNReal.coe_div (by positivity), ← ENNReal.coe_add, h, ENNReal.coe_inv hz, inv_inv]

/-- The charged operator at `B_i`, at values in `ℝ≥0`, is `z` if `z ≠ 0` and
`z⁻¹ = (m(b) + m(b′))/β`. Here `β > 0`. -/
theorem chargedPhiAtShares_side (hβ : 0 < β) (m : ∀ v, sideChain.Production v → ℝ≥0)
    (x : ℕ × Bool → ℝ≥0) (i : ℕ) {z : ℝ≥0} (hz : z ≠ 0)
    (h : m (i, true) false / β + m (i, true) true / β = z⁻¹) :
    sideChain.chargedPhiAtShares (charge β n) (fun v b => (m v b : ℝ≥0∞))
      (fun v => (x v : ℝ≥0∞)) (i, true) = z := by
  have h1 : ∀ b, charge β n (i, true) b = β := fun b => by simp [charge]
  rw [chargedPhiAtShares_apply, tsum_rule, prodCharge_side, prodCharge_side, h1, h1,
    ← ENNReal.coe_div hβ.ne', ← ENNReal.coe_div hβ.ne', ← ENNReal.coe_add, h, ENNReal.coe_inv hz,
    inv_inv]

/-- The grammar's solved charge is positive. Here `q > 1` and `β > 0`. -/
theorem gSol_pos (hq : 1 < q) (hβ : 0 < β) (v : ℕ × Bool) : 0 < gSol q β n v := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  simp only [gSol]
  split_ifs
  · positivity
  · exact (gVal_pos_le _).1

/-- **The grammar's solved charge.** Here `q > 1` and `β > 0`. -/
theorem isSolvedCharge_gSol (hq : 1 < q) (hβ : 0 < β) :
    sideChain.IsSolvedCharge (charge β n) (fun v b => (share q β n v b : ℝ≥0∞))
      fun v => (gSol q β n v : ℝ≥0∞) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine ⟨fun v => ENNReal.coe_pos.mpr (gSol_pos hq hβ v), fun _ => ENNReal.coe_ne_top,
    funext ?_⟩
  rintro ⟨i, c⟩
  cases c
  · refine chargedPhiAtShares_main hβ _ _ i (gSol_pos hq hβ _).ne' ?_
    rcases level_cases n i with ⟨h, h', hi⟩ | ⟨j, h, h', hi⟩
    · simp only [share, charge, gSol, h, h', hi, if_true, Bool.false_eq_true, if_false, gVal,
        pow_zero, div_one, inv_one]
      rw [show 1 + (1 + β) = 2 + β by ring, div_div, mul_comm 2, ← div_div,
        div_self (by positivity)]
      apply NNReal.coe_injective; push_cast; norm_num
    · simp only [share, charge, gSol, h, h', not_le.mpr hi, if_true, Bool.false_eq_true,
        if_false, gVal, inv_inv, div_one]
  · refine chargedPhiAtShares_side hβ _ _ i (gSol_pos hq hβ _).ne' ?_
    rw [← add_div, gSol]
    simp only [if_true, inv_div]
    congr 1
    simp only [share, if_true, Bool.false_eq_true, if_false]
    split_ifs with hi
    · rw [Nat.sub_eq_zero_of_le hi, pow_zero]
      apply NNReal.coe_injective; push_cast; norm_num
    · exact add_tsub_cancel_of_le (one_le_pow₀ hq.le)

/-- The kept shares, in `ℝ≥0`. -/
theorem keptShares_eq :
    sideChain.keptShares (fun v b => (share q β n v b : ℝ≥0∞)) (keep n) = fun v b =>
      ((if n ≤ (if v.2 then v.1 + 1 else v.1) ∨ b = false then share q β n v b else 0 : ℝ≥0) :
        ℝ≥0∞) := by
  funext v b
  simp only [keptShares_apply, Set.indicator_apply, keep, Set.mem_ofPred_eq]
  split_ifs <;> simp

/-- **The rule cut's solved charge.** Here `β > 0`. -/
theorem isSolvedCharge_cSol (hβ : 0 < β) :
    sideChain.IsSolvedCharge (charge β n)
      (sideChain.keptShares (fun v b => (share q β n v b : ℝ≥0∞)) (keep n))
      fun v => (cSol β v : ℝ≥0∞) := by
  have hpos : ∀ v, 0 < cSol β v := fun v => by
    simp only [cSol]; split_ifs
    · exact hβ
    · exact one_pos
  refine ⟨fun v => ENNReal.coe_pos.mpr (hpos v), fun _ => ENNReal.coe_ne_top, funext ?_⟩
  rw [keptShares_eq]
  rintro ⟨i, c⟩
  cases c
  · refine chargedPhiAtShares_main hβ _ _ i (hpos _).ne' ?_
    by_cases hi : n ≤ i
    · simp only [share, charge, cSol, hi, if_true, Bool.false_eq_true, if_false, true_or, inv_one]
      rw [show 1 + (1 + β) = 2 + β by ring, div_div, mul_comm 2, ← div_div,
        div_self (by positivity)]
      apply NNReal.coe_injective; push_cast; norm_num
    · simp [share, charge, cSol, hi]
  · refine chargedPhiAtShares_side hβ _ _ i (hpos _).ne' ?_
    rw [← add_div]
    by_cases hi : n ≤ i + 1
    · simp only [share, cSol, hi, if_true, true_or]
      rw [← one_div]; congr 1
      apply NNReal.coe_injective; push_cast; norm_num
    · simp [share, cSol, hi]

/-- Where everything is kept nothing is dropped. -/
theorem cutOutput_past {v : ℕ × Bool} (hi : n ≤ (if v.2 then v.1 + 1 else v.1))
    (f : sideChain.Production v → ℝ≥0∞) : ∑' b, (keep n v)ᶜ.indicator f b = 0 := by
  rw [tsum_rule]; simp [keep, hi]

/-- On the cut the dropped production is the second. -/
theorem cutOutput_on {v : ℕ × Bool} (hi : ¬ n ≤ (if v.2 then v.1 + 1 else v.1))
    (f : sideChain.Production v → ℝ≥0∞) : ∑' b, (keep n v)ᶜ.indicator f b = f true := by
  rw [tsum_rule]; simp [keep, hi]

/-- The references of `M_i`. -/
theorem refs_main {i : ℕ} {S : ℕ × Bool} (h : sideChain.Refs (i, false) S) :
    S = (i + 1, false) ∨ S = (i, true) := by
  obtain ⟨b, hb⟩ := h
  by_contra hne
  rw [not_or] at hne
  refine hb ?_
  cases b
  · simp
  · simp [Ne.symm hne.1, Ne.symm hne.2]

/-- `B_i` references nothing. -/
theorem not_refs_side {i : ℕ} {S : ℕ × Bool} : ¬ sideChain.Refs (i, true) S := by
  rintro ⟨b, hb⟩; exact hb rfl

/-- **The bound is a lower cut-output bound at the rule cut's solved charge.** Here `q > 1` and
`β > 0`. -/
theorem isLowerCutOutputBound_bound (hq : 1 < q) (hβ : 0 < β) :
    sideChain.IsLowerCutOutputBound (charge β n) (fun v b => (share q β n v b : ℝ≥0∞)) (keep n)
      (fun v => (cSol β v : ℝ≥0∞)) fun v => (bound q n v : ℝ≥0∞) := by
  rintro ⟨i, c⟩
  cases c
  · rcases level_cases n i with ⟨h, h', hi⟩ | ⟨j, h, h', hi⟩
    · rw [cutOutput_past (by simpa using hi), add_zero]
      refine ⟨by simp [bound, h], fun S hS => ?_⟩
      rcases refs_main hS with rfl | rfl <;> simp [bound, h, h']
    · have hco : sideChain.pricingOutput (charge β n) (fun v b => (share q β n v b : ℝ≥0∞))
          (fun v => (cSol β v : ℝ≥0∞)) (i, false) true = ((q - 1 : ℝ≥0) : ℝ≥0∞) := by
        rw [pricingOutput_apply, prodCharge_main_true]
        simp only [share, charge, cSol, not_le.mpr hi, if_true, Bool.false_eq_true, if_false]
        rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_mul,
          ← ENNReal.coe_div (by positivity)]
        congr 1
        rw [show 1 + (1 + β) = 2 + β by ring, mul_one, mul_div_assoc, div_self (by positivity),
          mul_one]
      have hone : (1 : ℝ≥0∞) + ((q - 1 : ℝ≥0) : ℝ≥0∞) = q := by
        rw [← ENNReal.coe_one, ← ENNReal.coe_add, add_tsub_cancel_of_le hq.le]
      rw [cutOutput_on (by simpa using hi), hco, hone]
      refine ⟨?_, fun S hS => ?_⟩
      · simp only [bound, Bool.false_eq_true, if_false, h]
        exact_mod_cast le_self_pow₀ hq.le (by omega)
      · rcases refs_main hS with rfl | rfl <;>
          simp only [bound, Bool.false_eq_true, if_false, if_true, h, h', ← ENNReal.coe_mul,
            pow_succ, mul_comm, le_refl]
  · refine ⟨?_, fun S hS => absurd hS not_refs_side⟩
    by_cases hi : n ≤ i + 1
    · rw [cutOutput_past (by simpa using hi), add_zero]
      simp [bound, Nat.sub_eq_zero_of_le hi]
    · rw [cutOutput_on (by simpa using hi), pricingOutput_apply, prodCharge_side]
      simp only [share, charge, cSol, bound, hi, if_true, if_false]
      rw [ENNReal.mul_div_cancel_right (ENNReal.coe_ne_zero.mpr hβ.ne') ENNReal.coe_ne_top,
        ← ENNReal.coe_one, ← ENNReal.coe_add, add_tsub_cancel_of_le (one_le_pow₀ hq.le)]

/-- An upper cut-output bound at the grammar's solved charge is at least a product over the cut
levels ahead. Here `β > 0` and `j ≤ n`. -/
theorem prod_le_of_isUpperCutOutputBound (hβ : 0 < β) {θ : ℕ × Bool → ℝ≥0∞}
    (hθ : sideChain.IsUpperCutOutputBound (charge β n) (fun v b => (share q β n v b : ℝ≥0∞))
      (keep n) (fun v => (gSol q β n v : ℝ≥0∞)) θ) (j : ℕ) (hj : j ≤ n) :
    ((∏ k ∈ Finset.range j, (gVal q β (k + 1))⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ θ (n - j, false) := by
  induction j with
  | zero =>
    have := (hθ (n, false)).1
    rw [cutOutput_past (by simp), tsub_zero, mul_one] at this
    simpa using this
  | succ j ih =>
    have hi : ¬ n ≤ n - (j + 1) := by omega
    have h : n - (n - (j + 1)) = j + 1 := by omega
    have hs : n - (j + 1) + 1 = n - j := by omega
    have hs' : n - (n - j) = j := by omega
    have href := (hθ (n - (j + 1), false)).2 (n - j, false)
      (hs ▸ ⟨true, by simp⟩)
    have hG := gVal_pos_le (q := q) (β := β) (j + 1)
    set D : ℝ≥0 := 1 + (gVal q β j + β / q ^ j) with hD
    have hco : (1 : ℝ≥0∞) - sideChain.pricingOutput (charge β n)
        (fun v b => (share q β n v b : ℝ≥0∞)) (fun v => (gSol q β n v : ℝ≥0∞))
        (n - (j + 1), false) true = gVal q β (j + 1) := by
      rw [pricingOutput_apply, prodCharge_main_true]
      simp only [share, charge, gSol, hi, if_true, Bool.false_eq_true, if_false, h, hs, hs']
      rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_mul,
        ← ENNReal.coe_div (by positivity), ← ENNReal.coe_one, ← ENNReal.coe_sub, ENNReal.coe_inj]
      refine tsub_eq_of_eq_add ?_
      have hg : gVal q β (j + 1) * (1 + (q - 1) * (2 + β) / D) = 1 := by
        rw [gVal]; exact inv_mul_cancel₀ (by positivity)
      calc 1 = gVal q β (j + 1) * (1 + (q - 1) * (2 + β) / D) := hg.symm
        _ = gVal q β (j + 1) + (q - 1) * (2 + β) * gVal q β (j + 1) / D := by ring
    rw [cutOutput_on (by simpa using hi), hco] at href
    rw [Finset.prod_range_succ, ENNReal.coe_mul, ENNReal.coe_inv hG.1.ne', ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul ((ih (by omega)).trans href)

/-- **The constant `e^{θ−1}` is sharp from a lower bound to an upper one.** -/
theorem exists_isLowerCutOutputBound_lt {t b : ℝ} (ht : 1 < t) (hb : b < Real.exp (t - 1)) :
    ∃ (γ : ∀ v, sideChain.Production v → ℝ≥0) (m : ∀ v, sideChain.Production v → ℝ≥0∞)
      (A : ∀ v, Set (sideChain.Production v)) (x y θ : ℕ × Bool → ℝ≥0∞),
      sideChain.IsPositiveCharge γ ∧ sideChain.IsUnnormalizedShares m ∧
      sideChain.IsSolvedCharge γ m x ∧ sideChain.IsSolvedCharge γ (sideChain.keptShares m A) y ∧
      x ≤ y ∧ (∀ v, y v ≤ θ v * x v) ∧ (∀ v, θ v ≠ ⊤) ∧ Tendsto θ cofinite (𝓝 1) ∧
      sideChain.IsLowerCutOutputBound γ m A y θ ∧ θ (0, false) = ENNReal.ofReal t ∧
      ∀ θ', sideChain.IsUpperCutOutputBound γ m A x θ' → ENNReal.ofReal b < θ' (0, false) := by
  obtain ⟨n, q', hn, hq', hqn, hlt⟩ := Real.exists_lt_prod_one_add_geometric_step ht hb
  lift q' to ℝ≥0 using zero_le_one.trans hq'.le with q
  have hq : 1 < q := by exact_mod_cast hq'
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hn0 : (0 : ℝ≥0) < n := by exact_mod_cast hn
  set β : ℝ≥0 := 2 * q ^ n * n with hβdef
  have hβ : 0 < β := by positivity
  refine ⟨charge β n, fun v b => (share q β n v b : ℝ≥0∞), keep n,
    fun v => (gSol q β n v : ℝ≥0∞), fun v => (cSol β v : ℝ≥0∞), fun v => (bound q n v : ℝ≥0∞),
    isPositiveCharge_charge hβ, isUnnormalizedShares_share hq, isSolvedCharge_gSol hq hβ,
    isSolvedCharge_cSol hβ, ?_, ?_, fun _ => ENNReal.coe_ne_top, ?_,
    isLowerCutOutputBound_bound hq hβ, ?_, fun θ' hθ' => ?_⟩
  · rintro ⟨i, c⟩
    refine ENNReal.coe_le_coe.mpr ?_
    cases c
    · simpa [gSol, cSol] using (gVal_pos_le (q := q) (β := β) (n - i)).2
    · simpa [gSol, cSol] using div_le_self bot_le (one_le_pow₀ hq.le)
  · rintro ⟨i, c⟩
    rw [← ENNReal.coe_mul]
    refine ENNReal.coe_le_coe.mpr ?_
    cases c
    · simp only [bound, gSol, cSol, Bool.false_eq_true, if_false]
      have := inv_pow_le_gVal (β := β) hq (n - i)
      rwa [inv_le_iff_one_le_mul₀' (pow_pos hq0 _)] at this
    · simp only [bound, gSol, cSol, if_true]
      rw [mul_div_cancel₀ _ (pow_pos hq0 _).ne']
  · refine tendsto_const_nhds.congr' ?_
    have hfin : {v : ℕ × Bool | v.1 < n}.Finite :=
      ((Set.finite_lt_nat n).prod (Set.finite_univ (α := Bool))).subset fun v hv => ⟨hv, trivial⟩
    filter_upwards [hfin.compl_mem_cofinite] with v hv
    have hv' : n ≤ v.1 := not_lt.mp hv
    have : n - (if v.2 then v.1 + 1 else v.1) = 0 := by split_ifs <;> omega
    simp [bound, this]
  · simp only [bound, Bool.false_eq_true, if_false, tsub_zero]
    rw [← hqn, ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
  · have h := prod_le_of_isUpperCutOutputBound hβ hθ' n le_rfl
    rw [Nat.sub_self] at h
    refine lt_of_lt_of_le ?_ h
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff
      (NNReal.coe_pos.mpr (Finset.prod_pos fun k _ => inv_pos.mpr (gVal_pos_le _).1))]
    refine hlt.trans_le ?_
    rw [NNReal.coe_prod]
    have hq1 : (0 : ℝ) ≤ q - 1 := by linarith
    refine Finset.prod_le_prod (fun k _ => by positivity) fun k hk => ?_
    have hkey : q ^ k * (n / (n + 1)) ≤ (2 + β) / (1 + (gVal q β k + β / q ^ k)) := by
      have hqk : 0 < q ^ k := pow_pos hq0 k
      have hqkn : q ^ k ≤ q ^ n := pow_le_pow_right₀ hq.le (Finset.mem_range.mp hk).le
      rw [le_div_iff₀ (by positivity)]
      calc q ^ k * (n / (n + 1)) * (1 + (gVal q β k + β / q ^ k))
          ≤ q ^ k * (n / (n + 1)) * (1 + (1 + β / q ^ k)) := by
            gcongr; exact (gVal_pos_le k).2
        _ = n / (n + 1) * (2 * q ^ k + β) := by field_simp; ring
        _ ≤ n / (n + 1) * (2 * q ^ n + β) := by gcongr
        _ = β := by rw [hβdef]; field_simp; ring
        _ ≤ 2 + β := le_add_self
    rw [gVal, inv_inv, mul_div_assoc, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hq.le,
      NNReal.coe_one, mul_assoc]
    gcongr
    have := NNReal.coe_le_coe.mpr hkey
    push_cast at this ⊢
    exact this

end RuleCutReverseConstantWitness

end CountableSkeleton

end PricedGrammars
