/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Countable.EnumeratedPresentation
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Computability.EventSequence
import PricedGrammars.Witness.CountableHypothesisLevelWitness

/-!
# One floor at each of infinitely many rules: the third level

The rules are `R_n → ⟨R_{n+1}⟩ | a_1 | a_2 | …`, infinitely many rules each with infinitely many
productions, and `R_0` reaches them all. Each rule carries an event sequence of its own: the charge
of its `k`-th production is `2^{-k}` at an event and `1` otherwise. A rule has a charge floor
exactly when its sequence has finitely many events, a `Σ⁰₂` condition; "every rule has one" asks it
of infinitely many rules, and is `Π⁰₃`-complete.

## Main definitions

* `CountableSkeleton.RuleFloorLevelWitness.manyRows` — the skeleton.
* `CountableSkeleton.RuleFloorLevelWitness.eventCharge` — the charge.

## Main results

* `RuleFloorLevelWitness.reach_manyRows` — the start reaches every rule.
* `RuleFloorLevelWitness.hasPerRuleChargeFloor_eventCharge_iff`,
  `RuleFloorLevelWitness.hasPositiveRuleFloor_eventCharge_iff` — the two floors hold exactly when
  every sequence has finitely many events.
* `RuleFloorLevelWitness.exists_isPiComplete_hasPerRuleChargeFloor` — a charge floor at every rule,
  `Σ m/γ` finite at every rule, and, for the quotients `share / charge` taken as shares, finite
  share scale at every rule are each `Π⁰₃`-complete.

## Modeling decisions

* **The shares are fixed**, `2^{-(k+1)}` at every rule, a share profile; the program enters through
  the charge alone.

## Scope

* The levels attained; the upper bounds are in `PricedGrammars.Countable.HypothesisLevels`. With
  finitely many productions at each rule the same questions are at the first level.

## Tags

witness, countable skeleton, charge floor, share scale, enumerated presentation
-/

@[expose] public section

open Nat.Partrec ArithmeticalHierarchy
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace RuleFloorLevelWitness

open HypothesisLevelWitness (half_pow_le half_pow_ne_top half_pow_pos)

/-- **The rules `R_n → ⟨R_{n+1}⟩ | a_1 | a_2 | …`**: production `0` passes to the next rule and
every other production is terminal. -/
noncomputable abbrev manyRows : CountableSkeleton ℕ where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n k := bif decide (k = 0) then Finsupp.single (n + 1) 1 else 0

/-- Its enumerated presentation. -/
noncomputable def manyRowsPresentation : EnumeratedPresentation fun _ : Code ↦ manyRows where
  enum _ y := some (bif decide (y.2 = 0) then [y.1 + 1] else [])
  computable_enum := (Computable.option_some.comp (Computable.cond
    (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0))
    (Computable.list_cons.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))
      (Computable.const [])) (Computable.const []))).to₂
  prodEquiv _ _ := (Equiv.subtypeUnivEquiv fun _ ↦ rfl).symm
  mult_eq _ n k := by
    change (bif decide (k = 0) then Finsupp.single (n + 1) 1 else 0) = _
    cases h : decide (k = 0) <;> simp [h]

/-- The start `R_0` reaches every rule. -/
theorem reach_manyRows (n : ℕ) : manyRows.Reach 0 n := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih => exact ih.tail ⟨(0 : ℕ), by simp⟩

/-- Every rule is productive. -/
theorem productive_manyRows : manyRows.Productive := fun n ↦
  .step (1 : ℕ) fun S hS ↦ absurd (by simp) hS

/-- The charge `2^{-k}` at the events of the rule's own sequence and `1` elsewhere. -/
noncomputable def eventCharge (ev : ℕ → ℕ → Bool) : ∀ n, manyRows.Production n → ℝ≥0 :=
  fun n (k : ℕ) ↦ bif ev n k then 2⁻¹ ^ k else 1

/-- The shares `2^{-(k+1)}` at every rule. -/
noncomputable def geomShares : ∀ n, manyRows.Production n → ℝ≥0∞ := fun _ (k : ℕ) ↦ 2⁻¹ ^ (k + 1)

/-- The shares are a share profile. -/
theorem isShareProfile_geomShares : manyRows.IsShareProfile geomShares :=
  ⟨fun _ k ↦ ⟨half_pow_pos _, half_pow_ne_top _⟩, fun _ ↦ by
    change ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

/-- The charge is positive. -/
theorem isPositiveCharge_eventCharge (ev : ℕ → ℕ → Bool) :
    manyRows.IsPositiveCharge (eventCharge ev) := fun n k ↦ by
  change 0 < bif ev n k then (2⁻¹ : ℝ≥0) ^ k else 1
  cases ev n k <;> simp

/-- The charge in `[0, ∞]`. -/
theorem coe_eventCharge (ev : ℕ → ℕ → Bool) (n k : ℕ) :
    (eventCharge ev n k : ℝ≥0∞) = bif ev n k then 2⁻¹ ^ k else 1 := by
  cases h : ev n k <;> simp [eventCharge, h, ENNReal.inv_pow]

/-- **Every rule has a charge floor exactly when every rule has finitely many events.** -/
theorem hasPerRuleChargeFloor_eventCharge_iff (ev : ℕ → ℕ → Bool) :
    manyRows.HasPerRuleChargeFloor (eventCharge ev) ↔ ∀ n, {t | ev n t = true}.Finite := by
  refine forall_congr' fun n ↦ ⟨fun ⟨c, hc, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hc (show (2⁻¹ : ℝ≥0) < 1 by
      rw [← NNReal.coe_lt_coe]; norm_num)
    refine (Set.finite_lt_nat K).subset fun t ht ↦ ?_
    by_contra hKt
    have h1 : c ≤ 2⁻¹ ^ t := by simpa [eventCharge, show ev n t = true from ht] using h t
    have h2 : (2⁻¹ : ℝ≥0) ^ t ≤ 2⁻¹ ^ K :=
      pow_le_pow_right_of_le_one' (by rw [← NNReal.coe_le_coe]; norm_num) (not_lt.1 hKt)
    exact absurd (h1.trans h2) (not_le.2 hK)
  · obtain ⟨B, hB⟩ := h.bddAbove
    refine ⟨2⁻¹ ^ B, by positivity, fun k ↦ ?_⟩
    have hone : (2⁻¹ : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
    cases hk : ev n k
    · simpa [eventCharge, hk] using pow_le_one' hone B
    · simpa [eventCharge, hk] using pow_le_pow_right_of_le_one' hone (hB hk)

/-- **`Σ m/γ` is finite at every rule exactly when every rule has finitely many events.** -/
theorem hasPositiveRuleFloor_eventCharge_iff (ev : ℕ → ℕ → Bool) :
    manyRows.HasPositiveRuleFloor (eventCharge ev) geomShares ↔
      ∀ n, {t | ev n t = true}.Finite := by
  refine forall_congr' fun n ↦ ?_
  have hterm : ∀ k : ℕ, geomShares n k / (eventCharge ev n k : ℝ≥0∞) =
      bif ev n k then 2⁻¹ else 2⁻¹ ^ (k + 1) := fun k ↦ by
    rw [coe_eventCharge]
    cases ev n k
    · simp [geomShares]
    · change (2⁻¹ : ℝ≥0∞) ^ (k + 1) / 2⁻¹ ^ k = 2⁻¹
      rw [pow_succ', mul_div_assoc, ENNReal.div_self (half_pow_pos k).ne' (half_pow_ne_top k),
        mul_one]
  constructor
  · intro h
    by_contra hinf
    have := (show {t | ev n t = true}.Infinite from hinf).to_subtype
    refine h (top_unique ?_)
    calc (⊤ : ℝ≥0∞) = ∑' _ : {t | ev n t = true}, (2⁻¹ : ℝ≥0∞) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (by simp)).symm
      _ = ∑' t : {t | ev n t = true}, geomShares n (t : ℕ) / (eventCharge ev n (t : ℕ) : ℝ≥0∞) :=
          tsum_congr fun t ↦ by rw [hterm, show ev n t = true from t.2, cond_true]
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
  · intro hfin
    have hle : ∀ k : ℕ, geomShares n k / (eventCharge ev n k : ℝ≥0∞) ≤
        (if k ∈ hfin.toFinset then 2⁻¹ else 0) + 2⁻¹ ^ (k + 1) := fun k ↦ by
      rw [hterm]
      cases hk : ev n k
      · exact le_add_self
      · rw [if_pos (by simpa using hk)]; exact le_self_add
    refine ((ENNReal.tsum_le_tsum hle).trans_lt ?_).ne
    rw [ENNReal.tsum_add, tsum_eq_sum (s := hfin.toFinset) fun k hk ↦ if_neg hk]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.sum_lt_top.2 fun k _ ↦ by split_ifs; all_goals simp, ?_⟩
    rw [ENNReal.tsum_geometric_add_one]
    exact lt_top_iff_ne_top.2 (ENNReal.mul_ne_top (by simp) (by simp))

/-- The charge is computable, for a computable double family of event sequences. -/
theorem isComputableRow_eventCharge {ev : Code × ℕ → ℕ → Bool} (hev : Computable₂ ev) :
    manyRowsPresentation.IsComputableRow fun c n k ↦
      (eventCharge (fun n ↦ ev (c, n)) n k : ℝ≥0∞) := by
  refine ⟨fun c y ↦ bif ev (c, y.1) y.2 then FracCode.pow (some (1, 1)) y.2 else FracCode.ofNat 1,
    ?_, fun c n k ↦ ?_⟩
  · exact (Computable.cond (hev.comp (Computable.fst.pair (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)) (FracCode.primrec₂_pow.to_comp.comp
        (Computable.const _) (Computable.snd.comp Computable.snd)) (Computable.const _)).to₂
  · change (eventCharge (fun n ↦ ev (c, n)) n k : ℝ≥0∞) = ENNReal.ofFracCode
      (bif ev (c, n) k then FracCode.pow (some (1, 1)) k else FracCode.ofNat 1)
    rw [coe_eventCharge]
    cases ev (c, n) k
    · simp
    · exact (ENNReal.ofFracCode_pow_half k).symm

/-- The shares are computable. -/
theorem isComputableRow_geomShares :
    manyRowsPresentation.IsComputableRow fun _ ↦ geomShares :=
  ⟨fun _ y ↦ FracCode.pow (some (1, 1)) (y.2 + 1), (FracCode.primrec₂_pow.to_comp.comp
    (Computable.const _) (Computable.succ.comp (Computable.snd.comp Computable.snd))).to₂,
    fun _ _ k ↦ (ENNReal.ofFracCode_pow_half (k + 1)).symm⟩

/-- The quotients `share / charge`, as shares of their own. -/
noncomputable def quotShares (ev : ℕ → ℕ → Bool) : ∀ n, manyRows.Production n → ℝ≥0∞ :=
  fun n k ↦ geomShares n k / (eventCharge ev n k : ℝ≥0∞)

/-- **Hypotheses at the third level, with the start reaching every rule.** On one productive
skeleton with enumerated productions, for positive charges and one share profile with computable
entries: "a charge floor at every rule", "`Σ m/γ` finite at every rule" and, for the quotients as
shares, "finite share scale at every rule" are each `Π⁰₃`-complete. -/
theorem exists_isPiComplete_hasPerRuleChargeFloor :
    ∃ (γ : Code → ∀ n, manyRows.Production n → ℝ≥0)
      (m' : Code → ∀ n, manyRows.Production n → ℝ≥0∞),
      ((∀ n, manyRows.Reach 0 n) ∧ manyRows.Productive ∧ manyRows.IsShareProfile geomShares) ∧
      ((∀ c, manyRows.IsPositiveCharge (γ c)) ∧ ∀ c, manyRows.IsUnnormalizedShares (m' c)) ∧
      ((manyRowsPresentation.IsComputableRow fun c n k ↦ (γ c n k : ℝ≥0∞)) ∧
        (manyRowsPresentation.IsComputableRow fun _ ↦ geomShares) ∧
        manyRowsPresentation.IsComputableRow m') ∧
      IsPiComplete 3 (fun c ↦ manyRows.HasPerRuleChargeFloor (γ c)) ∧
      IsPiComplete 3 (fun c ↦ manyRows.HasPositiveRuleFloor (γ c) geomShares) ∧
      IsPiComplete 3 (fun c ↦ ∀ n, manyRows.shareScale (m' c) n ≠ ⊤) := by
  obtain ⟨ev, hev, he⟩ := exists_isPiComplete_forall_finite_events
  refine ⟨fun c ↦ eventCharge fun n ↦ ev (c, n), fun c ↦ quotShares fun n ↦ ev (c, n),
    ⟨reach_manyRows, productive_manyRows, isShareProfile_geomShares⟩,
    ⟨fun c ↦ isPositiveCharge_eventCharge _, fun c n k ↦ ⟨ENNReal.div_pos (half_pow_pos _).ne'
      ENNReal.coe_ne_top, ENNReal.div_ne_top (half_pow_ne_top _)
        (ENNReal.coe_pos.2 (isPositiveCharge_eventCharge _ n k)).ne'⟩⟩,
    ⟨isComputableRow_eventCharge hev, isComputableRow_geomShares, ?_⟩,
    he.of_eq fun c ↦ (hasPerRuleChargeFloor_eventCharge_iff _).symm,
    he.of_eq fun c ↦ (hasPositiveRuleFloor_eventCharge_iff _).symm,
    he.of_eq fun c ↦ (hasPositiveRuleFloor_eventCharge_iff _).symm⟩
  obtain ⟨c, hc, hcv⟩ := isComputableRow_eventCharge hev
  obtain ⟨d, hd, hdv⟩ := isComputableRow_geomShares
  exact ⟨fun a y ↦ FracCode.div (d a y) (c a y), (FracCode.primrec₂_div.to_comp.comp hd hc).to₂,
    fun a R p ↦ by rw [ENNReal.ofFracCode_div, ← hdv, ← hcv]; rfl⟩

end RuleFloorLevelWitness

end CountableSkeleton

end PricedGrammars
