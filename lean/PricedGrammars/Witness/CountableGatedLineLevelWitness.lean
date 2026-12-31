/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableHiddenChargeLevelWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Computability.CutLevels
import PricedGrammars.Countable.LeastFixedPoint

/-!
# The level of an infinite least solution at rules with infinitely many productions is attained

A line `R_0, R_1, …` on which each rule passes on through a gate. No rule of the line has a finite
derivation, and the least solution at the start is the sum of the passes and of the gates. A gate
costs one where its search never succeeds and little where it does, so the sum is infinite exactly
when infinitely many searches never succeed.

## Main results

* `GatedLineWitness.chargedLfp_gatedLine` — the least solution on the line is the sum of the passes
  and the gates from the rule on.
* `GatedLineWitness.chargedLfp_gatedLine_eq_top_iff` — it is infinite at the start exactly when
  infinitely many searches never succeed.
* `GatedLineWitness.exists_isPiComplete_three_chargedLfp_eq_top` — "the least solution is infinite
  at the start" is `Π⁰₃`-complete, at a share profile and positive charges on an enumerated
  presentation, where the solved charge has a floor at each rule.

## Modeling decisions

* Every rule has the productions `Option ℕ`, with the shares of the gates of
  `PricedGrammars.Witness.CountableHiddenChargeWitness`; on the line they all have the same
  references and the same charge.

## Scope

* The upper bound is `CountableSkeleton.EnumeratedPresentation.isPi_three_chargedLfp_eq_top`. With
  finitely many productions at every rule the level is `Π⁰₂`, attained by
  `CountableSkeleton.LineChainWitness.exists_isPiComplete_chargedLfp_eq_top` in
  `PricedGrammars.Witness.CountableLineChainLevelWitness`.

## Tags

witness, countable skeleton, solved charge, arithmetical hierarchy, enumerated presentation
-/

@[expose] public section

noncomputable section

open Nat.Partrec ArithmeticalHierarchy
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace GatedLineWitness

open HiddenChargeWitness

/-- **The gated line**: `R_n → ⟨D_n⟩⟨R_{n+1}⟩`, once for every number `k`, and `D_n → b | a_i`, with
one terminal production `a_i` for every number `i`. The rule `R_n` is `Sum.inl n` and the gate `D_n`
is `Sum.inr n`; every rule has the productions `Option ℕ`. -/
def gatedLine : CountableSkeleton (ℕ ⊕ ℕ) where
  Production _ := Option ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R _ := R.elim (fun n ↦ Finsupp.single (Sum.inr n) 1 + Finsupp.single (Sum.inl (n + 1)) 1)
    fun _ ↦ 0

/-- The shares: one half on the first production and `2^{-(i+2)}` on the production `i`. -/
def lineShares : ∀ R, gatedLine.Production R → ℝ≥0∞ := fun _ p ↦
  p.elim 2⁻¹ fun i ↦ ((2⁻¹ * halfWeight i : ℝ≥0) : ℝ≥0∞)

/-- The charges: `2^{-n}` at `R_n`, and at the gate `D_n` the charge `2^{-(i+1)}·2^{-(n+1)}` on the
production `a_i` where the search `ev n` succeeds at `i`, and `1` elsewhere. -/
def lineCharge (ev : ℕ → ℕ → Bool) : ∀ R, gatedLine.Production R → ℝ≥0
  | Sum.inl n, _ => 2⁻¹ ^ n
  | Sum.inr n, p => p.elim 1 fun i ↦ bif ev n i then halfWeight i * 2⁻¹ ^ (n + 1) else 1

variable {ev : ℕ → ℕ → Bool}

theorem tsum_lineShares (R : ℕ ⊕ ℕ) : ∑' p, lineShares R p = 1 := by
  refine (ENNReal.tsum_option (α := ℕ) _).trans ?_
  simp only [lineShares, Option.elim_none, Option.elim_some, ENNReal.coe_mul]
  rw [ENNReal.tsum_mul_left, tsum_halfWeight, mul_one, ENNReal.coe_inv two_ne_zero,
    ENNReal.coe_ofNat, ENNReal.inv_two_add_inv_two]

theorem isShareProfile_lineShares : gatedLine.IsShareProfile lineShares := by
  refine ⟨fun R p ↦ ?_, fun R ↦ tsum_lineShares R⟩
  rcases p with _ | i
  · exact ⟨by simp [lineShares], by simp [lineShares]⟩
  · exact ⟨ENNReal.coe_pos.2 (mul_pos (by positivity) (halfWeight_pos i)), ENNReal.coe_ne_top⟩

theorem isPositiveCharge_lineCharge : gatedLine.IsPositiveCharge (lineCharge ev) := by
  rintro (n | n) (_ | i)
  · exact pow_pos (by norm_num) _
  · exact pow_pos (by norm_num) _
  · exact one_pos
  · change 0 < bif ev n i then halfWeight i * 2⁻¹ ^ (n + 1) else 1
    cases ev n i
    · exact one_pos
    · exact mul_pos (halfWeight_pos i) (pow_pos (by norm_num) _)

/-- The rule `R_0` reaches every rule of the gated line. -/
theorem reach_gatedLine : ∀ R, gatedLine.Reach (Sum.inl 0) R := by
  have h1 : ∀ n, gatedLine.Reach (Sum.inl 0) (Sum.inl n) := fun n ↦ by
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih => exact ih.tail ⟨none, by simp [gatedLine]⟩
  rintro (n | n)
  · exact h1 n
  · exact (h1 n).tail ⟨none, by simp [gatedLine]⟩

/-- The value of the gate `D_n`. -/
def lineGate (ev : ℕ → ℕ → Bool) (n : ℕ) : ℝ≥0∞ :=
  gateValue halfWeight (fun q i ↦ ev q.2 i) (0, n)

theorem chargedPhi_lineGate (x : ℕ ⊕ ℕ → ℝ≥0∞) (n : ℕ) :
    gatedLine.chargedPhiAtShares (lineCharge ev) lineShares x (Sum.inr n) = lineGate ev n := by
  rw [chargedPhiAtShares_apply]
  refine congrArg (·⁻¹) ((ENNReal.tsum_option (α := ℕ) _).trans ?_)
  simp [prodCharge, gatedLine, lineShares, lineCharge]

theorem chargedPhi_line (x : ℕ ⊕ ℕ → ℝ≥0∞) (n : ℕ) :
    gatedLine.chargedPhiAtShares (lineCharge ev) lineShares x (Sum.inl n) =
      2⁻¹ ^ n + (x (Sum.inr n) + x (Sum.inl (n + 1))) := by
  have h : ∀ p, gatedLine.prodCharge (lineCharge ev) x (R := Sum.inl n) p =
      2⁻¹ ^ n + (x (Sum.inr n) + x (Sum.inl (n + 1))) := fun p ↦ by
    change ((2⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) + (Finsupp.single (Sum.inr n : ℕ ⊕ ℕ) 1 +
      Finsupp.single (Sum.inl (n + 1)) 1).sum (fun S k ↦ ((k : ℕ) : ℝ≥0∞) * x S) = _
    rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring), Finsupp.sum_single_index
      (by simp), Finsupp.sum_single_index (by simp)]
    simp [ENNReal.inv_pow]
  rw [chargedPhiAtShares_apply]
  simp only [h, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, tsum_lineShares, one_mul, inv_inv]

theorem hasPositiveRuleFloor_lineCharge (h1 : ∀ n i j, ev n i = true → ev n j = true → i = j) :
    gatedLine.HasPositiveRuleFloor (lineCharge ev) lineShares := by
  intro R
  have h := chargedPhiAtShares_apply (G := gatedLine) (lineCharge ev) lineShares 0 R
  simp only [prodCharge_zero] at h
  rw [← ENNReal.inv_ne_zero, ← h]
  rcases R with n | n
  · rw [chargedPhi_line]
    simp
  · rw [chargedPhi_lineGate]
    exact gateValue_ne_zero halfWeight_pos tsum_halfWeight (fun q ↦ h1 q.2) _

/-- **The least solution on the line is the sum of the passes and the gates from the rule on.**
Here, on the gated line, the charges are `lineCharge ev` and the shares `lineShares`, `ev n` the
search at the gate of `R_n`. -/
theorem chargedLfp_gatedLine (n : ℕ) :
    gatedLine.chargedLfp (lineCharge ev) lineShares (Sum.inl n) =
      ∑' k, (2⁻¹ ^ (n + k) + lineGate ev (n + k)) := by
  set x := gatedLine.chargedLfp (lineCharge ev) lineShares with hx
  have hstep : ∀ n, x (Sum.inl n) = 2⁻¹ ^ n + lineGate ev n + x (Sum.inl (n + 1)) := fun n ↦ by
    have h := (congrFun (chargedPhiAtShares_chargedLfp (G := gatedLine) (lineCharge ev) lineShares)
      (Sum.inl n)).symm.trans (chargedPhi_line _ n)
    have hg := (congrFun (chargedPhiAtShares_chargedLfp (G := gatedLine) (lineCharge ev) lineShares)
      (Sum.inr n)).symm.trans (chargedPhi_lineGate _ n)
    rw [← hx] at h hg
    rw [h, hg, add_assoc]
  refine le_antisymm (chargedLfp_le_of_isSupersolution
    (y := Sum.elim (fun n ↦ ∑' k, (2⁻¹ ^ (n + k) + lineGate ev (n + k))) (lineGate ev))
      ?_ (Sum.inl n)) ?_
  · rintro (n | n)
    · rw [chargedPhi_line, ← add_assoc]
      refine le_of_eq ((tsum_eq_zero_add' ENNReal.summable).trans ?_).symm
      exact congrArg (_ + ·) (tsum_congr fun k ↦
        congrArg (fun j ↦ 2⁻¹ ^ j + lineGate ev j) (by omega))
    · exact (chargedPhi_lineGate _ n).le
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    have h : ∀ N, x (Sum.inl n) = ∑ k ∈ Finset.range N,
        (2⁻¹ ^ (n + k) + lineGate ev (n + k)) + x (Sum.inl (n + N)) := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, add_assoc, ← Nat.add_assoc, ← hstep (n + N), ← ih]
    exact (h N).symm ▸ le_self_add

/-- **The least solution at the start is infinite exactly when infinitely many searches never
succeed.** Here, on the gated line, the charges are `lineCharge ev` and the shares `lineShares`,
`ev n` the search at the gate of `R_n`. -/
theorem chargedLfp_gatedLine_eq_top_iff :
    gatedLine.chargedLfp (lineCharge ev) lineShares (Sum.inl 0) = ⊤ ↔
      {n | ∀ i, ev n i = false}.Infinite := by
  classical
  rw [chargedLfp_gatedLine]
  simp only [Nat.zero_add]
  constructor
  · intro h
    by_contra hfin
    rw [Set.not_infinite] at hfin
    refine absurd h (ne_top_of_le_ne_top (b := ∑' n, ((2⁻¹ : ℝ≥0∞) ^ n +
      ({n | ∀ i, ev n i = false}.indicator 1 n + (2⁻¹ : ℝ≥0∞) ^ n))) ?_
        (ENNReal.tsum_le_tsum fun n ↦ add_le_add_right ?_ _))
    · rw [ENNReal.tsum_add, ENNReal.tsum_add]
      have hg : ∑' n, (2⁻¹ : ℝ≥0∞) ^ n ≠ ⊤ := by rw [ENNReal.tsum_geometric]; simp
      refine ENNReal.add_ne_top.2 ⟨hg, ENNReal.add_ne_top.2 ⟨?_, hg⟩⟩
      rw [← tsum_subtype]
      have := hfin.fintype
      rw [tsum_fintype]
      exact ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.one_ne_top
    · by_cases hn : ∀ i, ev n i = false
      · rw [Set.indicator_of_mem (s := {n | ∀ i, ev n i = false}) hn]
        exact (gateValue_le_one tsum_halfWeight _).trans le_self_add
      · push Not at hn
        obtain ⟨i, hi⟩ := hn
        exact (gateValue_le (q := (0, n)) halfWeight_pos (by simpa using hi)).trans le_add_self
  · intro h
    have := h.to_subtype
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ∑' _ : {n | ∀ i, ev n i = false}, (1 : ℝ≥0∞) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ = ∑' n, {n | ∀ i, ev n i = false}.indicator 1 n :=
          tsum_subtype {n | ∀ i, ev n i = false} 1
      _ ≤ _ := ENNReal.tsum_le_tsum fun n ↦ by
          by_cases hn : ∀ i, ev n i = false
          · rw [Set.indicator_of_mem (show n ∈ {n | ∀ i, ev n i = false} from hn), lineGate,
              gateValue_eq_one tsum_halfWeight hn]
            exact le_add_self
          · rw [Set.indicator_of_notMem (s := {n | ∀ i, ev n i = false}) hn]
            exact bot_le

/-! ### The presentation -/

variable {α : Type*} [Primcodable α]

variable (α) in
/-- The gated line, with enumerated productions. -/
def linePresentation : EnumeratedPresentation fun _ : α ↦ gatedLine where
  enum _ y := some (Sum.casesOn y.1 (fun n ↦ [Sum.inr n, Sum.inl (n + 1)]) fun _ ↦ [])
  computable_enum := by
    have h : Computable₂ fun (_ : (ℕ ⊕ ℕ) × ℕ) (n : ℕ) ↦
        ([Sum.inr n, Sum.inl (n + 1)] : List (ℕ ⊕ ℕ)) :=
      (Computable.list_cons.comp (Computable.sumInr.comp Computable.snd)
        (Computable.list_cons.comp (Computable.sumInl.comp (Computable.succ.comp Computable.snd))
          (Computable.const []))).to₂
    exact (Computable.option_some.comp ((Computable.sumCasesOn Computable.fst h
      (Computable.const []).to₂).comp Computable.snd)).to₂
  prodEquiv _ _ := optionNatEquiv.trans (Equiv.subtypeUnivEquiv fun _ ↦ rfl).symm
  mult_eq _ R _ := by
    rcases R with n | n
    · simp [gatedLine]
    · rfl

/-- The code of a share. -/
def lineShareCode (k : ℕ) : FracCode :=
  bif decide (k = 0) then some (1, 1) else FracCode.pow (some (1, 1)) (k + 1)

theorem isComputableRow_lineShares : (linePresentation α).IsComputableRow fun _ ↦ lineShares := by
  have h : Computable lineShareCode := Computable.cond
    (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 0)) (Computable.const _)
      (computable_pow_half.comp Computable.succ)
  refine ⟨fun _ y ↦ lineShareCode y.2, (h.comp (Computable.snd.comp Computable.snd)).to₂,
    fun _ R p ↦ ?_⟩
  rcases p with _ | i
  · change (2⁻¹ : ℝ≥0∞) = ENNReal.ofFracCode (some (1, 1))
    simp [ENNReal.ofFracCode_some, one_add_one_eq_two]
  · change ((2⁻¹ * halfWeight i : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofFracCode (FracCode.pow (some (1, 1)) (i + 1 + 1))
    rw [ENNReal.ofFracCode_pow_half, halfWeight, ← pow_succ']
    simp [ENNReal.inv_pow]

/-- The code of a charge of a gate. -/
def lineGateCode (e : ℕ → Bool) (n k : ℕ) : FracCode :=
  bif decide (k = 0) then FracCode.ofNat 1
  else gateCode (fun i ↦ FracCode.pow (some (1, 1)) (i + 1)) e n (k - 1)

theorem isComputableRow_lineCharge {ev : α → ℕ → ℕ → Bool}
    (hev : Computable fun z : (α × ℕ) × ℕ ↦ ev z.1.1 z.1.2 z.2) :
    (linePresentation α).IsComputableRow fun a R p ↦ (lineCharge (ev a) R p : ℝ≥0∞) := by
  have hn : Computable fun z : (α × ((ℕ ⊕ ℕ) × ℕ)) × ℕ ↦ z.2 := Computable.snd
  have hk : Computable fun z : (α × ((ℕ ⊕ ℕ) × ℕ)) × ℕ ↦ z.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hi : Computable fun z : (α × ((ℕ ⊕ ℕ) × ℕ)) × ℕ ↦ z.1.2.2 - 1 :=
    Primrec.pred.to_comp.comp hk
  have ha : Computable fun z : (α × ((ℕ ⊕ ℕ) × ℕ)) × ℕ ↦ z.1.1 :=
    Computable.fst.comp Computable.fst
  have he := hev.comp ((ha.pair hn).pair hi)
  have hW : Computable fun i : ℕ ↦ FracCode.pow (some (1, 1)) (i + 1) :=
    computable_pow_half.comp Computable.succ
  have hg := computable_gateCode hW
    (e := fun z : (α × ((ℕ ⊕ ℕ) × ℕ)) × ℕ ↦ ev z.1.1 z.2) hi hn he
  have h2 : Computable fun z : (α × ((ℕ ⊕ ℕ) × ℕ)) × ℕ ↦
      lineGateCode (ev z.1.1 z.2) z.2 z.1.2.2 := by
    have h := Computable.cond (Primrec.eq.decide.to_comp.comp hk (Computable.const 0))
      (Computable.const (FracCode.ofNat 1)) hg
    exact h
  have h1 : Computable fun z : (α × ((ℕ ⊕ ℕ) × ℕ)) × ℕ ↦ FracCode.pow (some (1, 1)) z.2 :=
    computable_pow_half.comp hn
  have hR : Computable fun y : α × ((ℕ ⊕ ℕ) × ℕ) ↦ y.2.1 := Computable.fst.comp Computable.snd
  have h3 := Computable.sumCasesOn hR h1.to₂ h2.to₂
  refine ⟨_, h3.to₂, fun a R p ↦ ?_⟩
  rcases R with n | n
  · change ((2⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) = ENNReal.ofFracCode (FracCode.pow (some (1, 1)) n)
    rw [ENNReal.ofFracCode_pow_half]
    simp [ENNReal.inv_pow]
  · rcases p with _ | i
    · change ((1 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofFracCode (FracCode.ofNat 1)
      simp
    · change ((bif ev a n i then halfWeight i * 2⁻¹ ^ (n + 1) else 1 : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofFracCode (bif ev a n i then FracCode.mul (FracCode.pow (some (1, 1)) (i + 1))
          (FracCode.pow (some (1, 1)) (n + 1)) else FracCode.ofNat 1)
      cases ev a n i
      · simp
      · rw [cond_true, cond_true, ENNReal.ofFracCode_mul, ← coe_halfWeight,
          ENNReal.ofFracCode_pow_half]
        simp [ENNReal.inv_pow]

/-- **"The least solution of the pricing is infinite at the start" is `Π⁰₃`-complete** at rules with
infinitely many productions: on one skeleton with enumerated productions, the gated line, whose
start reaches every rule, at one share profile, `lineShares`, and positive charges with computable
entries, where the solved charge has a floor at each rule. -/
theorem exists_isPiComplete_three_chargedLfp_eq_top :
    ∃ γ : Code → ∀ R, gatedLine.Production R → ℝ≥0,
      ((∀ R, gatedLine.Reach (Sum.inl 0) R) ∧ gatedLine.IsShareProfile lineShares) ∧
      (∀ c, gatedLine.IsPositiveCharge (γ c) ∧ gatedLine.HasPositiveRuleFloor (γ c) lineShares) ∧
      ((linePresentation Code).IsComputableRow (fun _ ↦ lineShares) ∧
        (linePresentation Code).IsComputableRow fun c R p ↦ (γ c R p : ℝ≥0∞)) ∧
      IsPiComplete 3 fun c ↦ gatedLine.chargedLfp (γ c) lineShares (Sum.inl 0) = ⊤ := by
  obtain ⟨ev, hev, h1, he⟩ := exists_isPiComplete_infinite_forall_eq_false
  exact ⟨fun c ↦ lineCharge fun n ↦ ev (c, n), ⟨reach_gatedLine, isShareProfile_lineShares⟩,
    fun c ↦ ⟨isPositiveCharge_lineCharge, hasPositiveRuleFloor_lineCharge fun n ↦ h1 _⟩,
    ⟨isComputableRow_lineShares, isComputableRow_lineCharge hev⟩,
    he.of_eq fun c ↦ chargedLfp_gatedLine_eq_top_iff.symm⟩

end GatedLineWitness

end CountableSkeleton

end PricedGrammars
