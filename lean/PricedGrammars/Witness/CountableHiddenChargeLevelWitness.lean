/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Countable.EnumeratedPresentation
public import PricedGrammars.Witness.CountableHiddenChargeUniquenessWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Computability.CutLevels
import PricedGrammars.Classical.Computability.EventSequence
import PricedGrammars.Classical.Computability.PrimrecElementary
import PricedGrammars.Countable.ExpectedChargeReach
import PricedGrammars.Witness.CountableHiddenChargeExactnessWitness

/-!
# The levels of exactness and uniqueness without a charge floor are attained

The gated chains, over the codes of programs. With one terminal production at every rule a success
of a search is decided, and exactness asks for every chain that only finitely many stages are
silent: it is `Π⁰₃`-complete, one level above exactness under a charge floor. With infinitely many
terminal productions a success is a search among them, and each question rises by one more level:
exactness is `Π⁰₄`-complete, and uniqueness of the solved charge is `Π⁰₃`-complete.

## Main results

* `HiddenChargeWitness.exists_isPiComplete_three_isExactProfile` — exactness, read at every rule and
  at the start, is `Π⁰₃`-complete on a computable presentation, at positive charges.
* `HiddenChargeWitness.exists_isPiComplete_four_isExactProfile` — on an enumerated presentation,
  where the solved charge has a floor at each rule, exactness is `Π⁰₄`-complete and uniqueness of
  the solved charge is `Π⁰₃`-complete.

## Modeling decisions

* **One skeleton and one share profile for every program**: only the charges depend on the code.
* With infinitely many terminal productions their weights are `2^{-(i+1)}`, and with one terminal
  production its weight is one, so that every rule has a share profile with positive entries.
* The production numbered `0` is the pass, and the production numbered `i + 1` is `a_i`.

## Scope

* The upper bounds are in `PricedGrammars.Countable.ExactnessLevels`.

## Tags

witness, countable skeleton, exactness, uniqueness, arithmetical hierarchy, enumerated presentation
-/

@[expose] public section

noncomputable section

open Nat.Partrec Encodable ArithmeticalHierarchy
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HiddenChargeWitness

/-! ### The presentations -/

/-- The references of the first production of a rule, as a list. -/
def gatedRefs : GatedRule → List GatedRule
  | Sum.inl m => [Sum.inl (m + 1), Sum.inr (Sum.inl (m, 0))]
  | Sum.inr (Sum.inl q) => [Sum.inr (Sum.inr q), Sum.inr (Sum.inl (q.1, q.2 + 1))]
  | Sum.inr (Sum.inr _) => []

theorem computable_gatedRefs : Computable gatedRefs := by
  have h1 : Computable₂ fun (_ : GatedRule) (m : ℕ) ↦
      ([Sum.inl (m + 1), Sum.inr (Sum.inl (m, 0))] : List GatedRule) :=
    (Computable.list_cons.comp (Computable.sumInl.comp (Computable.succ.comp Computable.snd))
      (Computable.list_cons.comp (Computable.sumInr.comp (Computable.sumInl.comp
        (Computable.snd.pair (Computable.const 0)))) (Computable.const []))).to₂
  have h2 : Computable₂ fun (_ : GatedRule × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) (q : ℕ × ℕ) ↦
      ([Sum.inr (Sum.inr q), Sum.inr (Sum.inl (q.1, q.2 + 1))] : List GatedRule) :=
    (Computable.list_cons.comp (Computable.sumInr.comp (Computable.sumInr.comp Computable.snd))
      (Computable.list_cons.comp (Computable.sumInr.comp (Computable.sumInl.comp
        ((Computable.fst.comp Computable.snd).pair (Computable.succ.comp
          (Computable.snd.comp Computable.snd))))) (Computable.const []))).to₂
  have h3 : Computable fun y : GatedRule × ((ℕ × ℕ) ⊕ (ℕ × ℕ)) ↦ gatedRefs (Sum.inr y.2) :=
    (Computable.sumCasesOn (Computable.snd : Computable fun y :
      GatedRule × ((ℕ × ℕ) ⊕ (ℕ × ℕ)) ↦ y.2) h2 (Computable.const []).to₂).of_eq fun y ↦ by
        rcases y with ⟨_, q | q⟩ <;> rfl
  refine (Computable.sumCasesOn Computable.id h1 h3.to₂).of_eq fun R ↦ ?_
  rcases R with m | r <;> rfl

theorem gatedMult_eq (R : GatedRule) :
    gatedMult R = ((gatedRefs R).map fun S ↦ Finsupp.single S 1).sum := by
  rcases R with m | q | q <;> simp [gatedMult, gatedRefs]

/-- The number of a production over `ℕ`: the first is `0`, and `a_i` is `i + 1`. -/
def optionNatEquiv : Option ℕ ≃ ℕ where
  toFun p := p.elim 0 (· + 1)
  invFun k := k.casesOn none some
  left_inv p := by cases p <;> rfl
  right_inv k := by cases k <;> rfl

variable {α : Type*} [Primcodable α]

variable (α) in
/-- The gated chains with infinitely many terminal productions, enumerated. -/
def enumGated : EnumeratedPresentation fun _ : α ↦ gatedChains ℕ where
  enum _ y := some (bif decide (y.2 = 0) then gatedRefs y.1 else [])
  computable_enum := (Computable.option_some.comp (Computable.cond
    (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0))
    (computable_gatedRefs.comp (Computable.fst.comp Computable.snd)) (Computable.const []))).to₂
  prodEquiv _ _ := optionNatEquiv.trans (Equiv.subtypeUnivEquiv fun _ ↦ rfl).symm
  mult_eq _ R p := by
    rcases p with _ | i
    · exact gatedMult_eq R
    · rfl

variable (α) in
/-- The gated chains with one terminal production at each rule, presented computably. -/
def compGated : ComputablePresentation fun _ : α ↦ gatedChains Unit where
  refLists _ R := [gatedRefs R, []]
  computable_rows := (Computable.list_cons.comp (computable_gatedRefs.comp Computable.snd)
    (Computable.const _)).to₂
  prodEquiv _ _ := {
    toFun p := p.elim 0 fun _ ↦ 1
    invFun i := if i = 0 then none else some ()
    left_inv p := by rcases p with _ | ⟨⟩ <;> rfl
    right_inv i := by fin_cases i <;> rfl }
  mult_eq _ R p := by
    rcases p with _ | i
    · exact gatedMult_eq R
    · rfl

/-! ### The rows -/

/-- The code of the stop share. -/
def stopCode (n : ℕ) : FracCode := FracCode.mul (some (1, 3)) (FracCode.pow (some (1, 1)) n)

theorem ofFracCode_stopCode (n : ℕ) : ENNReal.ofFracCode (stopCode n) = stopShare n := by
  rw [stopCode, ENNReal.ofFracCode_mul, ENNReal.ofFracCode_pow_half, stopShare, ENNReal.coe_mul]
  congr 1
  · simp [ENNReal.ofFracCode_some]; norm_num
  · simp [ENNReal.inv_pow]

/-- The code of the pass share. -/
def passCode (n : ℕ) : FracCode := some (4 * 2 ^ n - 1, 4 * 2 ^ n - 1)

theorem ofFracCode_passCode (n : ℕ) :
    ENNReal.ofFracCode (passCode n) = ((1 - stopShare n : ℝ≥0) : ℝ≥0∞) := by
  have h1 : 4 * 2 ^ n - 1 + 1 = 4 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
  rw [passCode, ENNReal.ofFracCode_some_eq_coe, ENNReal.coe_inj, ← NNReal.coe_inj,
    NNReal.coe_sub ((stopShare_le_half n).trans (by rw [← NNReal.coe_le_coe]; norm_num))]
  generalize 4 * 2 ^ n - 1 = N at h1
  have h2 : (N : ℝ) + 1 = 4 * 2 ^ n := by exact_mod_cast h1
  have h3 : ((2 : ℝ)⁻¹) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  simp only [stopShare]
  push_cast
  rw [h2, div_eq_iff (by positivity)]
  linear_combination h2 + h3

/-- The code of the share of a production, from the code `W` of the weights. -/
def shareCode (W : ℕ → FracCode) (y : GatedRule × ℕ) : FracCode :=
  bif decide (y.2 = 0) then
    Sum.elim (fun _ ↦ some (1, 1)) (Sum.elim (fun q ↦ passCode q.2) fun _ ↦ some (1, 1)) y.1
  else FracCode.mul (Sum.elim (fun _ ↦ some (1, 1))
    (Sum.elim (fun q ↦ stopCode q.2) fun _ ↦ some (1, 1)) y.1) (W (y.2 - 1))

/-- The code of the charge of a terminal production of a gate. -/
def gateCode (W : ℕ → FracCode) (e : ℕ → Bool) (n i : ℕ) : FracCode :=
  bif e i then FracCode.mul (W i) (FracCode.pow (some (1, 1)) (n + 1)) else FracCode.ofNat 1

/-- The code of the charge of the first production of a rule. -/
def headCode (R : GatedRule) : FracCode :=
  Sum.elim (fun _ ↦ FracCode.ofNat 1)
    (Sum.elim (fun q ↦ FracCode.pow (some (1, 1)) q.2) fun _ ↦ FracCode.ofNat 1) R

/-- The code of the charge of the `i`-th terminal production of a rule. -/
def tailCode (W : ℕ → FracCode) (ev : ℕ × ℕ → ℕ → Bool) (i : ℕ) (R : GatedRule) : FracCode :=
  Sum.elim (fun _ ↦ FracCode.ofNat 1)
    (Sum.elim (fun _ ↦ FracCode.ofNat 1) fun q ↦ gateCode W (ev q) q.2 i) R

/-- The code of the charge of a production. -/
def chargeCode (W : ℕ → FracCode) (ev : α → ℕ × ℕ → ℕ → Bool) (a : α) (y : GatedRule × ℕ) :
    FracCode :=
  bif decide (y.2 = 0) then headCode y.1 else tailCode W (ev a) (y.2 - 1) y.1

/-- A function on the rules is computable when its three pieces are. -/
theorem computable_ruleCases {β : Type*} [Primcodable β] {f : β → GatedRule} (hf : Computable f)
    {a : β × ℕ → FracCode} {b c : β × (ℕ × ℕ) → FracCode} (ha : Computable a) (hb : Computable b)
    (hc : Computable c) : Computable fun y ↦ Sum.elim (fun m ↦ a (y, m))
      (Sum.elim (fun q ↦ b (y, q)) fun q ↦ c (y, q)) (f y) := by
  have h2 : Computable fun z : β × ((ℕ × ℕ) ⊕ (ℕ × ℕ)) ↦
      Sum.elim (fun q ↦ b (z.1, q)) (fun q ↦ c (z.1, q)) z.2 :=
    (Computable.sumCasesOn (Computable.snd : Computable fun z : β × ((ℕ × ℕ) ⊕ (ℕ × ℕ)) ↦ z.2)
      (hb.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
      (hc.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂).of_eq fun z ↦ by
        rcases z with ⟨_, q | q⟩ <;> rfl
  refine (Computable.sumCasesOn hf ha.to₂ h2.to₂).of_eq fun y ↦ ?_
  cases f y <;> rfl

theorem computable_pow_half : Computable fun n : ℕ ↦ FracCode.pow (some (1, 1)) n :=
  FracCode.primrec₂_pow.to_comp.comp (Computable.const _) Computable.id

theorem computable_stopCode : Computable stopCode :=
  FracCode.primrec₂_mul.to_comp.comp (Computable.const _) computable_pow_half

theorem computable_passCode : Computable passCode := by
  have h : Computable fun n : ℕ ↦ 4 * 2 ^ n - 1 := Primrec.nat_sub.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) Primrec.nat_two_pow.to_comp)
      (Computable.const 1)
  exact Computable.option_some.comp (h.pair h)

theorem computable_shareCode {W : ℕ → FracCode} (hW : Computable W) :
    Computable (shareCode W) := by
  have hq : Computable fun z : (GatedRule × ℕ) × (ℕ × ℕ) ↦ z.2.2 :=
    Computable.snd.comp Computable.snd
  have h1 := computable_ruleCases (β := GatedRule × ℕ) Computable.fst (a := fun _ ↦ some (1, 1))
    (b := fun z ↦ passCode z.2.2) (c := fun _ ↦ some (1, 1)) (Computable.const _)
    (computable_passCode.comp hq) (Computable.const _)
  have h2 := computable_ruleCases (β := GatedRule × ℕ) Computable.fst (a := fun _ ↦ some (1, 1))
    (b := fun z ↦ stopCode z.2.2) (c := fun _ ↦ some (1, 1)) (Computable.const _)
    (computable_stopCode.comp hq) (Computable.const _)
  have h3 : Computable fun y : GatedRule × ℕ ↦ W (y.2 - 1) :=
    hW.comp (Primrec.pred.to_comp.comp Computable.snd)
  have h0 : Computable fun y : GatedRule × ℕ ↦ decide (y.2 = 0) :=
    Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0)
  exact Computable.cond h0 h1 (FracCode.primrec₂_mul.to_comp.comp h2 h3)

theorem computable_gateCode {β : Type*} [Primcodable β] {W : ℕ → FracCode} (hW : Computable W)
    {e : β → ℕ → Bool} {n i : β → ℕ} (hi : Computable i) (hn : Computable n)
    (he : Computable fun z ↦ e z (i z)) : Computable fun z ↦ gateCode W (e z) (n z) (i z) :=
  Computable.cond he (FracCode.primrec₂_mul.to_comp.comp (hW.comp hi)
    (computable_pow_half.comp (Computable.succ.comp hn))) (Computable.const _)

theorem computable_headCode : Computable headCode := by
  have h : Computable fun z : GatedRule × (ℕ × ℕ) ↦ FracCode.pow (some (1, 1)) z.2.2 :=
    computable_pow_half.comp (Computable.snd.comp Computable.snd)
  exact computable_ruleCases Computable.id (a := fun _ ↦ FracCode.ofNat 1)
    (c := fun _ ↦ FracCode.ofNat 1) (Computable.const _) h (Computable.const _)

theorem computable_tailCode {β : Type*} [Primcodable β] {W : ℕ → FracCode} (hW : Computable W)
    {e : β → ℕ × ℕ → ℕ → Bool} {i : β → ℕ} {R : β → GatedRule} (hi : Computable i)
    (hR : Computable R) (he : Computable fun z : β × (ℕ × ℕ) ↦ e z.1 z.2 (i z.1)) :
    Computable fun y ↦ tailCode W (e y) (i y) (R y) := by
  have hc : Computable fun z : β × (ℕ × ℕ) ↦ gateCode W (e z.1 z.2) z.2.2 (i z.1) :=
    computable_gateCode hW (e := fun z : β × (ℕ × ℕ) ↦ e z.1 z.2) (hi.comp Computable.fst)
      (Computable.snd.comp Computable.snd) he
  exact computable_ruleCases hR (a := fun _ ↦ FracCode.ofNat 1)
    (b := fun _ ↦ FracCode.ofNat 1) (Computable.const _) (Computable.const _) hc

theorem computable_searchArg : Computable fun z : (α × (GatedRule × ℕ)) × (ℕ × ℕ) ↦
    ((z.1.1, z.2), z.1.2.2 - 1) := by
  have h1 : Computable fun z : (α × (GatedRule × ℕ)) × (ℕ × ℕ) ↦ z.1.1 :=
    Computable.fst.comp Computable.fst
  have h2 : Computable fun z : (α × (GatedRule × ℕ)) × (ℕ × ℕ) ↦ z.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  exact (h1.pair Computable.snd).pair (Primrec.pred.to_comp.comp h2)

theorem computable_search {ev : α → ℕ × ℕ → ℕ → Bool}
    (hev : Computable fun z : (α × (ℕ × ℕ)) × ℕ ↦ ev z.1.1 z.1.2 z.2) :
    Computable fun z : (α × (GatedRule × ℕ)) × (ℕ × ℕ) ↦ ev z.1.1 z.2 (z.1.2.2 - 1) := by
  have h := hev.comp computable_searchArg
  exact h

theorem computable_chargeCode {W : ℕ → FracCode} (hW : Computable W) {ev : α → ℕ × ℕ → ℕ → Bool}
    (hev : Computable fun z : (α × (ℕ × ℕ)) × ℕ ↦ ev z.1.1 z.1.2 z.2) :
    Computable₂ (chargeCode W ev) := by
  have h2 := computable_tailCode hW (e := fun y : α × (GatedRule × ℕ) ↦ ev y.1)
    (i := fun y ↦ y.2.2 - 1) (R := fun y ↦ y.2.1)
    (Primrec.pred.to_comp.comp (Computable.snd.comp Computable.snd))
    (Computable.fst.comp Computable.snd) (computable_search hev)
  exact Computable.cond (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd)
    (Computable.const 0)) (computable_headCode.comp (Computable.fst.comp Computable.snd)) h2

/-- The code of a share names the share. Here `W (e i)` is a code of the weight `w i`. -/
theorem gatedShares_eq {ι : Type} [Countable ι] {w : ι → ℝ≥0} {W : ℕ → FracCode} {e : ι → ℕ}
    (hw : ∀ i, (w i : ℝ≥0∞) = ENNReal.ofFracCode (W (e i))) (R : GatedRule) (p : Option ι) :
    gatedShares w R p = ENNReal.ofFracCode (shareCode W (R, p.elim 0 fun i ↦ e i + 1)) := by
  have hh : ENNReal.ofFracCode (some (1, 1)) = 2⁻¹ := by
    simp [ENNReal.ofFracCode_some, one_add_one_eq_two]
  rcases p with _ | i
  · rcases R with m | q | q
    · exact coe_one_sub_half.trans hh.symm
    · exact (ofFracCode_passCode _).symm
    · exact coe_one_sub_half.trans hh.symm
  · change ((tailShare R * w i : ℝ≥0) : ℝ≥0∞) = ENNReal.ofFracCode (FracCode.mul _ (W (e i)))
    rw [ENNReal.ofFracCode_mul, ← hw, ENNReal.coe_mul]
    congr 1
    rcases R with m | q | q
    · exact (by simp : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 2⁻¹).trans hh.symm
    · exact (ofFracCode_stopCode _).symm
    · exact (by simp : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 2⁻¹).trans hh.symm

omit [Primcodable α] in
/-- The code of a charge names the charge. Here `W (e i)` is a code of the weight `w i`. -/
theorem gatedCharge_eq {ι : Type} [Countable ι] {w : ι → ℝ≥0} {W : ℕ → FracCode} {e : ι → ℕ}
    (hw : ∀ i, (w i : ℝ≥0∞) = ENNReal.ofFracCode (W (e i))) (ev : α → ℕ × ℕ → ℕ → Bool) (a : α)
    (R : GatedRule) (p : Option ι) :
    (gatedCharge w (fun q i ↦ ev a q (e i)) R p : ℝ≥0∞) =
      ENNReal.ofFracCode (chargeCode W ev a (R, p.elim 0 fun i ↦ e i + 1)) := by
  have h1 : ((1 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofFracCode (FracCode.ofNat 1) := by simp
  rcases p with _ | i
  · rcases R with m | q | q
    · exact h1
    · change ((2⁻¹ ^ q.2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofFracCode (FracCode.pow (some (1, 1)) q.2)
      rw [ENNReal.ofFracCode_pow_half]
      simp [ENNReal.inv_pow]
    · exact h1
  · rcases R with m | q | q
    · exact h1
    · exact h1
    · change ((bif ev a q (e i) then w i * 2⁻¹ ^ (q.2 + 1) else 1 : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofFracCode (bif ev a q (e i) then
          FracCode.mul (W (e i)) (FracCode.pow (some (1, 1)) (q.2 + 1)) else FracCode.ofNat 1)
      cases ev a q (e i)
      · exact h1
      · rw [cond_true, cond_true, ENNReal.ofFracCode_mul, ← hw, ENNReal.ofFracCode_pow_half]
        simp [ENNReal.inv_pow]

/-- The weights `2^{-(i+1)}`. -/
def halfWeight (i : ℕ) : ℝ≥0 := 2⁻¹ ^ (i + 1)

theorem coe_halfWeight (i : ℕ) :
    (halfWeight i : ℝ≥0∞) = ENNReal.ofFracCode (FracCode.pow (some (1, 1)) (i + 1)) := by
  rw [ENNReal.ofFracCode_pow_half, halfWeight]
  simp [ENNReal.inv_pow]

theorem tsum_halfWeight : ∑' i, (halfWeight i : ℝ≥0∞) = 1 := by
  simp_rw [coe_halfWeight, ENNReal.ofFracCode_pow_half]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

theorem halfWeight_pos (i : ℕ) : 0 < halfWeight i := by unfold halfWeight; positivity

/-! ### The levels -/

/-- **Exactness without a charge floor is one level higher.** On one productive skeleton, the gated
chains with two productions at every rule, whose start reaches every rule, at one share profile and
positive charges with computable entries, "the share profile is exact" and "the harmonic part is
zero at the start" are `Π⁰₃`-complete. -/
theorem exists_isPiComplete_three_isExactProfile :
    ∃ (sp : ∀ R, (gatedChains Unit).Production R → ℝ≥0∞)
      (γ : Code → ∀ R, (gatedChains Unit).Production R → ℝ≥0),
      ((∀ R, (gatedChains Unit).Reach (Sum.inl 0) R) ∧ (gatedChains Unit).Productive ∧
        (gatedChains Unit).IsShareProfile sp ∧ ∀ c, (gatedChains Unit).IsPositiveCharge (γ c)) ∧
      ((compGated Code).IsComputableRow (fun _ ↦ sp) ∧
        (compGated Code).IsComputableRow fun c R p ↦ (γ c R p : ℝ≥0∞)) ∧
      IsPiComplete 3 (fun c ↦ (gatedChains Unit).IsExactProfile (γ c) sp) ∧
      IsPiComplete 3 fun c ↦ (gatedChains Unit).harmonicPart (γ c) sp
        ((gatedChains Unit).chargedLfp (γ c) sp) (Sum.inl 0) = 0 := by
  obtain ⟨ev, hev, he⟩ := exists_isPiComplete_forall_finite_events
  let ev' : Code → ℕ × ℕ → ℕ → Bool := fun c q _ ↦ !ev (c, q.1) q.2
  let w : Unit → ℝ≥0 := fun _ ↦ 1
  have hw0 : ∀ i, 0 < w i := fun _ ↦ one_pos
  have hw : ∑' i, (w i : ℝ≥0∞) = 1 := by simp [w]
  have h1 : ∀ (c : Code) q (i j : Unit), ev' c q 0 = true → ev' c q 0 = true → i = j :=
    fun _ _ _ _ _ _ ↦ rfl
  have hW : ∀ i : Unit, (w i : ℝ≥0∞) = ENNReal.ofFracCode ((fun _ ↦ FracCode.ofNat 1) 0) :=
    fun _ ↦ by simp [w]
  have hiff : ∀ c, (∀ n, {t | ev (c, n) t = true}.Finite) ↔
      (gatedChains Unit).IsExactProfile (gatedCharge w fun q _ ↦ ev' c q 0) (gatedShares w) :=
    fun c ↦ by
      rw [isExactProfile_iff_silent hw0 hw (h1 c)]
      refine forall_congr' fun m ↦ iff_of_eq (congrArg Set.Finite (Set.ext fun n ↦ ?_))
      simp [silent, ev']
  refine ⟨gatedShares w, fun c ↦ gatedCharge w fun q _ ↦ ev' c q 0,
    ⟨reach_gatedChains, productive_gatedChains, isShareProfile_gatedShares hw0 hw,
      fun c ↦ isPositiveCharge_gatedCharge hw0⟩, ⟨?_, ?_⟩, he.of_eq hiff,
    he.of_eq fun c ↦ (hiff c).trans (isExactProfile_iff_of_reach productive_gatedChains
      (isShareProfile_gatedShares hw0 hw) (hasPositiveRuleFloor_gatedCharge hw0 hw (h1 c))
        reach_gatedChains)⟩
  · refine ⟨fun _ ↦ shareCode fun _ ↦ FracCode.ofNat 1,
      ((computable_shareCode (Computable.const _)).comp Computable.snd).to₂, fun c R p ↦ ?_⟩
    refine (gatedShares_eq (W := fun _ ↦ FracCode.ofNat 1) (e := fun _ ↦ 0) hW R p).trans ?_
    rcases p with _ | ⟨⟩ <;> rfl
  · refine ⟨chargeCode (fun _ ↦ FracCode.ofNat 1) ev', computable_chargeCode (Computable.const _)
      (Primrec.not.to_comp.comp (hev.comp ((Computable.fst.comp Computable.fst).pair
        (Computable.fst.comp (Computable.snd.comp Computable.fst)))
          (Computable.snd.comp (Computable.snd.comp Computable.fst)))), fun c R p ↦ ?_⟩
    refine (gatedCharge_eq (W := fun _ ↦ FracCode.ofNat 1) (e := fun _ ↦ 0) hW ev' c R p).trans ?_
    rcases p with _ | ⟨⟩ <;> rfl

/-- The shares over `ℕ` are a computable row. Here the weights are `halfWeight`. -/
theorem isComputableRow_gatedShares :
    (enumGated α).IsComputableRow fun _ ↦ gatedShares halfWeight := by
  refine ⟨fun _ ↦ shareCode fun i ↦ FracCode.pow (some (1, 1)) (i + 1),
    ((computable_shareCode (computable_pow_half.comp Computable.succ)).comp Computable.snd).to₂,
      fun c R p ↦ ?_⟩
  refine (gatedShares_eq (W := fun i ↦ FracCode.pow (some (1, 1)) (i + 1)) (e := id)
    coe_halfWeight R p).trans ?_
  rcases p with _ | i <;> rfl

/-- The charges over `ℕ` are a computable row, for a computable family of searches. Here the weights
are `halfWeight`. -/
theorem isComputableRow_gatedCharge {ev : α → ℕ × ℕ → ℕ → Bool}
    (hev : Computable fun z : (α × (ℕ × ℕ)) × ℕ ↦ ev z.1.1 z.1.2 z.2) :
    (enumGated α).IsComputableRow fun a R p ↦ (gatedCharge halfWeight (ev a) R p : ℝ≥0∞) := by
  refine ⟨chargeCode (fun i ↦ FracCode.pow (some (1, 1)) (i + 1)) ev,
    computable_chargeCode (computable_pow_half.comp Computable.succ) hev, fun c R p ↦ ?_⟩
  refine (gatedCharge_eq (W := fun i ↦ FracCode.pow (some (1, 1)) (i + 1)) (e := id)
    coe_halfWeight ev c R p).trans ?_
  rcases p with _ | i <;> rfl

/-- **Exactness and uniqueness at rules with infinitely many productions.** On one productive
skeleton with enumerated productions, the gated chains with infinitely many terminal productions at
every rule, whose start reaches every rule, at one share profile and positive charges with
computable entries, where the solved charge has a floor at each rule: "the share profile is exact"
and "the harmonic part is zero at the start" are `Π⁰₄`-complete, and for another family of charges
"there is exactly one solved charge" is `Π⁰₃`-complete. -/
theorem exists_isPiComplete_four_isExactProfile :
    ∃ (sp : ∀ R, (gatedChains ℕ).Production R → ℝ≥0∞)
      (γ γ' : Code → ∀ R, (gatedChains ℕ).Production R → ℝ≥0),
      ((∀ R, (gatedChains ℕ).Reach (Sum.inl 0) R) ∧ (gatedChains ℕ).Productive ∧
        (gatedChains ℕ).IsShareProfile sp) ∧
      ((∀ c, (gatedChains ℕ).IsPositiveCharge (γ c) ∧
          (gatedChains ℕ).HasPositiveRuleFloor (γ c) sp) ∧
        ∀ c, (gatedChains ℕ).IsPositiveCharge (γ' c) ∧
          (gatedChains ℕ).HasPositiveRuleFloor (γ' c) sp) ∧
      ((enumGated Code).IsComputableRow (fun _ ↦ sp) ∧
        ((enumGated Code).IsComputableRow fun c R p ↦ (γ c R p : ℝ≥0∞)) ∧
        (enumGated Code).IsComputableRow fun c R p ↦ (γ' c R p : ℝ≥0∞)) ∧
      IsPiComplete 4 (fun c ↦ (gatedChains ℕ).IsExactProfile (γ c) sp) ∧
      IsPiComplete 4 (fun c ↦ (gatedChains ℕ).harmonicPart (γ c) sp
        ((gatedChains ℕ).chargedLfp (γ c) sp) (Sum.inl 0) = 0) ∧
      IsPiComplete 3 fun c ↦ ∃! x, (gatedChains ℕ).IsSolvedCharge (γ' c) sp x := by
  obtain ⟨ev, hev, h1, he⟩ := exists_isPiComplete_infinite_forall_eq_false
  obtain ⟨g, hg, hgc⟩ := he.exists_forall_not
  let ev₁ : Code → ℕ × ℕ → ℕ → Bool := fun c q k ↦ ev (g (c, q.1), q.2) k
  let ev₂ : Code → ℕ × ℕ → ℕ → Bool := fun c q k ↦ ev (c, q.2) k
  have hw0 := halfWeight_pos
  have hw := tsum_halfWeight
  have hu₁ : ∀ c q i j, ev₁ c q i = true → ev₁ c q j = true → i = j := fun c q ↦ h1 _
  have hu₂ : ∀ c q i j, ev₂ c q i = true → ev₂ c q j = true → i = j := fun c q ↦ h1 _
  have hiff : ∀ c, (∀ m, ¬ {n | ∀ k, ev (g (c, m), n) k = false}.Infinite) ↔
      (gatedChains ℕ).IsExactProfile (gatedCharge halfWeight (ev₁ c)) (gatedShares halfWeight) :=
    fun c ↦ by
      rw [isExactProfile_iff_silent hw0 hw (hu₁ c)]
      exact forall_congr' fun m ↦ Set.not_infinite
  have hq : Computable fun z : (Code × (ℕ × ℕ)) × ℕ ↦ z.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  refine ⟨gatedShares halfWeight, fun c ↦ gatedCharge halfWeight (ev₁ c),
    fun c ↦ gatedCharge halfWeight (ev₂ c),
    ⟨reach_gatedChains, productive_gatedChains, isShareProfile_gatedShares hw0 hw⟩,
    ⟨fun c ↦ ⟨isPositiveCharge_gatedCharge hw0, hasPositiveRuleFloor_gatedCharge hw0 hw (hu₁ c)⟩,
      fun c ↦ ⟨isPositiveCharge_gatedCharge hw0,
        hasPositiveRuleFloor_gatedCharge hw0 hw (hu₂ c)⟩⟩,
    ⟨isComputableRow_gatedShares, isComputableRow_gatedCharge ?_, isComputableRow_gatedCharge ?_⟩,
    hgc.of_eq hiff, hgc.of_eq fun c ↦ (hiff c).trans (isExactProfile_iff_of_reach
      productive_gatedChains (isShareProfile_gatedShares hw0 hw)
        (hasPositiveRuleFloor_gatedCharge hw0 hw (hu₁ c)) reach_gatedChains),
    he.of_eq fun c ↦ ?_⟩
  · exact hev.comp ((hg.comp ((Computable.fst.comp Computable.fst).pair (Computable.fst.comp
      (Computable.snd.comp Computable.fst)))).pair hq) Computable.snd
  · exact hev.comp ((Computable.fst.comp Computable.fst).pair hq) Computable.snd
  · rw [existsUnique_isSolvedCharge_iff hw0 hw (hu₂ c)]
    exact ⟨fun h _ ↦ h, fun h ↦ h 0⟩

end HiddenChargeWitness

end CountableSkeleton

end PricedGrammars
