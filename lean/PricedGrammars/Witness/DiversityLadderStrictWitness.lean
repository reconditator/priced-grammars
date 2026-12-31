/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.GradedMass
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
public import PricedGrammars.DerivationLaw.Entropy.MostProbableDerivation
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# A two-rule witness on which both steps of the ladder are strict

The ladder of effective counts descends from order one upwards: the reciprocal of the largest
derivation likelihood is at most the collision rung, which is at most the order-one rung. This file
exhibits a skeleton on which both of those inequalities are strict, so that neither can be
improved to an equality.

The skeleton has two rules. The first has one production that refers once to the second rule and
one that refers to nothing; the second has two productions that refer to nothing. At the charge
that pays two for the terminating production of the first rule and one for every other production,
and at equal shares, the harmonic system has exactly one nonnegative solution — the second rule's
equation reads nothing and fixes its solved charge at one, and the first rule's equation then
fixes its solved charge at two — and the rows the pricing draws give every production one half.
There are three derivations from the first rule, of likelihoods one half, one quarter and one
quarter, and the three rungs read

    `eff_∞ = 2`, `eff_2 = 8/3`, `eff_1 = 2^{3/2}`.

Nothing here is computed by listing the derivations: the graded mass, the largest derivation
probability and the ledger's diversity are each read off their own one-step recursion on this
two-rule skeleton.

## Main results

* `StrictLadderWitness.priced`, `StrictLadderWitness.solvedCharge_eq`,
  `StrictLadderWitness.output_eq` — the priced grammar exists, its solved charge is forced,
  and the rows it draws give every production one half.
* `StrictLadderWitness.derivMass_two_true`, `StrictLadderWitness.maxMass_true`,
  `StrictLadderWitness.derivationDiversity_true` — the collision mass, the largest derivation
  probability and the diversity of the first rule.
* `StrictLadderWitness.maxDiversity_true`, `StrictLadderWitness.renyiDiversity_two_true`,
  `StrictLadderWitness.renyiDiversity_one_true` — the three rungs.
* `StrictLadderWitness.ladder_values_of_charge_eq` — at every priced grammar with that charge and
  those shares (one exists, `StrictLadderWitness.priced`) the three rungs are two, eight thirds and
  two to the three halves, with both steps strict.

## Modeling decisions

* **A charge, not a probability.** The witness is specified by a charge and a share vector; the
  rows are the output of the pricing, never written down and never edited. That they come out
  uniform is a conclusion, not an assumption.
* **Stated at every priced grammar with that charge and those shares.** The values are not proved
  of one constructed object but of every priced grammar carrying the charge and the equal shares,
  together with the existence of one, so the statement is not vacuous.
* **Two rules, indexed by the booleans.** The first rule is `true` and the second is `false`, and
  each rule has two productions, again indexed by the booleans. Every fact about the skeleton is a
  two-way case split.
* **The values are read off recursions.** The collision mass and the largest derivation probability
  satisfy a one-step recursion over the productions of a rule, and the diversity satisfies the
  entropy ledger's recursion; each of the three values follows from the second rule's instance
  and then the first rule's. No derivation is ever enumerated.

## Scope

One skeleton, one charge, one share vector, one rule: the three rungs at the first rule, and the
strictness of the two steps between them. Nothing here is claimed about the rungs at any other
order, about the ladder at the second rule, about the varentropy of this skeleton, or about any
other skeleton. The witness shows that the two inequalities of the ladder cannot be strengthened to
equalities in general; it says nothing about how far apart the rungs can be.

## Tags

effective number, min-entropy, collision, diversity, witness, strict inequality
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace StrictLadderWitness

open Skeleton GradedMass DerivationLaw MostProbableDerivation

/-- **The witness skeleton**: two rules of two productions each. The first rule's first production
refers once to the second rule and its second production refers to nothing; both productions of the
second rule refer to nothing. -/
def skeleton : Skeleton Bool where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = true ∧ p = true ∧ S = false then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The charge of the witness**: two on the terminating production of the first rule, one on
every other production. -/
def charge : skeleton.ProdFun := fun (R : Bool) (p : Bool) => if R = true ∧ p = false then 2 else 1

/-- **The solved charge of the witness** at the charge of the witness and equal shares: two at the
first rule, one at the second. -/
def solvedChargeVec : Bool → ℝ := fun R => if R = true then 2 else 1

/-- **The rows the witness draws**: every production of every rule carries one half. -/
noncomputable def uniformRows : skeleton.ProdFun := fun _ _ => 1 / 2

/-! ### The skeleton, production by production -/

/-- Each rule of the witness has two productions. -/
lemma n_eq (R : Bool) : skeleton.n R = 2 := rfl

/-- A sum over the productions of a rule of the witness is a sum of two terms. -/
lemma sum_production {M : Type*} [AddCommMonoid M] {R : Bool} (f : skeleton.Production R → M) :
    ∑ p, f p = f true + f false := Fintype.sum_bool f

/-- No production of the witness refers to the first rule. -/
lemma mult_true (R : Bool) (p : skeleton.Production R) : skeleton.mult R p true = 0 := by
  cases R <;> cases p <;> rfl

/-- The first production of the first rule of the witness refers once to the second rule. -/
lemma mult_true_true_false : skeleton.mult true true false = 1 := rfl

/-- The terminating production of the first rule of the witness refers to nothing. -/
lemma mult_true_false_false : skeleton.mult true false false = 0 := rfl

/-- Neither production of the second rule of the witness refers to anything. -/
lemma mult_false_false (p : skeleton.Production false) : skeleton.mult false p false = 0 := by
  cases p <;> rfl

/-- The solved charge of the witness at the first rule is two. -/
lemma solvedChargeVec_true : solvedChargeVec true = 2 := rfl

/-- The solved charge of the witness at the second rule is one. -/
lemma solvedChargeVec_false : solvedChargeVec false = 1 := rfl

/-- The solved charge of the witness is positive. -/
lemma solvedChargeVec_pos (R : Bool) : 0 < solvedChargeVec R := by
  cases R <;> simp [solvedChargeVec]

/-- Under equal shares every share of the witness is one. -/
lemma equalShares_apply (R : Bool) (p : skeleton.Production R) : skeleton.equalShares R p = 1 := rfl

/-- The charge of the witness is positive on every production. -/
lemma charge_pos : skeleton.IsPositiveCharge charge := by
  intro R p
  cases R <;> cases p <;> simp [charge]

/-! ### The production charges and the fixed point -/

/-- **The production charge at a trial state**, at either production of the second rule of the
witness, is one at the charge of the witness: the second rule refers to nothing and carries charge
one. -/
lemma prodCharge_false (x : Bool → ℝ) (p : skeleton.Production false) :
    skeleton.prodCharge charge x p = 1 := by
  change charge false p + ∑ S : Bool, (skeleton.mult false p S : ℝ) * x S = _
  rw [Fintype.sum_bool]
  cases p <;> simp [charge, skeleton]

/-- **The production charge at a state worth one at the second rule** is two at both productions of
the first rule of the witness, at its charge. -/
lemma prodCharge_true (x : Bool → ℝ) (hx : x false = 1) (p : skeleton.Production true) :
    skeleton.prodCharge charge x p = 2 := by
  change charge true p + ∑ S : Bool, (skeleton.mult true p S : ℝ) * x S = _
  rw [Fintype.sum_bool]
  cases p
  · rw [mult_true true false, mult_true_false_false]; norm_num [charge]
  · rw [mult_true true true, mult_true_true_false]; norm_num [charge, hx]

/-- **The solved charge through a production of the witness** is the solved charge of the rule the
production belongs to. Here the charge is that of the witness. -/
lemma prodCharge_solvedChargeVec (R : Bool) (p : skeleton.Production R) :
    skeleton.prodCharge charge solvedChargeVec p = solvedChargeVec R := by
  cases R
  · rw [prodCharge_false, solvedChargeVec_false]
  · rw [prodCharge_true solvedChargeVec solvedChargeVec_false, solvedChargeVec_true]

/-- **The charged operator at a state whose production charges are constant on a rule's row**
returns that constant, when it is not zero. Here the grammar is the witness, at its charge and equal
shares. -/
lemma chargedPhiAtShares_eq (x : Bool → ℝ) (R : Bool) (c : ℝ)
    (hc : ∀ p : skeleton.Production R, skeleton.prodCharge charge x p = c) (hcR : c ≠ 0) :
    skeleton.chargedPhiAtShares charge skeleton.equalShares x R = c := by
  have hcard : Fintype.card (skeleton.Production R) = 2 := rfl
  have hsum : (∑ p : skeleton.Production R,
      skeleton.equalShares R p * (skeleton.prodCharge charge x p)⁻¹)
      = ∑ _p : skeleton.Production R, c⁻¹ :=
    Finset.sum_congr rfl fun p _ => by rw [equalShares_apply R p, hc p, one_mul]
  change (skeleton.n R : ℝ) / ∑ p : skeleton.Production R,
      skeleton.equalShares R p * (skeleton.prodCharge charge x p)⁻¹ = _
  rw [n_eq R, hsum, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  push_cast
  field_simp

/-- **The solved charge of the witness is a fixed point** of the charged operator at its
charge and equal shares. -/
lemma chargedPhiAtShares_solvedChargeVec (R : Bool) :
    skeleton.chargedPhiAtShares charge skeleton.equalShares solvedChargeVec R
        = solvedChargeVec R :=
  chargedPhiAtShares_eq solvedChargeVec R (solvedChargeVec R) (prodCharge_solvedChargeVec R)
      (solvedChargeVec_pos R).ne'

/-- **The witness is a priced grammar**: the charge is positive, the shares are equal, and the
solved charge is a nonnegative fixed point. -/
def priced : skeleton.PricedGrammar where
  charge := charge
  shares := skeleton.equalShares
  solvedCharge := solvedChargeVec
  charge_pos := charge_pos
  isShareVector := Skeleton.isShareVector_equalShares
  isFixedPoint := ⟨fun R => (solvedChargeVec_pos R).le, chargedPhiAtShares_solvedChargeVec⟩

/-! ### The rows the witness draws -/

/-- **The solved charge is determined** by the charge of the witness and equal shares: the second
rule's equation reads nothing and fixes its solved charge at one, and the first rule's equation then
fixes its solved charge at two. -/
lemma solvedCharge_eq (P : skeleton.PricedGrammar) (hc : P.charge = charge)
    (hm : P.shares = skeleton.equalShares) : P.solvedCharge = solvedChargeVec := by
  have hfix : ∀ R,
      skeleton.chargedPhiAtShares charge skeleton.equalShares P.solvedCharge R
          = P.solvedCharge R := by
    have h := P.isFixedPoint.2
    rw [hc, hm] at h
    exact h
  have hfalse : P.solvedCharge false = 1 :=
    (hfix false).symm.trans (chargedPhiAtShares_eq P.solvedCharge false 1 (prodCharge_false
        P.solvedCharge) one_ne_zero)
  have htrue : P.solvedCharge true = 2 :=
    (hfix true).symm.trans
      (chargedPhiAtShares_eq P.solvedCharge true 2 (prodCharge_true P.solvedCharge
          hfalse) two_ne_zero)
  funext R
  cases R
  · rw [hfalse, solvedChargeVec_false]
  · rw [htrue, solvedChargeVec_true]

/-- **The rows a priced grammar of the witness draws** at the charge of the witness and equal
shares: every production carries one half. -/
lemma output_eq (P : skeleton.PricedGrammar) (hc : P.charge = charge)
    (hm : P.shares = skeleton.equalShares) : P.output = uniformRows := by
  have hw := solvedCharge_eq P hc hm
  funext R p
  have hpos := (solvedChargeVec_pos R).ne'
  change P.shares R p * P.solvedCharge R / ((skeleton.n R : ℝ)
      * skeleton.prodCharge P.charge P.solvedCharge p)
      = 1 / 2
  rw [hm, hc, hw, equalShares_apply, one_mul, prodCharge_solvedChargeVec R p, n_eq R]
  push_cast
  field_simp

/-- The priced grammar `priced` of the witness draws the rows `uniformRows`, one half on every
production. -/
lemma priced_output : priced.output = uniformRows := output_eq priced rfl rfl

/-- **The rows the witness draws are a probability law on every rule.** -/
lemma isProperLaw_uniformRows : skeleton.IsProperLaw uniformRows :=
  priced_output ▸ priced.output_isProperLaw

/-- **The rows the witness draws have a subcritical mean matrix.** -/
lemma isSubcriticalLaw_uniformRows : skeleton.IsSubcriticalLaw uniformRows :=
  Skeleton.isSubcriticalLaw_of_isDrawnRows (Or.inl ⟨priced, priced_output⟩)

/-! ### The derivation law of the witness -/

/-- The number of productions of a rule of the witness is two. -/
lemma card_production (R : Bool) : Fintype.card (skeleton.Production R) = 2 := rfl

/-- **Every production of the witness has probability one half** under the derivation law of the
rows the witness draws. -/
lemma productionLaw_eq (R : Bool) (p : skeleton.Production R) :
    (ResidualLedger.lawOf skeleton uniformRows).productionLaw R p = ENNReal.ofReal (1 / 2) :=
  TiltSupersolution.productionLaw_lawOf isProperLaw_uniformRows.1
    isProperLaw_uniformRows.2 p

/-- A product over the rules, weighted by the references of a production of the second rule of the
witness, is one. -/
lemma prod_false (f : Bool → ℝ≥0∞) (p : skeleton.Production false) :
    ∏ S, f S ^ skeleton.mult false p S = 1 := by
  rw [Fintype.prod_bool, mult_true false p, mult_false_false p, pow_zero, pow_zero, one_mul]

/-- A product over the rules, weighted by the references of the first production of the first rule
of the witness, is the factor at the second rule. -/
lemma prod_true_true (f : Bool → ℝ≥0∞) :
    ∏ S, f S ^ skeleton.mult true true S = f false := by
  rw [Fintype.prod_bool, mult_true true true, mult_true_true_false, pow_zero, pow_one, one_mul]

/-- A product over the rules, weighted by the references of the terminating production of the first
rule of the witness, is one. -/
lemma prod_true_false (f : Bool → ℝ≥0∞) :
    ∏ S, f S ^ skeleton.mult true false S = 1 := by
  rw [Fintype.prod_bool, mult_true true false, mult_true_false_false, pow_zero, pow_zero, one_mul]

/-- **The collision mass of the second rule of the witness is one half**, at the rows it draws. -/
lemma derivMass_two_false :
    derivMass (ResidualLedger.lawOf skeleton uniformRows) 2 false = ENNReal.ofReal (1 / 2) := by
  have h := derivMass_natCast (R := false)
    (ResidualLedger.lawOf skeleton uniformRows) 2
  rw [Nat.cast_ofNat] at h
  have hterm : ∀ p : skeleton.Production false,
      (ResidualLedger.lawOf skeleton uniformRows).productionLaw false p ^ 2
        * ∏ S, derivMass (ResidualLedger.lawOf skeleton uniformRows) 2 S ^ skeleton.mult false p S
        = ENNReal.ofReal (1 / 2) ^ 2 := by
    intro p
    rw [productionLaw_eq false p, prod_false, mul_one]
  rw [h, Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_const, Finset.card_univ,
    card_production false, nsmul_eq_mul, ← ENNReal.ofReal_pow (by norm_num)]
  rw [show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- **The collision mass of the first rule of the witness is three eighths**, at the rows it draws —
a half squared for the derivation that stops, a quarter squared twice for the two that pass through
the second rule. -/
lemma derivMass_two_true :
    derivMass (ResidualLedger.lawOf skeleton uniformRows) 2 true = ENNReal.ofReal (3 / 8) := by
  have h := derivMass_natCast (R := true)
    (ResidualLedger.lawOf skeleton uniformRows) 2
  rw [Nat.cast_ofNat] at h
  have hterm : ∀ p : skeleton.Production true,
      (ResidualLedger.lawOf skeleton uniformRows).productionLaw true p ^ 2
        * ∏ S, derivMass (ResidualLedger.lawOf skeleton uniformRows) 2 S ^ skeleton.mult true p S
        = ENNReal.ofReal (1 / 2) ^ 2
          * ∏ S, derivMass (ResidualLedger.lawOf skeleton uniformRows) 2 S
              ^ skeleton.mult true p S := by
    intro p
    rw [productionLaw_eq true p]
  rw [h, Finset.sum_congr rfl fun p _ => hterm p, sum_production, prod_true_true, prod_true_false,
    derivMass_two_false, mul_one, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- A supremum over the productions of a rule of the witness is the larger of two values. -/
lemma iSup_production {R : Bool} (f : skeleton.Production R → ℝ≥0∞) : (⨆ p, f p) = f true ⊔ f false
    :=
  iSup_bool_eq

/-- **The likeliest derivation of the second rule of the witness carries one half**, at the rows it
draws. -/
lemma maxMass_false :
    maxMass (ResidualLedger.lawOf skeleton uniformRows) false = ENNReal.ofReal (1 / 2) := by
  rw [maxMass_recursion _]
  have hterm : ∀ p : skeleton.Production false,
      (ResidualLedger.lawOf skeleton uniformRows).productionLaw false p
        * ∏ S, maxMass (ResidualLedger.lawOf skeleton uniformRows) S ^ skeleton.mult false p S
        = ENNReal.ofReal (1 / 2) := by
    intro p
    rw [productionLaw_eq false p, prod_false, mul_one]
  rw [iSup_congr hterm, iSup_production, sup_idem]

/-- **The likeliest derivation of the first rule carries one half** — the derivation that stops.
Here the grammar is the witness, at the rows it draws. -/
lemma maxMass_true :
    maxMass (ResidualLedger.lawOf skeleton uniformRows) true = ENNReal.ofReal (1 / 2) := by
  rw [maxMass_recursion _]
  have hterm : ∀ p : skeleton.Production true,
      (ResidualLedger.lawOf skeleton uniformRows).productionLaw true p
        * ∏ S, maxMass (ResidualLedger.lawOf skeleton uniformRows) S ^ skeleton.mult true p S
        = ENNReal.ofReal (1 / 2)
          * ∏ S, maxMass (ResidualLedger.lawOf skeleton uniformRows) S
              ^ skeleton.mult true p S := by
    intro p
    rw [productionLaw_eq true p]
  rw [iSup_congr hterm, iSup_production, prod_true_true, prod_true_false, maxMass_false, mul_one]
  exact sup_eq_right.2 (by
    calc ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2)
        ≤ ENNReal.ofReal (1 / 2) * 1 := by
          gcongr
          exact ENNReal.ofReal_le_one.2 (by norm_num)
      _ = ENNReal.ofReal (1 / 2) := mul_one _)

/-! ### The ledger of the witness -/

/-- **Every row the witness draws has entropy the logarithm of two**: both rows are uniform over two
productions. -/
lemma ruleEntropy_eq (R : Bool) : ruleEntropy skeleton uniformRows R = Real.log 2 := by
  have hterm : ∀ p : skeleton.Production R, Real.negMulLog (uniformRows R p) = Real.log 2 / 2 := by
    intro p
    change Real.negMulLog (1 / 2) = _
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  rw [ruleEntropy_def, Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_const,
    Finset.card_univ, card_production R, nsmul_eq_mul]
  push_cast
  ring

/-- No rule of the witness refers to the first rule on average, at the rows the witness draws. -/
lemma meanMatrix_true (R : Bool) : skeleton.meanMatrix uniformRows R true = 0 := by
  rw [Skeleton.meanMatrix_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [mult_true R p]
  norm_num

/-- The second rule refers to nothing on average. Here the grammar is the witness, at the rows it
draws. -/
lemma meanMatrix_false_false : skeleton.meanMatrix uniformRows false false = 0 := by
  rw [Skeleton.meanMatrix_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [mult_false_false p]
  norm_num

/-- The first rule refers to the second half the time on average. Here the grammar is the witness,
at the rows it draws. -/
lemma meanMatrix_true_false : skeleton.meanMatrix uniformRows true false = 1 / 2 := by
  rw [Skeleton.meanMatrix_apply, sum_production, mult_true_true_false, mult_true_false_false]
  change (1 : ℝ) / 2 * (1 : ℕ) + 1 / 2 * ((0 : ℕ) : ℝ) = 1 / 2
  norm_num

/-- **The diversity of the second rule is two**: its two derivations are its two productions. Here
the grammar is the witness, at the rows it draws. -/
lemma derivationDiversity_false : skeleton.derivationDiversity uniformRows false = 2 := by
  rw [EntropyLedger.derivationDiversity_eq_exp_ruleEntropy_mul_prod skeleton
      isProperLaw_uniformRows isSubcriticalLaw_uniformRows false,
    ruleEntropy_eq, Fintype.prod_bool, meanMatrix_true, meanMatrix_false_false,
    Real.rpow_zero, Real.rpow_zero, mul_one, mul_one, Real.exp_log (by norm_num)]

/-- **The diversity of the first rule is two to the three halves**: its own row contributes a factor
of two, and it reads the second rule half the time. Here the grammar is the witness, at the rows it
draws. -/
lemma derivationDiversity_true :
    skeleton.derivationDiversity uniformRows true = (2 : ℝ) ^ (3 / 2 : ℝ) := by
  rw [EntropyLedger.derivationDiversity_eq_exp_ruleEntropy_mul_prod skeleton
      isProperLaw_uniformRows isSubcriticalLaw_uniformRows true,
    ruleEntropy_eq, Fintype.prod_bool, meanMatrix_true, meanMatrix_true_false,
    Real.rpow_zero, one_mul, derivationDiversity_false, Real.exp_log (by norm_num),
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]

/-! ### The three rungs of the witness, and the two strict steps -/

/-- **The far end of the ladder at the first rule of the witness reads two**, at the rows it draws.
-/
lemma maxDiversity_true : skeleton.maxDiversity uniformRows true = 2 := by
  rw [BatchCollision.maxDiversity_eq_minEntropyDiversity uniformRows isProperLaw_uniformRows true,
    minEntropyDiversity, maxMass_true, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- **The collision rung at the first rule of the witness reads eight thirds**, at the rows it
draws. -/
lemma renyiDiversity_two_true : skeleton.renyiDiversity uniformRows 2 true = 8 / 3 := by
  rw [BatchCollision.renyiDiversity_two, Skeleton.collisionProbability_eq,
    BatchCollision.poweredSum_eq_derivMass_lawOf uniformRows isProperLaw_uniformRows 2 true,
    derivMass_two_true, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    show ((3 : ℝ) / 8)⁻¹ = 8 / 3 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- **The order-one rung at the first rule of the witness reads two to the three halves**, at the
rows it draws. -/
lemma renyiDiversity_one_true :
    skeleton.renyiDiversity uniformRows 1 true = ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) := by
  rw [Skeleton.renyiDiversity_one, derivationDiversity_true]

/-- **The first step of the ladder is strict** at the first rule of the witness, at the rows it
draws. -/
lemma maxDiversity_lt_renyiDiversity_two :
    skeleton.maxDiversity uniformRows true < skeleton.renyiDiversity uniformRows 2 true := by
  rw [maxDiversity_true, renyiDiversity_two_true,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    show (8 : ℝ≥0∞) / 3 = ENNReal.ofReal (8 / 3) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- **The second step of the ladder is strict** at the first rule of the witness, at the rows it
draws. -/
lemma renyiDiversity_two_lt_renyiDiversity_one :
    skeleton.renyiDiversity uniformRows 2 true < skeleton.renyiDiversity uniformRows 1 true := by
  rw [renyiDiversity_two_true, renyiDiversity_one_true,
    show (8 : ℝ≥0∞) / 3 = ENNReal.ofReal (8 / 3) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 eight_div_three_lt_two_rpow

/-- **The ladder is strictly decreasing on the witness.** At every priced grammar of the witness at
the charge that pays two for the terminating production of the first rule and one for every other
production, and at equal shares, the three rungs of the first rule read two, eight thirds and two to
the three halves — both inequalities of the ladder strict (such a priced grammar exists:
`StrictLadderWitness.priced`). -/
theorem ladder_values_of_charge_eq (P : skeleton.PricedGrammar) (hc : P.charge = charge)
    (hm : P.shares = skeleton.equalShares) :
    P.maxDiversity true = 2 ∧ P.renyiDiversity 2 true = 8 / 3 ∧
      P.renyiDiversity 1 true = ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) ∧
      P.maxDiversity true < P.renyiDiversity 2 true ∧
      P.renyiDiversity 2 true < P.renyiDiversity 1 true := by
  have ho : P.output = uniformRows := output_eq P hc hm
  have h1 : P.maxDiversity true = skeleton.maxDiversity uniformRows true := by
    rw [Skeleton.PricedGrammar.maxDiversity_eq, ho]
  have h2 : P.renyiDiversity 2 true = skeleton.renyiDiversity uniformRows 2 true := by
    rw [Skeleton.PricedGrammar.renyiDiversity_eq, ho]
  have h3 : P.renyiDiversity 1 true = skeleton.renyiDiversity uniformRows 1 true := by
    rw [Skeleton.PricedGrammar.renyiDiversity_eq, ho]
  exact ⟨h1.trans maxDiversity_true, h2.trans renyiDiversity_two_true,
    h3.trans renyiDiversity_one_true,
    h1 ▸ h2 ▸ maxDiversity_lt_renyiDiversity_two,
    h2 ▸ h3 ▸ renyiDiversity_two_lt_renyiDiversity_one⟩

end StrictLadderWitness

end PricedGrammars
