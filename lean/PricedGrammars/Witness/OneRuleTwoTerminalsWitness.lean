/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Pricing.EscortRows
public import PricedGrammars.Pricing.GeometricMixture
public import PricedGrammars.Pricing.MaskPricingFrom
public import PricedGrammars.Witness.RampBaseUniformWitness
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Pricing.ChargeSelfCompensation
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Pricing.PricedOutputCharacterization
import PricedGrammars.Solver.TangentChainKilledChain

/-!
# Witness: guarantees read on one rule with two terminal productions

The skeleton is `S → a | b` (`RampBaseUniformWitness.twoWordSkeleton`): nothing is referenced, every
derivation has one node, and the pricing output is read off the charge and the shares. It marks the
edge of statements that hold on wider grammars under a hypothesis or in one direction.

## Main results

* `OneRuleTwoTerminalsWitness.equalContribution_of_smul_output`: a positive multiple below one of
  the output at equal shares is strictly positive, subcritical and gives the two productions equal
  contributions, and it is not the output.
* `OneRuleTwoTerminalsWitness.fisherInfo_no_cross_entry`: the Fisher information of the output,
  pulled back to the shares, couples no two rules and is not zero.
* `OneRuleTwoTerminalsWitness.escortRows_eq_rowwise`: the escort rows are the powered entries
  renormalised over the rule.
* `OneRuleTwoTerminalsWitness.geometricMixtureRows_face`: the geometric mixture of a law that
  gives mass to one production with a strictly positive law is no pricing output.
* `OneRuleTwoTerminalsWitness.isMaskPricingFrom_single_production`: the law that gives all its mass
  to one production is a mask pricing.

## Modeling decisions

* **The multiple of the output** is a comparison row and nothing more: it is measured against the
  characterisation of the output by equal contributions and is not installed.
* **The production `true` is `a`, the production `false` is `b`.**

## Scope

One skeleton with one rule. The statements hold at every positive charge and every share vector they
name; nothing is said here about grammars with references.

## Tags

pricing output, equal contributions, Fisher information, escort, geometric mixture, witness
-/

@[expose] public section

open scoped ENNReal BigOperators Matrix

namespace PricedGrammars

namespace OneRuleTwoTerminalsWitness

open Skeleton RampBaseUniformWitness

/-- A sum over the productions of the rule of `S → a | b` has the two terms of its two productions.
-/
theorem sum_production (f : twoWordSkeleton.Production () → ℝ) :
    ∑ p, f p = f (true : Bool) + f (false : Bool) :=
  Fintype.sum_bool f

/-- The rule of `S → a | b` has two productions. -/
theorem twoWordSkeleton_n (R : Unit) : twoWordSkeleton.n R = 2 := rfl

/-- The rule of `S → a | b` is productive: its productions are terminal. -/
theorem twoWordSkeleton_productive : twoWordSkeleton.Productive := fun _ =>
  IsProductive.step (false : Bool) fun _ hS => absurd rfl hS

/-- On `S → a | b` the production charge is the charge: nothing is referenced. -/
theorem prodCharge_eq_charge (γ : twoWordSkeleton.ProdFun) (x : Unit → ℝ) {R : Unit}
    (p : twoWordSkeleton.Production R) : twoWordSkeleton.prodCharge γ x p = γ R p := by
  have h : ∀ S : Unit, (twoWordSkeleton.mult R p S : ℝ) = 0 := fun _ => Nat.cast_zero
  simp [prodCharge, h]

/-- On `S → a | b` every nonnegative row is subcritical: nothing is referenced. -/
theorem isSubcriticalLaw_of_nonneg {Q : twoWordSkeleton.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) :
    twoWordSkeleton.IsSubcriticalLaw Q := by
  refine (twoWordSkeleton.isSubcriticalLaw_iff_exists_one_add_mulVec_le hQ).2
    ⟨fun _ => 1, fun _ => zero_le_one, fun R => ?_⟩
  rw [Skeleton.mulVec_meanMatrix_apply]
  have h : ∀ (p : twoWordSkeleton.Production R) (S : Unit),
      (twoWordSkeleton.mult R p S : ℝ) = 0 := fun _ _ => Nat.cast_zero
  simp [h]

/-- **A subcritical row with equal contributions that is no pricing output.** On `S → a | b`, at
equal shares and every positive charge, `c` times the output, `0 < c < 1`, is strictly positive and
subcritical and its two productions contribute equally to the solved charge of the rule, and it is
not proper and not the output. So the characterisation of the output by equal contributions keeps
the condition that the row sums to one. -/
theorem equalContribution_of_smul_output (P : twoWordSkeleton.PricedGrammar)
    (hm : P.shares = twoWordSkeleton.equalShares) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    twoWordSkeleton.IsPositiveLaw (c • P.output) ∧
      twoWordSkeleton.IsSubcriticalLaw (c • P.output) ∧
      (∀ (R : Unit) (p q : twoWordSkeleton.Production R),
        (c • P.output) R p * twoWordSkeleton.prodChargeAtExpected P.charge (c • P.output) R p =
          (c • P.output) R q *
            twoWordSkeleton.prodChargeAtExpected P.charge (c • P.output) R q) ∧
      ¬ twoWordSkeleton.IsProperLaw (c • P.output) ∧ c • P.output ≠ P.output := by
  have hpos : ∀ R p, 0 < (c • P.output) R p := fun R p => mul_pos hc0 (P.output_pos R p)
  have hnot : ¬ twoWordSkeleton.IsProperLaw (c • P.output) := by
    intro h
    have h1 := h.2 ()
    have h2 := P.output_isProperLaw.2 ()
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h2, mul_one] at h1
    exact hc1.ne h1
  refine ⟨hpos, isSubcriticalLaw_of_nonneg fun R p => (hpos R p).le, fun R p q => ?_, hnot,
    fun h => hnot (h.symm ▸ P.output_isProperLaw)⟩
  have key := ((PricedOutputCharacterization.equalContribution_iff_eq_output P hm P.output).2
    rfl).2.2 R p q
  simp only [prodChargeAtExpected, prodChargeFun, prodCharge_eq_charge, Pi.smul_apply,
    smul_eq_mul] at key ⊢
  rw [mul_assoc, key, mul_assoc]

/-- **One rule: no two rules are coupled.** On `S → a | b`, at every positive charge and share
vector the Fisher information of the output, pulled back to the shares, has no entry between
coordinates of two different rules, for want of a second rule, and it is not zero. So the pull-back
can couple the shares of two rules (`CrossRuleFisherWitness.exists_cross_entry_ne_zero`) and need
not. -/
theorem fisherInfo_no_cross_entry (cut : Bool) {γ m : twoWordSkeleton.ProdFun}
    (hγ : twoWordSkeleton.IsPositiveCharge γ) (hm : twoWordSkeleton.IsShareVector m) :
    (∀ a b : twoWordSkeleton.CoordIdx, a.1.1 ≠ b.1.1 →
      ((twoWordSkeleton.chartCoordJacobian cut γ m)ᵀ * twoWordSkeleton.outputFisher cut γ m () *
        twoWordSkeleton.chartCoordJacobian cut γ m) a b = 0) ∧
      (twoWordSkeleton.chartCoordJacobian cut γ m)ᵀ * twoWordSkeleton.outputFisher cut γ m () *
        twoWordSkeleton.chartCoordJacobian cut γ m ≠ 0 := by
  refine ⟨fun a b hab => absurd (Subsingleton.elim _ _) hab, ?_⟩
  have hadm : twoWordSkeleton.IsAdmissibleGrammar () γ :=
    ⟨fun _ => CountFlow.UsedReaches.refl, twoWordSkeleton_productive, hγ.isActiveCharge ()⟩
  rw [← twoWordSkeleton.fisherInfo_eq_chartCoordJacobian hadm cut hm]
  intro h0
  have hP := twoWordSkeleton.posDef_fisherInfo hadm cut hm
  obtain ⟨p, hp⟩ : ∃ p : Bool, ¬ twoWordSkeleton.IsPivot (R := ()) p := by
    by_contra hne
    push Not at hne
    exact Bool.false_ne_true ((hne false).trans (hne true).symm)
  have := hP.diag_pos (i := (⟨⟨(), p⟩, hp⟩ : twoWordSkeleton.CoordIdx))
  rw [h0] at this
  exact lt_irrefl _ this

/-- The derivations of `S → a | b` are its two productions: every derivation has one node. -/
def derivationEquiv : Bool ≃ twoWordSkeleton.Derivation () where
  toFun := word
  invFun τ := match τ with | .node p _ => p
  left_inv _ := rfl
  right_inv τ := by
    cases τ with
    | node p f =>
      refine congrArg (Derivation.node p) ?_
      funext _ i
      exact Fin.elim0 i

/-- On `S → a | b` the probability of a one-node derivation is the entry of its production. -/
theorem prob_word (Q : twoWordSkeleton.ProdFun) (p : Bool) : (word p).prob Q = Q () p := by
  refine (Derivation.prob_node Q _ _).trans ?_
  have : IsEmpty (Σ S : Unit, Fin (twoWordSkeleton.mult () p S)) := ⟨fun c => Fin.elim0 c.2⟩
  rw [Fintype.prod_empty, mul_one]

/-- On `S → a | b` the powered sum is the sum of the two powered entries. -/
theorem poweredSum_eq (Q : twoWordSkeleton.ProdFun) (β : ℝ) :
    twoWordSkeleton.poweredSum Q β () =
      ENNReal.ofReal (Q () (true : Bool)) ^ β + ENNReal.ofReal (Q () (false : Bool)) ^ β := by
  rw [poweredSum, ← derivationEquiv.tsum_eq, tsum_bool, add_comm]
  exact congrArg₂ (fun a b => ENNReal.ofReal a ^ β + ENNReal.ofReal b ^ β)
    (prob_word Q true) (prob_word Q false)

/-- **Renormalising the powered row by row is exact here.** On `S → a | b`, at every strictly
positive row and every real order the escort rows are the powered entries divided by their sum over
the rule. So the powered rows renormalised rule by rule can be the escort, and on a grammar with
references they need not be (`RigidSelfLoopWitness.escort_not_rowwise_witness`). -/
theorem escortRows_eq_rowwise {Q : twoWordSkeleton.ProdFun} (hQ : twoWordSkeleton.IsPositiveLaw Q)
    (β : ℝ) (p : twoWordSkeleton.Production ()) :
    twoWordSkeleton.escortRows Q β () p = Q () p ^ β / ∑ q, Q () q ^ β := by
  have h : ∀ S : Unit, twoWordSkeleton.mult () p S = 0 := fun _ => rfl
  have h1 : (0 : ℝ) < Q () (true : Bool) := hQ () _
  have h2 : (0 : ℝ) < Q () (false : Bool) := hQ () _
  have hZ : (twoWordSkeleton.poweredSum Q β ()).toReal = ∑ q, Q () q ^ β := by
    rw [poweredSum_eq, sum_production]
    generalize Q () (true : Bool) = a at h1 ⊢
    generalize Q () (false : Bool) = b at h2 ⊢
    rw [ENNReal.ofReal_rpow_of_pos h1, ENNReal.ofReal_rpow_of_pos h2,
      ← ENNReal.ofReal_add (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _),
      ENNReal.toReal_ofReal (add_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _))]
  rw [escortRows_apply, hZ]
  simp [h]

/-- **The law with all its mass on one production is a mask pricing.** On `S → a | b` the mask keeps
the production `a` alone, and the pricing of the kept grammar, extended by zero, gives `a`
probability one and `b` probability zero. -/
theorem isMaskPricingFrom_single_production {P : twoWordSkeleton.ProdFun}
    (hP : ∀ p : Bool, P () p = if p = true then 1 else 0) :
    twoWordSkeleton.IsMaskPricingFrom () P := by
  let A : twoWordSkeleton.KeptSet :=
    ⟨fun _ => ({(true : Bool)} : Finset Bool), fun _ => Finset.singleton_nonempty _⟩
  let a : (twoWordSkeleton.maskSub A).Production () :=
    ⟨(true : Bool), Finset.mem_singleton_self (true : Bool)⟩
  have : Subsingleton ((twoWordSkeleton.maskSub A).Production ()) :=
    ⟨fun p q => Subtype.ext
      ((Finset.mem_singleton.1 p.2).trans (Finset.mem_singleton.1 q.2).symm)⟩
  have huniv : (Finset.univ : Finset ((twoWordSkeleton.maskSub A).Production ())) = {a} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun _ _ => Subsingleton.elim _ _⟩
  have hprod : (twoWordSkeleton.maskSub A).Productive := fun _ =>
    IsProductive.step a fun _ hS => absurd rfl hS
  have hm : twoWordSkeleton.IsMaskShare A fun _ _ => (2 : ℝ) := by
    refine ⟨fun _ _ => two_pos, fun R => ?_⟩
    change ∑ _p : (twoWordSkeleton.maskSub A).Production (), (2 : ℝ) = ((2 : ℕ) : ℝ)
    rw [huniv, Finset.sum_singleton, Nat.cast_ofNat]
  have hγ : twoWordSkeleton.IsPositiveCharge fun _ _ => 1 := fun _ _ => one_pos
  have hP0 : ∀ R p, 0 ≤ P R p := fun _ p => by
    have h := hP p
    cases p <;> simp_all
  have hproper : twoWordSkeleton.IsProperLaw P := by
    refine ⟨hP0, fun _ => ?_⟩
    rw [sum_production, hP, hP]
    simp
  refine IsMaskPricingFrom.of_maskLaw (A := A) (γ := fun _ _ => 1) (m' := fun _ _ => 2)
    (fun R _ => hprod R) hγ hm hproper (isSubcriticalLaw_of_nonneg hP0) fun _ _ p => ?_
  refine (hP p).trans ?_
  cases p with
  | false =>
    exact (twoWordSkeleton.maskExtend_of_notMem A _ (R := ()) (p := (false : Bool))
      fun h => Bool.false_ne_true (Finset.mem_singleton.1 h)).symm
  | true =>
    have h1 := sum_chart_eq_one hprod (γ := twoWordSkeleton.maskCharge (fun _ _ => 1) A)
      (m := twoWordSkeleton.maskSubShares A fun _ _ => 2) (fun _ _ => one_pos)
      (twoWordSkeleton.isShareVector_maskSubShares A hm) ()
    rw [huniv, Finset.sum_singleton] at h1
    exact h1.symm.trans (twoWordSkeleton.maskExtend_of_mem A _ (R := ()) (p := (true : Bool))
      (Finset.mem_singleton_self (true : Bool))).symm

/-- **Where one law gives mass to a single production the mixture is no pricing output.** On
`S → a | b` let `P` put all its mass on the production `a` and `Q` give mass to both. At every real
weight `α` the rows of the geometric mixture, taken over the productions that `P` gives mass to, are
those of `P`, and they are the pricing output of no positive charge and no share vector. So the
mixture of two laws is priced where both give mass to every production. -/
theorem geometricMixtureRows_face {P Q : twoWordSkeleton.ProdFun}
    (hP : ∀ p : Bool, P () p = if p = true then 1 else 0)
    (hQ : twoWordSkeleton.IsPositiveLaw Q) {α : ℝ} :
    twoWordSkeleton.geometricMixtureRows P Q α = P ∧
      ∀ γ m : twoWordSkeleton.ProdFun, twoWordSkeleton.IsPositiveCharge γ →
        twoWordSkeleton.IsShareVector m →
          twoWordSkeleton.geometricMixtureRows P Q α ≠ twoWordSkeleton.chart γ m := by
  have hrow : twoWordSkeleton.geometricMixtureRows P Q α = P := by
    have hQ1 : (0 : ℝ) < Q () (true : Bool) := hQ () _
    have hPt : P () (true : Bool) = 1 := by simp [hP]
    have hPf : P () (false : Bool) = 0 := by simp [hP]
    have hsum : twoWordSkeleton.twoLawPoweredSum P Q α () =
        ENNReal.ofReal (Q () (true : Bool)) ^ (1 - α) := by
      rw [twoLawPoweredSum, ← derivationEquiv.tsum_eq, tsum_bool]
      have h1 : (derivationEquiv true).prob P = 1 := (prob_word P true).trans hPt
      have h2 : (derivationEquiv false).prob P = 0 := (prob_word P false).trans hPf
      have h3 : (derivationEquiv true).prob Q = Q () (true : Bool) := prob_word Q true
      rw [h1, h2, h3]
      simp
    have hZ : (twoWordSkeleton.twoLawPoweredSum P Q α ()).toReal =
        Q () (true : Bool) ^ (1 - α) := by
      rw [hsum]
      generalize Q () (true : Bool) = a at hQ1 ⊢
      rw [ENNReal.ofReal_rpow_of_pos hQ1, ENNReal.toReal_ofReal (Real.rpow_nonneg hQ1.le _)]
    have hZ0 : Q () (true : Bool) ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hQ1 _).ne'
    funext R p
    have h : ∀ S : Unit, twoWordSkeleton.mult R p S = 0 := fun _ => rfl
    have hred : twoWordSkeleton.geometricMixtureRows P Q α R p =
        twoWordSkeleton.geometricMixtureWeights P Q α R p / Q () (true : Bool) ^ (1 - α) := by
      rw [← hZ]
      simp [geometricMixtureRows, h]
    rw [hred]
    unfold geometricMixtureWeights
    cases p with
    | false =>
      change (if 0 < P () (false : Bool) then _ else (0 : ℝ)) / _ = P () (false : Bool)
      rw [hPf, if_neg (lt_irrefl _), zero_div]
    | true =>
      change (if 0 < P () (true : Bool) then
        P () (true : Bool) ^ α * Q () (true : Bool) ^ (1 - α) else (0 : ℝ)) / _ = P () (true : Bool)
      rw [hPt, if_pos one_pos, Real.one_rpow, one_mul, div_self hZ0]
  refine ⟨hrow, fun γ m hγ hm h => ?_⟩
  have hpos := chart_pos_of_isShareVector twoWordSkeleton_productive hγ hm () (false : Bool)
  rw [← h, hrow, hP false] at hpos
  simp at hpos

end OneRuleTwoTerminalsWitness

end PricedGrammars
