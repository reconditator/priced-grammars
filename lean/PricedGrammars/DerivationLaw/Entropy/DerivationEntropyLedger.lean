/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Entropy.DerivationEntropy
public import PricedGrammars.Estimation.ShareTuning
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Visitation.VisitationIteration
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Pricing.RowEntropySolvedChargeForm

/-!
# The entropy of the derivation law, its ledger and its diversity

The rows of a priced law are a row assignment `Q` on the skeleton. This file measures
the law those rows induce on complete derivations: the entropy series `Σ_τ −P(τ)·ln P(τ)` is
summable, its value is the visit-weighted total `Σ_R v_s(R)·H_R` of the rules' own entropies,
that number is the solve of the affine system `H(·) = H_· + M·H(·)` at the start, and the diversity
`eff = exp H(·)` satisfies the one-step product recursion `eff(R) = e^{H_R}·Π_S eff(S)^{M(R,S)}`.

The readings at a priced grammar name the same numbers in pricing coordinates: the row entropy is
the built solved-charge form, the mean matrix is the priced mean matrix, the ledger is the built
entropy ledger and the visitation is the tree-law visitation of the charge and the shares.

## Main results

* `EntropyLedger.summable_negMulLog_prob` — the entropy series of the derivation law converges.
* `EntropyLedger.derivationEntropy_eq_sum_visits_mul`,
  `EntropyLedger.derivationEntropy_eq_logDiversity` — the entropy is the visit-weighted total of
  the row entropies, hence the ledger solve at the start.
* `EntropyLedger.derivationDiversity_eq_exp_ruleEntropy_mul_prod` — the one-step product
  recursion of the diversity.
* `EntropyLedger.visits_eq_neumannSolve_single`,
  `EntropyLedger.derivationEntropy_eq_sum_neumannSolve_mul` — the tree-law visitation as the Neumann
  solve of the transposed mean matrix at the one-hot source, and the entropy read against it.
* `EntropyLedger.hasSum_pow_mulVec_rowEntropy`, `EntropyLedger.entropyLedger_eq_add_mulVec`,
  `EntropyLedger.eq_entropyLedger_of_affine`,
  `EntropyLedger.entropyLedger_apply_eq_derivationEntropy` — the ledger of a priced grammar is
  the sum of the series, solves its affine system, is the only solution, and its value at a rule
  is the entropy of the derivation law from that rule.
* `EntropyLedger.derivationEntropy_eq_sum_meanTreeLawVisitation_mul`,
  `EntropyLedger.derivationDiversity_eq_exp_sum_meanTreeLawVisitation_mul`,
  `EntropyLedger.derivationDiversity_eq_exp_rowEntropy_mul_prod` — the same three readings in
  pricing coordinates.
* `EmphasisGradient.derivationEntropy_eq_expectedCharge_neg_log` — the entropy of the derivation
  law is its expected charge with the surprisal of its rows as the charge.

## Modeling decisions

* **Two hypotheses at the law level, one at the priced level.** The law-level statements carry
  exactly properness of the rows and a spectral radius below one for their own mean matrix; the
  priced readings derive the spectral bound from the fact that every rule has a production, and take
  nothing else.
* **The entropy is the real series.** `derivationEntropy` is a real `tsum` with the junk value `0`
  off summability; summability is proved here, so the junk branch never fires under the stated
  hypotheses. The bridge to the extended-real entropy of the residual layer, and the identification
  of the two readings of the likelihood, are the statements of the sibling modules and are used, not
  re-proved.
* **The ledger is the Neumann series.** Solvability and uniqueness are the `Matrix.neumannSolve_eq`
  and `Matrix.eq_neumannSolve`, never an inversion of `1 − M`.
* **Pricing coordinates.** No row is reweighted, tilted, floored or renormalised: the priced
  readings are the law-level statements at the pricing output of the triple.

## Scope

Nothing here is quantitative: no bound on the entropy in terms of the grammar's size, no rate for
the convergence of the series, and no statement at a critical or supercritical law (where the
derivation measure `Skeleton.derivationMeasure` is the junk zero measure). The conditioned law at a
root production is not treated here.

## Tags

derivation entropy, entropy ledger, diversity, visitation, Neumann series, skeleton
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix MeasureTheory

namespace PricedGrammars

namespace EntropyLedger

open Skeleton DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The entropy of the derivation law -/

section Law

variable [DecidableEq V] (G) {Q : G.ProdFun}

/-- **The entropy series of the derivation law converges.** Here `Q` is proper and subcritical. -/
theorem summable_negMulLog_prob (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) :
    Summable (fun τ : G.Derivation s => Real.negMulLog (τ.prob Q)) := by
  have hne : (∑' τ : G.Derivation s, ENNReal.ofReal (Real.negMulLog (τ.prob Q))) ≠ ⊤ := by
    rw [← treeEntropy_eq_tsum_ofReal G hQ s]
    exact treeEntropy_ne_top G hQ hsub s
  refine (ENNReal.summable_toReal hne).congr fun τ => ?_
  exact ENNReal.toReal_ofReal (negMulLog_prob_nonneg hQ τ)

/-- **The entropy of the derivation law is the visit-weighted total of the row entropies.** Here `Q`
is proper and subcritical. -/
theorem derivationEntropy_eq_sum_visits_mul (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (s : V) :
    G.derivationEntropy Q s =
      ∑ R, CriticalVisits.visits G Q s R * DerivationLaw.ruleEntropy G Q R := by
  rw [derivationEntropy_eq_toReal_treeEntropy G hQ s]
  exact DerivationLaw.toReal_treeEntropy_eq_sum_visits_mul G hQ.1 hQ.2 hsub s

/-- **The entropy of the derivation law is the ledger solve at the start.** Here `Q` is proper and
subcritical. -/
theorem derivationEntropy_eq_logDiversity (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (s : V) : G.derivationEntropy Q s = DerivationLaw.logDiversity G Q s := by
  rw [derivationEntropy_eq_sum_visits_mul G hQ hsub s]
  exact (DerivationLaw.logDiversity_eq_sum_visits_mul G Q hQ.1 hQ.2 hsub s).symm

/-- **The visitation of a row assignment is the Neumann solve of the transposed mean matrix at the
one-hot source.** Here `Q` is proper and subcritical. -/
theorem visits_eq_neumannSolve_single (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (s : V) :
    CriticalVisits.visits G Q s = (G.meanMatrix Q)ᵀ.neumannSolve (Pi.single s 1) := by
  rw [CriticalVisits.visits_eq_neumannSolve_transpose hQ.1 hQ.2 hsub s,
    Pi.single_one_eq_ite]

/-- **The entropy of the derivation law against the Neumann visitation.** Here `Q` is proper and
subcritical. -/
theorem derivationEntropy_eq_sum_neumannSolve_mul (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) :
    G.derivationEntropy Q s =
      ∑ R, (G.meanMatrix Q)ᵀ.neumannSolve (Pi.single s 1) R *
        DerivationLaw.ruleEntropy G Q R := by
  rw [derivationEntropy_eq_sum_visits_mul G hQ hsub s, visits_eq_neumannSolve_single G hQ hsub s]

/-- **The one-step product recursion of the diversity.** The diversity of a rule is the exponential
of its own entropy times the product of its children's diversities, each raised to the mean number
of times the rule refers to it. Here `Q` is proper and subcritical. -/
theorem derivationDiversity_eq_exp_ruleEntropy_mul_prod (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (R : V) :
    G.derivationDiversity Q R =
      Real.exp (DerivationLaw.ruleEntropy G Q R) *
        ∏ S, G.derivationDiversity Q S ^ G.meanMatrix Q R S := by
  have hdiv : ∀ S : V, G.derivationDiversity Q S = Real.exp (DerivationLaw.logDiversity G Q S) :=
    fun S => by
      rw [G.derivationDiversity_eq Q S, derivationEntropy_eq_logDiversity G hQ hsub S]
  have hpow : ∀ S : V, G.derivationDiversity Q S ^ G.meanMatrix Q R S =
      Real.exp (DerivationLaw.logDiversity G Q S * G.meanMatrix Q R S) := fun S => by
    rw [hdiv S, Real.exp_mul]
  rw [hdiv R, Finset.prod_congr rfl fun S _ => hpow S, ← Real.exp_sum, ← Real.exp_add,
    DerivationLaw.logDiversity_apply_eq_add_sum G Q hsub R]
  exact congrArg Real.exp (by
    refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
    ring)

end Law

/-! ### The readings at a priced grammar -/

section Priced

variable [DecidableEq V] (G) (P : G.PricedGrammar)

omit [DecidableEq V] in
/-- The solved-charge-form row entropy of a priced grammar is the rule entropy of its output. -/
theorem rowEntropy_eq_ruleEntropy_fun :
    P.rowEntropy = DerivationLaw.ruleEntropy G P.output :=
  funext fun R => SolvedChargeEntropy.rowEntropy_eq_ruleEntropy P R

/-- **The entropy ledger of a priced grammar is the diversity ledger of its output law.** -/
theorem entropyLedger_eq_logDiversity :
    P.entropyLedger = DerivationLaw.logDiversity G P.output :=
  congrArg (Matrix.neumannSolve (G.meanMatrix P.output)) (rowEntropy_eq_ruleEntropy_fun G P)

/-- **The ledger is the sum of the Neumann series of the mean matrix at the row entropies.** -/
theorem hasSum_pow_mulVec_rowEntropy :
    HasSum (fun k : ℕ => (P.meanMat ^ k) *ᵥ P.rowEntropy) P.entropyLedger := by
  have hsum : ∀ i j : V, Summable fun k : ℕ => (P.meanMat ^ k) i j :=
    Matrix.summable_pow_apply_of_spectralRadius_lt_one
      (P.isSubcriticalLaw_output)
  rw [Pi.hasSum]
  exact fun R => (Matrix.summable_pow_mulVec_of_summable_apply hsum P.rowEntropy R).hasSum

/-- **The ledger solves its affine system.** -/
theorem entropyLedger_eq_add_mulVec :
    P.entropyLedger = P.rowEntropy + P.meanMat *ᵥ P.entropyLedger :=
  Matrix.neumannSolve_eq
    (Matrix.summable_pow_apply_of_spectralRadius_lt_one
      (P.isSubcriticalLaw_output)) P.rowEntropy

/-- **The ledger is the only solution of its affine system.** -/
theorem eq_entropyLedger_of_affine (x : V → ℝ)
    (hx : x = P.rowEntropy + P.meanMat *ᵥ x) : x = P.entropyLedger :=
  Matrix.eq_neumannSolve
    (Matrix.summable_pow_apply_of_spectralRadius_lt_one
      (P.isSubcriticalLaw_output)) hx

/-- **The ledger at a rule is the entropy of the derivation law from that rule.** -/
theorem entropyLedger_apply_eq_derivationEntropy (s : V) :
    P.entropyLedger s = P.derivationEntropy s := by
  rw [P.derivationEntropy_eq s,
    derivationEntropy_eq_logDiversity G P.output_isProperLaw
      (P.isSubcriticalLaw_output) s,
    entropyLedger_eq_logDiversity G P]

/-- **The entropy of the derivation law in pricing coordinates**: from `s` it is the sum over the
rules `R` of the mean tree-law visits to `R` times the row entropy at `R`. -/
theorem derivationEntropy_eq_sum_meanTreeLawVisitation_mul (s : V) :
    P.derivationEntropy s =
      ∑ R, G.meanTreeLawVisitation P.charge P.shares s R * P.rowEntropy R := by
  rw [P.derivationEntropy_eq s,
    derivationEntropy_eq_sum_visits_mul G P.output_isProperLaw
      (P.isSubcriticalLaw_output) s]
  exact Finset.sum_congr rfl fun R _ => by
    rw [meanTreeLawVisitation_eq_visits G P s R,
      SolvedChargeEntropy.rowEntropy_eq_ruleEntropy P R]

/-- **The diversity of the derivation law in pricing coordinates.** -/
theorem derivationDiversity_eq_exp_sum_meanTreeLawVisitation_mul (s : V) :
    P.derivationDiversity s =
      Real.exp (∑ R, G.meanTreeLawVisitation P.charge P.shares s R * P.rowEntropy R) := by
  rw [P.derivationDiversity_eq s, G.derivationDiversity_eq P.output s,
    ← P.derivationEntropy_eq s, derivationEntropy_eq_sum_meanTreeLawVisitation_mul G P s]

omit [DecidableEq V] in
/-- **The one-step product recursion of the diversity in pricing coordinates.** -/
theorem derivationDiversity_eq_exp_rowEntropy_mul_prod (R : V) :
    P.derivationDiversity R =
      Real.exp (P.rowEntropy R) * ∏ S, P.derivationDiversity S ^ P.meanMat R S := by
  classical
  have hkey := derivationDiversity_eq_exp_ruleEntropy_mul_prod G P.output_isProperLaw
    (P.isSubcriticalLaw_output) R
  rw [P.derivationDiversity_eq R, hkey, SolvedChargeEntropy.rowEntropy_eq_ruleEntropy P R]
  exact congrArg _ (Finset.prod_congr rfl fun S _ => by rw [P.derivationDiversity_eq S]; rfl)

end Priced

end EntropyLedger

open PricedGrammars.Skeleton in
/-- **The entropy of the derivation law is the law's expected charge at the surprisal**
at a proper subcritical law: `H(s) = Γ̄^{−ln Q}_Q(s)`. -/
theorem EmphasisGradient.derivationEntropy_eq_expectedCharge_neg_log {V : Type*} [Fintype V]
    [DecidableEq V] {H : PricedGrammars.Skeleton V} {Q : H.ProdFun}
    (hQ : H.IsProperLaw Q) (hsub : H.IsSubcriticalLaw Q) (s : V) : H.derivationEntropy Q s =
    H.expectedCharge (fun R p ↦ -Real.log (Q R p)) Q s := by
  rw [EntropyLedger.derivationEntropy_eq_logDiversity H hQ hsub s]
  have hc : H.chargePerNode (fun R p => -Real.log (Q R p)) Q = DerivationLaw.ruleEntropy H Q := by
    funext R
    rw [chargePerNode_apply, DerivationLaw.ruleEntropy_def]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.negMulLog]
    ring
  rw [expectedCharge, hc]
  rfl

end PricedGrammars
