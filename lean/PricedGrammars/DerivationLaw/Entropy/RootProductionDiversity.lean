/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropy
import PricedGrammars.DerivationLaw.Moments.ChargeCensus
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge

/-!
# The derivation law conditioned on the production taken at the root

Conditioning the law of derivations from a rule on the event that the root applies a fixed
production leaves the sub-derivations hanging below it, one per reference, independent and
each distributed as the law from the rule it refers to. This file measures the joint law of the
offspring, the joint law of those sub-derivations: its entropy is the total of the entropies of the
laws from the referenced rules, counted once per occurrence. So the diversity of the conditioned law
is the product of the diversities of the laws from the referenced rules, once per occurrence, at a
production with any number of references; at one with none it is one.

## Main results

* `RootConditioning.tsum_ofReal_negMulLog_prod` — at strictly positive proper subcritical rows, the
  entropy of the joint law of the offspring (one independent sub-derivation per reference) is
  the total of the entropies of the laws from the referenced rules, one term per occurrence.
* `RootConditioning.exp_tsum_negMulLog_cond_eq_prod` — at strictly positive proper subcritical rows,
  at every production, the diversity of the conditioned law is the product over the rules of their
  diversities, each to the power of its number of occurrences;
  `RootConditioning.exp_tsum_negMulLog_cond_priced` reads it at a priced grammar.
* `RootConditioning.exp_tsum_negMulLog_cond_eq_mul` — its case of one occurrence of each of two
  rules: the product of their two diversities.

## Modeling decisions

* **The conditioned law is a measurement.** It is Mathlib's `ProbabilityTheory.cond` of the built
  derivation measure on the event that the root applies the production; no row is edited to
  produce it, and the grammar is untouched. The assembly of the offspring at a fixed production, and
  the masses that law gives one derivation and that event, are the statements of the
  sibling modules and are used, not re-proved.
* **Positivity of the rows is a hypothesis.** The logarithm of a product splits only where every
  factor is positive; at a skeleton a priced grammar supplies that positivity, and at
  the law level it is carried as a hypothesis.
* **The extended reals carry the interchange.** The sum over the possible offspring of a
  per-occurrence quantity is done in `ℝ≥0∞`, where the lemmas on the offspring hold with no
  summability side condition, and is moved to the reals at the end through finiteness of the
  entropy.

## Scope

Only the root is conditioned, and only on a single production: nothing here conditions on a
deeper event, on a set of productions, or on a statistic of the derivation. The rows are strictly
positive; rows with zero entries are not treated.

## Tags

conditioned law, root production, offspring, entropy, diversity, skeleton
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory ProbabilityTheory

namespace PricedGrammars

namespace RootConditioning

open Skeleton DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The entropy of the conditioned law at a root production -/

section Cond

variable [DecidableEq V] (G) {Q : G.ProdFun}

/-- Finiteness of the extended-real entropy series of the derivation law. Here `Q` is proper and
subcritical. -/
theorem tsum_ofReal_negMulLog_prob_ne_top (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (T : V) :
    (∑' τ : G.Derivation T, ENNReal.ofReal (Real.negMulLog (τ.prob Q))) ≠ ⊤ := by
  rw [← EntropyLedger.treeEntropy_eq_tsum_ofReal G hQ T]
  exact EntropyLedger.treeEntropy_ne_top G hQ hsub T

omit [DecidableEq V] in
/-- The extended-real entropy series of the derivation law reads the built entropy. Here `Q` is
proper. -/
theorem toReal_tsum_ofReal_negMulLog_prob (hQ : G.IsProperLaw Q) (T : V) :
    (∑' τ : G.Derivation T, ENNReal.ofReal (Real.negMulLog (τ.prob Q))).toReal =
      G.derivationEntropy Q T := by
  rw [← EntropyLedger.treeEntropy_eq_tsum_ofReal G hQ T]
  exact (EntropyLedger.derivationEntropy_eq_toReal_treeEntropy G hQ T).symm

/-- One distinguished reference of a production contributes the entropy of the law from the rule it
refers to. Here `Q` is proper and subcritical. -/
theorem tsum_offspring_single (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {R : V}
    (p : G.Production R) (z : Σ U : V, Fin (G.mult R p U)) :
    (∑' c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1),
        (∏ y, derivMass (G.rowsLaw Q hQ) (c y)) *
          ENNReal.ofReal (-Real.log ((c z).prob Q))) =
      ∑' τ : G.Derivation z.1, ENNReal.ofReal (Real.negMulLog (τ.prob Q)) := by
  have hL : IsSubcritical (G.rowsLaw Q hQ) :=
    DerivationLaw.isSubcritical_ofAssignment hQ.1 hQ.2 hsub
  rw [DerivationLaw.tsum_weight_single (G.rowsLaw Q hQ) hL p
    (fun _ w => ENNReal.ofReal (-Real.log (w.prob Q))) z]
  refine tsum_congr fun w => ?_
  rw [Skeleton.weight_rowsLaw Q hQ, ← ENNReal.ofReal_mul (EntropyLedger.prob_nonneg hQ w)]
  congr 1
  rw [Real.negMulLog]
  ring

/-- **The entropy of the joint law of the offspring is the total of the entropies of the laws from
the referenced rules**, one term per reference occurrence. Here `Q` is proper, strictly positive and
subcritical. -/
theorem tsum_ofReal_negMulLog_prod (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (hpos : ∀ (S : V) (q : G.Production S), 0 < Q S q) {R : V} (p : G.Production R) :
    (∑' c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1),
        ENNReal.ofReal (Real.negMulLog (∏ z, (c z).prob Q))) =
      ∑ z : Σ U : V, Fin (G.mult R p U),
        ∑' τ : G.Derivation z.1, ENNReal.ofReal (Real.negMulLog (τ.prob Q)) := by
  have hexp : ∀ c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1),
      ENNReal.ofReal (Real.negMulLog (∏ z, (c z).prob Q)) =
        ∑ z : Σ U : V, Fin (G.mult R p U),
          (∏ y, derivMass (G.rowsLaw Q hQ) (c y)) *
            ENNReal.ofReal (-Real.log ((c z).prob Q)) := by
    intro c
    have hlog : Real.log (∏ z : Σ U : V, Fin (G.mult R p U), (c z).prob Q) =
        ∑ z : Σ U : V, Fin (G.mult R p U), Real.log ((c z).prob Q) :=
      Real.log_prod fun z _ => (prob_pos hpos (c z)).ne'
    have hneg : ∀ z : Σ U : V, Fin (G.mult R p U), 0 ≤ -Real.log ((c z).prob Q) := fun z =>
      neg_nonneg.mpr (Real.log_nonpos (EntropyLedger.prob_nonneg hQ (c z))
        (EntropyLedger.prob_le_one hQ (c z)))
    have hterm : Real.negMulLog (∏ z : Σ U : V, Fin (G.mult R p U), (c z).prob Q) =
        ∑ z : Σ U : V, Fin (G.mult R p U),
          (∏ y : Σ U : V, Fin (G.mult R p U), (c y).prob Q) * (-Real.log ((c z).prob Q)) := by
      rw [Real.negMulLog, hlog, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [hterm, ENNReal.ofReal_sum_of_nonneg fun z _ =>
      mul_nonneg (Finset.prod_nonneg fun y _ => EntropyLedger.prob_nonneg hQ (c y)) (hneg z)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun y _ => EntropyLedger.prob_nonneg hQ (c y)),
      ENNReal.ofReal_prod_of_nonneg fun y _ => EntropyLedger.prob_nonneg hQ (c y)]
    exact congrArg (fun t => t * ENNReal.ofReal (-Real.log ((c z).prob Q)))
      (Finset.prod_congr rfl fun y _ => (Skeleton.weight_rowsLaw Q hQ (c y)).symm)
  rw [tsum_congr hexp, Summable.tsum_finsetSum fun z _ => ENNReal.summable]
  exact Finset.sum_congr rfl fun z _ => tsum_offspring_single G hQ hsub p z

/-- A total over the reference occurrences of a production carrying one occurrence of each of two
rules is the sum of the two values. -/
theorem sum_sigma_of_mult_eq {R : V} (p : G.Production R) {A B : V}
    (hmult : ∀ S : V, G.mult R p S = (if S = A then 1 else 0) + (if S = B then 1 else 0))
    (f : V → ℝ≥0∞) : ∑ z : Σ U : V, Fin (G.mult R p U), f z.1 = f A + f B := by
  rw [Fintype.sum_sigma]
  have hconst : ∀ S : V, (∑ _y : Fin (G.mult R p S), f S) = (G.mult R p S) • f S := fun S => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hsplit : ∀ S : V, (G.mult R p S) • f S =
      (if S = A then f S else 0) + (if S = B then f S else 0) := by
    intro S
    rw [hmult S, add_smul]
    by_cases hA : S = A <;> by_cases hB : S = B <;> simp [hA, hB]
  rw [Finset.sum_congr rfl fun S _ => (hconst S).trans (hsplit S), Finset.sum_add_distrib]
  simp

/-- **The entropy of the conditioned law** at a production is the total, over its reference
occurrences, of the extended-real entropy series of the laws from the referenced rules, read in the
reals. Here `Q` is proper, strictly positive and subcritical. -/
theorem tsum_negMulLog_cond_eq_toReal_sum (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (hpos : ∀ (S : V) (q : G.Production S), 0 < Q S q) (R : V) (p : G.Production R) :
    (∑' τ : G.Derivation R, Real.negMulLog
        ((ProbabilityTheory.cond (G.derivationMeasure Q hQ R)
          {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}) {τ}).toReal) =
      (∑ z : Σ U : V, Fin (G.mult R p U),
        ∑' τ : G.Derivation z.1, ENNReal.ofReal (Real.negMulLog (τ.prob Q))).toReal := by
  have hprodnn : ∀ c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1),
      0 ≤ ∏ z, (c z).prob Q := fun c =>
    Finset.prod_nonneg fun z _ => EntropyLedger.prob_nonneg hQ (c z)
  have hprodle : ∀ c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1),
      (∏ z, (c z).prob Q) ≤ 1 := fun c =>
    Finset.prod_le_one (fun z _ => EntropyLedger.prob_nonneg hQ (c z))
      (fun z _ => EntropyLedger.prob_le_one hQ (c z))
  have hsupp : Function.support (fun τ : G.Derivation R => Real.negMulLog
      ((ProbabilityTheory.cond (G.derivationMeasure Q hQ R)
        {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}) {τ}).toReal) ⊆
      Set.range (fun c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1) =>
        (Derivation.node p (fun S i => c ⟨S, i⟩) : G.Derivation R)) := by
    rw [range_node_eq p]
    intro τ hτ
    by_contra hmem
    exact hτ (by simp [cond_apply_of_not_mem G hQ p hmem])
  have hstep1 : (∑' τ : G.Derivation R, Real.negMulLog
      ((ProbabilityTheory.cond (G.derivationMeasure Q hQ R)
        {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}) {τ}).toReal) =
      ∑' c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1),
        Real.negMulLog (∏ z, (c z).prob Q) := by
    rw [← (node_injective p).tsum_eq hsupp]
    exact tsum_congr fun c => by
      rw [cond_apply_node G hQ hsub hpos p c, ENNReal.toReal_ofReal (hprodnn c)]
  rw [hstep1, ← tsum_ofReal_negMulLog_prod G hQ hsub hpos p,
    ENNReal.tsum_toReal_eq fun c => ENNReal.ofReal_ne_top]
  exact tsum_congr fun c =>
    (ENNReal.toReal_ofReal (Real.negMulLog_nonneg (hprodnn c) (hprodle c))).symm

/-- **The diversity of the conditioned law at a production**: conditioned on the root applying a
production, the derivations from a rule have diversity the product over the rules of their
diversities, each to the power of its number of occurrences in the production. Here `Q` is proper,
strictly positive and subcritical. -/
theorem exp_tsum_negMulLog_cond_eq_prod (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (hpos : ∀ (S : V) (q : G.Production S), 0 < Q S q) (R : V) (p : G.Production R) :
    Real.exp (∑' τ : G.Derivation R, Real.negMulLog
        ((ProbabilityTheory.cond (G.derivationMeasure Q hQ R)
          {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}) {τ}).toReal) =
      ∏ S, G.derivationDiversity Q S ^ G.mult R p S := by
  rw [tsum_negMulLog_cond_eq_toReal_sum G hQ hsub hpos R p,
    ENNReal.toReal_sum fun z _ => tsum_ofReal_negMulLog_prob_ne_top G hQ hsub z.1,
    Fintype.sum_sigma, Real.exp_sum]
  refine Finset.prod_congr rfl fun S _ => ?_
  simp only [toReal_tsum_ofReal_negMulLog_prob G hQ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.exp_nat_mul,
    G.derivationDiversity_eq Q S]

/-- **The diversity of the conditioned law at a two-reference production.** Conditioned on the root
applying a production with one occurrence of each of two rules, the derivations from a rule have
diversity the product of the diversities of the two. Here `Q` is proper, strictly positive and
subcritical. -/
theorem exp_tsum_negMulLog_cond_eq_mul (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (hpos : ∀ (S : V) (q : G.Production S), 0 < Q S q) (R : V) (p : G.Production R) (A B : V)
    (hmult : ∀ S : V, G.mult R p S = (if S = A then 1 else 0) + (if S = B then 1 else 0)) :
    Real.exp (∑' τ : G.Derivation R, Real.negMulLog
        ((ProbabilityTheory.cond (G.derivationMeasure Q hQ R)
          {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}) {τ}).toReal) =
      G.derivationDiversity Q A * G.derivationDiversity Q B := by
  rw [tsum_negMulLog_cond_eq_toReal_sum G hQ hsub hpos R p,
    sum_sigma_of_mult_eq G p hmult
      (fun S => ∑' τ : G.Derivation S, ENNReal.ofReal (Real.negMulLog (τ.prob Q))),
    ENNReal.toReal_add (tsum_ofReal_negMulLog_prob_ne_top G hQ hsub A)
      (tsum_ofReal_negMulLog_prob_ne_top G hQ hsub B),
    toReal_tsum_ofReal_negMulLog_prob G hQ A, toReal_tsum_ofReal_negMulLog_prob G hQ B,
    Real.exp_add, G.derivationDiversity_eq Q A, G.derivationDiversity_eq Q B]

end Cond

/-! ### The reading at a priced grammar -/

section Priced

variable [DecidableEq V] (G) (P : G.PricedGrammar)

/-- **The diversity of the conditioned law at a production, in pricing coordinates**: the product
over the rules of their diversities, each to the power of its number of occurrences. -/
theorem exp_tsum_negMulLog_cond_priced (R : V) (p : G.Production R) :
    Real.exp (∑' τ : G.Derivation R, Real.negMulLog
        ((ProbabilityTheory.cond (P.derivationMeasure R)
          {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}) {τ}).toReal) =
      ∏ S, P.derivationDiversity S ^ G.mult R p S :=
  exp_tsum_negMulLog_cond_eq_prod G P.output_isProperLaw
    (P.isSubcriticalLaw_output) (P.output_pos) R p

end Priced

end RootConditioning

end PricedGrammars
