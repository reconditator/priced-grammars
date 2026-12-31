/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PricedGrammars.Skeleton.Derivations
import Mathlib.Algebra.Ring.IsFormallyReal

/-!
# The residual ledger: derivation counts and likelihoods

The finite bookkeeping every divergence computation over complete derivations consumes: the
`ℕ`-valued production and visit counts of a complete derivation, and the probability of a
derivation evaluated under a row table (read as the output of a pricing, never edited here). The
finite entropy toolkit it is read with — `InformationTheory.entropy`,
`InformationTheory.crossEntropy`
and Gibbs' inequality `InformationTheory.entropy_le_crossEntropy` — is declared in
`PricedGrammars.Classical.InformationTheory.RelativeEntropy`.

## Main definitions

* `prodCount`, `visitCount` — the `ℕ`-valued pathwise statistics of a complete
  derivation.
* `treeProb` — the probability of a derivation under a row table.

## Main results

* `treeProb_eq_prod_pow` — the likelihood factorization `Π_p P(p)^{cnt(p)}`.
* `log_treeProb` — its logarithm, the identity every entropy computation
  consumes.

That the `ℕ`-valued counts are the `ℝ≥0∞`-valued `derivProductionCount` and `derivVisits`
(`ResidualLedger.prodCount_cast`, `ResidualLedger.visitCount_cast`) is proved in
`PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw`.

## Modeling decisions

* Every statement is about one complete derivation: its counts and its probability under a row
  table.
* The support side conditions are load-bearing and are stated, never assumed away: a likelihood
  factorization with a zero factor is not the sum of the logarithms.
* `treeProb` reads a row table as given; nothing in this file constructs, reweights or refits a
  row table.

## Scope

Everything here concerns a single derivation: no sum over derivations and no entropy of a law is
stated. No expected count or visit table of a tree law is defined here.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006

## Tags

likelihood, derivation counts, skeleton
-/

@[expose] public section

open scoped BigOperators Topology ENNReal

namespace PricedGrammars

namespace ResidualLedger

open PricedGrammars PricedGrammars.Skeleton

variable {V : Type*} [Fintype V]

/-! ### Derivations, counted -/

open scoped Classical in
/-- The number of times a complete derivation uses a named production. -/
noncomputable def prodCount (G : Skeleton V) {T : V} (q : G.Production T) :
    ∀ {R : V}, G.Derivation R → ℕ
  | R, .node p ch =>
      (if (⟨R, p⟩ : Σ U : V, G.Production U) = ⟨T, q⟩ then 1 else 0)
        + ∑ c : Σ U : V, Fin (G.mult R p U), prodCount G q (ch c.1 c.2)

open scoped Classical in
/-- The number of nodes of a complete derivation carrying a named rule. -/
noncomputable def visitCount (G : Skeleton V) (S : V) :
    ∀ {R : V}, G.Derivation R → ℕ
  | R, .node p ch =>
      (if S = R then 1 else 0)
        + ∑ c : Σ U : V, Fin (G.mult R p U), visitCount G S (ch c.1 c.2)

/-! ### The likelihood of a derivation -/

/-- The probability of a complete derivation under an assignment. -/
noncomputable def treeProb (G : Skeleton V) (P : ∀ R : V, G.Production R → ℝ) :
    ∀ {R : V}, G.Derivation R → ℝ
  | R, .node p ch =>
      P R p * ∏ c : Σ U : V, Fin (G.mult R p U), treeProb G P (ch c.1 c.2)

/-- The probability of a derivation is nonnegative under a nonnegative
assignment. -/
theorem treeProb_nonneg (G : Skeleton V) {P : ∀ R : V, G.Production R → ℝ}
    (hP : ∀ (R : V) (p : G.Production R), 0 ≤ P R p) {R : V} (t : G.Derivation R) :
    0 ≤ treeProb G P t := by
  induction t with
  | @node R' p ch ih =>
      rw [treeProb]
      exact mul_nonneg (hP R' p) (Finset.prod_nonneg fun c _ => ih c.1 c.2)

/-- **The likelihood factorization.** -/
theorem treeProb_eq_prod_pow (G : Skeleton V) (P : ∀ R : V, G.Production R → ℝ)
    {R : V} (t : G.Derivation R) :
    treeProb G P t = ∏ e : Σ T : V, G.Production T, P e.1 e.2 ^ prodCount G e.2 t := by
  classical
  induction t with
  | @node R' p ch ih =>
      rw [treeProb]
      have hsplit : ∀ e : Σ T : V, G.Production T,
          P e.1 e.2 ^ prodCount G e.2 (.node p ch)
            = P e.1 e.2 ^ (if (⟨R', p⟩ : Σ U : V, G.Production U) = ⟨e.1, e.2⟩ then 1 else 0)
              * ∏ c : Σ U : V, Fin (G.mult R' p U), P e.1 e.2 ^ prodCount G e.2 (ch c.1 c.2) := by
        intro e
        rw [prodCount, pow_add, Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_congr rfl fun e (_ : e ∈ Finset.univ) => hsplit e,
        Finset.prod_mul_distrib]
      congr 1
      · rw [Finset.prod_eq_single (⟨R', p⟩ : Σ T : V, G.Production T)]
        · rw [if_pos rfl, pow_one]
        · intro e _ he
          rw [if_neg fun hcon => he hcon.symm, pow_zero]
        · intro hcon
          exact absurd (Finset.mem_univ (⟨R', p⟩ : Σ T : V, G.Production T)) hcon
      · rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun c _ => (ih c.1 c.2)

/-- **The log-likelihood.** With the assignment nonzero on every production the
derivation uses, the logarithm of the likelihood is the count-weighted sum of
the logarithms of the row entries. -/
theorem log_treeProb (G : Skeleton V) (P : ∀ R : V, G.Production R → ℝ)
    {R : V} (t : G.Derivation R)
    (hP : ∀ (T : V) (q : G.Production T), prodCount G q t ≠ 0 → P T q ≠ 0) :
    Real.log (treeProb G P t)
      = ∑ e : Σ T : V, G.Production T, (prodCount G e.2 t : ℝ) * Real.log (P e.1 e.2) := by
  classical
  rw [treeProb_eq_prod_pow, Real.log_prod (fun e _ => ?_)]
  · exact Finset.sum_congr rfl fun e _ => Real.log_pow _ _
  · by_cases hc : prodCount G e.2 t = 0
    · rw [hc, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (hP e.1 e.2 hc)

end ResidualLedger

end PricedGrammars
