/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.VaryingEnvironmentSurvival
public import PricedGrammars.Countable.ChainFinishing
public import PricedGrammars.Countable.LawClasses

/-!
# Chain grammars: the probability of a node at depth `n`, up to constants

On a chain grammar (`CountableSkeleton.chain`) a law is a Galton–Watson process in a varying
environment (`CountableSkeleton.chainRefCountLaw`). The probability that a derivation from `R_m`
has a node at depth `n` is `1 − Q_{R_m}(height ≤ n)`; with at most `bd` references per production it
is comparable, with constants depending on `bd` only, to the inverse of
`B_n = 1/(mn_m⋯mn_{m+n−1}) + Σ_{k<n} kv_{m+k}/(mn_m⋯mn_{m+k−1})`, where `mn` are the chain means
and `kv_j = f_j''(1)/mn_j²` the second factorial moment of the number of references at `R_j` over
the squared chain mean (Kersting's two-sided bound, `VaryingGaltonWatson.survivalProb_bounds`).

## Main results

* `CountableSkeleton.chain_one_sub_heightMass_bounds` — for a law with at most `bd` references per
  production: `B_n⁻¹/max(1, bd/2) ≤ 1 − Q_{R_m}(height ≤ n) ≤ 2·max(1, bd)·B_n⁻¹`; no finishing
  hypothesis, no stop floor.
* `CountableSkeleton.chain_le_inv_one_sub_heightMass`,
  `CountableSkeleton.chain_inv_one_sub_heightMass_le` — the exact inverse forms
  `1/μ + K/(2 bd) ≤ (1 − Q(height ≤ n))⁻¹ ≤ 1/μ + (bd/2)·K`, `μ = mn_m⋯mn_{m+n−1}` and `K` the sum
  over `k < n` in `B_n`.
* `CountableSkeleton.one_sub_heightMass_chain_eq` — the bridge: `1 − Q_{R_m}(height ≤ n)` is the
  survival probability of the environment of numbers of references;
  `CountableSkeleton.secondFactorialMoment_chainRefCountLaw` — its second factorial moment is
  `Σ_p Q(p|R_n)·k(k−1)`.

## Modeling decisions

* **A node at depth `n`** exists exactly when the height exceeds `n`, so its probability is
  `1 − heightMass Q n R_m`, read through the tree system
  (`CountableSkeleton.heightMass_eq_iterate`).
* Kersting's sum is the classical `VaryingGaltonWatson.kerstingSum` of the environment of numbers of
  references; the mean products are written with the chain means.

## Scope

* The exact asymptotic `~ 2/Σ kv_k/mn_{<k−1}` in Kersting's critical case and the exponential limit
  of the conditioned generation size are not proved here.
* Only chains in the sense of `CountableSkeleton.chain` are covered.

## Tags

countable skeleton, chain grammar, varying environment, survival probability, Kersting
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

universe u

namespace PricedGrammars

namespace CountableSkeleton

variable {P : ℕ → Type u} [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] {k : ∀ n, P n → ℕ}

omit [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] in
/-- The second factorial moment of the environment of numbers of references is `Σ_p
Q(p|R_n)·k(k−1)`. -/
theorem secondFactorialMoment_chainRefCountLaw (Q : ∀ n, P n → ℝ≥0∞) (n : ℕ) :
    VaryingGaltonWatson.secondFactorialMoment (chainRefCountLaw k Q) n =
      ∑' p, Q n p * ((k n p).descFactorial 2 : ℝ≥0∞) := by
  rw [VaryingGaltonWatson.secondFactorialMoment]
  simp_rw [mul_comm ((Nat.descFactorial _ 2 : ℕ) : ℝ≥0∞)]
  exact tsum_chainRefCountLaw_mul Q n fun j => (j.descFactorial 2 : ℝ≥0∞)

/-- **The probability of a node at depth `n`** below `R_m` is the survival probability of the
environment of numbers of references from generation `m` over `n` generations. -/
theorem one_sub_heightMass_chain_eq (Q : ∀ n, P n → ℝ≥0∞) (m n : ℕ) :
    1 - (chain P k).heightMass Q n m =
      VaryingGaltonWatson.survivalProb (chainRefCountLaw k Q) m n := by
  rw [heightMass_eq_iterate, chain_generatingMap_eq]
  rfl

/-- **Kersting's lower bound on a chain, exact form**: for a law with at most `bd` references per
production, `1/μ + K/(2 bd) ≤ (1 − Q_{R_m}(height ≤ n))⁻¹`, where `μ = mn_m⋯mn_{m+n−1}` is the
product of the chain means and `K` is Kersting's sum of the environment of numbers of references. -/
theorem chain_le_inv_one_sub_heightMass {bd : ℕ} (Q : (chain P k).ProperLaw)
    (hbd : (chain P k).RefsBoundedBy bd) (m n : ℕ) :
    (∏ i ∈ range n, chainMean k Q.rows (m + i))⁻¹ +
        VaryingGaltonWatson.kerstingSum (chainRefCountLaw k Q.rows) m n / (2 * bd) ≤
      (1 - (chain P k).heightMass Q.rows n m)⁻¹ := by
  rw [one_sub_heightMass_chain_eq]
  simpa only [mean_chainRefCountLaw] using
    VaryingGaltonWatson.inv_prod_mean_add_div_le_inv_survivalProb (tsum_chainRefCountLaw Q)
      (chainRefCountLaw_eq_zero hbd Q.rows) m n

/-- **Kersting's upper bound on a chain, exact form**: for a law with at most `bd` references per
production, `(1 − Q_{R_m}(height ≤ n))⁻¹ ≤ 1/μ + (bd/2)·K`, where `μ = mn_m⋯mn_{m+n−1}` is the
product of the chain means and `K` is Kersting's sum of the environment of numbers of references. -/
theorem chain_inv_one_sub_heightMass_le {bd : ℕ} (Q : (chain P k).ProperLaw)
    (hbd : (chain P k).RefsBoundedBy bd) (m n : ℕ) :
    (1 - (chain P k).heightMass Q.rows n m)⁻¹ ≤
      (∏ i ∈ range n, chainMean k Q.rows (m + i))⁻¹ +
        bd / 2 * VaryingGaltonWatson.kerstingSum (chainRefCountLaw k Q.rows) m n := by
  rw [one_sub_heightMass_chain_eq]
  simpa only [mean_chainRefCountLaw] using
    VaryingGaltonWatson.inv_survivalProb_le_inv_prod_mean_add (tsum_chainRefCountLaw Q)
      (chainRefCountLaw_eq_zero hbd Q.rows) m n

/-- **Kersting's two-sided bound on a chain**: for a law with at most `bd` references per
production, the probability that a derivation from `R_m` has a node at depth `n` lies between
`B⁻¹/max(1, bd/2)` and `2·max(1, bd)·B⁻¹`, where `B = 1/(mn_m⋯mn_{m+n−1}) + K` and `K` is Kersting's
sum of the environment of numbers of references. -/
theorem chain_one_sub_heightMass_bounds {bd : ℕ} (Q : (chain P k).ProperLaw)
    (hbd : (chain P k).RefsBoundedBy bd) (m n : ℕ) :
    (max 1 ((bd : ℝ≥0∞) / 2))⁻¹ * ((∏ i ∈ range n, chainMean k Q.rows (m + i))⁻¹ +
        VaryingGaltonWatson.kerstingSum (chainRefCountLaw k Q.rows) m n)⁻¹ ≤
          1 - (chain P k).heightMass Q.rows n m ∧
      1 - (chain P k).heightMass Q.rows n m ≤
        2 * max 1 (bd : ℝ≥0∞) * ((∏ i ∈ range n, chainMean k Q.rows (m + i))⁻¹ +
          VaryingGaltonWatson.kerstingSum (chainRefCountLaw k Q.rows) m n)⁻¹ := by
  rw [one_sub_heightMass_chain_eq]
  simpa only [mean_chainRefCountLaw] using
    VaryingGaltonWatson.survivalProb_bounds (tsum_chainRefCountLaw Q)
      (chainRefCountLaw_eq_zero hbd Q.rows) m n

end CountableSkeleton

end PricedGrammars
