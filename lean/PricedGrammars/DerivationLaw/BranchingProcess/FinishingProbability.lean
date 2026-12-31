/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ConditionedKeptLaw
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.DerivationLaw.BranchingProcess.DualWeights
import PricedGrammars.DerivationLaw.BranchingProcess.OffspringProduct
import PricedGrammars.DerivationLaw.BranchingProcess.SurvivalCertificate

/-!
# The finishing probabilities of a law

For rows `Q` on a skeleton, the finishing probability `q_R` of a rule `R` is
`Skeleton.extinctionVector`: the supremum of the iterates `f_Q^[k](0)` of the generating map
`f_Q(x)_R = Σ_p Q(p|R)·Π_S x_S^{c_p(S)}`, `c_p(S)` the number of references of `p` to `S`. This file
identifies it, for a proper law on a skeleton, with the total probability of the finite derivations,
shows that it solves the finishing equations, and computes the likelihood of a derivation under the
extinction-dual rows `Q̂(p|R) = Q(p|R)·Π_S q_S^{c_p(S)}/q_R`. That `q` is the least nonnegative
supersolution of the finishing equations is `Skeleton.extinctionVector_le_of_generatingMap_le`, in
`ExpectedChargeCertificates`.

## Main results

* `Skeleton.generatingMap_iterate_eq_heightMass` — on a skeleton the iterates are
  the height-bounded finishing masses.
* `Skeleton.extinctionVector_eq_toReal_mass` — on a skeleton, for a proper law,
  `q_R` is the extinction mass of the law of the rows.
* `Skeleton.extinctionVector_mem_Icc`, `Skeleton.extinctionVector_eq_sum`,
  `Skeleton.tsum_ofReal_prob_eq_ofReal_extinctionVector` — under the same hypotheses
  `q ∈ [0, 1]`, `q` solves the finishing equations, and the finite derivations from `R` carry
  total probability `q_R`.
* `Skeleton.summable_prob`, `Skeleton.tsum_prob` — the same total probability as a sum of reals.
* `Skeleton.prob_extinctionDualRows` — under the same hypotheses, every finite derivation
  `τ` from `s` has `Q̂(τ) = Q(τ)/q_s` (both sides zero when `q_s = 0`).
* `Skeleton.tsum_ofReal_prob_div_extinctionVector`,
  `Skeleton.eq_ofReal_prob_div_extinctionVector_of_odds` — at `q_s > 0` the masses `Q(τ)/q_s`
  on the derivations from `s` sum to one, and a mass function of total mass one agreeing with `Q` on
  every odds (`μ(τ)·Q(τ′) = μ(τ′)·Q(τ)`) is `Q/q_s`.

## Modeling decisions

* **`q` is the Kleene supremum.** No new object is introduced: the theorems are read on
  `extinctionVector`, whose junk value (unbounded iterates) never occurs for a proper law.
* **Derivations are finite.** "Finishing" is read on `Derivation`, the finite derivations, with
  likelihood `Derivation.prob`; sums are taken in `[0, ∞]`, except in
  `Skeleton.summable_prob` and `Skeleton.tsum_prob`, which take real sums.
* **The rows are an input.** `Q` and `Q̂` are production functions the statements read; nothing
  here computes a law from a charge and a share vector, and nothing edits one.

## Scope

The identification with the extinction mass, the finishing equations and the likelihood formula
assume a proper law.

## Tags

finishing probability, extinction, generating map, least fixed point, Kleene iteration
-/

@[expose] public section

open scoped BigOperators
open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- On a skeleton the Kleene iterates of the generating map are the height-bounded
finishing masses. -/
theorem generatingMap_iterate_eq_heightMass (Q : G.ProdFun) :
    ∀ n : ℕ, (G.generatingMap Q)^[n] 0 = G.heightMass Q n
  | 0 => by
      funext R
      rw [generatingMap_iterate_zero, heightMass_zero]
  | n + 1 => by
      funext R
      rw [Function.iterate_succ_apply', generatingMap_iterate_eq_heightMass Q n,
        generatingMap_apply _ _ _, heightMass_succ _ _]

/-- **The finishing probabilities are the extinction masses**: on a skeleton, for a
proper law `Q`, `q_R` is the total mass of the finite derivations from `R` under `Q`. -/
theorem extinctionVector_eq_toReal_mass {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (R : V) : G.extinctionVector Q R = (mass (G.rowsLaw Q hQ) R).toReal := by
  have hle : ∀ k : ℕ, (G.generatingMap Q)^[k] 0 R ≤ (mass (G.rowsLaw Q hQ) R).toReal := by
    intro k
    rw [rowsLaw_eq_ofAssignment]
    exact (CertifiedDecisions.generatingMap_iterate_le_mass hQ k R).2
  have hbdd : BddAbove (Set.range fun k : ℕ => (G.generatingMap Q)^[k] 0 R) :=
    ⟨_, Set.forall_mem_range.2 hle⟩
  refine le_antisymm (ciSup_le hle) ?_
  have hq0 : 0 ≤ G.extinctionVector Q R :=
    le_trans (CertifiedDecisions.generatingMap_iterate_le_mass hQ 0 R).1
      (le_ciSup hbdd 0)
  have hm : mass (G.rowsLaw Q hQ) R ≤ ENNReal.ofReal (G.extinctionVector Q R) := by
    refine mass_le_of_massAt_le _ fun n => ?_
    rw [← truncMass_eq_massAt, ← ofReal_heightMass hQ, ← generatingMap_iterate_eq_heightMass]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd n)
  exact ENNReal.toReal_le_of_le_ofReal hq0 hm

/-- The finishing probabilities of a proper law on a skeleton lie in `[0, 1]`. -/
theorem extinctionVector_mem_Icc {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (R : V) : 0 ≤ G.extinctionVector Q R ∧ G.extinctionVector Q R ≤ 1 := by
  rw [extinctionVector_eq_toReal_mass hQ]
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact mass_le_one _ R)⟩

/-- **The finishing probabilities solve the finishing equations** `q_R = Σ_p Q(p|R)·Π_S
q_S^{c_p(S)}` on a skeleton. Here `Q` is proper. -/
theorem extinctionVector_eq_sum {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (R : V) :
    G.extinctionVector Q R =
      ∑ p : G.Production R, Q R p * ∏ S, G.extinctionVector Q S ^ G.mult R p S := by
  have h := DualWeights.massReal_fix (G.rowsLaw Q hQ) (R := R)
  simp only [DualWeights.massReal, rowsLaw_eq_ofAssignment, prodProb_ofAssignment] at h
  simp only [extinctionVector_eq_toReal_mass hQ]
  exact h

/-- **The finite derivations from `R` carry total probability `q_R`** under a proper law on a
skeleton. -/
theorem tsum_ofReal_prob_eq_ofReal_extinctionVector {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (R : V) :
    ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob Q) =
      ENNReal.ofReal (G.extinctionVector Q R) := by
  rw [extinctionVector_eq_toReal_mass hQ, ENNReal.ofReal_toReal (ne_top_of_le_ne_top
    ENNReal.one_ne_top (mass_le_one _ R))]
  simp only [mass, weight_rowsLaw]

/-- Under a proper law the probabilities of the derivations from a rule are summable. -/
theorem summable_prob {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (R : V) :
    Summable fun τ : G.Derivation R => τ.prob Q :=
  (ENNReal.summable_toReal (f := fun τ : G.Derivation R => ENNReal.ofReal (τ.prob Q)) (by
    rw [tsum_ofReal_prob_eq_ofReal_extinctionVector hQ R]; exact ENNReal.ofReal_ne_top)).congr
    fun τ => ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 τ)

/-- Under a proper law the probabilities of the derivations from a rule sum to its finishing
probability. -/
theorem tsum_prob {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (R : V) :
    ∑' τ : G.Derivation R, τ.prob Q = G.extinctionVector Q R := by
  have h := congrArg ENNReal.toReal (tsum_ofReal_prob_eq_ofReal_extinctionVector hQ R)
  rw [ENNReal.toReal_ofReal (extinctionVector_mem_Icc hQ R).1,
    ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top] at h
  rw [← h]
  exact tsum_congr fun τ => (ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 τ)).symm

open scoped ENNReal in
/-- **A law agreeing with `Q` on every odds is `Q` normalised by the finishing probability.** Here
`Q` is proper, the law is a mass function of total mass one on the derivations from `s`, and the
finishing probability of `s` is positive. -/
theorem eq_ofReal_prob_div_extinctionVector_of_odds {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hq0 : 0 < G.extinctionVector Q s)
    (μ : G.Derivation s → ℝ≥0∞) (hμ : ∑' τ, μ τ = 1)
    (hodds : ∀ τ τ' : G.Derivation s,
      μ τ * ENNReal.ofReal (τ'.prob Q) = μ τ' * ENNReal.ofReal (τ.prob Q)) :
    ∀ τ : G.Derivation s, μ τ = ENNReal.ofReal (τ.prob Q / G.extinctionVector Q s) := by
  intro τ
  have hsum := tsum_ofReal_prob_eq_ofReal_extinctionVector hQ s
  have hkey : μ τ * ENNReal.ofReal (G.extinctionVector Q s) = ENNReal.ofReal (τ.prob Q) := by
    rw [← hsum, ← ENNReal.tsum_mul_left, tsum_congr fun τ' => hodds τ τ', ENNReal.tsum_mul_right,
      hμ, one_mul]
  rw [ENNReal.ofReal_div_of_pos hq0, ENNReal.eq_div_iff (ENNReal.ofReal_pos.2 hq0).ne'
    ENNReal.ofReal_ne_top, mul_comm]
  exact hkey

/-- The conditioned law gives total mass one from a rule that finishes with positive probability.
Here `Q` is proper. -/
theorem tsum_ofReal_prob_div_extinctionVector {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hq0 : 0 < G.extinctionVector Q s) :
    ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q / G.extinctionVector Q s) = 1 := by
  simp_rw [ENNReal.ofReal_div_of_pos hq0, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, tsum_ofReal_prob_eq_ofReal_extinctionVector hQ s,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top]

/-- The likelihood of one finite derivation is at most the finishing probability of its root. Here
`Q` is proper. -/
theorem prob_le_extinctionVector {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {R : V} (τ : G.Derivation R) : τ.prob Q ≤ G.extinctionVector Q R := by
  have h := ENNReal.le_tsum (f := fun τ : G.Derivation R => ENNReal.ofReal (τ.prob Q)) τ
  rw [tsum_ofReal_prob_eq_ofReal_extinctionVector hQ] at h
  exact (ENNReal.ofReal_le_ofReal_iff (extinctionVector_mem_Icc hQ R).1).1 h

/-- **The extinction-dual rows telescope**: on a skeleton, a finite derivation from `R` has
likelihood under the extinction-dual rows times `q_R` equal to its likelihood under `Q`. Here `Q` is
proper. -/
theorem prob_extinctionDualRows_mul {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    ∀ {R : V} (τ : G.Derivation R),
      τ.prob (G.extinctionDualRows Q) * G.extinctionVector Q R = τ.prob Q
  | R, .node p ch => by
      by_cases hq : G.extinctionVector Q R = 0
      · rw [hq, mul_zero]
        exact (le_antisymm (hq ▸ prob_le_extinctionVector hQ (.node p ch))
          (Derivation.prob_nonneg hQ.1 _)).symm
      · have hchild : ∀ c : Σ S : V, Fin (G.mult R p S),
            (ch c.1 c.2).prob (G.extinctionDualRows Q) * G.extinctionVector Q c.1
              = (ch c.1 c.2).prob Q :=
          fun c => prob_extinctionDualRows_mul hQ (ch c.1 c.2)
        rw [Derivation.prob_node, Derivation.prob_node, ← Finset.prod_congr rfl
          fun c _ => hchild c, Finset.prod_mul_distrib, ← OffspringProduct.prod_pow_mult,
          extinctionDualRows_apply]
        field_simp

/-- **The extinction-dual rows give a finite derivation its likelihood given finishing**: on a
skeleton, `Q̂(τ) = Q(τ)/q_s` for every finite derivation `τ` from `s` (both sides are `0` when `q_s
= 0`). Here `Q` is proper. -/
theorem prob_extinctionDualRows {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s : V}
    (τ : G.Derivation s) :
    τ.prob (G.extinctionDualRows Q) = τ.prob Q / G.extinctionVector Q s := by
  by_cases hq : G.extinctionVector Q s = 0
  · rw [hq, div_zero]
    cases τ with
    | node p ch =>
      rw [Derivation.prob_node, extinctionDualRows_apply, hq, div_zero, zero_mul]
  · rw [eq_div_iff hq]
    exact prob_extinctionDualRows_mul hQ τ

end Skeleton

end PricedGrammars
