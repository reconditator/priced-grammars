/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# The output of a priced grammar among external laws, and the solved charge as a centroid

Fix a priced grammar `P` at a charge `γ` positive on every production and a share vector `m`, on a
skeleton. Read an external law `Q` by the chart: its expected charge `Γ̄^γ_Q` and its production
charges at `Γ̄^γ_Q`, `Γ̄^γ_Q(p) = γ(p) + Σ_S c_p(S)·Γ̄^γ_Q(S)`, where `c_p(S)` counts the references
of `p` to `S`. Below, `n_R` is the number of productions of `R`. The contribution of a production is
`Q(p|R)·Γ̄^γ_Q(p)`. This file proves that the output of `P` is the unique proper, subcritical law
whose contributions stand in the ratios `m_p : m_q` within every rule (at the equal shares: the
unique one whose contributions are equal within every rule), and that the solved charge `Γ̄(R)` is
the unique minimiser over `y > 0` of the share-weighted Itakura–Saito objective
`y ↦ Σ_p m_p·IS(y, Γ̄(p))`.

## Main results

* `PricedOutputCharacterization.expectedCharge_output`,
  `PricedOutputCharacterization.prodChargeAtExpected_output` — the output read as a law gives the
  solved charge and the solved charges through the productions back.
* `PricedOutputCharacterization.n_mul_output_mul_prodChargeAtExpected` — the share identity
  `n_R·P(p|R)·Γ̄^γ_P(p) = m_p·Γ̄(R)` at the output.
* `PricedOutputCharacterization.n_mul_mul_prodChargeAtExpected_of_ratio` — at a subcritical law,
  the cross-multiplied ratio condition gives the share identity
  `n_R·Q(p|R)·Γ̄^γ_Q(p) = m_p·Γ̄^γ_Q(R)`.
* `PricedOutputCharacterization.eq_output_of_share_identity` — a proper subcritical law with the
  share identity is the output.
* `PricedOutputCharacterization.ratio_iff_eq_output` — proper, subcritical, contributions in the
  ratios of the shares, iff the output.
* `PricedOutputCharacterization.equalContribution_iff_eq_output` — the same at the equal shares.
* `PricedOutputCharacterization.shareISObjective_eq_add` — the offset identity
  `Σ_p m_p·IS(y, Γ̄(p)) = Σ_p m_p·IS(Γ̄(R), Γ̄(p)) + n_R·IS(y, Γ̄(R))`.
* `PricedOutputCharacterization.shareISObjective_solvedCharge_lt` — `Γ̄(R) > 0` and every other
  `y > 0` has a strictly larger objective.

## Modeling decisions

* **Ratios are cross-multiplied.** The condition "contributions in the ratios `m_p : m_q`" is
  `Q(p|R)·Γ̄^γ_Q(p)·m_q = Q(q|R)·Γ̄^γ_Q(q)·m_p` for all productions `p, q` of a rule; no division
  by a share or a contribution is formed.
* **No positivity of the external law.** The law `Q` is only proper and subcritical; strict
  positivity of its entries is a consequence (it equals the output), never a premise.
* **Uniqueness goes through the fixed point.** The share identity makes `Γ̄^γ_Q` a nonnegative
  fixed point at `(γ, m)` whose pricing output is `Q`; the uniqueness of the nonnegative
  fixed point identifies it with the solved charge of `P`. No productivity is read.
* **The centroid needs no calculus.** Minimality comes from the Bregman offset identity
  and the sign of the divergence.

## Scope

Every statement assumes a priced grammar (a positive charge, a share vector and a nonnegative
fixed point). Nothing here treats laws that are
not proper or not subcritical, or shares vanishing somewhere. The external
law is read by the chart and compared with the output; no law is formed from another law.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace PricedOutputCharacterization

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The output read as a law -/

section ExpectedCharge

variable [DecidableEq V]

/-- **The output read as a law gives the solved charge back**: on a skeleton, the accumulated charge
of the output `P` of a priced grammar, at the charge `γ` of the grammar, is its solved charge,
`Γ̄^γ_P = Γ̄`. -/
theorem expectedCharge_output (P : G.PricedGrammar) (R : V) :
    G.expectedCharge P.charge P.output R = P.solvedCharge R :=
  (IsCoherentPair.expectedCharge_eq G P.charge_pos P.solvedCharge_nonneg
    P.isChargedCoherent_output.isCoherentPair).2 R

/-- **The output read as a law gives the solved charges through the productions back**: on a
skeleton, `Γ̄^γ_P(·) = Γ̄(·)`, the solved charges through the productions of the priced grammar.
Here `P` is the output of the priced grammar and `γ` its charge. -/
theorem prodChargeAtExpected_output (P : G.PricedGrammar) :
    G.prodChargeAtExpected P.charge P.output = P.prodSolvedCharge := by
  have h : G.expectedCharge P.charge P.output = P.solvedCharge :=
      funext (expectedCharge_output P)
  rw [prodChargeAtExpected, h, PricedGrammar.prodSolvedCharge_eq]

/-- **The share identity at the output**: on a skeleton, `n_R·P(p|R)·Γ̄^γ_P(p) = m_p·Γ̄(R)` at every
production. Here `n_R` is the number of productions of `R`, and `P`, `γ` and `m` are the output, the
charge and the shares of a priced grammar. -/
theorem n_mul_output_mul_prodChargeAtExpected (P : G.PricedGrammar) (R : V)
    (p : G.Production R) :
    (G.n R : ℝ) * P.output R p * G.prodChargeAtExpected P.charge P.output R p =
      P.shares R p * P.solvedCharge R := by
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hw := (P.prodCharge_charge_solvedCharge_pos p).ne'
  rw [prodChargeAtExpected_output P]
  change (G.n R : ℝ) * G.chargedPAtShares P.charge P.shares P.solvedCharge p *
      G.prodCharge P.charge P.solvedCharge p = P.shares R p * P.solvedCharge R
  rw [mul_assoc, chargedPAtShares_mul_prodCharge hw]
  field_simp

/-- **Ratios of contributions give the share identity**: on a skeleton, if a subcritical law `Q` has
`Q(p|R)·Γ̄^γ_Q(p)·m_q = Q(q|R)·Γ̄^γ_Q(q)·m_p` for all productions of every rule, then
`n_R·Q(p|R)·Γ̄^γ_Q(p) = m_p·Γ̄^γ_Q(R)` at every production. Here `n_R` is the number of productions
of `R`, and `γ` and `m` are the charge and the shares of a priced grammar. -/
theorem n_mul_mul_prodChargeAtExpected_of_ratio (P : G.PricedGrammar)
    {Q : G.ProdFun} (hsub : G.IsSubcriticalLaw Q)
    (hr : ∀ R (p q : G.Production R),
      Q R p * G.prodChargeAtExpected P.charge Q R p * P.shares R q =
        Q R q * G.prodChargeAtExpected P.charge Q R q * P.shares R p)
    (R : V) (p : G.Production R) :
    (G.n R : ℝ) * Q R p * G.prodChargeAtExpected P.charge Q R p =
      P.shares R p * G.expectedCharge P.charge Q R := by
  have hsum : ∑ q : G.Production R, Q R p * G.prodChargeAtExpected P.charge Q R p * P.shares R q =
      ∑ q : G.Production R, Q R q * G.prodChargeAtExpected P.charge Q R q * P.shares R p :=
    Finset.sum_congr rfl fun q _ => hr R p q
  rw [← Finset.mul_sum, ← Finset.sum_mul, P.isShareVector.2 R,
    ChargedChartBijection.sum_mul_prodChargeAtExpected hsub P.charge R] at hsum
  linear_combination hsum

/-- **The share identity determines the output**: on a skeleton, a proper subcritical law `Q` with
`n_R·Q(p|R)·Γ̄^γ_Q(p) = m_p·Γ̄^γ_Q(R)` at every production is the output of the priced grammar at
`(γ, m)`. Here `n_R` is the number of productions of `R`. -/
theorem eq_output_of_share_identity (P : G.PricedGrammar) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (hid : ∀ R (p : G.Production R), (G.n R : ℝ) * Q R p * G.prodChargeAtExpected P.charge Q R p =
      P.shares R p * G.expectedCharge P.charge Q R) :
    Q = P.output := by
  obtain ⟨hfix, hout⟩ := ChargedChartBijection.isNonnegFixedPoint_of_mul_prodCharge_eq
    (ChargedChartBijection.expectedCharge_pos P.charge_pos hQ hsub)
    (ChargedChartBijection.prodChargeAtExpected_pos P.charge_pos hQ.1)
    hQ.2 hid
  have hW :=
      ChargedSolveDynamics.isNonnegFixedPoint_unique P.charge_pos P.isShareVector.1 hfix
    P.isFixedPoint
  rw [← hout, hW, PricedGrammar.output_eq]

/-- **The output is the unique law with contributions in the ratios of the shares**: on a
skeleton, a law `Q` is proper, subcritical and has
`Q(p|R)·Γ̄^γ_Q(p)·m_q = Q(q|R)·Γ̄^γ_Q(q)·m_p` for all productions of every rule, iff `Q` is the
output of the priced grammar. -/
theorem ratio_iff_eq_output (P : G.PricedGrammar) (Q : G.ProdFun) :
    (G.IsProperLaw Q ∧ G.IsSubcriticalLaw Q ∧
      ∀ R (p q : G.Production R),
        Q R p * G.prodChargeAtExpected P.charge Q R p * P.shares R q =
          Q R q * G.prodChargeAtExpected P.charge Q R q * P.shares R p) ↔
      Q = P.output := by
  constructor
  · rintro ⟨hQ, hsub, hr⟩
    exact eq_output_of_share_identity P hQ hsub
      (n_mul_mul_prodChargeAtExpected_of_ratio P hsub hr)
  · rintro rfl
    refine ⟨P.output_isProperLaw, P.isSubcriticalLaw_output, fun R p q => ?_⟩
    have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
    have hp := n_mul_output_mul_prodChargeAtExpected P R p
    have hq := n_mul_output_mul_prodChargeAtExpected P R q
    refine mul_left_cancel₀ hn ?_
    linear_combination P.shares R q * hp - P.shares R p * hq

/-- **At the equal shares the output is the unique law with equal contributions**: on a skeleton,
for a priced grammar with charge `γ` at the equal shares, a law `Q` is proper, subcritical and has
`Q(p|R)·Γ̄^γ_Q(p) = Q(q|R)·Γ̄^γ_Q(q)` for all productions of every rule, iff `Q` is the output. -/
theorem equalContribution_iff_eq_output (P : G.PricedGrammar)
    (hP : P.shares = G.equalShares) (Q : G.ProdFun) :
    (G.IsProperLaw Q ∧ G.IsSubcriticalLaw Q ∧
      ∀ R (p q : G.Production R),
        Q R p * G.prodChargeAtExpected P.charge Q R p = Q R q
            * G.prodChargeAtExpected P.charge Q R q) ↔
      Q = P.output := by
  rw [← ratio_iff_eq_output P Q, hP]
  simp only [equalShares, unitCharge, mul_one]

end ExpectedCharge

/-! ### The solved charge as the share-weighted Itakura–Saito centroid -/

/-- **The offset identity at the solved charge**: on a skeleton, for every `y > 0`,
`Σ_p m_p·IS(y, Γ̄(p)) = Σ_p m_p·IS(Γ̄(R), Γ̄(p)) + n_R·IS(y, Γ̄(R))`, with `Γ̄(p)` the solved
charges through the productions of the priced grammar. Here `m` are its shares, `Γ̄(R)` its solved
charge at `R`, `IS` the Itakura–Saito divergence and `n_R` the number of productions of `R`. -/
theorem shareISObjective_eq_add (P : G.PricedGrammar) (R : V) {y : ℝ}
    (hy : 0 < y) :
    G.shareISObjective P.shares P.prodSolvedCharge R y =
      G.shareISObjective P.shares P.prodSolvedCharge R (P.solvedCharge R) +
        (G.n R : ℝ) * InformationTheory.ISdiv y (P.solvedCharge R) := by
  have hWpos := P.solvedCharge_pos R
  have hh := (G.isShareAccounted_prodChargeFun P.charge_pos P.isShareVector
    P.isFixedPoint).harmonic R
  have hS : ∑ p : G.Production R,
      P.shares R p / G.prodChargeFun P.charge P.solvedCharge R p ≠ 0 := fun h => by
    rw [h, div_zero] at hh
    exact hWpos.ne' hh
  have hharm : P.solvedCharge R * ∑ p : G.Production R,
      P.shares R p / P.prodSolvedCharge R p = (G.n R : ℝ) := by
    rw [PricedGrammar.prodSolvedCharge_eq]
    conv_lhs => rw [hh]
    exact div_mul_cancel₀ _ hS
  exact InformationTheory.sum_ISdiv_eq_add (fun p =>
      P.prodCharge_charge_solvedCharge_pos p) (P.isShareVector.2 R)
    hy hWpos hharm

/-- **The solved charge is the unique minimiser of the share-weighted Itakura–Saito objective**: on
a skeleton, at every rule `Γ̄(R) > 0`, and every `y > 0` other than `Γ̄(R)` has
`Σ_p m_p·IS(Γ̄(R), Γ̄(p)) < Σ_p m_p·IS(y, Γ̄(p))`. Here `m` are the shares of a priced grammar, `Γ̄`
its solved charge and `IS` the Itakura–Saito divergence. -/
theorem shareISObjective_solvedCharge_lt (P : G.PricedGrammar) (R : V) :
    0 < P.solvedCharge R ∧ ∀ y : ℝ, 0 < y → y ≠ P.solvedCharge R →
      G.shareISObjective P.shares P.prodSolvedCharge R (P.solvedCharge R) <
        G.shareISObjective P.shares P.prodSolvedCharge R y := by
  have hWpos := P.solvedCharge_pos R
  refine ⟨hWpos, fun y hy hne => ?_⟩
  rw [shareISObjective_eq_add P R hy]
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
  exact lt_add_of_pos_right _ (mul_pos hn (InformationTheory.ISdiv_pos hy hWpos hne))

end PricedOutputCharacterization

end PricedGrammars
