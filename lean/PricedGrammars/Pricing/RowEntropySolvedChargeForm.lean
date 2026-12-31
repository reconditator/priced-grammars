/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Entropy.DerivationEntropy
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger

/-!
# The solved-charge-form row entropy is the Shannon entropy of the row

A priced grammar prices a production of a rule `R` at `P(p|R) = m_p·Γ̄(R)/(n_R·Γ̄(p))`, a quotient
of pricing-coordinate data: the share `m_p`, the solved charge `Γ̄(R)` at the rule, the out-degree
`n_R` and the solved charge `Γ̄(p)` through the production. The number

    `H_R = ln(n_R/Γ̄(R)) + ⟨ln Γ̄(·)⟩_R − ⟨ln m⟩_R`

is built from the same data. This file proves that it is exactly the Shannon entropy
`Σ_p −P(p|R)·ln P(p|R)` of the priced row, records the two further readings of the same number
against the relative entropy of the row over the normalised shares, and bounds it between zero
and `ln n_R`, with the equality case at the top.

Everything is read in pricing coordinates: the row is the pricing output of the triple, never an
edited probability row, and the equality case is stated as a proportionality between the solved
charges through the productions and the shares.

## Main results

* `SolvedChargeEntropy.rowEntropy_eq_sum_negMulLog` — the solved-charge form is the Shannon
  entropy of the row, hence equals the `DerivationLaw.ruleEntropy` of the pricing output
  (`SolvedChargeEntropy.rowEntropy_eq_ruleEntropy`).
* `SolvedChargeEntropy.rowEntropy_eq_expect` — the solved-charge form written with the priced
  averages.
* `SolvedChargeEntropy.sum_output_mul_log_ratio_eq` — the relative entropy of the row over the
  shares normalised by the out-degree is `ln Γ̄(R) − ⟨ln Γ̄(·)⟩_R`.
* `SolvedChargeEntropy.rowEntropy_eq_log_n_sub` — the entropy as `ln n_R` less the mean log share
  less that relative entropy.
* `SolvedChargeEntropy.rowEntropy_nonneg`, `SolvedChargeEntropy.rowEntropy_le_log_n` — the two
  bounds.
* `SolvedChargeEntropy.rowEntropy_eq_log_n_iff` — the top is attained exactly when the solved
  charges through the productions are proportional to the shares on the rule.

## Modeling decisions

* **The row is an output.** Every statement is at `P.output`, the pricing output of the triple
  `(γ, m, Γ̄)` of a priced grammar; no row is reweighted, floored, mixed or renormalised here.
* **The relative entropy is written out.** The quantity `Σ_p P(p|R)·ln(P(p|R)/(m_p/n_R))` is
  written as the sum it is, not through a named divergence object, so that the identities hold
  as stated with Lean's logarithm conventions.
* **The equality case is a proportionality, not a normalisation.** The top of the range is
  attained exactly when `Γ̄(p) = c·m_p` for a single constant `c` on the rule; the constant is
  then forced to be `Γ̄(R)`, but the statement does not name it.

## Scope

This file says nothing about the derivation law, its entropy, the entropy ledger or the
visitation: it is the row-level identity and its two bounds only. The bounds are stated at a
priced grammar of the given skeleton; nothing here transfers them along a cut, a lift or a
coarsening, and nothing here is quantitative about how far below `ln n_R` the entropy sits.

## Tags

row entropy, Shannon entropy, pricing output, relative entropy, share vector, pricing coordinates
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace SolvedChargeEntropy

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The logarithm of a priced row entry at a skeleton -/

/-- The logarithm of a priced row entry splits into the four pricing-coordinate logarithms. -/
theorem log_output (P : G.PricedGrammar) {R : V} (p : G.Production R) :
    Real.log (P.output R p) =
      Real.log (P.shares R p) + Real.log (P.solvedCharge R) - Real.log (G.n R : ℝ) -
        Real.log (P.prodSolvedCharge R p) := by
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (G.n_pos R)
  have hW : 0 < P.solvedCharge R := P.solvedCharge_pos R
  have hm : 0 < P.shares R p := P.isShareVector.1 R p
  have hw : 0 < P.prodSolvedCharge R p := P.prodCharge_charge_solvedCharge_pos p
  have hout : P.output R p = P.shares R p * P.solvedCharge R / ((G.n R : ℝ)
      * P.prodSolvedCharge R p) := rfl
  rw [hout, Real.log_div (by positivity) (by positivity), Real.log_mul hm.ne' hW.ne',
    Real.log_mul hn.ne' hw.ne']
  ring

/-! ### The solved-charge form is the Shannon entropy of the row -/

/-- **The row entropy in solved-charge form is the Shannon entropy of the priced row.** The
pricing-coordinate expression `ln(n_R/Γ̄(R)) + ⟨ln Γ̄(·)⟩_R − ⟨ln m⟩_R` is the sum
`Σ_p −P(p|R)·ln P(p|R)` over the productions of the rule. Here `n_R` is the number of productions of
`R`, `m` are the shares, `P` the output, `Γ̄(R)` the solved charge at `R` and `Γ̄(·)` those through
its productions, all of a priced grammar, and `⟨·⟩_R` is the average under the priced row. -/
theorem rowEntropy_eq_sum_negMulLog (P : G.PricedGrammar) (R : V) :
    P.rowEntropy R = ∑ p : G.Production R, Real.negMulLog (P.output R p) := by
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (G.n_pos R)
  have hW : 0 < P.solvedCharge R := P.solvedCharge_pos R
  have hsum : ∑ p : G.Production R, P.output R p = 1 := P.output_isProperLaw.2 R
  have key : ∑ p : G.Production R, Real.negMulLog (P.output R p) =
      (∑ p : G.Production R, P.output R p) * (Real.log (G.n R : ℝ) - Real.log (P.solvedCharge R))
          +
        ∑ p : G.Production R, P.output R p * Real.log (P.prodSolvedCharge R p) -
        ∑ p : G.Production R, P.output R p * Real.log (P.shares R p) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.negMulLog, log_output P p]
    ring
  have hunfold : P.rowEntropy R = Real.log ((G.n R : ℝ) / P.solvedCharge R) +
      ∑ p : G.Production R, P.output R p * Real.log (P.prodSolvedCharge R p) -
      ∑ p : G.Production R, P.output R p * Real.log (P.shares R p) := rfl
  rw [hunfold, key, hsum, one_mul, Real.log_div hn.ne' hW.ne']

/-- The solved-charge-form row entropy is the rule entropy of the pricing output. -/
theorem rowEntropy_eq_ruleEntropy (P : G.PricedGrammar) (R : V) :
    P.rowEntropy R = DerivationLaw.ruleEntropy G P.output R :=
  rowEntropy_eq_sum_negMulLog P R

/-- **The solved-charge form, written with the priced averages.** -/
theorem rowEntropy_eq_expect (P : G.PricedGrammar) (R : V) :
    P.rowEntropy R = Real.log ((G.n R : ℝ) / P.solvedCharge R) +
      G.pricedAvg P.output R (fun p => Real.log (P.prodSolvedCharge R p)) -
      G.pricedAvg P.output R (fun p => Real.log (P.shares R p)) := rfl

/-! ### The relative entropy of the row over the normalised shares -/

/-- **The relative entropy of the priced row over the normalised shares** `m/n_R` is
`ln Γ̄(R) − ⟨ln Γ̄(·)⟩_R`: the whole of it is carried by the solved charge at the rule and the
solved charges through the productions. Here `n_R` is the number of productions of `R`, `m` are the
shares and `⟨·⟩_R` is the average under the priced row. -/
theorem sum_output_mul_log_ratio_eq (P : G.PricedGrammar) (R : V) :
    ∑ p : G.Production R, P.output R p * Real.log (P.output R p / (P.shares R p / (G.n R : ℝ))) =
      Real.log (P.solvedCharge R) -
        G.pricedAvg P.output R (fun p => Real.log (P.prodSolvedCharge R p)) := by
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (G.n_pos R)
  have hsum : ∑ p : G.Production R, P.output R p = 1 := P.output_isProperLaw.2 R
  have hterm : ∀ p : G.Production R,
      P.output R p * Real.log (P.output R p / (P.shares R p / (G.n R : ℝ))) =
        P.output R p * Real.log (P.solvedCharge R) -
          P.output R p * Real.log (P.prodSolvedCharge R p) := by
    intro p
    have hm : 0 < P.shares R p := P.isShareVector.1 R p
    rw [Real.log_div (P.output_pos R p).ne' (by positivity),
      Real.log_div hm.ne' hn.ne', log_output P p]
    ring
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
    one_mul]
  rfl

/-- **The entropy as the log out-degree less the mean log share less the relative entropy.** -/
theorem rowEntropy_eq_log_n_sub (P : G.PricedGrammar) (R : V) :
    P.rowEntropy R = Real.log (G.n R : ℝ) -
      G.pricedAvg P.output R (fun p => Real.log (P.shares R p)) -
      ∑ p : G.Production R, P.output R p * Real.log (P.output R p / (P.shares R p / (G.n R : ℝ)))
          := by
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (G.n_pos R)
  have hW : 0 < P.solvedCharge R := P.solvedCharge_pos R
  rw [sum_output_mul_log_ratio_eq P R, rowEntropy_eq_expect P R,
    Real.log_div hn.ne' hW.ne']
  ring

/-! ### The two bounds and the equality case -/

/-- **The row entropy is nonnegative.** -/
theorem rowEntropy_nonneg (P : G.PricedGrammar) (R : V) :
    0 ≤ P.rowEntropy R := by
  rw [rowEntropy_eq_ruleEntropy P R]
  exact DerivationLaw.ruleEntropy_nonneg G P.output P.output_isProperLaw.1
    P.output_isProperLaw.2 R

/-- The relative entropy of the priced row over the uniform row, written as a sum of the nonnegative
Gibbs integrands, is `ln n_R − H_R`, with `n_R` the number of productions of `R` and `H_R` the row
entropy. -/
theorem sum_klTerm_uniform_eq (P : G.PricedGrammar) (R : V) :
    ∑ p : G.Production R,
        (P.output R p * Real.log (P.output R p / ((G.n R : ℝ))⁻¹) - P.output R p +
          ((G.n R : ℝ))⁻¹) =
      Real.log (G.n R : ℝ) - P.rowEntropy R := by
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (G.n_pos R)
  have hsum : ∑ p : G.Production R, P.output R p = 1 := P.output_isProperLaw.2 R
  have hcard : (Finset.univ : Finset (G.Production R)).card = G.n R := Finset.card_univ
  have hterm : ∀ p : G.Production R,
      P.output R p * Real.log (P.output R p / ((G.n R : ℝ))⁻¹) - P.output R p +
          ((G.n R : ℝ))⁻¹ =
        (P.output R p * Real.log (G.n R : ℝ) - Real.negMulLog (P.output R p)) -
          P.output R p + ((G.n R : ℝ))⁻¹ := by
    intro p
    rw [Real.log_div (P.output_pos R p).ne' (by positivity), Real.log_inv,
      Real.negMulLog]
    ring
  rw [Finset.sum_congr rfl fun p _ => hterm p]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hsum, one_mul, Finset.sum_const, hcard, nsmul_eq_mul,
    mul_inv_cancel₀ hn.ne', rowEntropy_eq_sum_negMulLog P R]
  ring

/-- **The row entropy is at most the logarithm of the out-degree.** -/
theorem rowEntropy_le_log_n (P : G.PricedGrammar) (R : V) :
    P.rowEntropy R ≤ Real.log (G.n R : ℝ) := by
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (G.n_pos R)
  have hnn : 0 ≤ Real.log (G.n R : ℝ) - P.rowEntropy R := by
    rw [← sum_klTerm_uniform_eq P R]
    exact Finset.sum_nonneg fun p _ =>
      InformationTheory.sub_add_nonneg_of_pos (P.output_pos R p)
        (by positivity)
  linarith

/-- **The top of the range is attained exactly at a proportional rule.** The row entropy equals the
logarithm `ln n_R` of the number of productions of `R` if and only if the solved charges through the
productions of the rule are a single constant multiple of its shares. -/
theorem rowEntropy_eq_log_n_iff (P : G.PricedGrammar) (R : V) :
    P.rowEntropy R = Real.log (G.n R : ℝ) ↔
      ∃ c : ℝ, ∀ p : G.Production R, P.prodSolvedCharge R p = c * P.shares R p := by
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (G.n_pos R)
  have hW : 0 < P.solvedCharge R := P.solvedCharge_pos R
  have hsum : ∑ p : G.Production R, P.output R p = 1 := P.output_isProperLaw.2 R
  constructor
  · intro hEq
    refine ⟨P.solvedCharge R, fun p => ?_⟩
    have hzero : ∑ p : G.Production R,
        (P.output R p * Real.log (P.output R p / ((G.n R : ℝ))⁻¹) - P.output R p +
          ((G.n R : ℝ))⁻¹) = 0 := by
      rw [sum_klTerm_uniform_eq P R, hEq, sub_self]
    have hnn : ∀ q' ∈ (Finset.univ : Finset (G.Production R)),
        0 ≤ P.output R q' * Real.log (P.output R q' / ((G.n R : ℝ))⁻¹) - P.output R q' +
          ((G.n R : ℝ))⁻¹ := fun q' _ =>
      InformationTheory.sub_add_nonneg_of_pos (P.output_pos R q')
        (by positivity)
    have hq : P.output R p = ((G.n R : ℝ))⁻¹ :=
      (InformationTheory.sub_add_eq_zero_iff (P.output_pos R p)
        (by positivity)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero p (Finset.mem_univ p))
    have hw : 0 < P.prodSolvedCharge R p := P.prodCharge_charge_solvedCharge_pos p
    have hout : P.shares R p * P.solvedCharge R / ((G.n R : ℝ) * P.prodSolvedCharge R p) =
        ((G.n R : ℝ))⁻¹ := hq
    have h2 := (div_eq_iff (mul_pos hn hw).ne').mp hout
    rw [inv_mul_cancel_left₀ hn.ne'] at h2
    rw [← h2]
    ring
  · rintro ⟨c, hc⟩
    have hp : ∀ p : G.Production R, 0 < P.shares R p := fun p => P.isShareVector.1 R p
    obtain ⟨p₀⟩ : Nonempty (G.Production R) := Fintype.card_pos_iff.mp (G.n_pos R)
    have hnne : (G.n R : ℝ) ≠ 0 := hn.ne'
    have hcpos : 0 < c := by
      have hw : 0 < P.prodSolvedCharge R p₀ := P.prodCharge_charge_solvedCharge_pos p₀
      rw [hc p₀] at hw
      have hdiv := div_pos hw (hp p₀)
      rwa [mul_div_assoc, div_self (hp p₀).ne', mul_one] at hdiv
    have hcne : c ≠ 0 := hcpos.ne'
    have hval : ∀ p : G.Production R, P.output R p = P.solvedCharge R / ((G.n R : ℝ) * c) := by
      intro p
      have hmne : P.shares R p ≠ 0 := (hp p).ne'
      have hout : P.output R p = P.shares R p * P.solvedCharge R / ((G.n R : ℝ)
          * P.prodSolvedCharge R p) :=
        rfl
      rw [hout, hc p]
      field_simp
    have hcard : (Finset.univ : Finset (G.Production R)).card = G.n R := Finset.card_univ
    have hWc : P.solvedCharge R = c := by
      have h1 := hsum
      rw [Finset.sum_congr rfl fun p _ => hval p, Finset.sum_const, hcard, nsmul_eq_mul] at h1
      field_simp at h1
      linarith
    have hunif : ∀ p : G.Production R, P.output R p = ((G.n R : ℝ))⁻¹ := by
      intro p
      rw [hval p, hWc, mul_comm ((G.n R : ℝ)) c, ← div_div, div_self hcne, one_div]
    rw [rowEntropy_eq_sum_negMulLog P R,
      Finset.sum_congr rfl fun p _ => congrArg Real.negMulLog (hunif p), Finset.sum_const,
      hcard, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
    field_simp

end SolvedChargeEntropy

end PricedGrammars
