/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
public import PricedGrammars.Pricing.PricingOutput

/-!
# Power means of a rule and the Rényi entropies of a row

At a rule `R` with shares `m` and values `w` through the productions, the share-weighted power mean
of order `−α` of those values is `pm^m_{−α}(R) = (n_R⁻¹·Σ_p m_p^α·w(p)^{−α})^{−1/α}`; at equal
shares it is the plain power mean of order `−α` of those values, and at order `−1` at a priced
grammar it is the rule's solved charge, which is proved in another module
(`RenyiRowLadder.IsPricedRow.sharePowerMean_one`). The Rényi entropy of order `α` of a row `Q(·|R)`
is `H_α(R) = (1/(1−α))·ln Σ_p Q(p|R)^α`, with the Shannon entropy at `α = 1` and the min-entropy
`H_∞(R) = −ln max_p Q(p|R)` at the far end.

## Main definitions

* `Skeleton.sharePowerMean` — `pm^m_{−α}(R)` at shares `m` and values `w` through the
  productions.
* `Skeleton.rowRenyiEntropy` — `H_α(R)` of the row `Q(·|R)`, the Shannon entropy
  `DerivationLaw.ruleEntropy` at `α = 1`.
* `Skeleton.rowMinEntropy` — `H_∞(R) = −ln max_p Q(p|R)`.
* `Skeleton.PricedGrammar.sharePowerMean`, `Skeleton.PricedGrammar.rowRenyiEntropy`,
  `Skeleton.PricedGrammar.rowMinEntropy` — the readings at a priced grammar (its shares,
  solved charges through the productions and output rows).

## Main results

Definitional lemmas, and:

* `Skeleton.rowRenyiEntropy_zero` — `H_0(R) = ln n_R`.

## Modeling decisions

* **General arguments.** The power mean takes the shares and the values through the
  productions as production functions and the entropies take the rows, so the same objects serve a
  priced grammar, the cut triple and drawn rows of a cut pricing, and any other row assignment.
* **Power conventions.** Powers are Lean's real `rpow`, which at a negative base is not the
  analytic power (shares, solved charges and priced rows are positive at a priced grammar, a
  theorem), and `0^0 = 1`, `0^α = 0` for `α ≠ 0`. So `Σ_p Q(p|R)^0 = n_R` whatever zeros the row
  has, and `H_0(R) = ln n_R` is the formula itself.
* **Orders.** `sharePowerMean` is stated for `α ≠ 0`; JUNK VALUE `1` at `α = 0` (the exponent
  `−1/0` is `0` in Lean). `rowRenyiEntropy` is stated for `α ≥ 0`; at `α = 1` it is the Shannon
  entropy (the formula's `1/0` is not used); at negative orders it returns the same formula,
  which no statement here reads.
* **The min-entropy** reads the maximum as the supremum over the finite production type
  (`⨆ p, Q(p|R)`).

## Scope

Objects and definitional lemmas. Nothing here proves the fixed-point reading of the power mean
at order `−1`, any expression of the Rényi entropies through power means, any monotonicity in the
order, the bound `H_α(R) ≤ ln n_R`, or the limits of `H_α` at `1` and at `∞`.

## Tags

power mean, Rényi entropy, Shannon entropy, min-entropy, shares, solved charges
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The share-weighted power mean of order `−α`** at a rule `R`, shares `m` and values `w`
through the productions: `pm^m_{−α}(R) = (n_R⁻¹·Σ_p m_p^α·w(p)^{−α})^{−1/α}` (real `rpow`). Stated
for `α ≠ 0`; JUNK VALUE `1` at `α = 0`. -/
noncomputable def sharePowerMean (m w : G.ProdFun) (α : ℝ) (R : V) : ℝ :=
  ((G.n R : ℝ)⁻¹ * ∑ p : G.Production R, m R p ^ α * w R p ^ (-α)) ^ (-α⁻¹)

/-- Unfolding the share-weighted power mean. -/
lemma sharePowerMean_eq (m w : G.ProdFun) (α : ℝ) (R : V) :
    G.sharePowerMean m w α R
      = ((G.n R : ℝ)⁻¹ * ∑ p : G.Production R, m R p ^ α * w R p ^ (-α)) ^ (-α⁻¹) := rfl

/-- **The Rényi entropy of order `α`** of the row `Q(·|R)`:
`H_α(R) = (1/(1−α))·ln Σ_p Q(p|R)^α` for `α ≠ 1` (real `rpow`, `Real.log`), and the Shannon
entropy `Σ_p −Q(p|R)·ln Q(p|R)` (the `DerivationLaw.ruleEntropy`) at `α = 1`. -/
noncomputable def rowRenyiEntropy (Q : G.ProdFun) (α : ℝ) (R : V) : ℝ :=
  if α = 1 then DerivationLaw.ruleEntropy G Q R
  else Real.log (∑ p : G.Production R, Q R p ^ α) / (1 - α)

/-- At order one the Rényi entropy of a row is its Shannon entropy. -/
lemma rowRenyiEntropy_one (Q : G.ProdFun) (R : V) :
    G.rowRenyiEntropy Q 1 R = DerivationLaw.ruleEntropy G Q R := if_pos rfl

/-- Away from order one the Rényi entropy of a row is the rescaled logarithm of its power sum. -/
lemma rowRenyiEntropy_of_ne_one (Q : G.ProdFun) {α : ℝ} (hα : α ≠ 1) (R : V) :
    G.rowRenyiEntropy Q α R = Real.log (∑ p : G.Production R, Q R p ^ α) / (1 - α) := if_neg hα

/-- At order zero the Rényi entropy of a row is `ln n_R`. -/
lemma rowRenyiEntropy_zero (Q : G.ProdFun) (R : V) :
    G.rowRenyiEntropy Q 0 R = Real.log (G.n R) := by
  rw [rowRenyiEntropy_of_ne_one G Q zero_ne_one]
  simp [n]

/-- **The min-entropy** of the row `Q(·|R)`: `H_∞(R) = −ln max_p Q(p|R)`, the maximum read as the
supremum over the finite production type. -/
noncomputable def rowMinEntropy (Q : G.ProdFun) (R : V) : ℝ :=
  -Real.log (⨆ p : G.Production R, Q R p)

/-- Unfolding the min-entropy. -/
lemma rowMinEntropy_eq (Q : G.ProdFun) (R : V) :
    G.rowMinEntropy Q R = -Real.log (⨆ p : G.Production R, Q R p) := rfl

/-! ### Readings at a priced grammar -/

namespace PricedGrammar

variable {G}

/-- **The share-weighted power mean of order `−α`** of a priced grammar, at its shares and solved
charges through the productions: `(n_R⁻¹·Σ_p m_p^α·Γ̄(p)^{−α})^{−1/α}`. JUNK VALUE: `1` at `α = 0`.
-/
noncomputable def sharePowerMean (P : G.PricedGrammar) (α : ℝ) (R : V) : ℝ :=
  G.sharePowerMean P.shares P.prodSolvedCharge α R

/-- The power mean of a priced grammar unfolds. -/
@[simp]
lemma sharePowerMean_eq (P : G.PricedGrammar) (α : ℝ) (R : V) :
    P.sharePowerMean α R = G.sharePowerMean P.shares P.prodSolvedCharge α R := rfl

/-- **The Rényi entropy of order `α`** of a row of a priced grammar, at its output. -/
noncomputable def rowRenyiEntropy (P : G.PricedGrammar) (α : ℝ) (R : V) : ℝ :=
  G.rowRenyiEntropy P.output α R

/-- The Rényi entropy of a row of a priced grammar unfolds. -/
@[simp]
lemma rowRenyiEntropy_eq (P : G.PricedGrammar) (α : ℝ) (R : V) :
    P.rowRenyiEntropy α R = G.rowRenyiEntropy P.output α R := rfl

/-- **The min-entropy** of a row of a priced grammar, at its output. -/
noncomputable def rowMinEntropy (P : G.PricedGrammar) (R : V) : ℝ :=
  G.rowMinEntropy P.output R

/-- The min-entropy of a row of a priced grammar unfolds. -/
@[simp]
lemma rowMinEntropy_eq (P : G.PricedGrammar) (R : V) :
    P.rowMinEntropy R = G.rowMinEntropy P.output R := rfl

end PricedGrammar

end Skeleton

end PricedGrammars
