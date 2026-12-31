/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.RenyiEntropyMonotone
public import PricedGrammars.Countable.RowReadings
import PricedGrammars.Classical.Analysis.TsumVarianceBound

/-!
# The Rényi ladder and the variance ceiling of a priced row on countable skeletons

At a share profile `sp` and a solved charge `x`, the priced row at a rule `R` is
`P(p|R) = sp_p·x(R)/γ_x(p)`, strictly positive and summing to one at a rule with countably many
productions. Its Rényi entropies descend in the order on the orders where they are finite, are
bounded below by the min-entropy, which is nonnegative; at a rule with finitely many productions
every order is admissible, `H_0(R) = ln n_R`, and every order `α > 0` and the min-entropy give at
most `ln n_R`, with equality exactly when the ratio `γ_x(p)/sp_p` of the production charge to its
share is constant on the rule. The variance of a bounded function under any row law obeys the
Bhatia–Davis ceiling. With the rule-local readings of `CountableSkeleton.ruleLocalReadings`, these
are the row identities of a priced row, packaged in `CountableSkeleton.rowIdentities`.

## Main results

* `CountableSkeleton.rowRenyiEntropy_eq_renyiEntropy`,
  `CountableSkeleton.rowMinEntropy_eq_minEntropy` — the row's Rényi and min-entropies are those
  of its real masses (`InformationTheory.renyiEntropy`, `InformationTheory.minEntropy`), for any
  row with values at most one.
* `CountableSkeleton.summable_rpow_pricingOutput_iff` — the power sum of the priced row at order
  `α` converges iff `Σ_p (sp_p/γ_x(p))^α` does.
* `CountableSkeleton.rowRenyiEntropy_antitoneOn` — at a share profile and a solved charge,
  `α ↦ H_α(R)` is nonincreasing on the admissible orders of the row
  (`InformationTheory.renyiOrders`), an up-set containing every order above one.
* `CountableSkeleton.rowMinEntropy_le_rowRenyiEntropy`, `CountableSkeleton.rowMinEntropy_nonneg`
  — `0 ≤ H_∞(R) ≤ H_α(R)` at every admissible order.
* `CountableSkeleton.rowRenyiEntropy_zero`, `CountableSkeleton.rowRenyiEntropy_le_log_card`,
  `CountableSkeleton.rowMinEntropy_le_log_card` — at a rule with finitely many productions,
  `H_0(R) = ln n_R`, and
  `H_α(R) ≤ ln n_R` (`α > 0`) and `H_∞(R) ≤ ln n_R`, each with equality iff `γ_x(p)/sp_p` is
  constant on `R`; at `α = 1` this is `0 ≤ H_R ≤ ln n_R`.
* `CountableSkeleton.pricedCov_self_le_of_bounded`,
  `CountableSkeleton.pricedCov_self_eq_iff_ne_zero_of_bounded` — for any row law at `R` and `g`
  with values in `[a, b]`, `Var(g) ≤ (b − 𝔼g)(𝔼g − a)`, with equality iff `g` is endpoint-valued
  on the support.
* `CountableSkeleton.rowIdentities` — every row identity of a priced row, packaged.

## Modeling decisions

* **No productivity, floor or exactness.** Every statement reads one rule. The ladder is read at one
  share profile and one solved charge (finite and positive at every rule); the variance ceiling
  reads any row law, the comparison with the entropies of the real masses a row with values at most
  one, and `H_0(R) = ln n_R` any row.
* **Admissible orders.** Real Rényi entropies read `0` where their series diverge; the ladder is
  stated on the orders where the power sum (and at order one the entropy series) converges, which
  is "nonincreasing on `[0, ∞]`" with the value `+∞` below those orders.
* **Rules with finitely many productions** carry `[Fintype (G.Production R)]`; `n_R` is its
  cardinality. On a rule with
  infinitely many productions `ln n_R` has no meaning, and the bound `H_R ≤ −⟨ln sp⟩_R` of
  `CountableSkeleton.tsum_mul_log_div_nonneg` takes its place.
* **Profile normalisation.** The finite ladder's condition "`Γ̄(p)/m_p` constant" reads
  "`γ_x(p)/sp_p` constant": the finite share vector is `n_R·sp`.

## Scope

* The statements about the law itself (finishing, tree-law visitation, the entropy ledger along a
  derivation, pressure) are not row identities and are not claimed here.
* The ladder has no limit statement as `α → ∞`; the min-entropy enters by the floor inequality.
* The equality cases of the bounds by `ln n_R` are proved at a rule with finitely many productions
  only.

## Tags

countable skeleton, priced row, Rényi entropy, min-entropy, power mean, Bhatia–Davis inequality
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The row as a family of real masses -/

/-- The Rényi entropy of a row with values at most one is the Rényi entropy of its real masses. -/
theorem rowRenyiEntropy_eq_renyiEntropy {Q : ∀ R, G.Production R → ℝ≥0∞} {R : V}
    (hQ : ∀ p, (Q R p).toReal ≤ 1) (α : ℝ) :
    G.rowRenyiEntropy Q α R = InformationTheory.renyiEntropy (fun p => (Q R p).toReal) α := by
  by_cases hα : α = 1
  · subst hα
    rw [rowRenyiEntropy, if_pos rfl, InformationTheory.renyiEntropy_one, toReal_rowEntropy hQ]
  · rw [rowRenyiEntropy, if_neg hα, InformationTheory.renyiEntropy_of_ne_one _ hα]

/-- The min-entropy of a row is the min-entropy of its real masses. -/
theorem rowMinEntropy_eq_minEntropy (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.rowMinEntropy Q R = InformationTheory.minEntropy (fun p => (Q R p).toReal) := rfl

variable {γ : ∀ R, G.Production R → ℝ≥0} {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- The real masses of the priced row are strictly positive. Here `sp` is a share profile and `x` a
solved charge at it. -/
theorem IsSolvedCharge.toReal_pricingOutput_pos (hx : G.IsSolvedCharge γ sp x)
    (hsp : G.IsShareProfile sp) {R : V} (p : G.Production R) :
    0 < (G.pricingOutput γ sp x R p).toReal := by
  rw [hx.toReal_pricingOutput hsp p]
  exact div_pos (mul_pos (ENNReal.toReal_pos (hsp.1 R p).1.ne' (hsp.1 R p).2)
    (ENNReal.toReal_pos (hx.pos R).ne' (hx.ne_top R))) (hx.toReal_prodCharge_pos hsp p)

/-- The real masses of the priced row sum to one. Here `x` is a solved charge at the shares `sp`. -/
theorem IsSolvedCharge.hasSum_toReal_pricingOutput (hx : G.IsSolvedCharge γ sp x) (R : V) :
    HasSum (fun p => (G.pricingOutput γ sp x R p).toReal) 1 := by
  have hs : Summable fun p => (G.pricingOutput γ sp x R p).toReal :=
    ENNReal.summable_toReal (by
      rw [tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)]
      exact ENNReal.one_ne_top)
  exact hx.tsum_toReal_pricingOutput R ▸ hs.hasSum

/-- **The power sums of the priced row in pricing form**: `Σ_p P(p|R)^α` converges iff
`Σ_p (sp_p/γ_x(p))^α` does (`P(p|R)^α = x(R)^α·(sp_p/γ_x(p))^α`). Here `sp` is a share profile and
`x` a solved charge at it. -/
theorem summable_rpow_pricingOutput_iff (hx : G.IsSolvedCharge γ sp x)
    (hsp : G.IsShareProfile sp) (R : V) (α : ℝ) :
    (Summable fun p => (G.pricingOutput γ sp x R p).toReal ^ α) ↔
      Summable fun p => ((sp R p).toReal / (G.prodCharge γ x p).toReal) ^ α := by
  have hxr : 0 < (x R).toReal := ENNReal.toReal_pos (hx.pos R).ne' (hx.ne_top R)
  have he : (fun p => (G.pricingOutput γ sp x R p).toReal ^ α) =
      fun p => (x R).toReal ^ α * ((sp R p).toReal / (G.prodCharge γ x p).toReal) ^ α :=
    funext fun p => by
      rw [hx.toReal_pricingOutput hsp p, mul_comm (sp R p).toReal, mul_div_assoc,
        Real.mul_rpow hxr.le (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  rw [he]
  exact summable_mul_left_iff (Real.rpow_pos_of_pos hxr α).ne'

/-! ### The ladder at a rule with countably many productions -/

/-- **The Rényi ladder of a priced row descends**: at a share profile and a solved charge,
`α ↦ H_α(R)` is nonincreasing on the admissible orders of the row. -/
theorem rowRenyiEntropy_antitoneOn (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp)
    (R : V) :
    AntitoneOn (fun α => G.rowRenyiEntropy (G.pricingOutput γ sp x) α R)
      (InformationTheory.renyiOrders fun p => (G.pricingOutput γ sp x R p).toReal) := by
  have h := InformationTheory.renyiEntropy_antitoneOn (hx.toReal_pricingOutput_pos hsp (R := R))
    (hx.hasSum_toReal_pricingOutput R)
  intro a ha b hb hab
  simp only [rowRenyiEntropy_eq_renyiEntropy (fun p => hx.toReal_pricingOutput_le_one p)]
  exact h ha hb hab

/-- **The min-entropy is the floor of the ladder**: `H_∞(R) ≤ H_α(R)` at every admissible order of
the priced row. Here `sp` is a share profile and `x` a solved charge at it. -/
theorem rowMinEntropy_le_rowRenyiEntropy (hx : G.IsSolvedCharge γ sp x)
    (hsp : G.IsShareProfile sp) {R : V} {α : ℝ}
    (hα : α ∈ InformationTheory.renyiOrders fun p => (G.pricingOutput γ sp x R p).toReal) :
    G.rowMinEntropy (G.pricingOutput γ sp x) R ≤
      G.rowRenyiEntropy (G.pricingOutput γ sp x) α R := by
  rw [rowRenyiEntropy_eq_renyiEntropy (fun p => hx.toReal_pricingOutput_le_one p)]
  exact InformationTheory.minEntropy_le_renyiEntropy (hx.toReal_pricingOutput_pos hsp)
    (hx.hasSum_toReal_pricingOutput R) hα

/-- **The min-entropy of the priced row is nonnegative.** Here `sp` is a share profile and `x` a
solved charge at it. -/
theorem rowMinEntropy_nonneg (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp)
    (R : V) : 0 ≤ G.rowMinEntropy (G.pricingOutput γ sp x) R :=
  InformationTheory.minEntropy_nonneg (hx.toReal_pricingOutput_pos hsp (R := R))
    (hx.hasSum_toReal_pricingOutput R)

/-! ### A rule with finitely many productions -/

section FiniteRow

variable {R : V} [Fintype (G.Production R)]

/-- **The Rényi entropy of order zero of a rule with finitely many productions** is `ln n_R`. -/
theorem rowRenyiEntropy_zero (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.rowRenyiEntropy Q 0 R = Real.log (Fintype.card (G.Production R)) := by
  have h := InformationTheory.renyiEntropy_zero (fun p => (Q R p).toReal)
  rw [InformationTheory.renyiEntropy_of_ne_one _ zero_ne_one] at h
  rw [rowRenyiEntropy, if_neg zero_ne_one]
  exact h

/-- At a rule with finitely many productions the real masses of the priced row sum to one as a
finite sum. Here `x` is a solved charge at the shares `sp`. -/
theorem IsSolvedCharge.sum_toReal_pricingOutput (hx : G.IsSolvedCharge γ sp x) :
    ∑ p, (G.pricingOutput γ sp x R p).toReal = 1 := by
  rw [← hx.tsum_toReal_pricingOutput R, tsum_fintype]

/-- Two masses of the priced row agree iff the ratios `γ_x(p)/sp_p` agree. Here `sp` is a share
profile and `x` a solved charge at it. -/
theorem IsSolvedCharge.toReal_pricingOutput_eq_iff (hx : G.IsSolvedCharge γ sp x)
    (hsp : G.IsShareProfile sp) {R : V} (p q : G.Production R) :
    (G.pricingOutput γ sp x R p).toReal = (G.pricingOutput γ sp x R q).toReal ↔
      (G.prodCharge γ x p).toReal / (sp R p).toReal =
        (G.prodCharge γ x q).toReal / (sp R q).toReal := by
  have hxr : 0 < (x R).toReal := ENNReal.toReal_pos (hx.pos R).ne' (hx.ne_top R)
  have hsp0 : ∀ p : G.Production R, 0 < (sp R p).toReal := fun p =>
    ENNReal.toReal_pos (hsp.1 R p).1.ne' (hsp.1 R p).2
  rw [hx.toReal_pricingOutput hsp p, hx.toReal_pricingOutput hsp q, mul_div_right_comm,
    mul_div_right_comm (sp R q).toReal, mul_left_inj' hxr.ne',
    div_eq_div_iff (hx.toReal_prodCharge_pos hsp p).ne' (hx.toReal_prodCharge_pos hsp q).ne',
    div_eq_div_iff (hsp0 p).ne' (hsp0 q).ne']
  constructor <;> intro h <;> linarith

/-- **The ladder is capped by `ln n_R` at a rule with finitely many productions**: for `α > 0`,
`H_α(R) ≤ ln n_R`, with equality iff `γ_x(p)/sp_p` is constant on `R` (at `α = 1`: `H_R ≤ ln n_R`).
Here `sp` is a share profile and `x` a solved charge at it. -/
theorem rowRenyiEntropy_le_log_card (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp)
    {α : ℝ} (hα : 0 < α) :
    G.rowRenyiEntropy (G.pricingOutput γ sp x) α R ≤
        Real.log (Fintype.card (G.Production R)) ∧
      (G.rowRenyiEntropy (G.pricingOutput γ sp x) α R =
          Real.log (Fintype.card (G.Production R)) ↔
        ∀ p q : G.Production R, (G.prodCharge γ x p).toReal / (sp R p).toReal =
          (G.prodCharge γ x q).toReal / (sp R q).toReal) := by
  rw [rowRenyiEntropy_eq_renyiEntropy (fun p => hx.toReal_pricingOutput_le_one p)]
  obtain ⟨h1, h2⟩ := InformationTheory.renyiEntropy_le_log_card
    (hx.toReal_pricingOutput_pos hsp (R := R)) hx.sum_toReal_pricingOutput hα
  refine ⟨h1, h2.trans ?_⟩
  exact forall₂_congr fun p q => hx.toReal_pricingOutput_eq_iff hsp p q

/-- **The min-entropy of a finite priced row is at most `ln n_R`**, with equality iff `γ_x(p)/sp_p`
is constant on `R`. Here `sp` is a share profile and `x` a solved charge at it. -/
theorem rowMinEntropy_le_log_card (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp) :
    G.rowMinEntropy (G.pricingOutput γ sp x) R ≤ Real.log (Fintype.card (G.Production R)) ∧
      (G.rowMinEntropy (G.pricingOutput γ sp x) R =
          Real.log (Fintype.card (G.Production R)) ↔
        ∀ p q : G.Production R, (G.prodCharge γ x p).toReal / (sp R p).toReal =
          (G.prodCharge γ x q).toReal / (sp R q).toReal) := by
  rw [rowMinEntropy_eq_minEntropy]
  obtain ⟨h1, h2⟩ := InformationTheory.minEntropy_le_log_card
    (hx.toReal_pricingOutput_pos hsp (R := R)) hx.sum_toReal_pricingOutput
  refine ⟨h1, h2.trans ?_⟩
  exact forall₂_congr fun p q => hx.toReal_pricingOutput_eq_iff hsp p q

end FiniteRow

/-! ### The variance ceiling at a row -/

section Variance

variable {Q : ∀ R, G.Production R → ℝ≥0∞} {R : V}

theorem hasSum_toReal_of_tsum_eq_one (hQ : ∑' p, Q R p = 1) :
    HasSum (fun p => (Q R p).toReal) 1 := by
  have hne : ∀ p, Q R p ≠ ⊤ := fun p =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hQ ▸ ENNReal.le_tsum p)
  have hs : Summable fun p => (Q R p).toReal :=
    ENNReal.summable_toReal (by rw [hQ]; exact ENNReal.one_ne_top)
  have h := ENNReal.tsum_toReal_eq hne
  rw [hQ, ENNReal.toReal_one] at h
  exact h ▸ hs.hasSum

/-- **The Bhatia–Davis ceiling at a row**: for a row law at `R` (row mass one) and `g` with values
in `[a, b]`, `Var_R(g) ≤ (b − ⟨g⟩_R)(⟨g⟩_R − a)`. -/
theorem pricedCov_self_le_of_bounded (hQ : ∑' p, Q R p = 1) {g : G.Production R → ℝ} {a b : ℝ}
    (hg : ∀ p, g p ∈ Set.Icc a b) :
    G.pricedCov Q R g g ≤ (b - G.pricedAvg Q R g) * (G.pricedAvg Q R g - a) :=
  Real.tsum_variance_le_sub_mul_sub (fun _ => ENNReal.toReal_nonneg)
    (hasSum_toReal_of_tsum_eq_one hQ) hg

/-- **The equality case of the Bhatia–Davis ceiling at a row**: equality iff `g` takes only the
values `a` and `b` on the support of the row. Here the row at `R` has mass one and `g` takes values
in `[a, b]`. -/
theorem pricedCov_self_eq_iff_ne_zero_of_bounded (hQ : ∑' p, Q R p = 1)
    {g : G.Production R → ℝ} {a b : ℝ} (hg : ∀ p, g p ∈ Set.Icc a b) :
    G.pricedCov Q R g g = (b - G.pricedAvg Q R g) * (G.pricedAvg Q R g - a) ↔
      ∀ p, Q R p ≠ 0 → g p = a ∨ g p = b := by
  have hne : ∀ p, Q R p ≠ ⊤ := fun p =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hQ ▸ ENNReal.le_tsum p)
  refine (Real.tsum_variance_eq_sub_mul_sub_iff (fun _ => ENNReal.toReal_nonneg)
    (hasSum_toReal_of_tsum_eq_one hQ) hg).trans (forall_congr' fun p => ?_)
  rw [Ne, ENNReal.toReal_eq_zero_iff, not_or, Ne]
  exact ⟨fun h h0 => h ⟨h0, hne p⟩, fun h h0 => h h0.1⟩

end Variance

/-! ### Every row identity, packaged -/

/-- **The row identities of a priced row on countable skeletons.** At a share profile `sp` and a
solved charge `x`, at a rule `R`, with `P` the pricing output: the rule-local readings
(`CountableSkeleton.ruleLocalReadings`: the contribution `P(p|R)·γ_x(p) = sp_p·x(R)`, the priced
averages and the harmonic mean, the covariance as a share gap, the row entropy in pricing form and
its divergence from the shares where the log-series converge, the power means and the Rényi and
min-entropy rungs); the Bhatia–Davis ceiling for every `g` with values in `[a, b]`, with its
equality case; `0 ≤ H_R`; the Rényi ladder nonincreasing on the admissible orders, which form an
up-set containing every order above one and are, away from order one, the orders where
`Σ_p (sp_p/γ_x(p))^α` converges; `0 ≤ H_∞(R) ≤ H_α(R)` there; and at a rule with finitely many
productions
`H_0(R) = ln n_R`, `H_α(R) ≤ ln n_R` for `α > 0` and `H_∞(R) ≤ ln n_R`, each with equality iff
`γ_x(p)/sp_p` is constant on `R`. -/
theorem rowIdentities (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp) (R : V) :
    ((∀ p : G.Production R, G.pricingOutput γ sp x R p * G.prodCharge γ x p = sp R p * x R) ∧
    (∀ g : G.Production R → ℝ,
      G.pricedAvg (G.pricingOutput γ sp x) R (fun p => (G.prodCharge γ x p).toReal * g p) =
        (x R).toReal * G.pricedAvg sp R g) ∧
    G.pricedAvg (G.pricingOutput γ sp x) R (fun p => (G.prodCharge γ x p).toReal) =
      (x R).toReal ∧
    (x R).toReal = (∑' p, (sp R p).toReal / (G.prodCharge γ x p).toReal)⁻¹ ∧
    (∀ g : G.Production R → ℝ,
      G.pricedCov (G.pricingOutput γ sp x) R (fun p => (G.prodCharge γ x p).toReal) g =
        (x R).toReal * G.shareGap γ sp x R g) ∧
    ((Summable fun p : G.Production R =>
        (G.pricingOutput γ sp x R p).toReal * Real.log (G.prodCharge γ x p).toReal) →
      (Summable fun p : G.Production R =>
        (G.pricingOutput γ sp x R p).toReal * Real.log (sp R p).toReal) →
      G.rowEntropy (G.pricingOutput γ sp x) R ≠ ⊤ ∧
        (G.rowEntropy (G.pricingOutput γ sp x) R).toReal =
          G.pricedAvg (G.pricingOutput γ sp x) R
              (fun p => Real.log (G.prodCharge γ x p).toReal) -
            G.pricedAvg (G.pricingOutput γ sp x) R (fun p => Real.log (sp R p).toReal) -
            Real.log (x R).toReal ∧
        (G.rowEntropy (G.pricingOutput γ sp x) R).toReal =
          -G.pricedAvg (G.pricingOutput γ sp x) R (fun p => Real.log (sp R p).toReal) -
            ∑' p, (G.pricingOutput γ sp x R p).toReal *
              Real.log ((G.pricingOutput γ sp x R p).toReal / (sp R p).toReal) ∧
        ∑' p, (G.pricingOutput γ sp x R p).toReal *
            Real.log ((G.pricingOutput γ sp x R p).toReal / (sp R p).toReal) =
          Real.log (x R).toReal - G.pricedAvg (G.pricingOutput γ sp x) R
            (fun p => Real.log (G.prodCharge γ x p).toReal) ∧
        0 ≤ ∑' p, (G.pricingOutput γ sp x R p).toReal *
            Real.log ((G.pricingOutput γ sp x R p).toReal / (sp R p).toReal) ∧
        (∑' p, (G.pricingOutput γ sp x R p).toReal *
            Real.log ((G.pricingOutput γ sp x R p).toReal / (sp R p).toReal) = 0 ↔
          ∀ p : G.Production R, (G.prodCharge γ x p).toReal = (x R).toReal)) ∧
    G.sharePowerMean γ sp x 1 R = (x R).toReal ∧
    (∀ α : ℝ, 0 < α → α ≠ 1 → (Summable fun p : G.Production R =>
        ((sp R p).toReal / (G.prodCharge γ x p).toReal) ^ α) →
      G.rowRenyiEntropy (G.pricingOutput γ sp x) α R =
        α / (1 - α) * Real.log (G.sharePowerMean γ sp x 1 R / G.sharePowerMean γ sp x α R)) ∧
    G.rowMinEntropy (G.pricingOutput γ sp x) R =
      -Real.log (x R).toReal -
        Real.log (⨆ p, (sp R p).toReal / (G.prodCharge γ x p).toReal)) ∧
    (∀ (g : G.Production R → ℝ) (a b : ℝ), (∀ p, g p ∈ Set.Icc a b) →
      G.pricedCov (G.pricingOutput γ sp x) R g g ≤
          (b - G.pricedAvg (G.pricingOutput γ sp x) R g) *
            (G.pricedAvg (G.pricingOutput γ sp x) R g - a) ∧
        (G.pricedCov (G.pricingOutput γ sp x) R g g =
            (b - G.pricedAvg (G.pricingOutput γ sp x) R g) *
              (G.pricedAvg (G.pricingOutput γ sp x) R g - a) ↔
          ∀ p, G.pricingOutput γ sp x R p ≠ 0 → g p = a ∨ g p = b)) ∧
    0 ≤ (G.rowEntropy (G.pricingOutput γ sp x) R).toReal ∧
    AntitoneOn (fun α => G.rowRenyiEntropy (G.pricingOutput γ sp x) α R)
      (InformationTheory.renyiOrders fun p => (G.pricingOutput γ sp x R p).toReal) ∧
    (∀ a b : ℝ, a ∈ InformationTheory.renyiOrders
        (fun p => (G.pricingOutput γ sp x R p).toReal) → a ≤ b →
      b ∈ InformationTheory.renyiOrders fun p => (G.pricingOutput γ sp x R p).toReal) ∧
    (∀ α : ℝ, 1 < α →
      α ∈ InformationTheory.renyiOrders fun p => (G.pricingOutput γ sp x R p).toReal) ∧
    (∀ α : ℝ, α ≠ 1 →
      ((α ∈ InformationTheory.renyiOrders fun p => (G.pricingOutput γ sp x R p).toReal) ↔
        Summable fun p => ((sp R p).toReal / (G.prodCharge γ x p).toReal) ^ α)) ∧
    0 ≤ G.rowMinEntropy (G.pricingOutput γ sp x) R ∧
    (∀ α ∈ InformationTheory.renyiOrders fun p => (G.pricingOutput γ sp x R p).toReal,
      G.rowMinEntropy (G.pricingOutput γ sp x) R ≤
        G.rowRenyiEntropy (G.pricingOutput γ sp x) α R) ∧
    ∀ [Fintype (G.Production R)],
      G.rowRenyiEntropy (G.pricingOutput γ sp x) 0 R =
          Real.log (Fintype.card (G.Production R)) ∧
        (∀ α : ℝ, 0 < α →
          G.rowRenyiEntropy (G.pricingOutput γ sp x) α R ≤
              Real.log (Fintype.card (G.Production R)) ∧
            (G.rowRenyiEntropy (G.pricingOutput γ sp x) α R =
                Real.log (Fintype.card (G.Production R)) ↔
              ∀ p q : G.Production R, (G.prodCharge γ x p).toReal / (sp R p).toReal =
                (G.prodCharge γ x q).toReal / (sp R q).toReal)) ∧
        G.rowMinEntropy (G.pricingOutput γ sp x) R ≤
            Real.log (Fintype.card (G.Production R)) ∧
          (G.rowMinEntropy (G.pricingOutput γ sp x) R =
              Real.log (Fintype.card (G.Production R)) ↔
            ∀ p q : G.Production R, (G.prodCharge γ x p).toReal / (sp R p).toReal =
              (G.prodCharge γ x q).toReal / (sp R q).toReal) := by
  have hP0 := hx.toReal_pricingOutput_pos hsp (R := R)
  have hP1 := hx.hasSum_toReal_pricingOutput R
  have hQ : ∑' p, G.pricingOutput γ sp x R p = 1 :=
    tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)
  refine ⟨ruleLocalReadings hx hsp R,
    fun g a b hg => ⟨pricedCov_self_le_of_bounded hQ hg,
      pricedCov_self_eq_iff_ne_zero_of_bounded hQ hg⟩,
    ENNReal.toReal_nonneg, rowRenyiEntropy_antitoneOn hx hsp R,
    fun a b ha hab => InformationTheory.mem_renyiOrders_of_le hP0 hP1 ha hab,
    fun α hα => InformationTheory.mem_renyiOrders_of_one_lt hP0 hP1 hα,
    fun α hα => ⟨fun h => (summable_rpow_pricingOutput_iff hx hsp R α).1 h.1,
      fun h => ⟨(summable_rpow_pricingOutput_iff hx hsp R α).2 h, fun h1 => absurd h1 hα⟩⟩,
    rowMinEntropy_nonneg hx hsp R, fun α hα => rowMinEntropy_le_rowRenyiEntropy hx hsp hα,
    ⟨rowRenyiEntropy_zero _, fun α hα => rowRenyiEntropy_le_log_card hx hsp hα,
      rowMinEntropy_le_log_card hx hsp⟩⟩

end CountableSkeleton

end PricedGrammars
