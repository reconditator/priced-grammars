/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ConductanceSeries

/-!
# The conductance series read through one chosen reference

The conductance series counts a production through its most conductive reference: the term
`c_{k+1}(R) = Σ_p m_p · sup_S c_k(S)/c_p(S)` takes the supremum over the rules `S` the production
refers to. Reading every production through ONE chosen reference `σ(R, p)` instead gives the terms
`c^σ_{k+1}(R) = Σ_p m_p · c^σ_k(σ(R, p))/c_p(σ(R, p))`, with the same first term. These terms are at
most the conductance terms, so the series read through `σ` is at least the conductance series: it
diverges wherever the conductance series does.

## Main definitions

* `PricedGrammars.CountableSkeleton.conductanceTermThrough` — the term `c^σ_k(R)` read through the
  references chosen by `σ`.
* `PricedGrammars.CountableSkeleton.conductanceSeriesThrough` — the series `Σ_k 1/c^σ_k(R)`.

## Main results

* `PricedGrammars.CountableSkeleton.conductanceTermThrough_le_conductanceTerm` — `c^σ_k ≤ c_k` at
  every rule and every `k`, for every choice `σ`.
* `PricedGrammars.CountableSkeleton.conductanceSeries_le_conductanceSeriesThrough`,
  `PricedGrammars.CountableSkeleton.conductanceSeriesThrough_eq_top_of_conductanceSeries_eq_top`
  — the series read through `σ` is at least the conductance series, and diverges where it diverges.

## Modeling decisions

* The choice `σ` is any function from productions to rules. A production whose chosen rule it does
  not refer to (`c_p(σ(R, p)) = 0`), in particular a production with no reference, contributes `0`
  to `c^σ_{k+1}`, as a production with no reference contributes `0` to `c_{k+1}`.
* Values are in `[0, ∞]`, with the conventions of
  `PricedGrammars.CountableSkeleton.conductanceTerm`.

## Scope

* Only the comparison with the conductance series is proved here.

## Tags

conductance series, reference, selection, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*}

/-- **The terms of the conductance series read through chosen references**: `c^σ_0(R)` is the
first conductance term `Σ_p m_p/γ(p)`, and `c^σ_{k+1}(R) = Σ_p m_p · c^σ_k(σ(R, p))/c_p(σ(R, p))`,
a production contributing `0` when it does not refer to its chosen rule `σ(R, p)`. -/
def conductanceTermThrough (G : CountableSkeleton V) (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (σ : ∀ R, G.Production R → V) : ℕ → V → ℝ≥0∞
  | 0 => fun R => ∑' p, m R p / (γ R p : ℝ≥0∞)
  | k + 1 => fun R => ∑' p, m R p *
      if G.mult R p (σ R p) = 0 then 0
      else conductanceTermThrough G γ m σ k (σ R p) / (G.mult R p (σ R p) : ℝ≥0∞)

/-- **The conductance series read through chosen references**: `Σ_k 1/c^σ_k(R)` in `[0, ∞]`. -/
def conductanceSeriesThrough (G : CountableSkeleton V) (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (σ : ∀ R, G.Production R → V) (R : V) : ℝ≥0∞ :=
  ∑' k, (G.conductanceTermThrough γ m σ k R)⁻¹

variable {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {σ : ∀ R, G.Production R → V}

/-- The first term read through chosen references is the first conductance term. -/
theorem conductanceTermThrough_zero (R : V) :
    G.conductanceTermThrough γ m σ 0 R = ∑' p, m R p / (γ R p : ℝ≥0∞) := rfl

/-- The recursion of the terms read through chosen references. -/
theorem conductanceTermThrough_succ (k : ℕ) (R : V) :
    G.conductanceTermThrough γ m σ (k + 1) R = ∑' p, m R p *
      if G.mult R p (σ R p) = 0 then 0
      else G.conductanceTermThrough γ m σ k (σ R p) / (G.mult R p (σ R p) : ℝ≥0∞) := rfl

/-- **Read through chosen references, the terms are at most the conductance terms**: one chosen
reference conducts at most as much as the most conductive one. -/
theorem conductanceTermThrough_le_conductanceTerm (k : ℕ) (R : V) :
    G.conductanceTermThrough γ m σ k R ≤ G.conductanceTerm γ m k R := by
  induction k generalizing R with
  | zero => exact le_rfl
  | succ k ih =>
    rw [conductanceTermThrough_succ, conductanceTerm_succ]
    refine ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl ?_
    split_ifs with h
    · exact bot_le
    · exact le_iSup₂_of_le (f := fun S (_ : G.mult R p S ≠ 0) =>
        G.conductanceTerm γ m k S / (G.mult R p S : ℝ≥0∞)) (σ R p) h
        (ENNReal.div_le_div_right (ih _) _)

/-- **The series read through chosen references is at least the conductance series.** -/
theorem conductanceSeries_le_conductanceSeriesThrough (R : V) :
    G.conductanceSeries γ m R ≤ G.conductanceSeriesThrough γ m σ R :=
  ENNReal.tsum_le_tsum fun k =>
    ENNReal.inv_le_inv.mpr (conductanceTermThrough_le_conductanceTerm k R)

/-- Where the conductance series diverges, the series read through any choice of references
diverges. -/
theorem conductanceSeriesThrough_eq_top_of_conductanceSeries_eq_top {R : V}
    (h : G.conductanceSeries γ m R = ⊤) : G.conductanceSeriesThrough γ m σ R = ⊤ :=
  top_le_iff.mp (h ▸ conductanceSeries_le_conductanceSeriesThrough R)

end CountableSkeleton

end PricedGrammars
