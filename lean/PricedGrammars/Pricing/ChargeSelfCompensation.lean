/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ComponentLocality
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Pricing.ChargeRescale
import PricedGrammars.Pricing.ProductionChargeMonotonicity
import PricedGrammars.Solver.SolveSensitivity

/-!
# Self-compensation: how the chart answers a change of charge, from the ratio of two pricing outputs

The pricing output at a charge `γ`, a share vector `m` and a state `x` is
`P(q|R) = m_q·x(R) / (n_R·γ_x(q))`, with the production charge `γ_x(q) = γ(q) + Σ_S c_q(S)·x(S)`. At
two charges and two states over the same shares, the share and the production count cancel from the
ratio of the two outputs at a production: what is left is the growth of the state at the rule
divided by the growth of the production charge through the production.

Now keep the share vector `m` and replace a positive charge `γ` by a second positive charge `γ'`;
re-solve. Write `Γ̄`, `Γ̄′` for the from-zero solves at the two charges, `Γ̄(q)`,
`Γ̄′(q)` for the solved charges through a production `q`, and call `g(T) = Γ̄′(T)/Γ̄(T)` and
`g(q) = Γ̄′(q)/Γ̄(q)` the growth factors. The module shows that the chart answers a change of
charge through these growth factors alone: within a rule, probability moves from the productions
whose solved charge through them grew more than the rule's solved charge to those whose grew less.
The standing assumptions of this part are every rule productive, both
charges positive on every production and `m` a share vector.

## Main results

### The ratio of two pricing outputs

* `Skeleton.pricingOutput_div_pricingOutput` — on any skeleton, at any two charges and
  states and any shares, when `m_q`, `x(R)` and both production charges at `q` are nonzero:
  `P'(q|R)/P(q|R) = (x'(R)/x(R)) / (γ'_{x'}(q)/γ_x(q))`.

### Self-compensation of the chart

* `Skeleton.chart_div_chart` — `P′(q|R)/P(q|R) = g(R)/g(q)` at every production.
* `Skeleton.chargeGrowth_harmonicMean` — `1/g(R) = Σ_q P(q|R)/g(q)`: `g(R)` is the
  `P(·|R)`-weighted harmonic mean of the production growths; some production of `R` has
  `g(q) ≤ g(R)` and some `g(R) ≤ g(q)`, strictly when two productions of `R` differ in growth, and
  `g(R)` is the common value when they agree.
* `Skeleton.chart_lt_chart_iff_growth` — `P′(q|R) > P(q|R)` iff `g(q) < g(R)`, and
  `P′(q|R) < P(q|R)` iff `g(R) < g(q)`.
* `Skeleton.chart_div_chart_of_shares`, `Skeleton.chargeGrowth_harmonicMean_of_shareRow` — the row
  identity and the mean identity at one charge and two share vectors:
  `P′(r|T)/P(r|T) = (m′(r)/m(r))·g(T)/g(r)` at every production, and `1/g(T) = Σ_r P(r|T)/g(r)` at a
  rule where the two share vectors agree.
* `Skeleton.prodChargeGrowth_convex` — `g(q)` is a convex combination of `γ′(q)/γ(q)` and
  the growths of the referenced rules, with positive weight on `γ′(q)/γ(q)`; here `γ'` need not
  be positive.
* `Skeleton.chargeGrowth_bounds` — `g(T)` lies between the least and the largest ratio
  `γ′(q)/γ(q)` over the productions reachable from `T`; `g = 1` where nothing re-charged is
  reachable; `γ ≤ γ′` gives `g ≥ 1` everywhere.
* `Skeleton.chargeGrowth_selfCompensation` — when `γ ≤ γ′`: a production that is raised or
  leans on a raised part has `g(q) > 1`; in a rule with such a production, a production that
  reaches nothing re-charged gains probability and every production of largest growth loses it.
* `Skeleton.chargeGrowth_smul` — at `γ′ = a·γ` (`a > 0`), `g ≡ a` and the chart is unchanged.
* `Skeleton.prodChargeGrowth_le_prod_pow` — when `γ ≤ γ′`, a production whose charge is
  unchanged has `g(q) ≤ Π_S g(S)^{c_q(S)}`.
* `Skeleton.Derivation.chargeGrowth_mul_prob_chart_le` — when `γ ≤ γ′`, a derivation
  every production of which keeps its charge has `g(R)·P(t) ≤ P′(t)`, with `R` its root.
* Helpers: `Skeleton.harmonicMean_bounds` (a weighted harmonic mean lies between its
  extreme terms), `Skeleton.chargedLfp_le_of_le_on_reach` (monotonicity read on
  the reach of a rule), `Skeleton.chargedLfp_lt_of_reach_raised` (strict increase
  at a rule reaching a raised production), `Skeleton.prodChargeFun_le_of_charge_le`,
  `Skeleton.chart_pos_of_isShareVector`.

## Modeling decisions

* The chart is the pricing output at the from-zero solve (`Skeleton.chart`); only the
  charge changes, the share vector is held, and no probability is edited: every law compared here
  is the chart of a charge and a share vector.
* The output-ratio identity is stated at arbitrary states, not only at the from-zero solve, so
  that it applies to the chart and to outputs on other skeletons read at any state. The production
  charge is written through `Skeleton.prodChargeFun`, which is the production charge of
  the pricing output by definition; no positivity is assumed there, only the nonvanishing that the
  cancellation needs.
* "Reachable from `T`" is `Skeleton.Reach T`, which contains `T` itself; "re-charged" is
  `γ′(q) ≠ γ(q)` and "raised" is `γ(q) < γ′(q)`.
* The two charges are arbitrary positive charges: no shape of the change (one production, one
  component) is assumed. An admissible grammar supplies the standing assumptions through
  `Skeleton.IsAdmissibleGrammar.productive` and `Skeleton.IsAdmissibleGrammar.charge_pos`.

## Scope

* The output-ratio identity is algebraic: it says nothing about the sign or size of either
  output, and does not assume that `x` or `x'` is a fixed point. Its hypotheses `m_q ≠ 0`,
  `x(R) ≠ 0` and nonzero production charges cannot be dropped: with a zero denominator Lean's
  division returns `0` on one side only.
* Every growth result except `Skeleton.prodChargeGrowth_convex` needs both charges positive
  on every production; the convex identity needs only `γ` positive.
* The self-compensation clauses, the product bound and the derivation bound assume the charge is
  only raised (`γ ≤ γ′`); a change that raises some productions and lowers others is covered only
  by the row identity, the harmonic-mean identity, the gain/loss criterion and the bounds by the
  reached charge ratios.
* The bounds by the reached charge ratios are attained by some reachable production; they are not
  claimed strict.
-/

@[expose] public section
section PricingOutputRatio

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The ratio of two pricing outputs.** At charges `γ`, `γ'`, shares `m` and states `Γ`, `Γ'`,
at a production `q` of `R` with `m_q ≠ 0`, `Γ(R) ≠ 0` and nonzero production charges at both pairs,
the ratio `P'(q|R)/P(q|R)` is the growth `Γ'(R)/Γ(R)` of the rule divided by the growth of the
production charge through `q`. -/
theorem pricingOutput_div_pricingOutput (γ γ' m : G.ProdFun) (Γ Γ' : V → ℝ) {R : V}
    (q : G.Production R) (hm : m R q ≠ 0) (hΓ : Γ R ≠ 0)
    (hw : G.prodChargeFun γ Γ R q ≠ 0) (hw' : G.prodChargeFun γ' Γ' R q ≠ 0) :
    G.pricingOutput γ' m Γ' R q / G.pricingOutput γ m Γ R q =
      (Γ' R / Γ R) / (G.prodChargeFun γ' Γ' R q / G.prodChargeFun γ Γ R q) := by
  have hn : (G.n R : ℝ) ≠ 0 := by
    have : 0 < G.n R := Fintype.card_pos_iff.mpr ⟨q⟩
    exact_mod_cast this.ne'
  rw [pricingOutput_apply, pricingOutput_apply]
  change m R q * Γ' R / (G.n R * G.prodChargeFun γ' Γ' R q) /
      (m R q * Γ R / (G.n R * G.prodChargeFun γ Γ R q)) = _
  field_simp

end Skeleton

end PricedGrammars

end PricingOutputRatio

section ChargeGrowth

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A weighted harmonic mean lies between the extreme terms.** If `1/a = Σ P_i/x_i` with
positive weights summing to one and positive terms, then some term is at most `a` and some at
least `a`, both strictly when two terms differ, and `a` is the common value when all agree. -/
theorem harmonicMean_bounds {ι : Type*} [Fintype ι] {P x : ι → ℝ} {a : ℝ}
    (hP : ∀ i, 0 < P i) (hP1 : ∑ i, P i = 1) (hx : ∀ i, 0 < x i)
    (h : 1 / a = ∑ i, P i / x i) :
    (∃ i, x i ≤ a) ∧ (∃ i, a ≤ x i) ∧
      ((∃ i j, x i ≠ x j) → (∃ i, x i < a) ∧ ∃ i, a < x i) ∧
      ((∀ i j, x i = x j) → ∀ i, a = x i) := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    rw [hc, Finset.sum_empty] at hP1
    exact zero_ne_one hP1
  have ha : 0 < a :=
    one_div_pos.1 (h ▸ Finset.sum_pos (fun i _ => div_pos (hP i) (hx i)) hne)
  have hsa : ∑ i, P i / a = 1 / a := by rw [← Finset.sum_div, hP1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have : ∑ i, P i / x i < ∑ i, P i / a :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ => div_lt_div_of_pos_left (hP i) ha (hc i)
    linarith
  · by_contra hc
    push Not at hc
    have : ∑ i, P i / a < ∑ i, P i / x i :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ => div_lt_div_of_pos_left (hP i) (hx i) (hc i)
    linarith
  · rintro ⟨i, j, hij⟩
    constructor
    · by_contra hc
      push Not at hc
      have hle : ∀ k ∈ Finset.univ, P k / x k ≤ P k / a := fun k _ =>
        div_le_div_of_nonneg_left (hP k).le ha (hc k)
      have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (by linarith)
      have hk : ∀ k, x k = a := fun k => by
        have := heq k (Finset.mem_univ _)
        rw [div_eq_div_iff (hx k).ne' ha.ne'] at this
        exact (mul_left_cancel₀ (hP k).ne' this).symm
      exact hij ((hk i).trans (hk j).symm)
    · by_contra hc
      push Not at hc
      have hle : ∀ k ∈ Finset.univ, P k / a ≤ P k / x k := fun k _ =>
        div_le_div_of_nonneg_left (hP k).le (hx k) (hc k)
      have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (by linarith)
      have hk : ∀ k, x k = a := fun k => by
        have := heq k (Finset.mem_univ _)
        rw [div_eq_div_iff ha.ne' (hx k).ne'] at this
        exact mul_left_cancel₀ (hP k).ne' this
      exact hij ((hk i).trans (hk j).symm)
  · intro hall i
    have hs : ∑ k, P k / x k = 1 / x i := by
      rw [Finset.sum_congr rfl fun k _ => by rw [hall k i], ← Finset.sum_div, hP1]
    rw [hs] at h
    have := congrArg (fun t => 1 / t) h
    simpa using this

/-- **The row identity.** On a productive skeleton, at two positive charges `γ`,
`γ'` and a share vector `m`, the chart moves inversely to the growth of the solved charges
through the productions: `P′(q|R)/P(q|R) = g(R)/g(q)`, with `g(R) = Γ̄′(R)/Γ̄(R)` and
`g(q) = Γ̄′(q)/Γ̄(q)`. -/
theorem chart_div_chart (hpr : G.Productive) {γ γ' m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ') (hm : G.IsShareVector m)
    (R : V) (q : G.Production R) :
    G.chart γ' m R q / G.chart γ m R q =
      (G.chargedLfp γ' m R / G.chargedLfp γ m R) /
        (G.prodChargeFun γ' (G.chargedLfp γ' m) R q /
          G.prodChargeFun γ (G.chargedLfp γ m) R q) := by
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have h₂ := G.isShareAccounted_prodChargeFun hγ' hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ' hm.1 hpr)
  rw [chart_eq, chart_eq]
  exact G.pricingOutput_div_pricingOutput γ γ' m _ _ q (hm.1 R q).ne'
    (h₁.solvedCharge_pos R).ne' (h₁.prodSolvedCharge_pos R q).ne'
    (h₂.prodSolvedCharge_pos R q).ne'

/-- The chart of a positive charge and a share vector is strictly positive. Here `G` is productive.
-/
theorem chart_pos_of_isShareVector (hpr : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (R : V) (q : G.Production R) :
    0 < G.chart γ m R q := by
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  rw [chart_eq, pricingOutput_apply]
  exact div_pos (mul_pos (hm.1 R q) (h₁.solvedCharge_pos R))
    (mul_pos hn (h₁.prodSolvedCharge_pos R q))

/-- **A rule's growth is the chart-weighted harmonic mean of its productions' growths.** On a
productive skeleton, at two positive charges and a share vector,
`1/g(R) = Σ_q P(q|R)/g(q)`; hence some production of `R` has `g(q) ≤ g(R)` and some has
`g(R) ≤ g(q)`, both strictly when two productions of `R` differ in growth, and `g(R)` is the
common value when they all agree. -/
theorem chargeGrowth_harmonicMean (hpr : G.Productive) {γ γ' m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ') (hm : G.IsShareVector m)
    (R : V) :
    let g : V → ℝ := fun T => G.chargedLfp γ' m T / G.chargedLfp γ m T
    let gp : G.ProdFun := fun T q =>
      G.prodChargeFun γ' (G.chargedLfp γ' m) T q /
        G.prodChargeFun γ (G.chargedLfp γ m) T q
    1 / g R = ∑ q, G.chart γ m R q / gp R q ∧
      (∃ q, gp R q ≤ g R) ∧ (∃ q, g R ≤ gp R q) ∧
      ((∃ q q', gp R q ≠ gp R q') → (∃ q, gp R q < g R) ∧ ∃ q, g R < gp R q) ∧
      ((∀ q q', gp R q = gp R q') → ∀ q, g R = gp R q) := by
  intro g gp
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have h₂ := G.isShareAccounted_prodChargeFun hγ' hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ' hm.1 hpr)
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hW := h₁.solvedCharge_pos R
  have hW' := h₂.solvedCharge_pos R
  have hP := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm.1
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have hP1 : ∑ q, G.chart γ m R q = 1 := by rw [chart_eq]; exact hP.2 R
  have hgp : ∀ q, 0 < gp R q := fun q =>
    div_pos (h₂.prodSolvedCharge_pos R q) (h₁.prodSolvedCharge_pos R q)
  have hg : 0 < g R := div_pos hW' hW
  have hsum : ∑ q, m R q / G.prodChargeFun γ' (G.chargedLfp γ' m) R q =
      G.n R / G.chargedLfp γ' m R := by
    have hh := h₂.harmonic R
    have hS : 0 < ∑ q, m R q / G.prodChargeFun γ' (G.chargedLfp γ' m) R q :=
      Finset.sum_pos (fun q _ => div_pos (hm.1 R q) (h₂.prodSolvedCharge_pos R q))
        (Finset.univ_nonempty_iff.mpr
          (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero R))))
    rw [eq_div_iff hS.ne'] at hh
    field_simp
    linarith
  have hid : 1 / g R = ∑ q, G.chart γ m R q / gp R q := by
    have hterm : ∀ q, G.chart γ m R q / gp R q = G.chargedLfp γ m R / G.n R *
        (m R q / G.prodChargeFun γ' (G.chargedLfp γ' m) R q) := fun q => by
      have hw := h₁.prodSolvedCharge_pos R q
      have hw' := h₂.prodSolvedCharge_pos R q
      simp only [gp, chart_eq, pricingOutput_apply]
      change m R q * _ / (_ * G.prodChargeFun γ _ R q) / (_ / _) = _
      field_simp
    rw [Finset.sum_congr rfl fun q _ => hterm q, ← Finset.mul_sum, hsum]
    simp only [g]
    field_simp
  exact ⟨hid, harmonicMean_bounds (fun q => chart_pos_of_isShareVector hpr hγ hm R q) hP1
    hgp hid⟩

/-- **Who gains, who loses.** On a productive skeleton, at two positive charges and
a share vector, a production gains probability exactly when the solved charge through it grows
less than its rule's solved charge (`g(q) < g(R)`), and loses it exactly when it grows more. -/
theorem chart_lt_chart_iff_growth (hpr : G.Productive) {γ γ' m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ') (hm : G.IsShareVector m)
    (R : V) (q : G.Production R) :
    (G.chart γ m R q < G.chart γ' m R q ↔
      G.prodChargeFun γ' (G.chargedLfp γ' m) R q /
          G.prodChargeFun γ (G.chargedLfp γ m) R q <
        G.chargedLfp γ' m R / G.chargedLfp γ m R) ∧
    (G.chart γ' m R q < G.chart γ m R q ↔
      G.chargedLfp γ' m R / G.chargedLfp γ m R <
        G.prodChargeFun γ' (G.chargedLfp γ' m) R q /
          G.prodChargeFun γ (G.chargedLfp γ m) R q) := by
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have h₂ := G.isShareAccounted_prodChargeFun hγ' hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ' hm.1 hpr)
  have hP := chart_pos_of_isShareVector hpr hγ hm R q
  have hgp : 0 < G.prodChargeFun γ' (G.chargedLfp γ' m) R q /
      G.prodChargeFun γ (G.chargedLfp γ m) R q :=
    div_pos (h₂.prodSolvedCharge_pos R q) (h₁.prodSolvedCharge_pos R q)
  have hdiv := chart_div_chart hpr hγ hγ' hm R q
  constructor
  · rw [← one_lt_div hP, hdiv, one_lt_div hgp]
  · rw [← div_lt_one hP, hdiv, div_lt_one hgp]

/-- **The cushion.** On a productive skeleton, at a positive charge `γ`, any second
charge `γ'` and a share vector, the growth `g(q) = Γ̄′(q)/Γ̄(q)` of a production is the convex
combination `(γ(q)/Γ̄(q))·(γ′(q)/γ(q)) + Σ_S (c_q(S)·Γ̄(S)/Γ̄(q))·g(S)`: the weights sum to one,
the weight on the production's own charge ratio is positive and the others are nonnegative. -/
theorem prodChargeGrowth_convex (hpr : G.Productive) {γ γ' m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (T : V) (q : G.Production T) :
    G.prodChargeFun γ' (G.chargedLfp γ' m) T q /
        G.prodChargeFun γ (G.chargedLfp γ m) T q =
      γ T q / G.prodChargeFun γ (G.chargedLfp γ m) T q * (γ' T q / γ T q) +
        ∑ S, (G.mult T q S : ℝ) * G.chargedLfp γ m S /
          G.prodChargeFun γ (G.chargedLfp γ m) T q *
            (G.chargedLfp γ' m S / G.chargedLfp γ m S) ∧
    γ T q / G.prodChargeFun γ (G.chargedLfp γ m) T q +
        ∑ S, (G.mult T q S : ℝ) * G.chargedLfp γ m S /
          G.prodChargeFun γ (G.chargedLfp γ m) T q = 1 ∧
    0 < γ T q / G.prodChargeFun γ (G.chargedLfp γ m) T q ∧
    ∀ S, 0 ≤ (G.mult T q S : ℝ) * G.chargedLfp γ m S /
      G.prodChargeFun γ (G.chargedLfp γ m) T q := by
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have hΓp := h₁.prodSolvedCharge_pos T q
  have hW := h₁.solvedCharge_pos
  have hγq := hγ T q
  set Γp := G.prodChargeFun γ (G.chargedLfp γ m) T q with hΓp_def
  refine ⟨?_, ?_, div_pos hγq hΓp, fun S => div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (hW S).le) hΓp.le⟩
  · have h1 : γ T q / Γp * (γ' T q / γ T q) = γ' T q / Γp := by field_simp
    have h2 : ∀ S, (G.mult T q S : ℝ) * G.chargedLfp γ m S / Γp *
        (G.chargedLfp γ' m S / G.chargedLfp γ m S) =
          (G.mult T q S : ℝ) * G.chargedLfp γ' m S / Γp := fun S => by
      have := (hW S).ne'
      field_simp
    rw [h1, Finset.sum_congr rfl fun S _ => h2 S, ← Finset.sum_div, ← add_div,
      ← prodChargeFun_apply]
  · rw [← Finset.sum_div, ← add_div, ← prodChargeFun_apply, ← hΓp_def, div_self hΓp.ne']

/-- **Growth is bounded by the charge ratios reached.** On a productive skeleton, at
two positive charges `γ`, `γ'` and a share vector: at every rule `T`, `g(T)` lies between the
least and the largest ratio `γ′(q)/γ(q)` over the productions `q` of the rules reachable from `T`
(each bound attained by such a production); `g = 1` at every rule and every production from
which no production with `γ′(q) ≠ γ(q)` is reachable; and `γ ≤ γ′` gives `g ≥ 1` at every rule
and production. -/
theorem chargeGrowth_bounds (hpr : G.Productive) {γ γ' m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ') (hm : G.IsShareVector m) :
    let Γ := G.chargedLfp γ m
    let Γ' := G.chargedLfp γ' m
    let g : V → ℝ := fun T => Γ' T / Γ T
    let gp : G.ProdFun := fun T q => G.prodChargeFun γ' Γ' T q / G.prodChargeFun γ Γ T q
    (∀ T, (∃ U, ∃ q : G.Production U, G.Reach T U ∧ γ' U q / γ U q ≤ g T) ∧
      ∃ U, ∃ q : G.Production U, G.Reach T U ∧ g T ≤ γ' U q / γ U q) ∧
    (∀ T, (∀ U (q : G.Production U), G.Reach T U → γ' U q = γ U q) → g T = 1) ∧
    (∀ T (q : G.Production T), γ' T q = γ T q →
      (∀ S, G.mult T q S ≠ 0 → ∀ U (q' : G.Production U), G.Reach S U → γ' U q' = γ U q') →
        gp T q = 1) ∧
    ((∀ U (q : G.Production U), γ U q ≤ γ' U q) → (∀ T, 1 ≤ g T) ∧ ∀ T (q : G.Production T), 1 ≤ gp
        T q) := by
  intro Γ Γ' g gp
  classical
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have hΓ : ∀ S, 0 < Γ S := h₁.solvedCharge_pos
  have hw : ∀ T (q : G.Production T), 0 < G.prodChargeFun γ Γ T q := h₁.prodSolvedCharge_pos
  have hsmul : ∀ {c : ℝ}, 0 < c → ∀ T, G.chargedLfp (c • γ) m T = c * Γ T :=
    fun hc T => congrFun (ChargeRescale.chargedLfp_smul G γ m hc.le) T
  have hsγ : ∀ {c : ℝ}, 0 < c → G.IsPositiveCharge (c • γ) := fun hc U q => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos hc (hγ U q)
  refine ⟨fun T => ?_, fun T hT => ?_, fun T q hq hS => ?_, fun hup => ?_⟩
  · let s := (Finset.univ : Finset ((U : V) × G.Production U)).filter (fun x => G.Reach T x.1)
    have hq0 : Nonempty (G.Production T) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero T))
    obtain ⟨q0⟩ := hq0
    have hs : s.Nonempty := ⟨⟨T, q0⟩, by simp [s, CountFlow.UsedReaches.refl]⟩
    have hr : ∀ x : (U : V) × G.Production U, 0 < γ' x.1 x.2 / γ x.1 x.2 := fun x =>
      div_pos (hγ' _ _) (hγ _ _)
    obtain ⟨x0, hx0, hmin⟩ := s.exists_min_image (fun x => γ' x.1 x.2 / γ x.1 x.2) hs
    obtain ⟨x1, hx1, hmax⟩ := s.exists_max_image (fun x => γ' x.1 x.2 / γ x.1 x.2) hs
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hx1 hmin hmax
    refine ⟨⟨x0.1, x0.2, hx0, ?_⟩, ⟨x1.1, x1.2, hx1, ?_⟩⟩
    · have hle := chargedLfp_le_of_le_on_reach hpr (hsγ (hr x0)) hγ' hm.1
        (T := T) fun U hU q => by
          have := hmin ⟨U, q⟩ hU
          simp only [Pi.smul_apply, smul_eq_mul]
          exact (le_div_iff₀ (hγ U q)).mp this
      rw [hsmul (hr x0)] at hle
      exact (le_div_iff₀ (hΓ T)).mpr hle
    · have hle := chargedLfp_le_of_le_on_reach hpr hγ' (hsγ (hr x1)) hm.1
        (T := T) fun U hU q => by
          have := hmax ⟨U, q⟩ hU
          simp only [Pi.smul_apply, smul_eq_mul]
          exact (div_le_iff₀ (hγ U q)).mp this
      rw [hsmul (hr x1)] at hle
      exact (div_le_iff₀ (hΓ T)).mpr hle
  · have : Γ' T = Γ T := chargedLfp_congr_reach (fun U hU q => hT U q hU)
      (fun _ _ _ => rfl)
    simp only [g, this, div_self (hΓ T).ne']
  · have heq : G.prodChargeFun γ' Γ' T q = G.prodChargeFun γ Γ T q := by
      rw [prodChargeFun_apply, prodChargeFun_apply, hq]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hm0 : G.mult T q S = 0
      · simp [hm0]
      · have : Γ' S = Γ S := chargedLfp_congr_reach
          (fun U hU q' => hS S hm0 U q' hU) (fun _ _ _ => rfl)
        rw [this]
    simp only [gp, heq, div_self (hw T q).ne']
  · have hmono := SolveSensitivity.chargedLfp_mono_charge hpr hγ hγ' hm.1 hup
    refine ⟨fun T => (one_le_div (hΓ T)).mpr (hmono T), fun T q => ?_⟩
    exact (one_le_div (hw T q)).mpr (prodChargeFun_le_of_charge_le hpr hγ hγ' hm.1 hup T q)

/-- **Self-compensation.** On a productive skeleton, at a share vector and positive
charges with `γ ≤ γ′` (the charge only raised): every production that is itself raised or
references a rule from which a raised production is reachable has `g(q) > 1`; and in a rule with
such a production and another production `q'` that is not re-charged and references only rules
from which nothing re-charged is reachable, `q'` gains probability and every production of the
rule with the largest growth loses it. -/
theorem chargeGrowth_selfCompensation (hpr : G.Productive)
    {γ γ' m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ')
    (hm : G.IsShareVector m) (hup : ∀ U (q : G.Production U), γ U q ≤ γ' U q) :
    let Γ := G.chargedLfp γ m
    let Γ' := G.chargedLfp γ' m
    let gp : G.ProdFun := fun T q => G.prodChargeFun γ' Γ' T q / G.prodChargeFun γ Γ T q
    (∀ T (q : G.Production T),
      (γ T q < γ' T q ∨
        ∃ S, G.mult T q S ≠ 0 ∧ ∃ U, ∃ q' : G.Production U, G.Reach S U ∧ γ U q' < γ' U q') →
      1 < gp T q) ∧
    ∀ T (q q' : G.Production T),
      (γ T q < γ' T q ∨
        ∃ S, G.mult T q S ≠ 0 ∧ ∃ U, ∃ q'' : G.Production U, G.Reach S U ∧ γ U q'' < γ' U q'') →
      γ' T q' = γ T q' →
      (∀ S, G.mult T q' S ≠ 0 → ∀ U (q'' : G.Production U), G.Reach S U → γ' U q'' = γ U q'') →
      G.chart γ m T q' < G.chart γ' m T q' ∧
        ∀ q'' : G.Production T, (∀ q''' : G.Production T, gp T q''' ≤ gp T q'') →
          G.chart γ' m T q'' < G.chart γ m T q'' := by
  intro Γ Γ' gp
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have hw : ∀ T (q : G.Production T), 0 < G.prodChargeFun γ Γ T q := h₁.prodSolvedCharge_pos
  have hΓ : ∀ S, 0 < Γ S := h₁.solvedCharge_pos
  have hmono := SolveSensitivity.chargedLfp_mono_charge hpr hγ hγ' hm.1 hup
  have hlt : ∀ T (q : G.Production T),
      (γ T q < γ' T q ∨
        ∃ S, G.mult T q S ≠ 0 ∧ ∃ U, ∃ q' : G.Production U, G.Reach S U ∧ γ U q' < γ' U q') →
      G.prodChargeFun γ Γ T q < G.prodChargeFun γ' Γ' T q := by
    intro T q hq
    rw [prodChargeFun_apply, prodChargeFun_apply]
    have hsle : ∀ S ∈ Finset.univ, (G.mult T q S : ℝ) * Γ S ≤ (G.mult T q S : ℝ) * Γ' S :=
      fun S _ => mul_le_mul_of_nonneg_left (hmono S) (Nat.cast_nonneg _)
    rcases hq with hq | ⟨S, hS, U, q', hSU, hq'⟩
    · exact add_lt_add_of_lt_of_le hq (Finset.sum_le_sum hsle)
    · refine add_lt_add_of_le_of_lt (hup T q) (Finset.sum_lt_sum hsle ⟨S, Finset.mem_univ _, ?_⟩)
      have hpos : (0 : ℝ) < G.mult T q S := by exact_mod_cast Nat.pos_of_ne_zero hS
      exact mul_lt_mul_of_pos_left
        (chargedLfp_lt_of_reach_raised hpr hγ hγ' hm hup hSU q' hq') hpos
  have hgp1 : ∀ T (q : G.Production T),
      (γ T q < γ' T q ∨
        ∃ S, G.mult T q S ≠ 0 ∧ ∃ U, ∃ q' : G.Production U, G.Reach S U ∧ γ U q' < γ' U q') →
      1 < gp T q := fun T q hq => (one_lt_div (hw T q)).mpr (hlt T q hq)
  refine ⟨hgp1, fun T q q' hq hq'γ hq'S => ?_⟩
  have hbounds := chargeGrowth_bounds hpr hγ hγ' hm
  have hq'1 : gp T q' = 1 := hbounds.2.2.1 T q' hq'γ hq'S
  have hgT : 1 < Γ' T / Γ T := by
    have := mul_chargedLfp_lt_of_prodChargeFun hpr hγ hγ' hm one_pos T
      (fun r => by rw [one_mul]; exact prodChargeFun_le_of_charge_le hpr hγ hγ' hm.1 hup T r)
      ⟨q, by rw [one_mul]; exact hlt T q hq⟩
    rw [one_mul] at this
    exact (one_lt_div (hΓ T)).mpr this
  have hiff := chart_lt_chart_iff_growth hpr hγ hγ' hm T
  have hq'lt : gp T q' < Γ' T / Γ T := by rw [hq'1]; exact hgT
  refine ⟨(hiff q').1.mpr hq'lt, fun q'' hmax => ?_⟩
  have hmean := chargeGrowth_harmonicMean hpr hγ hγ' hm T
  have hne : ∃ a b : G.Production T, gp T a ≠ gp T b :=
    ⟨q, q', by rw [hq'1]; exact (hgp1 T q hq).ne'⟩
  obtain ⟨q₀, hq₀⟩ := (hmean.2.2.2.1 hne).2
  exact (hiff q'').2.mpr (hq₀.trans_le (hmax q₀))

/-- **The equality case: a rescaled charge.** On a productive skeleton, at a positive
charge `γ`, a share vector and `a > 0`, the charge `a • γ` has growth `a` at every rule and every
production, and the same chart as `γ`. -/
theorem chargeGrowth_smul (hpr : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {a : ℝ} (ha : 0 < a) :
    let Γ := G.chargedLfp γ m
    let Γ' := G.chargedLfp (a • γ) m
    (∀ T, Γ' T / Γ T = a) ∧
    (∀ T (q : G.Production T),
      G.prodChargeFun (a • γ) Γ' T q / G.prodChargeFun γ Γ T q = a) ∧
    G.chart (a • γ) m = G.chart γ m := by
  intro Γ Γ'
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have hΓ' : ∀ T, Γ' T = a * Γ T := fun T =>
    congrFun (ChargeRescale.chargedLfp_smul G γ m ha.le) T
  refine ⟨fun T => ?_, fun T q => ?_, ChargeRescale.chart_smul G γ m ha⟩
  · rw [hΓ', mul_div_assoc, div_self (h₁.solvedCharge_pos T).ne', mul_one]
  · have hw := (h₁.prodSolvedCharge_pos T q).ne'
    have : G.prodChargeFun (a • γ) Γ' T q = a * G.prodChargeFun γ Γ T q := by
      rw [prodChargeFun_apply, prodChargeFun_apply, mul_add, Finset.mul_sum]
      simp only [hΓ', Pi.smul_apply, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [this, mul_div_assoc, div_self hw, mul_one]

/-- **The product cushion.** On a productive skeleton, at two positive charges `γ ≤ γ'`
and a share vector, the growth `g(q) = Γ̄′(q)/Γ̄(q)` through a production whose charge is
unchanged is at most `Π_S g(S)^{c_q(S)}`, the product of the growths of the referenced rules. -/
theorem prodChargeGrowth_le_prod_pow {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (hpr : G.Productive)
    {γ γ' m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ')
    (hm : G.IsShareVector m) (hle : ∀ (U : V) (q : G.Production U), γ U q ≤ γ' U q) (T : V) (q :
        G.Production T)
    (hq : γ' T q = γ T q) : G.prodChargeFun γ' (G.chargedLfp γ' m) T q /
    G.prodChargeFun γ (G.chargedLfp γ m) T q ≤ ∏ S, (G.chargedLfp γ' m S /
    G.chargedLfp γ m S) ^ G.mult T q S := by
  obtain ⟨hconv, hsum, hapos, hnn⟩ := G.prodChargeGrowth_convex hpr (γ' := γ') hγ hm T q
  have hg := ((G.chargeGrowth_bounds hpr hγ hγ' hm).2.2.2 hle).1
  simp only at hg
  have hratio : γ' T q / γ T q = 1 := by rw [hq]; exact div_self (hγ T q).ne'
  rw [hconv, hratio, mul_one]
  set Γp := G.prodChargeFun γ (G.chargedLfp γ m) T q
  set Γ := G.chargedLfp γ m
  set Γ' := G.chargedLfp γ' m
  have hsum_le : ∑ S, (G.mult T q S : ℝ) * Γ S / Γp ≤ 1 := by linarith
  have hb : ∀ S, (G.mult T q S : ℝ) * Γ S / Γp * (Γ' S / Γ S - 1) ≤
      (G.mult T q S : ℝ) * (Γ' S / Γ S - 1) := by
    intro S
    have h1 : 0 ≤ Γ' S / Γ S - 1 := by linarith [hg S]
    apply mul_le_mul_of_nonneg_right _ h1
    rcases Nat.eq_zero_or_pos (G.mult T q S) with h0 | hpos
    · simp [h0]
    · have hS : (G.mult T q S : ℝ) * Γ S / Γp ≤ ∑ S', (G.mult T q S' : ℝ) * Γ S' / Γp :=
        Finset.single_le_sum (f := fun S' => (G.mult T q S' : ℝ) * Γ S' / Γp)
          (fun S' _ => hnn S') (Finset.mem_univ S)
      have : (1 : ℝ) ≤ G.mult T q S := by exact_mod_cast hpos
      linarith
  have hbern := Finset.one_add_sum_mul_le_prod_pow
    (z := fun S => Γ' S / Γ S - 1) (fun S => by linarith [hg S]) (G.mult T q)
  simp only [add_sub_cancel] at hbern
  calc γ T q / Γp + ∑ S, (G.mult T q S : ℝ) * Γ S / Γp * (Γ' S / Γ S)
      = 1 + ∑ S, (G.mult T q S : ℝ) * Γ S / Γp * (Γ' S / Γ S - 1) := by
        have : γ T q / Γp = 1 - ∑ S, (G.mult T q S : ℝ) * Γ S / Γp := by linarith
        rw [this]
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        ring
    _ ≤ 1 + ∑ S, (G.mult T q S : ℝ) * (Γ' S / Γ S - 1) := by
        linarith [Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) => hb S]
    _ ≤ _ := hbern

/-- **The telescoped row identity.** On a productive skeleton, at two positive charges
`γ ≤ γ'` and a share vector, a derivation every production of which keeps its charge has
`g(R)·P(t) ≤ P′(t)`, with `g(R) = Γ̄′(R)/Γ̄(R)` the growth at its root and `P`, `P′` the charts. -/
theorem Derivation.chargeGrowth_mul_prob_chart_le (hpr : G.Productive)
    {γ γ' m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ')
    (hm : G.IsShareVector m) (hle : ∀ (U : V) (q : G.Production U), γ U q ≤ γ' U q)
    {R : V} (t : G.Derivation R)
    (heq : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∈ t.uses → γ' T q = γ T q)
        :
    G.chargedLfp γ' m R / G.chargedLfp γ m R * t.prob (G.chart γ m) ≤
      t.prob (G.chart γ' m) := by
  have hg := (G.chargeGrowth_bounds hpr hγ hγ' hm).2.2.2 hle
  simp only at hg
  induction t with
  | @node R p ch ih =>
    have hmem : ∀ c : (Σ S : V, Fin (G.mult R p S)), ∀ T (q : G.Production T),
        (⟨T, q⟩ : (T : V) × G.Production T) ∈ (ch c.1 c.2).uses →
          (⟨T, q⟩ : (T : V) × G.Production T) ∈ (Derivation.node p ch).uses := by
      intro c T q h
      rw [Derivation.uses_node]
      exact Multiset.mem_cons_of_mem (Multiset.mem_sum.2 ⟨c, Finset.mem_univ _, h⟩)
    have hroot : γ' R p = γ R p :=
      heq R p (by rw [Derivation.uses_node]; exact Multiset.mem_cons_self _ _)
    have hchild := fun c : (Σ S : V, Fin (G.mult R p S)) =>
      ih c.1 c.2 (fun T q h => heq T q (hmem c T q h))
    rw [Derivation.prob_node, Derivation.prob_node]
    set Γ := G.chargedLfp γ m
    set Γ' := G.chargedLfp γ' m
    have hP0 : ∀ c : (Σ S : V, Fin (G.mult R p S)), 0 ≤ (ch c.1 c.2).prob (G.chart γ m) :=
      fun c => Derivation.prob_nonneg
        (fun T q => (chart_pos_of_isShareVector hpr hγ hm T q).le) _
    have hprod : (∏ S, (Γ' S / Γ S) ^ G.mult R p S) *
        ∏ c : (Σ S : V, Fin (G.mult R p S)), (ch c.1 c.2).prob (G.chart γ m) ≤
          ∏ c : (Σ S : V, Fin (G.mult R p S)), (ch c.1 c.2).prob (G.chart γ' m) := by
      rw [← Finset.prod_sigma_eq_prod_pow (G.mult R p) (fun S => Γ' S / Γ S),
        ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod
        (fun c _ => mul_nonneg (by linarith [hg.1 c.1]) (hP0 c)) (fun c _ => hchild c)
    have hcush := prodChargeGrowth_le_prod_pow hpr hγ hγ' hm hle R p hroot
    have hrow := chart_div_chart hpr hγ hγ' hm R p
    have hA := chart_pos_of_isShareVector hpr hγ hm R p
    have hA' := chart_pos_of_isShareVector hpr hγ' hm R p
    have hgp := hg.2 R p
    set gp := G.prodChargeFun γ' Γ' R p / G.prodChargeFun γ Γ R p
    have hgp0 : 0 < gp := lt_of_lt_of_le one_pos hgp
    have hA'eq : G.chart γ' m R p * gp = Γ' R / Γ R * G.chart γ m R p := by
      rw [div_eq_iff hA.ne'] at hrow
      rw [hrow]; field_simp; rfl
    have hprod0 : 0 ≤ ∏ c : (Σ S : V, Fin (G.mult R p S)), (ch c.1 c.2).prob (G.chart γ m) :=
      Finset.prod_nonneg fun c _ => hP0 c
    calc Γ' R / Γ R * (G.chart γ m R p *
          ∏ c : (Σ S : V, Fin (G.mult R p S)), (ch c.1 c.2).prob (G.chart γ m))
        = G.chart γ' m R p * gp *
          ∏ c : (Σ S : V, Fin (G.mult R p S)), (ch c.1 c.2).prob (G.chart γ m) := by
          rw [hA'eq]; ring
      _ ≤ G.chart γ' m R p * (∏ S, (Γ' S / Γ S) ^ G.mult R p S) *
          ∏ c : (Σ S : V, Fin (G.mult R p S)), (ch c.1 c.2).prob (G.chart γ m) := by
          gcongr
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod hA'.le

/-- **The row identity at two share vectors.** On a productive skeleton, at a
positive charge and share vectors `m`, `m'`, at every production
`P′(r|T)/P(r|T) = (m′(r)/m(r))·g(T)/g(r)`, with `g(T) = Γ̄′(T)/Γ̄(T)` and `g(r) = Γ̄′(r)/Γ̄(r)`
the growth factors from the pricing at `(γ, m)` to the pricing at `(γ, m')`. -/
theorem chart_div_chart_of_shares {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {γ m m' : G.ProdFun} (hpr : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (hm' : G.IsShareVector m') (T : V) (r : G.Production T) : G.chart γ m'
    T r / G.chart γ m T r = m' T r / m T r * (G.chargedLfp γ m' T / G.chargedLfp γ
    m T / (G.prodChargeFun γ (G.chargedLfp γ m') T r / G.prodChargeFun γ
    (G.chargedLfp γ m) T r)) := by
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have h₂ := G.isShareAccounted_prodChargeFun hγ hm'
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm'.1 hpr)
  have hn : (0 : ℝ) < G.n T := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero T)
  have hw := h₁.prodSolvedCharge_pos T r
  have hw' := h₂.prodSolvedCharge_pos T r
  have hW := h₁.solvedCharge_pos T
  have hW' := h₂.solvedCharge_pos T
  have hmr := hm.1 T r
  have hmr' := hm'.1 T r
  simp only [chart_eq, pricingOutput_apply]
  change m' T r * _ / (_ * G.prodChargeFun γ _ T r) / (m T r * _ / (_
      * G.prodChargeFun γ _ T r)) = _
  field_simp

/-- **The mean identity at a row the two share vectors share.** On a productive skeleton,
at a positive charge and share vectors `m`, `m'` equal on the row of `T`,
`1/g(T) = Σ_r P(r|T)/g(r)`, with the growth factors from `(γ, m)` to `(γ, m')`. -/
theorem chargeGrowth_harmonicMean_of_shareRow {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ m m' : G.ProdFun} (hpr : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (hm' : G.IsShareVector m') (T : V)
    (hrow : ∀ (r : G.Production T), m' T r = m T r) : (1 : ℝ) / (G.chargedLfp γ m' T /
    G.chargedLfp γ m T) = ∑ r, G.chart γ m T r / (G.prodChargeFun γ
    (G.chargedLfp γ m') T r / G.prodChargeFun γ (G.chargedLfp γ m) T r) := by
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have h₂ := G.isShareAccounted_prodChargeFun hγ hm'
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm'.1 hpr)
  have hn : (0 : ℝ) < G.n T := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero T)
  have hW := h₁.solvedCharge_pos T
  have hW' := h₂.solvedCharge_pos T
  have hsum : ∑ r, m T r / G.prodChargeFun γ (G.chargedLfp γ m') T r =
      G.n T / G.chargedLfp γ m' T := by
    have hh := h₂.harmonic T
    have hS : 0 < ∑ r, m' T r / G.prodChargeFun γ (G.chargedLfp γ m') T r :=
      Finset.sum_pos (fun r _ => div_pos (hm'.1 T r) (h₂.prodSolvedCharge_pos T r))
        (Finset.univ_nonempty_iff.mpr
          (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero T))))
    rw [eq_div_iff hS.ne'] at hh
    rw [Finset.sum_congr rfl fun r _ => by rw [← hrow r]]
    field_simp
    linarith
  have hterm : ∀ r, G.chart γ m T r / (G.prodChargeFun γ (G.chargedLfp γ m') T r /
      G.prodChargeFun γ (G.chargedLfp γ m) T r) = G.chargedLfp γ m T /
        G.n T * (m T r / G.prodChargeFun γ (G.chargedLfp γ m') T r) := fun r => by
    have hw := h₁.prodSolvedCharge_pos T r
    have hw' := h₂.prodSolvedCharge_pos T r
    simp only [chart_eq, pricingOutput_apply]
    change m T r * _ / (_ * G.prodChargeFun γ _ T r) / (_ / _) = _
    field_simp
  rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum, hsum]
  field_simp

end Skeleton

end PricedGrammars

end ChargeGrowth
