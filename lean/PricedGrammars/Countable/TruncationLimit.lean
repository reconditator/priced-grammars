/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.TruncationBrackets

/-!
# What the truncation brackets close on

The iterates from zero `Φ_m^n(0)` increase to the least fixed point `Γ̄_m` under the positive rule
floor (RF). At a positive charge and a closed share profile, where `Γ̄_m` is finite, `Γ̄_m` is the
expected charge of its pricing output plus the harmonic part `𝔥`; so the iterates from zero converge
to that sum, and where the harmonic part is not zero their limit lies strictly above the expected
charge of the output law: the brackets close on the solved charge, not on the law's expected charge.

A two-sided bracket of `Γ̄_m` at a rule is obtained from finitely many evaluations: at every `n`,
`Φ_m^n(0) ≤ Γ̄_m ≤ Φ_m^n(y)` for every supersolution `y`.

## Main results

* `CountableSkeleton.iterate_zero_le_chargedLfp_le_iterate` — at every `n` and every
  supersolution `y`, `Φ_m^n(0) ≤ Γ̄_m ≤ Φ_m^n(y)`; no other hypothesis.
* `CountableSkeleton.tendsto_iterate_zero_expectedCharge_add_harmonicPart` — at a positive
  charge, a closed share profile and under (RF), where `Γ̄_m` is finite at every rule, the iterates
  from zero converge to `Γ̄^γ_{P} + 𝔥` at every rule, `P` the pricing output at `Γ̄_m`.
* `CountableSkeleton.expectedCharge_lt_chargedLfp_of_harmonicPart_ne_zero` — under
  the same hypotheses, at a rule where the harmonic part is not zero the output law's expected
  charge is strictly below `Γ̄_m`, the limit of the iterates from zero.

## Modeling decisions

* **Values in `[0, ∞]`.** The iterates, the expected charge and the harmonic part are vectors in
  `[0, ∞]^V`; finiteness of `Γ̄_m` is a hypothesis where the decomposition needs it.

## Scope

No rate of convergence is stated here. The brackets give a numerical value only through explicit
evaluation of finitely many iterates on a given skeleton.

## Tags

countable skeleton, truncation, iterate from zero, harmonic part, expected charge, bracket
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A two-sided bracket from finitely many iterates**: at every `n` and every supersolution `y`
of the charged operator, `Φ_m^n(0) ≤ Γ̄_m ≤ Φ_m^n(y)`; no other hypothesis. -/
theorem iterate_zero_le_chargedLfp_le_iterate {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞} (hy : G.IsSupersolution γ m y) (n : ℕ) :
    (G.chargedPhiAtShares γ m)^[n] 0 ≤ G.chargedLfp γ m ∧
      G.chargedLfp γ m ≤ (G.chargedPhiAtShares γ m)^[n] y :=
  ⟨(iterate_zero_le_and_le_iterate_top γ m (chargedPhiAtShares_chargedLfp γ m) n).1,
    chargedLfp_le_iterate_of_isSupersolution hy n⟩

/-- **The iterates from zero close on the solved charge, the law's expected charge plus the harmonic
part**: at a positive charge, a closed share profile and under the positive rule floor (RF), where
`Γ̄_m` is finite at every rule, `Φ_m^n(0)(R) → Γ̄^γ_P(R) + 𝔥(R)`, `P` the pricing output at `Γ̄_m`.
-/
theorem tendsto_iterate_zero_expectedCharge_add_harmonicPart
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile m)
    (hRF : G.HasPositiveRuleFloor γ m) (hfin : ∀ S, G.chargedLfp γ m S ≠ ⊤) (R : V) :
    Tendsto (fun n => (G.chargedPhiAtShares γ m)^[n] 0 R) atTop
      (𝓝 (G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R +
        G.harmonicPart γ m (G.chargedLfp γ m) R)) := by
  have h := congrFun (expectedCharge_add_harmonicPart hγ hm hfin) R
  rw [Pi.add_apply] at h
  rw [h]
  exact tendsto_iterate_zero_chargedLfp hRF R

/-- **Where the harmonic part is not zero, the brackets do not close on the law's expected
charge**: at a positive charge, a closed share profile, where `Γ̄_m` is finite at every rule, at a
rule where `𝔥(R) ≠ 0` the expected charge of the pricing output at `Γ̄_m` is strictly below
`Γ̄_m(R)`. -/
theorem expectedCharge_lt_chargedLfp_of_harmonicPart_ne_zero
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile m)
    (hfin : ∀ S, G.chargedLfp γ m S ≠ ⊤) {R : V}
    (hh : G.harmonicPart γ m (G.chargedLfp γ m) R ≠ 0) :
    G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R <
      G.chargedLfp γ m R := by
  have h := congrFun (expectedCharge_add_harmonicPart hγ hm hfin) R
  rw [Pi.add_apply] at h
  have hd : G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin R) (h ▸ le_self_add)
  calc G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R
      < G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R +
          G.harmonicPart γ m (G.chargedLfp γ m) R :=
        ENNReal.lt_add_right hd hh
    _ = G.chargedLfp γ m R := h

end CountableSkeleton

end PricedGrammars

end
