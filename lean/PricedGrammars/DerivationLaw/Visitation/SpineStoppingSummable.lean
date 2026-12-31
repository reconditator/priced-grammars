/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.ChargePointedMeasure
public import PricedGrammars.DerivationLaw.Visitation.ChargePointedSpine
import PricedGrammars.DerivationLaw.Visitation.SpinalDecomposition

/-!
# The spine's stopping series are convergent

At every priced grammar on a skeleton, the spine from a rule `s` is a killed chain on rules with
kernel `𝔎` (`Skeleton.PricedGrammar.spineKernel`) and killing `kill`
(`Skeleton.PricedGrammar.spineKilling`). Its stopping law reads the Green series `Σ_k 𝔎^k(s,
R)·kill(R)` on rules and `Σ_k 𝔎^k(s, R)·(m_p/n_R)·(γ(p)/Γ̄(p))` on productions. Both are real
`tsum`s, which read `0` on a family that is not summable. This file states the law of the mark under
the charge-pointed law, and the many-to-one formula at the marked node read through the spine, with
the summability of each series beside the value it is read at.

## Main results

* `Skeleton.PricedGrammar.chargePointedLaw_markStopping_and_summable` — at every priced grammar
  on a skeleton and every start `s`: for every production `p` of `R` the series
  `Σ_k 𝔎^k(s, R)·(m_p/n_R)·(γ(p)/Γ̄(p))` is summable and the mark applies `p` with probability its
  sum, which is `t_s(p)·γ(p)/Γ̄(s)`; for every rule `R` the series `Σ_k 𝔎^k(s, R)·kill(R)` is
  summable and the mark is labelled `R` with probability its sum, which is `v_s(R)·d(R)/Γ̄(s)`.
* `Skeleton.PricedGrammar.chargePointed_manyToOne_and_summable` — at every priced grammar on a
  skeleton, every start `s` and every nonnegative statistic `F` of the complete
  derivation below a node: the charge-weighted sum of `F` over the nodes has the mean
  `Σ_p t_s(p)·γ(p)·𝔼[F | the root applies p]`, the production series of the spine are summable,
  and the mean is `Γ̄(s)·Σ_p stop_s(p)·𝔼[F | the root applies p]` with `stop_s(p)` their sums.

## Modeling decisions

* **Summability is stated, not assumed.** Each real series is stated summable beside the value
  it is read at; the summability is the convergence of the spine's stopping law
  (`Skeleton.PricedGrammar.spine_stopping`), so no statement here holds by the value `0` of a
  divergent series.
* **Charges and shares.** Every statement holds at every positive charge and every share vector
  of the priced grammar; the law of the mark is an output of the pricing.

## Scope

Productivity is not assumed. The skeleton is finite.

## Tags

spine, stopping law, Green series, charge-pointed law, many-to-one, summable series
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

namespace PricedGrammar

open DerivationNodes

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The stopping law of the mark, with its series summable.** At every priced grammar on a
skeleton and every start `s`, under the charge-pointed law: for every production `p` of
`R`, the series `Σ_k 𝔎^k(s, R)·(m_p/n_R)·(γ(p)/Γ̄(p))` is summable and the mark applies `p` with
probability its sum, which is `t_s(p)·γ(p)/Γ̄(s)`; for every rule `R`, the series
`Σ_k 𝔎^k(s, R)·kill(R)` is summable and the mark is labelled `R` with probability its sum, which is
`v_s(R)·d(R)/Γ̄(s)`. -/
theorem chargePointedLaw_markStopping_and_summable (P : G.PricedGrammar)
    (s : V) :
    (∀ (R : V) (p : G.Production R),
      (Summable fun k : ℕ => (P.spineKernel ^ k) s R *
          (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p))) ∧
      P.chargePointedLaw s {x | x.mark.prod = some ⟨R, p⟩} =
        ENNReal.ofReal (∑' k : ℕ, (P.spineKernel ^ k) s R *
          (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p))) ∧
      P.chargePointedLaw s {x | x.mark.prod = some ⟨R, p⟩} =
        ENNReal.ofReal (P.expectedUses s p * P.charge R p / P.solvedCharge s)) ∧
    ∀ R : V,
      (Summable fun k : ℕ => (P.spineKernel ^ k) s R * P.spineKilling R) ∧
      P.chargePointedLaw s {x | x.mark.rule = R} =
        ENNReal.ofReal (∑' k : ℕ, (P.spineKernel ^ k) s R * P.spineKilling R) ∧
      P.chargePointedLaw s {x | x.mark.rule = R} =
        ENNReal.ofReal (P.expectedVisits s R * P.chargePerNode R / P.solvedCharge s) := by
  obtain ⟨hR, hp, -⟩ := P.spine_stopping s
  obtain ⟨h1, h2⟩ := P.chargePointedLaw_markStopping s
  exact ⟨fun R p => ⟨(hp R p).summable, h1 R p⟩, fun R => ⟨(hR R).summable, h2 R⟩⟩

/-- **Many-to-one at the marked node, with the spine's series summable.** At every priced grammar
on a skeleton, every start `s` and every nonnegative statistic `F` of the complete
derivation below a node: `𝔼[Σ_u γ(p_u)·F(τ_u)] = Σ_p t_s(p)·γ(p)·𝔼[F(τ) | the root applies p]`;
for every production `p` of `R` the series `Σ_k 𝔎^k(s, R)·(m_p/n_R)·(γ(p)/Γ̄(p))` is summable; and
the same mean is `Γ̄(s)·Σ_p stop_s(p)·𝔼[F(τ) | the root applies p]`, `stop_s(p)` the sum of that
series. -/
theorem chargePointed_manyToOne_and_summable (P : G.PricedGrammar) (s : V)
    (F : ∀ T : V, G.Derivation T → ℝ≥0∞) :
    ∫⁻ τ : G.Derivation s, ∑' u : Node τ,
        u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) * F u.rule u.subtree
        ∂P.derivationMeasure s =
      ∑ R, ∑ p : G.Production R, ENNReal.ofReal (P.expectedUses s p * P.charge R p) *
        ∫⁻ σ, F R σ
          ∂(P.derivationMeasure R)[|{σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}] ∧
    (∀ (R : V) (p : G.Production R),
      Summable fun k : ℕ => (P.spineKernel ^ k) s R *
        (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p))) ∧
    ∫⁻ τ : G.Derivation s, ∑' u : Node τ,
        u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) * F u.rule u.subtree
        ∂P.derivationMeasure s =
      ENNReal.ofReal (P.solvedCharge s) *
        ∑ R, ∑ p : G.Production R,
          ENNReal.ofReal (∑' k : ℕ, (P.spineKernel ^ k) s R *
            (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p))) *
          ∫⁻ σ, F R σ
            ∂(P.derivationMeasure R)[|{σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}] :=
  ⟨(P.chargePointed_manyToOne s F).1,
    fun R p => ((P.spine_stopping s).2.1 R p).summable,
    (P.chargePointed_manyToOne s F).2⟩

end PricedGrammar

end Skeleton

end PricedGrammars
