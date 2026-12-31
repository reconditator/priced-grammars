/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Pricing.MaskShares
import PricedGrammars.DerivationLaw.Divergence.TwoPricingLedger
import PricedGrammars.DerivationLaw.Visitation.TreeLawVisitationSupport

/-!
# The divergence from the production-count-kept law of a family, along the family's reach

Let `A` be any family of productions (it may keep no production at some rules), `γ` a charge and
`m` shares on the productions of the skeleton. The production-count-kept law of `A` is
`P^A(p|R) = m_p·Γ̄^A(R)/(n_R·Γ̄^A(p))` on `p ∈ A R` and `0` off `A R`, at the production-count-kept
from-zero solve `Γ̄^A`. This file reads rows `P` equal to that law on every rule the start `s`
reaches through productions of `A`, against rows `Q` priced from a drawn triple `(m′, Γ′, w′)`:
the tree-law visitation of `P` from `s` vanishes off that reach, and at every rule of the reach
the code-length statistic, the log-ratio statistic and the row divergence take their pricing form.
No masked grammar is formed: the statements hold at every family.

## Main results

* `Skeleton.treeLawVisitation_eq_zero_of_productionCountKeptLaw` — at proper rows equal to the
  production-count-kept law along the reach of `A`, the tree-law visitation from `s` vanishes at
  every rule the start does not reach through productions of `A`.
* `Skeleton.codeStat_eq_log_of_productionCountKeptLaw` — at a reached rule `R` and `p ∈ A R`, the
  code-length statistic is `ln(n_R·Γ̄^A(p)/(m_p·Γ̄^A(R)))`.
* `Skeleton.logRatioStat_eq_log_of_productionCountKeptLaw` — on a skeleton, at a reached rule and
  `p ∈ A R`, against a drawn triple, the log-ratio statistic is
  `ln(m_p·Γ̄^A(R)·w′(p)/(m′_p·Γ′(R)·Γ̄^A(p)))`.
* `Skeleton.rowKL_eq_of_productionCountKeptLaw` — on a skeleton, at proper rows and a reached rule
  `R`, against a drawn triple,
  `KL_R(P ‖ Q) = ln(Γ̄^A(R)/Γ′(R)) + ⟨ln m − ln m′⟩_R + ⟨ln w′ − ln Γ̄^A(·)⟩_R`.

## Modeling decisions

* **The reach along a family** is `CountFlow.UsedReaches G (fun T q => q ∈ A T) s`: the rules the
  start reaches through productions of `A`. It needs no grammar on the kept productions, so the
  statements are made at every family `A`; at a kept set it is the reach of the masked grammar
  (`Skeleton.mem_reachSet_maskSub_iff_usedReaches`), and at a kept set the production-count-kept
  law is the masked grammar's pricing output extended by zero
  (`Skeleton.productionCountKeptLaw_eq_maskExtend`).
* **Rows are read, never edited.** `P` is any rows agreeing with the production-count-kept law on
  the reach; off the reach nothing is asked of `P` but that it be proper, which the visitation and
  row-divergence statements assume.
* **The averages are under `P`**, so a production outside `A R` (where `P` vanishes on the reach)
  contributes `0` whatever value its statistic carries; the per-production identities are stated
  on `A R`.

## Scope

No hypothesis on the charge, the shares or the family is read beyond what each statement names; the
code-length and log-ratio statements do not assume that the production-count-kept law is proper; the
visitation and row-divergence statements assume `P` proper, which asks it of that law on the reach.
Where the family keeps no production at a reached rule, the rows `P` vanish on that rule's row, so
the row-divergence statement (which assumes `P` proper on a skeleton) is vacuous there. The
divergence ledger itself (the visitation-weighted sum of row divergences) is not restated here; it
holds at any proper subcritical rows against drawn rows
(`Skeleton.treeDivergence_eq_sum_treeLawVisitation_of_drawnTriple`).

## Tags

Kullback–Leibler divergence, pricing, mask, family of productions, tree-law visitation
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The tree-law visitation off the reach of a family.** At proper rows `P` equal to the
production-count-kept law of a family `A` on every rule the start reaches through productions of
`A`, the tree-law visitation from the start vanishes at every rule outside that reach. -/
theorem treeLawVisitation_eq_zero_of_productionCountKeptLaw {s : V}
    {A : ∀ R, Finset (G.Production R)} {γ m P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPA : ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R →
      ∀ p : G.Production R, P R p = G.productionCountKeptLaw γ m A R p)
    {R : V} (hR : ¬ CountFlow.UsedReaches G (fun T q => q ∈ A T) s R) :
    G.treeLawVisitation P s R = 0 :=
  treeLawVisitation_eq_zero_of_not_mem_maskReach hPp.1
    (fun T hT p hp => by rw [hPA T hT p]; exact G.productionCountKeptLaw_of_notMem γ m A hp) hR

omit [DecidableEq V] in
/-- The production-count-kept law of a family, on a kept production, in priced form
`m_p·Γ̄^A(R)/(n_R·Γ̄^A(p))`, with `m` the shares, `Γ̄^A` the production-count-kept from-zero solve
of the family `A` and `Γ̄^A(p)` the solved charge through `p` at it. -/
theorem productionCountKeptLaw_eq_div_of_mem (γ m : G.ProdFun)
    (A : ∀ R, Finset (G.Production R)) {R : V} {p : G.Production R} (hp : p ∈ A R) :
    G.productionCountKeptLaw γ m A R p =
      m R p * G.productionCountKeptChargedLfp γ m A R /
        ((G.n R : ℝ) * G.prodChargeFun γ (G.productionCountKeptChargedLfp γ m A) R p) :=
  G.productionCountKeptLaw_of_mem γ m A hp

omit [DecidableEq V] in
/-- **The code-length statistic at the production-count-kept law of a family.** At rows `P` equal to
the production-count-kept law of `A` on every rule the start reaches through productions of `A`, at
every such rule `R` and `p ∈ A R`, the code-length statistic is `ln(n_R·Γ̄^A(p)/(m_p·Γ̄^A(R)))`,
with `m` the shares, `Γ̄^A` the production-count-kept from-zero solve and `Γ̄^A(p)` the solved
charge through `p` at it. -/
theorem codeStat_eq_log_of_productionCountKeptLaw {s : V}
    {A : ∀ R, Finset (G.Production R)} {γ m P : G.ProdFun}
    (hPA : ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R →
      ∀ p : G.Production R, P R p = G.productionCountKeptLaw γ m A R p)
    {R : V} (hR : CountFlow.UsedReaches G (fun T q => q ∈ A T) s R)
    {p : G.Production R} (hp : p ∈ A R) :
    G.codeStat P R p =
      Real.log ((G.n R : ℝ) * G.prodChargeFun γ (G.productionCountKeptChargedLfp γ m A) R p /
        (m R p * G.productionCountKeptChargedLfp γ m A R)) :=
  neg_log_eq_of_form ((hPA R hR p).trans (productionCountKeptLaw_eq_div_of_mem γ m A hp))

/-- **The log-ratio statistic at the production-count-kept law of a family against a drawn triple.**
On a skeleton, at rows `P` equal to the production-count-kept law of `A` on every rule the start
reaches through productions of `A`, and rows `Q` priced from a drawn triple `(m′, Γ′, w′)`: at every
such rule `R` and `p ∈ A R`, the log-ratio statistic is
`ln(m_p·Γ̄^A(R)·w′(p)/(m′_p·Γ′(R)·Γ̄^A(p)))`, with `m` the shares, `Γ̄^A` the production-count-kept
from-zero solve and `Γ̄^A(p)` the solved charge through `p` at it. -/
theorem logRatioStat_eq_log_of_productionCountKeptLaw {s : V}
    {A : ∀ R, Finset (G.Production R)} {γ m P : G.ProdFun}
    (hPA : ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R →
      ∀ p : G.Production R, P R p = G.productionCountKeptLaw γ m A R p)
    {Q m' : G.ProdFun} {Γ' : V → ℝ} {w' : G.ProdFun}
    (hQ : (∃ Q' : G.PricedGrammar, Q'.output = Q ∧ Q'.shares = m' ∧ Q'.solvedCharge = Γ' ∧
        Q'.prodSolvedCharge = w') ∨
      ∃ cp : G.CutPricing, cp.drawnRows = Q ∧ cp.shares = m' ∧ cp.solvedCharge = Γ' ∧
        cp.prodSolvedCharge = w')
    {R : V} (hR : CountFlow.UsedReaches G (fun T q => q ∈ A T) s R)
    {p : G.Production R} (hp : p ∈ A R) :
    G.logRatioStat P Q R p =
      Real.log (m R p * G.productionCountKeptChargedLfp γ m A R * w' R p /
        (m' R p * Γ' R *
          G.prodChargeFun γ (G.productionCountKeptChargedLfp γ m A) R p)) :=
  log_div_eq_log_of_forms (Nat.cast_pos.2 (G.n_pos R)).ne'
    ((hPA R hR p).trans (productionCountKeptLaw_eq_div_of_mem γ m A hp))
    (eq_div_of_drawnTriple hQ R p)

/-- **The row divergence at the production-count-kept law of a family against a drawn triple.** On a
skeleton, at proper rows `P` equal to the production-count-kept law of `A` on every rule the start
reaches through productions of `A`, and rows `Q` priced from a drawn triple `(m′, Γ′, w′)`: at every
such rule `R`, `KL_R(P ‖ Q) = ln(Γ̄^A(R)/Γ′(R)) + ⟨ln m − ln m′⟩_R + ⟨ln w′ − ln Γ̄^A(·)⟩_R`, with
`m` the shares, `Γ̄^A` the production-count-kept from-zero solve and `Γ̄^A(p)` the solved charge
through `p` at it. -/
theorem rowKL_eq_of_productionCountKeptLaw {s : V}
    {A : ∀ R, Finset (G.Production R)} {γ m P : G.ProdFun}
    (hPA : ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R →
      ∀ p : G.Production R, P R p = G.productionCountKeptLaw γ m A R p)
    (hPp : G.IsProperLaw P)
    {Q m' : G.ProdFun} {Γ' : V → ℝ} {w' : G.ProdFun}
    (hQ : (∃ Q' : G.PricedGrammar, Q'.output = Q ∧ Q'.shares = m' ∧ Q'.solvedCharge = Γ' ∧
        Q'.prodSolvedCharge = w') ∨
      ∃ cp : G.CutPricing, cp.drawnRows = Q ∧ cp.shares = m' ∧ cp.solvedCharge = Γ' ∧
        cp.prodSolvedCharge = w')
    {R : V} (hR : CountFlow.UsedReaches G (fun T q => q ∈ A T) s R) :
    VisitKL.rowKL G P Q R =
      Real.log (G.productionCountKeptChargedLfp γ m A R / Γ' R) +
        G.pricedAvg P R (fun p => Real.log (m R p) - Real.log (m' R p)) +
        G.pricedAvg P R (fun p =>
          Real.log (w' R p)
            - Real.log (G.prodChargeFun γ (G.productionCountKeptChargedLfp γ m A) R p)) := by
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows (isDrawnRows_of_drawnTriple hQ)
  have hn : (G.n R : ℝ) ≠ 0 := (Nat.cast_pos.2 (G.n_pos R)).ne'
  refine rowKL_eq_of_log_div₃ (hPp.2 R) _ _ _ fun p hp0 => ?_
  have hp : p ∈ A R := by
    by_contra hn'
    exact hp0 ((hPA R hR p).trans (G.productionCountKeptLaw_of_notMem γ m A hn'))
  exact log_div_eq_of_forms hn ((hPA R hR p).trans (productionCountKeptLaw_eq_div_of_mem γ m A hp))
    (eq_div_of_drawnTriple hQ R p) hp0 (hQpos R p).ne'

end Skeleton

end PricedGrammars
