/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge

/-!
# Quantitative margins of a priced grammar

A priced grammar carries a positive charge `γ`, a share vector `m` and a nonnegative fixed point
`Γ̄` of the charged operator; its solved charges through the productions are
`Γ̄(p) = γ(p) + Σ_S c_p(S)·Γ̄(S)` (`c_p(S)` counts the references of `p` to `S`, and `n_R` is the
number of productions of `R`), its output rows `P(p|R) = m_p·Γ̄(R)/(n_R·Γ̄(p))`, its mean matrix `M`
and its charge per node `d(R) = Σ_p P(p|R)·γ(p)`. Write `γ_min` for the least charge over all
productions. This file bounds the pricing quantitatively, at every positive charge and every share
vector: the charge per node is at least `γ_min`, the spectral radius of the mean matrix is at most
`1 − min_R d(R)/Γ̄(R)`, which is at most `1 − γ_min/max_R Γ̄(R) < 1`, and every output probability
is at least `m_p·γ_min/(n_R·max_q Γ̄(q))`. It then gathers these margins with the properness,
positivity and coherence of the output, the affine identity `Γ̄ = d + M·Γ̄` and the
expected-accumulated-charge reading of `Γ̄` into one statement.

## Main results

* `Skeleton.PricedGrammar.leastCharge_le_solvedCharge` — `γ_min ≤ Γ̄(R)` at
  every rule.
* `Skeleton.PricedGrammar.realRadius_meanMat_le_one_sub_iInf` —
  `ρ(M) ≤ 1 − min_R d(R)/Γ̄(R)`.
* `Skeleton.PricedGrammar.one_sub_iInf_le_one_sub_leastCharge_div_iSup` —
  `1 − min_R d(R)/Γ̄(R) ≤ 1 − γ_min/max_R Γ̄(R)`.
* `Skeleton.PricedGrammar.one_sub_leastCharge_div_iSup_lt_one` — `1 − γ_min/max_R Γ̄(R) < 1`.
* `Skeleton.PricedGrammar.shares_mul_leastCharge_div_le_output` —
  `m_p·γ_min/(n_R·max_q Γ̄(q)) ≤ P(p|R)`.
* `Skeleton.PricedGrammar.safe_pricing` — the output is proper, positive and
  coherent, `Γ̄ = d + M·Γ̄` with `d ≥ γ_min`, the three-link radius bound, the lower bound on the
  output, and `Γ̄(R)` is the solved charge, which is the expected charge of a derivation from `R`.
  The radius bound is on `Matrix.realRadius` of `Skeleton.PricedGrammar.meanMat`; the subcriticality
  predicate of the output, `G.IsSubcriticalLaw P.output`, is
  `Skeleton.PricedGrammar.isSubcriticalLaw_output`, proved in
  `PricedAccumulatedCharge`.

## Modeling decisions

* **Minima and maxima are lattice infima and suprema.** `min_R` and `max_R` over rules are
  `⨅ R` and `⨆ R` in `ℝ`, and `max_q Γ̄(q)` is `⨆ q : G.Production R`; over a finite nonempty index
  they
  are attained. On an empty rule type the real infimum is `0` (Lean's `sInf ∅ = 0`), and the
  radius bound still holds there, since the spectrum of the trivial matrix is empty.
* **The radius is the `Matrix.realRadius`**, the `toReal` of the extended spectral radius of
  the
  complexified matrix; the bound is obtained in `ℝ≥0∞` from the Collatz–Wielandt test
  `Matrix.spectralRadius_le_of_mulVec_le` at the test vector `Γ̄ > 0`, using `M·Γ̄ = Γ̄ − d`.
* **The law is an output.** The only law read is the pricing output of the priced grammar; no row
  is formed, reweighted, mixed or normalised here.

## Scope

The lower bounds `γ_min ≤ Γ̄(R)` and `m_p·γ_min/(n_R·max_q Γ̄(q)) ≤ P(p|R)`, the comparison of
the two margins and the strict inequality `1 − γ_min/max_R Γ̄(R) < 1` need only a production
somewhere. Nothing here shows that the bounds are attained, compares them across
charges or shares, or bounds `ρ(M)` from below.

## Tags

priced grammar, spectral radius, Collatz–Wielandt, least charge, output lower bound
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory Matrix

namespace PricedGrammars

namespace Skeleton

namespace PricedGrammar

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The solved charge is at least the least charge** at every rule of a priced grammar:
`γ_min ≤ Γ̄(R)`. -/
theorem leastCharge_le_solvedCharge [Nonempty ((R : V) × G.Production R)]
    (P : G.PricedGrammar) {R : V} :
    G.leastCharge P.charge ≤ P.solvedCharge R :=
  (P.chargedPhiAtShares_solvedCharge R) ▸
    leastCharge_le_chargedPhiAtShares P.charge_pos P.isShareVector P.solvedCharge_nonneg

/-- **The strict margin** `1 − γ_min/max_R Γ̄(R) < 1` of a priced grammar on a skeleton with at
least one production. Here `γ_min` is the least charge and `Γ̄` the solved charge. -/
theorem one_sub_leastCharge_div_iSup_lt_one [Nonempty ((R : V) × G.Production R)]
    (P : G.PricedGrammar) :
    1 - G.leastCharge P.charge / ⨆ R, P.solvedCharge R < 1 := by
  obtain ⟨R, p⟩ := Classical.arbitrary ((R : V) × G.Production R)
  have hc : 0 < G.leastCharge P.charge := (leastCharge_pos_iff P.charge).2 P.charge_pos
  have hsup : 0 < ⨆ S, P.solvedCharge S :=
    (hc.trans_le (P.leastCharge_le_solvedCharge)).trans_le
      (le_ciSup (Set.finite_range _).bddAbove R)
  exact sub_lt_self 1 (div_pos hc hsup)

/-- **Comparison of the two margins**: `1 − min_R d(R)/Γ̄(R) ≤ 1 − γ_min/max_R Γ̄(R)`. Here `d` is
the charge per node, `Γ̄` the solved charge and `γ_min` the least charge of a priced grammar. -/
theorem one_sub_iInf_le_one_sub_leastCharge_div_iSup [Nonempty ((R : V) × G.Production R)]
    (P : G.PricedGrammar) :
    1 - ⨅ R, P.chargePerNode R / P.solvedCharge R ≤ 1 - G.leastCharge P.charge / ⨆ R,
        P.solvedCharge R := by
  have : Nonempty V := ⟨(Classical.arbitrary ((R : V) × G.Production R)).1⟩
  refine sub_le_sub_left (le_ciInf fun R => ?_) 1
  have hc : 0 < G.leastCharge P.charge := (leastCharge_pos_iff P.charge).2 P.charge_pos
  have hW := P.solvedCharge_pos R
  have hsup : P.solvedCharge R ≤ ⨆ S, P.solvedCharge S :=
      le_ciSup (Set.finite_range _).bddAbove R
  calc G.leastCharge P.charge / ⨆ S,
      P.solvedCharge S ≤ G.leastCharge P.charge / P.solvedCharge R :=
        div_le_div_of_nonneg_left hc.le hW hsup
    _ ≤ P.chargePerNode R / P.solvedCharge R :=
        div_le_div_of_nonneg_right (P.leastCharge_le_chargePerNode R) hW.le

/-- **The radius bound**: the spectral radius of the mean matrix of a priced grammar is at most
`1 − min_R d(R)/Γ̄(R)` (Collatz–Wielandt at `Γ̄ > 0`, from `M·Γ̄ = Γ̄ − d`). Here `Γ̄` is the solved
charge, `d` the charge per node and `M` the mean matrix. -/
theorem realRadius_meanMat_le_one_sub_iInf [DecidableEq V] (P : G.PricedGrammar)
    :
    realRadius P.meanMat ≤ 1 - ⨅ R, P.chargePerNode R / P.solvedCharge R := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h0 : realRadius P.meanMat = 0 := by
      unfold realRadius
      rw [spectralRadius, spectrum.of_subsingleton]
      simp
    rw [h0, Real.iInf_of_isEmpty, sub_zero]
    exact zero_le_one
  · have hW := P.solvedCharge_pos
    have hbdd : BddBelow (Set.range fun R => P.chargePerNode R / P.solvedCharge R) :=
      (Set.finite_range _).bddBelow
    have hMW : ∀ R,
        (P.meanMat *ᵥ P.solvedCharge) R = P.solvedCharge R - P.chargePerNode R := fun R => by
      have h := congrFun P.solvedCharge_eq_chargePerNode_add_meanMat_mulVec R
      rw [Pi.add_apply] at h
      linarith
    have hMW0 : ∀ R, 0 ≤ (P.meanMat *ᵥ P.solvedCharge) R := fun R =>
      Finset.sum_nonneg fun S _ =>
        mul_nonneg (G.meanMatrix_nonneg P.output_isProperLaw.1 R S) (P.solvedCharge_nonneg S)
    have hle1 : ∀ R, P.chargePerNode R / P.solvedCharge R ≤ 1 := fun R => by
      rw [div_le_one (hW R)]
      linarith [hMW R, hMW0 R]
    have hc0 : 0 ≤ 1 - ⨅ R, P.chargePerNode R / P.solvedCharge R :=
      sub_nonneg.2 ((ciInf_le hbdd (Classical.arbitrary V)).trans (hle1 _))
    refine ENNReal.toReal_le_of_le_ofReal hc0
      (Matrix.spectralRadius_le_of_mulVec_le (G.meanMatrix_nonneg P.output_isProperLaw.1) hW
        hc0 fun R => ?_)
    have hi : (⨅ S,
        P.chargePerNode S / P.solvedCharge S) * P.solvedCharge R ≤ P.chargePerNode R :=
      (le_div_iff₀ (hW R)).1 (ciInf_le hbdd R)
    change (P.meanMat *ᵥ P.solvedCharge) R ≤ _
    rw [hMW R]
    linarith

/-- **The output is bounded below**: `m_p·γ_min/(n_R·max_q Γ̄(q)) ≤ P(p|R)` at every production of a
priced grammar. Here `n_R` is the number of productions of `R`, `m` are the shares, `γ_min` the
least charge, `Γ̄(q)` the solved charge through `q` and `P` the output. -/
theorem shares_mul_leastCharge_div_le_output [Nonempty ((R : V) × G.Production R)]
    (P : G.PricedGrammar) (R : V) (p : G.Production R) :
    P.shares R p * G.leastCharge P.charge / ((G.n R : ℝ) * ⨆ q : G.Production R,
        P.prodSolvedCharge R q)
      ≤ P.output R p := by
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
  have hw : 0 < P.prodSolvedCharge R p := P.prodCharge_charge_solvedCharge_pos p
  have hsup : P.prodSolvedCharge R p ≤ ⨆ q : G.Production R, P.prodSolvedCharge R q :=
    le_ciSup (Set.finite_range _).bddAbove p
  have hm : 0 ≤ P.shares R p := (P.isShareVector.1 R p).le
  change _ ≤ P.shares R p * P.solvedCharge R / ((G.n R : ℝ) * P.prodSolvedCharge R p)
  calc P.shares R p * G.leastCharge P.charge / ((G.n R : ℝ) * ⨆ q : G.Production R,
      P.prodSolvedCharge R q)
        ≤ P.shares R p * P.solvedCharge R / ((G.n R : ℝ) * ⨆ q : G.Production R,
            P.prodSolvedCharge R q) := by
        gcongr
        · exact mul_nonneg hn.le (hw.le.trans hsup)
        · exact P.leastCharge_le_solvedCharge
    _ ≤ P.shares R p * P.solvedCharge R / ((G.n R : ℝ) * P.prodSolvedCharge R p) := by
        gcongr
        exact mul_nonneg hm (P.solvedCharge_nonneg R)

/-- **Safe pricing at every charge and share vector.** On a skeleton, a priced grammar with charge
`γ`, shares `m` and fixed point `Γ̄` satisfies: its output is a proper, strictly positive law with
`P(p|R)·Γ̄(p) = m_p·Γ̄(R)/n_R` and `Σ_p P(p|R)·Γ̄(p) = Γ̄(R)`; `Γ̄ = d + M·Γ̄` with `d ≥ γ_min`;
`ρ(M) ≤ 1 − min_R d(R)/Γ̄(R) ≤ 1 − γ_min/max_R Γ̄(R) < 1`; `P(p|R) ≥ m_p·γ_min/(n_R·max_q Γ̄(q))`;
and `Γ̄(R)` is the solved charge, which is the expected charge of a derivation drawn from `R` under
the output. -/
theorem safe_pricing [DecidableEq V] [Nonempty ((R : V) × G.Production R)]
    (P : G.PricedGrammar) :
    (G.IsProperLaw P.output ∧ G.IsPositiveLaw P.output ∧
      (∀ R (p : G.Production R),
        P.output R p * P.prodSolvedCharge R p = P.shares R p * P.solvedCharge R / (G.n R : ℝ)) ∧
      ∀ R, ∑ p : G.Production R, P.output R p * P.prodSolvedCharge R p = P.solvedCharge R) ∧
    ((∀ R, P.solvedCharge R = P.chargePerNode R + (P.meanMat *ᵥ P.solvedCharge) R) ∧
      ∀ R, G.leastCharge P.charge ≤ P.chargePerNode R) ∧
    (realRadius P.meanMat ≤ 1 - ⨅ R, P.chargePerNode R / P.solvedCharge R ∧
      1 - ⨅ R, P.chargePerNode R / P.solvedCharge R ≤ 1 - G.leastCharge P.charge / ⨆ R,
          P.solvedCharge R ∧
      1 - G.leastCharge P.charge / ⨆ R, P.solvedCharge R < 1) ∧
    (∀ R (p : G.Production R),
      P.shares R p * G.leastCharge P.charge / ((G.n R : ℝ) * ⨆ q : G.Production R,
          P.prodSolvedCharge R q)
        ≤ P.output R p) ∧
    (∀ R, ∫⁻ τ, G.accumulatedCharge P.charge R τ ∂(P.derivationMeasure R) =
      ENNReal.ofReal (P.solvedCharge R)) :=
  ⟨⟨P.output_isProperLaw, P.output_pos,
      fun _ p => chargedPAtShares_mul_prodCharge (P.prodCharge_charge_solvedCharge_pos p).ne',
      fun R => P.isChargedCoherent_output.expect_prodCharge R⟩,
    ⟨fun R => congrFun P.solvedCharge_eq_chargePerNode_add_meanMat_mulVec R,
      P.leastCharge_le_chargePerNode⟩,
    ⟨P.realRadius_meanMat_le_one_sub_iInf,
      P.one_sub_iInf_le_one_sub_leastCharge_div_iSup,
      P.one_sub_leastCharge_div_iSup_lt_one⟩,
    P.shares_mul_leastCharge_div_le_output,
    P.lintegral_accumulatedCharge⟩

end PricedGrammar

end Skeleton

end PricedGrammars
