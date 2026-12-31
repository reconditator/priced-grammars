/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.RenyiEntropyMonotone
public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.RowEntropy
public import PricedGrammars.Countable.Visitation
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.FlowsAndUses
import PricedGrammars.Countable.RowRenyiLadder

/-!
# The counting side on countable skeletons: order one of the priced row, two cones at a symmetric
mean matrix, and the expected uses of a strictly positive law

Three facts, each one theorem. At a solved charge, where the row entropy of the priced row is
finite, order one is among the orders at which the Rényi ladder of the row is finite. Where the
mean matrix is symmetric, the invariant-measure cone is the cone of finite harmonic functions. The
expected uses of a strictly positive law of finite expected size from a start that reaches every
rule conserve flow with root mass `𝟙_s`, have finite total and are positive on every production.

## Main results

* `PricedGrammars.CountableSkeleton.one_mem_renyiOrders_of_rowEntropy_ne_top` — order one is
  admissible for the priced row at finite row entropy; any solved charge.
* `PricedGrammars.CountableSkeleton.invariantMeasureCone_eq_of_transpose_eq` — at a symmetric
  mean matrix the two cones coincide; any row function.
* `PricedGrammars.CountableSkeleton.treeLawExpectedUses_conservesFlow_finite_pos` — the expected
  uses of a strictly positive law of finite expected size from a start reaching every rule: flow
  conserving, of finite total, positive.

## Modeling decisions

* The admissible orders are `InformationTheory.renyiOrders` of the real row; the row entropy is
  `CountableSkeleton.rowEntropy` in `[0, ∞]`.
* The total of a vector is the sum of its rule masses; for the expected uses it is the expected
  size.

## Scope

* The order-one statement needs only a solved charge; no share-profile hypothesis is used.
* The expected-uses statement assumes the law strictly positive, the start reaching every rule
  and the expected size finite; each is used.

## Tags

Rényi entropy, row entropy, invariant measure, harmonic function, expected uses, flow
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Order one is admissible at finite row entropy**: at a solved charge, where the row entropy
of the priced row is finite, order one is among the orders at which the row's Rényi ladder is
finite. -/
theorem one_mem_renyiOrders_of_rowEntropy_ne_top {γ : ∀ R, G.Production R → ℝ≥0}
    {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ sp x) {R : V}
    (hH : G.rowEntropy (G.pricingOutput γ sp x) R ≠ ⊤) :
    (1 : ℝ) ∈ InformationTheory.renyiOrders fun p => (G.pricingOutput γ sp x R p).toReal := by
  refine ⟨by simpa only [Real.rpow_one] using (hx.hasSum_toReal_pricingOutput R).summable,
    fun _ => ?_⟩
  unfold rowEntropy at hH
  refine (ENNReal.summable_toReal hH).congr fun p => ENNReal.toReal_ofReal
    (Real.negMulLog_nonneg ENNReal.toReal_nonneg (hx.toReal_pricingOutput_le_one p))

/-- **At a symmetric mean matrix the two cones coincide**: the invariant-measure cone is the cone
of finite harmonic functions of the mean matrix. -/
theorem invariantMeasureCone_eq_of_transpose_eq {Q : ∀ R, G.Production R → ℝ≥0∞}
    (h : (G.meanMatrix Q).transpose = G.meanMatrix Q) :
    G.invariantMeasureCone Q = {ϰ | (G.meanMatrix Q).IsHarmonic ϰ ∧ ∀ R, ϰ R ≠ ⊤} := by
  rw [invariantMeasureCone, h]

/-- **The expected uses of a strictly positive law of finite expected size**: from a start that
reaches every rule they conserve flow with root mass `𝟙_s`, have finite total (the expected size)
and are positive on every production. -/
theorem treeLawExpectedUses_conservesFlow_finite_pos [DecidableEq V] {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) {s : V} (hsize : G.expectedSize Q.rows s ≠ ⊤)
    (hreach : ∀ R, G.Reach s R) :
    G.ConservesFlow (G.treeLawExpectedUses Q.rows s) (Pi.single s 1) ∧
      ∑' R, G.ruleMass (G.treeLawExpectedUses Q.rows s) R ≠ ⊤ ∧
      ∀ R (p : G.Production R), G.treeLawExpectedUses Q.rows s R p ≠ 0 := by
  have hv0 : ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 := fun R => by
    induction hreach R with
    | refl => exact treeLawVisitation_self_ne_zero Q.rows s
    | tail _ hbc ih =>
      obtain ⟨p, hp⟩ := hbc
      exact treeLawVisitation_ne_zero_of_mem_support ih (hQ _ p).ne' hp
  refine ⟨(conservesFlow_mul_rows_iff Q (G.treeLawVisitation Q.rows s) s).2
    (treeLawVisitation_eq_single_add Q.rows s), ?_, fun R p => mul_ne_zero (hv0 R) (hQ R p).ne'⟩
  have hm : ∀ R, G.ruleMass (G.treeLawExpectedUses Q.rows s) R = G.treeLawVisitation Q.rows s R :=
    ruleMass_expectedUses Q (G.treeLawVisitation Q.rows s)
  simp_rw [hm]
  have h := potential_eq_tsum_treeLawVisitation_mul Q.rows 1 s
  simp only [Pi.one_apply, mul_one] at h
  rw [← h]
  exact hsize

end CountableSkeleton

end PricedGrammars
