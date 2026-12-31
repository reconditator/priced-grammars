/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.SampleMaximum
public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemFunction
public import PricedGrammars.Witness.BottleneckWitness
public import PricedGrammars.Witness.CriticalChainDepthWitness
public import PricedGrammars.Witness.CriticalPairWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.PolynomialSystem.PolynomialSystemSizes
import PricedGrammars.Classical.Probability.GeneratingFunctionTail
import PricedGrammars.DerivationLaw.BranchingProcess.HelperCount
import PricedGrammars.DerivationLaw.Census.SizeTailReducible
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# Witnesses for the largest of `N` derivations

Three grammars, each read at one law; the first two have spectral radius one.

The first is `o → ⟨o⟩⟨o⟩ | a` at even odds. Its sizes are all odd, so its critical class is
size-periodic, and the largest of `N` derivations over `N²` converges in law to the Fréchet law of
shape `1/2` with the constant `√(2/π)`.

The second is `CriticalChainWitness.criticalChain`, that is `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a`,
`C → ⟨C⟩⟨C⟩ | c`, at `(1/2, 1/4, 1/4)` and even odds. Both rules are critical classes and `A`
reaches `C`. Every derivation finishes, yet from `A` the size tail is of order `n^{-1/4}`, so the
largest of `N` derivations is of order `N⁴`. The order `N²` therefore needs the hypothesis that no
critical class reaches another.

The third is `A → ⟨A⟩ | a` at `(0, 1)`. The rule `A` lies in a cyclic component and the law is
proper and subcritical, but the loop has probability zero and every draw has one node. So the
largest of `N` derivations over `log N` tends to zero: the positive limit of
`Skeleton.ae_tendsto_prefixMax_nodeCount_div_log` at a safe law needs the law to be strictly
positive.

## Main results

* `PricedGrammars.LargestDerivationWitness.odd_nodeCount_branchOrHalt`,
  `PricedGrammars.LargestDerivationWitness.isCriticalClass_univ_branchOrHalt`,
  `PricedGrammars.LargestDerivationWitness.tendsto_sqrt_mul_measureReal_lt_nodeCount_branchOrHalt`,
  `PricedGrammars.LargestDerivationWitness.tendsto_cdf_sampleMax_branchOrHalt` — the first grammar:
  its sizes are odd, its one rule is its one critical class, its size tail and its largest
  derivation.
* `PricedGrammars.LargestDerivationWitness.mass_criticalChainLaw` — in the second grammar every
  derivation finishes, from both rules.
* `PricedGrammars.LargestDerivationWitness.tendsto_mul_one_sub_iterate_criticalChain` — its depth
  tail from `A`, at the iterates of the generating map.
* `PricedGrammars.LargestDerivationWitness.tendsto_rpow_mul_measureReal_lt_nodeCount` — its size
  tail from `A`, with the constant `2^{-1/4} / Γ(3/4)`.
* `PricedGrammars.LargestDerivationWitness.tendsto_cdf_sampleMax_criticalChain` — the largest of
  `N` derivations from `A` over `N⁴` converges in law to a Fréchet law of shape `1/4`.
* `PricedGrammars.LargestDerivationWitness.tendsto_measureReal_sampleMax_criticalChain_le` — for
  every `x` the probability that it is at most `x N²` tends to zero.
* `PricedGrammars.LargestDerivationWitness.ae_tendsto_prefixMax_deadLoopLaw` — on the third grammar
  the largest of `N` derivations over `log N` tends to zero almost surely.

## Modeling decisions

* The second grammar, its law, its two critical classes and the reach from `A` to `C` are those of
  `PricedGrammars.CriticalChainWitness`, with `A = 0` and `C = 1`; nothing of them is defined here.
* The tail is read off the two quadratic equations of the size series, solved for one minus the
  series.

## Scope

Three hand-built grammars. Nothing is said about a general chain of critical classes.

## Tags

witness, critical class, largest derivation, size tail
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology PricedGrammars.DepthTail
open scoped ENNReal Matrix

namespace PricedGrammars.LargestDerivationWitness

open Skeleton

/-! ### Two references or none, at even odds -/

section BranchOrHalt

open CriticalPair

/-- Every derivation of `o → ⟨o⟩⟨o⟩ | a` at even odds finishes. -/
theorem mass_branchOrHaltLaw (R : Unit) :
    DerivationLaw.mass (branchOrHalt.rowsLaw branchOrHaltLaw isProperLaw_branchOrHaltLaw) R = 1 :=
  mass_rowsLaw_branchOrHaltLaw

/-- Every derivation of `o → ⟨o⟩⟨o⟩ | a` has an odd number of nodes, so its sizes are periodic. -/
theorem odd_nodeCount_branchOrHalt {R : Unit} (τ : branchOrHalt.Derivation R) :
    Odd (DerivationLaw.nodeCount τ) := by
  induction τ with
  | node p ch ih =>
    rw [DerivationLaw.nodeCount_node_sum, Fintype.sum_unique]
    have hp : ∀ p : Fin 2, p = 0 ∨ p = 1 := by decide
    rcases hp p with rfl | rfl
    · have h0 := Nat.odd_iff.1 (ih () ⟨0, by simp⟩)
      have h1 := Nat.odd_iff.1 (ih () ⟨1, by simp⟩)
      have hs : ∑ i, DerivationLaw.nodeCount (ch () i)
          = DerivationLaw.nodeCount (ch () ⟨0, by simp⟩)
            + DerivationLaw.nodeCount (ch () ⟨1, by simp⟩) := Fin.sum_univ_two _
      exact Nat.odd_iff.2 ((congrArg (fun m => (1 + m) % 2) hs).trans (by omega))
    · exact odd_one

/-- The mean matrix of `o → ⟨o⟩⟨o⟩ | a` at even odds has every entry one, so every rule reaches
every rule. -/
theorem reachable_branchOrHalt (i j : Unit) :
    Matrix.Reachable (branchOrHalt.meanMatrix branchOrHaltLaw) i j :=
  Matrix.reachable_of_apply_pos (by rw [meanMatrix_branchOrHaltLaw]; exact one_pos)

/-- The one rule of `o → ⟨o⟩⟨o⟩ | a` is a critical class at even odds. -/
theorem isCriticalClass_univ_branchOrHalt :
    IsCriticalClass (branchOrHalt.meanMatrix branchOrHaltLaw) Set.univ := by
  refine ⟨⟨Set.univ_nonempty, fun i _ j _ => reachable_branchOrHalt i j, fun _ _ _ => trivial⟩, ?_⟩
  rw [show (branchOrHalt.meanMatrix branchOrHaltLaw).blockOn Set.univ
    = branchOrHalt.meanMatrix branchOrHaltLaw by
      ext i j; exact Matrix.blockOn_of_mem trivial trivial]
  exact spectralRadius_meanMatrix_branchOrHaltLaw

/-- `o → ⟨o⟩⟨o⟩ | a` at even odds has no critical class other than the set of its one rule. -/
theorem eq_univ_of_isCriticalClass_branchOrHalt {C : Set Unit}
    (h : IsCriticalClass (branchOrHalt.meanMatrix branchOrHaltLaw) C) : C = Set.univ := by
  obtain ⟨c, hc⟩ := h.1.nonempty
  exact Set.eq_univ_of_forall fun _ => hc

/-- **The size tail of `o → ⟨o⟩⟨o⟩ | a` at even odds:** `√n · P(|τ| > n) → √(2/π)` for the
derivation `τ`. -/
theorem tendsto_sqrt_mul_measureReal_lt_nodeCount_branchOrHalt :
    Tendsto (fun n : ℕ => √(n : ℝ) * (CriticalSize.derivPMFOfConsistent
        (branchOrHalt.rowsLaw branchOrHaltLaw isProperLaw_branchOrHaltLaw)
        mass_branchOrHaltLaw ()).toMeasure.real {τ | n < DerivationLaw.nodeCount τ}) atTop
      (𝓝 √(2 / Real.pi)) := by
  set M := branchOrHalt.meanMatrix branchOrHaltLaw with hM
  have hM1 : ∀ i j, M i j = 1 := fun i j => by rw [hM, meanMatrix_branchOrHaltLaw]; rfl
  have hreach := reachable_branchOrHalt
  have hblock : M.blockOn Set.univ = M := by ext i j; exact Matrix.blockOn_of_mem trivial trivial
  have hvec : (1 : Unit → ℝ) ᵥ* M = 1 := by
    ext j; simp [Matrix.vecMul, dotProduct, hM1]
  have hmul : M *ᵥ (1 : Unit → ℝ) = 1 := by
    ext j; simp [Matrix.mulVec, dotProduct, hM1]
  have huv : IsClassPerronPair M Set.univ 1 1 :=
    ⟨fun _ _ => ⟨one_pos, one_pos⟩, fun _ h => absurd trivial h, by rw [hblock, hvec],
      by rw [hblock, hmul], by simp [dotProduct]⟩
  have hB : classConstant (branchOrHalt.offspringSystem branchOrHaltLaw
      isProperLaw_branchOrHaltLaw.1) 1 1 = 1 / 2 := by
    have : (branchOrHalt.offspringSystem branchOrHaltLaw
        isProperLaw_branchOrHaltLaw.1).hessianOne 1 () = 1 := by
      refine (Fin.sum_univ_two _).trans ?_
      simp [offspringSystem]
      norm_num
    simp [classConstant, dotProduct, this]
  have h := tendsto_sqrt_mul_measureReal_lt_nodeCount_of_forall_eq isProperLaw_branchOrHaltLaw
    mass_branchOrHaltLaw spectralRadius_meanMatrix_branchOrHaltLaw
    isCriticalClass_univ_branchOrHalt (fun _ => eq_univ_of_isCriticalClass_branchOrHalt) huv
    (ut := 1) (vt := 1)
    ⟨fun _ => zero_le_one, hvec, fun _ _ => rfl, fun R h => absurd (hreach R R) (h R trivial)⟩
    ⟨fun _ => zero_le_one, hmul, fun _ _ => rfl, fun R h => absurd (hreach R R) (h R trivial)⟩
    ()
  rw [hB] at h
  convert h using 2
  simp
  field_simp

/-- **The largest derivation at even odds.** The largest size of `N` independent derivations of
`o → ⟨o⟩⟨o⟩ | a` at even odds, over `N²`, converges in law to the Fréchet law of shape `1/2` with
the constant `√(2/π)`. -/
theorem tendsto_cdf_sampleMax_branchOrHalt (x : ℝ) :
    Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent
          (branchOrHalt.rowsLaw branchOrHaltLaw isProperLaw_branchOrHaltLaw)
          mass_branchOrHaltLaw ()).toMeasure).map
          fun ω => (sampleMax DerivationLaw.nodeCount N ω : ℝ) / (N : ℝ) ^ 2) x) atTop
      (𝓝 (cdf (frechetMeasure (1 / 2) √(2 / Real.pi)) x)) := by
  have h := tendsto_cdf_sampleMax _ _ (by norm_num : (0 : ℝ) < 1 / 2)
    (Real.sqrt_pos.2 (div_pos two_pos Real.pi_pos))
    (by simpa only [Real.sqrt_eq_rpow (Nat.cast _)] using
      tendsto_sqrt_mul_measureReal_lt_nodeCount_branchOrHalt) x
  simpa only [one_div_one_div, Real.rpow_two] using h

end BranchOrHalt

/-! ### A critical class that reaches another -/

section CriticalChain

open CriticalChainWitness

/-- The generating map of the critical chain at the law `criticalChainLaw`:
`𝔉(x) = (x_A²/2 + x_C/4 + 1/4, x_C²/2 + 1/2)`. -/
theorem evalReal_criticalChainLaw (x : Fin 2 → ℝ) :
    (criticalChain.offspringSystem criticalChainLaw isProperLaw_criticalChainLaw.1).evalReal x =
      ![1 / 2 * x 0 ^ 2 + 1 / 4 * x 1 + 1 / 4, 1 / 2 * x 1 ^ 2 + 1 / 2] := by
  ext R
  rw [MonotonePolySystem.evalReal]
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl
  · refine (Fin.sum_univ_three _).trans ?_
    simp [offspringSystem, criticalChain, criticalChainLaw]
  · refine (Fin.sum_univ_two _).trans ?_
    simp [offspringSystem, criticalChain, criticalChainLaw]

/-- The least solution of the generating map of the critical chain at the law `criticalChainLaw` is
one at both rules. -/
theorem leastSolution_criticalChainLaw :
    (criticalChain.offspringSystem criticalChainLaw
      isProperLaw_criticalChainLaw.1).leastSolution = 1 := by
  set F := criticalChain.offspringSystem criticalChainLaw isProperLaw_criticalChainLaw.1
  have hne := F.leastSolution_ne_top (isProbabilistic_offspringSystem isProperLaw_criticalChainLaw)
  have h := F.evalReal_toReal_leastSolution hne
  rw [evalReal_criticalChainLaw] at h
  have h1 := congrFun h 1
  have h0 := congrFun h 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have e1 : (F.leastSolution 1).toReal = 1 := by
    nlinarith [sq_nonneg ((F.leastSolution 1).toReal - 1)]
  rw [e1] at h0
  have e0 : (F.leastSolution 0).toReal = 1 := by
    nlinarith [sq_nonneg ((F.leastSolution 0).toReal - 1)]
  ext R
  rw [← ENNReal.ofReal_toReal (hne R)]
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;> simp [e0, e1]

/-- Every derivation of the critical chain at the law `criticalChainLaw` finishes, from both rules.
-/
theorem mass_criticalChainLaw (R : Fin 2) :
    DerivationLaw.mass (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw) R
      = 1 := by
  rw [mass_rowsLaw_eq_leastSolution, leastSolution_criticalChainLaw]; rfl

/-- **The depth tail from `A` in the critical chain at the law `criticalChainLaw`, at the iterates
of the generating map:** `√n (1 − (𝔉^n(0))_A)` tends to one, so `n (1 − (𝔉^n(0))_A)` leaves every
bound. As every derivation finishes, these are the masses of a node at depth `n` of
`PricedGrammars.CriticalChainWitness.tendsto_depthMass`. -/
theorem tendsto_mul_one_sub_iterate_criticalChain :
    Tendsto (fun n : ℕ => √(n : ℝ) * (1 - (criticalChain.offspringSystem criticalChainLaw
        isProperLaw_criticalChainLaw.1).evalReal^[n] 0 0)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - (criticalChain.offspringSystem criticalChainLaw
        isProperLaw_criticalChainLaw.1).evalReal^[n] 0 0)) atTop atTop := by
  simpa only [toReal_tsum_lt_height_rowsLaw_of_mass_eq_one isProperLaw_criticalChainLaw
    mass_criticalChainLaw] using tendsto_depthMass isProperLaw_criticalChainLaw

/-- **One minus the size series of `A` in the critical chain at the law `criticalChainLaw` is
asymptotic to `2^{-1/4} (1 − x)^{1/4}` as `x` rises to one.** -/
theorem tendsto_one_sub_sizeSeries_top :
    Tendsto (fun x : ℝ => (1 - ∑' n, (criticalChain.offspringSystem criticalChainLaw
        isProperLaw_criticalChainLaw.1).treeCoeff 0 n * x ^ n) / (1 - x) ^ (1 / 4 : ℝ)) (𝓝[<] 1)
      (𝓝 (2 ^ (-(1 / 4) : ℝ))) := by
  set F := criticalChain.offspringSystem criticalChainLaw isProperLaw_criticalChainLaw.1
  have hP : F.IsProbabilistic := isProbabilistic_offspringSystem isProperLaw_criticalChainLaw
  set f : Fin 2 → ℝ → ℝ := fun R x => ∑' n, F.treeCoeff R n * x ^ n with hf
  have hlim : ∀ R, Tendsto (f R) (𝓝[<] 1) (𝓝 1) :=
    tendsto_sizeSeries_one hP leastSolution_criticalChainLaw
  have hx : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hsq : Tendsto (fun x : ℝ => √(1 - x)) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hx.const_sub 1).sqrt
  have hI : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x ∧ x < 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using hx
  -- the bottom rule
  have hD : Tendsto (fun x => (1 - f 1 x) / √(1 - x)) (𝓝[<] 1) (𝓝 √2) := by
    have h1 : Tendsto (fun x => √(2 * f 1 x / x)) (𝓝[<] 1) (𝓝 √(2 * 1 / 1)) :=
      (((hlim 1).const_mul 2).div hx one_ne_zero).sqrt
    rw [mul_one, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [hI] with x ⟨h0, h1⟩
    obtain ⟨he, hn, hl⟩ := MonotonePolySystem.sizeSeries_eq_and_mem hP h0.le h1.le 1
    rw [evalReal_criticalChainLaw] at he
    simp only [Matrix.cons_val_one] at he
    change f 1 x = x * (1 / 2 * f 1 x ^ 2 + 1 / 2) at he
    change f 1 x ≤ 1 at hl
    have h1x : 0 < 1 - x := by linarith
    have : (1 - f 1 x) ^ 2 = 2 * f 1 x / x * (1 - x) := by field_simp; linarith
    rw [eq_div_iff (Real.sqrt_pos.2 h1x).ne', ← Real.sqrt_mul' _ h1x.le, ← this,
      Real.sqrt_sq (by linarith)]
  -- the top rule
  have hE : Tendsto (fun x => √((1 - f 1 x) / √(1 - x) / 2 + 2 * f 0 x / x * √(1 - x)))
      (𝓝[<] 1) (𝓝 √(√2 / 2 + 2 * 1 / 1 * 0)) :=
    ((hD.div_const 2).add ((((hlim 0).const_mul 2).div hx one_ne_zero).mul hsq)).sqrt
  have hc : √(√2 / 2 + 2 * 1 / 1 * 0) = (2 : ℝ) ^ (-(1 / 4) : ℝ) := by
    rw [mul_zero, add_zero, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      show (2 : ℝ) ^ (1 / 2 : ℝ) / 2 = 2 ^ (-(1 / 2) : ℝ) by
        rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub two_pos, Real.rpow_one],
      ← Real.rpow_mul two_pos.le]
    norm_num
  rw [hc] at hE
  refine hE.congr' ?_
  filter_upwards [hI] with x ⟨h0, h1⟩
  obtain ⟨he, hn, hl⟩ := MonotonePolySystem.sizeSeries_eq_and_mem hP h0.le h1.le 0
  rw [evalReal_criticalChainLaw] at he
  simp only [Matrix.cons_val_zero] at he
  change f 0 x = x * (1 / 2 * f 0 x ^ 2 + 1 / 4 * f 1 x + 1 / 4) at he
  change f 0 x ≤ 1 at hl
  change _ = (1 - f 0 x) / _
  have h1x : 0 < 1 - x := by linarith
  have hs : 0 < √(1 - x) := Real.sqrt_pos.2 h1x
  have hq : (1 - x) ^ (1 / 4 : ℝ) = √(√(1 - x)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h1x.le]; norm_num
  have key : (1 - f 0 x) ^ 2
      = ((1 - f 1 x) / √(1 - x) / 2 + 2 * f 0 x / x * √(1 - x)) * √(1 - x) := by
    rw [add_mul, mul_assoc _ √(1 - x), Real.mul_self_sqrt h1x.le]
    field_simp
    linarith
  rw [hq, eq_div_iff (Real.sqrt_pos.2 hs).ne', ← Real.sqrt_mul' _ hs.le, ← key,
    Real.sqrt_sq (by linarith)]

/-- **The size tail from `A` in the critical chain at the law `criticalChainLaw` is of order
`n^{-1/4}`:** `n^{1/4} · P(|τ| > n) → 2^{-1/4} / Γ(3/4)`. -/
theorem tendsto_rpow_mul_measureReal_lt_nodeCount :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ) * (CriticalSize.derivPMFOfConsistent
        (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw)
        mass_criticalChainLaw 0).toMeasure.real {τ | n < DerivationLaw.nodeCount τ}) atTop
      (𝓝 (2 ^ (-(1 / 4) : ℝ) / Real.Gamma (3 / 4))) := by
  have hts := summable_treeCoeff_offspringSystem isProperLaw_criticalChainLaw 0
  have hgf := tendsto_one_sub_sizeSeries_top
  have h := Tauberian.tendsto_rpow_mul_tsum_tail (MonotonePolySystem.treeCoeff_nonneg _ 0) hts
    (by norm_num) (by norm_num) hgf
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h
  refine h.congr fun n => ?_
  rw [measureReal_lt_nodeCount_eq_tsum_treeCoeff isProperLaw_criticalChainLaw
    mass_criticalChainLaw hts
    (Tauberian.tsum_eq_one_of_tendsto_one_sub_div_rpow hts (by norm_num) hgf)]

/-- The constant `2^{-1/4} / Γ(3/4)` of the size tail from `A` in the critical chain is positive. -/
theorem tailConstant_pos : (0 : ℝ) < 2 ^ (-(1 / 4) : ℝ) / Real.Gamma (3 / 4) :=
  div_pos (by positivity) (Real.Gamma_pos_of_pos (by norm_num))

/-- **The largest derivation from `A` in the critical chain at the law `criticalChainLaw` is of
order `N⁴`:** over `N⁴` the largest size of `N` independent derivations converges in law to the
Fréchet law of shape `1/4` with the constant `2^{-1/4} / Γ(3/4)`. -/
theorem tendsto_cdf_sampleMax_criticalChain (x : ℝ) :
    Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N => (CriticalSize.derivPMFOfConsistent
        (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw)
        mass_criticalChainLaw 0).toMeasure).map
          fun ω => (sampleMax DerivationLaw.nodeCount N ω : ℝ) / (N : ℝ) ^ 4) x) atTop
      (𝓝 (cdf (frechetMeasure (1 / 4) (2 ^ (-(1 / 4) : ℝ) / Real.Gamma (3 / 4))) x)) := by
  have h := tendsto_cdf_sampleMax _ _ (by norm_num) tailConstant_pos
    tendsto_rpow_mul_measureReal_lt_nodeCount x
  simpa only [one_div_one_div, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h

/-- **The order `N²` fails:** for every `x` the probability that the largest of `N` independent
derivations from `A` in the critical chain at the law `criticalChainLaw` has size at most `x N²`
tends to zero. -/
theorem tendsto_measureReal_sampleMax_criticalChain_le (x : ℝ) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N => (CriticalSize.derivPMFOfConsistent
        (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw)
        mass_criticalChainLaw 0).toMeasure).real
          {ω | (sampleMax DerivationLaw.nodeCount N ω : ℝ) ≤ x * (N : ℝ) ^ 2}) atTop (𝓝 0) := by
  refine tendsto_measureReal_sampleMax_le_zero _ _ (by norm_num) tailConstant_pos
    tendsto_rpow_mul_measureReal_lt_nodeCount ?_
  have h : Tendsto (fun N : ℕ => x * ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 (x * 0)) :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_mul x
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [one_div_one_div, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

end CriticalChain

/-! ### A cyclic component entered with probability zero -/

section DeadLoop

open BottleneckWitness

/-- The law `(0, 1)` on `A → ⟨A⟩ | a`: the loop has probability zero, the exit one. -/
def deadLoopLaw : loopExit.ProdFun := fun (_ : Unit) (p : Bool) => if p then 1 else 0

theorem isProperLaw_deadLoopLaw : loopExit.IsProperLaw deadLoopLaw := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · cases p <;> simp [deadLoopLaw]
  · change ∑ p : Bool, (if p then (1 : ℝ) else 0) = 1
    simp

theorem isSubcriticalLaw_deadLoopLaw : loopExit.IsSubcriticalLaw deadLoopLaw := by
  refine (isSubcriticalLaw_iff_exists_one_add_mulVec_le _ isProperLaw_deadLoopLaw.1).2
    ⟨1, zero_le_one, fun R => ?_⟩
  have h0 : loopExit.meanMatrix deadLoopLaw = 0 := by
    ext i j
    change ∑ p : Bool, (if p then (1 : ℝ) else 0) * ((if p then 0 else 1 : ℕ) : ℝ) = 0
    simp
  simp [h0]

/-- The rule of `A → ⟨A⟩ | a` lies in a cyclic component. -/
theorem not_isAcyclicBelow_loopExit : ¬ Condensation.IsAcyclicBelow loopExit () := by
  intro h
  exact (h () ((Condensation.mem_downClosure _ _ _).2 (Or.inl rfl))).2 ⟨false, one_ne_zero⟩

/-- **A loop of probability zero.** Along independent draws at the law `(0, 1)` on `A → ⟨A⟩ | a`,
almost surely the largest size among the first `N`, over `log N`, tends to zero. -/
theorem ae_tendsto_prefixMax_deadLoopLaw :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
        loopExit.derivationMeasure deadLoopLaw isProperLaw_deadLoopLaw ()),
      Tendsto (fun N : ℕ =>
        (prefixMax (fun i => DerivationLaw.nodeCount (ω i)) N : ℝ) / Real.log N) atTop
        (𝓝 0) := by
  have := loopExit.isProbabilityMeasure_derivationMeasure isProperLaw_deadLoopLaw
    isSubcriticalLaw_deadLoopLaw ()
  have h1 : ∀ᵐ τ ∂loopExit.derivationMeasure deadLoopLaw isProperLaw_deadLoopLaw (),
      DerivationLaw.nodeCount τ = 1 := by
    rw [ae_iff, ← Set.biUnion_of_singleton {τ | ¬ DerivationLaw.nodeCount τ = 1}]
    refine (measure_biUnion_null_iff (Set.to_countable _)).2 fun τ hτ => ?_
    rw [RootConditioning.derivationMeasure_singleton _ _ isSubcriticalLaw_deadLoopLaw]
    cases τ with
    | node p ch =>
      rw [Derivation.prob_node]
      cases p with
      | false => simp [deadLoopLaw]
      | true =>
        refine absurd ?_ (show ¬ DerivationLaw.nodeCount _ = 1 from hτ)
        refine (DerivationLaw.nodeCount_node_sum (G := loopExit) (R := ()) true ch).trans ?_
        exact congrArg (1 + ·) (a₂ := 0) ((Fintype.sum_unique _).trans (Fin.sum_univ_zero _))
  refine ae_tendsto_prefixMax_div_log_zero _ _ fun t => ?_
  rw [lintegral_congr_ae (g := fun _ => ENNReal.ofReal (Real.exp (t * 1)))
    (h1.mono fun τ hτ => by simp [hτ])]
  simp

end DeadLoop

end PricedGrammars.LargestDerivationWitness

end
