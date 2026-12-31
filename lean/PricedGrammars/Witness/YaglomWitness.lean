/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.DerivationLaw.Moments.ConsistentFirstMoment
public import PricedGrammars.Witness.CriticalPairWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.WielandtSharp
import PricedGrammars.Classical.PolynomialSystem.YaglomCore
import PricedGrammars.DerivationLaw.BranchingProcess.YaglomOnGrammar
import PricedGrammars.Witness.KestenTreeWitness

/-!
# Witness grammars for Yaglom's theorem on the grammar

Two grammars read against the statements of
`PricedGrammars.DerivationLaw.BranchingProcess.YaglomOnGrammar`: the critical binary law
"branch or halt" at even odds, on which the constants of Yaglom's limit are computed, and a
periodic two-rule grammar on which the direction of a deep generation has no limit.

## Main definitions

* `YaglomWitness.alternatingPair`, `YaglomWitness.alternatingPairLaw` — the skeleton
  `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b` and its law, `(1, 0)` at `A` and `(1/2, 1/2)` at `B`.

## Main results

* `YaglomWitness.branchOrHalt_yaglom_witness` — on `S → ⟨S⟩⟨S⟩ | ε` at `(1/2, 1/2)`:
  `u = v = 1`, `B = 1/2`, `n · Q(a node at depth n) → 2`, and `Z_n / n` given a node at depth
  `n` converges in law to the exponential law of mean `1/2`.
* `YaglomWitness.alternatingPair_derivCensus_ne_zero` — on the alternating pair, a rule present
  at depth `n` of a derivation is its root rule exactly when `n` is even.
* `YaglomWitness.alternatingPair_witness` — the alternating law is proper with an irreducible,
  critical, non-primitive mean matrix and a branching production; its total masses are one; from
  `A` the census lives on `A` at even depths and on `B` at odd depths; and the law of `Z_n / n`
  given a node at depth `n` converges, against bounded continuous functions, to no measure.

## Modeling decisions

* The skeletons and laws are written as literals; "branch or halt" is the library's
  `CriticalPair.branchOrHalt` with `CriticalPair.branchOrHaltLaw`.
* On the alternating pair `u = (1/4, 1/2)` and `v = (2, 1)`. Non-convergence is shown with the
  bounded continuous function `y ↦ exp (-2 max (y 0) 0)`: along even depths its expectation is
  the Laplace transform of `⟨Z_n, v⟩ / n` at `1`, tending to `1 / (1 + B) < 1`, and along odd
  depths it is the transform at `0`, tending to `1`.

## Scope

* These are concrete witnesses only; no general statement is made here. At a periodic mean
  matrix only the failure of the vector limit is shown, not a limit along residue classes.

## Tags

witness, Yaglom's theorem, periodic mean matrix, critical branching
-/
@[expose] public section

open scoped ENNReal Matrix
open MeasureTheory Filter Topology ProbabilityTheory

namespace PricedGrammars.YaglomWitness

open Skeleton DerivationLaw CriticalPair KestenTreeWitness

/-- **Yaglom's limit on "branch or halt" at even odds.** The vectors `u = v = 1` are fixed by the
mean matrix on either side, the mean `B` of the limit is `1/2`, `n` times the probability of a node
at depth `n` tends to `2`, and the number `Z_n` of nodes at depth `n`, divided by `n`, given a node
at depth `n` converges in law to the exponential law of mean `1/2`. -/
theorem branchOrHalt_yaglom_witness :
    let one : Unit → ℝ := fun _ => 1
    branchOrHalt.meanMatrix branchOrHaltLaw *ᵥ one = one ∧
    one ᵥ* branchOrHalt.meanMatrix branchOrHaltLaw = one ∧ one ⬝ᵥ one = 1 ∧
    (∑ T, one T * ∑ p : branchOrHalt.Production T, branchOrHaltLaw T p *
      ((∑ S, (branchOrHalt.mult T p S : ℝ) * one S) ^ 2 -
        ∑ S, (branchOrHalt.mult T p S : ℝ) * one S ^ 2)) / 2 = 1 / 2 ∧
    ∀ hQ : branchOrHalt.IsProperLaw branchOrHaltLaw,
      Tendsto (fun n : ℕ => (n : ℝ) * (∑' τ : branchOrHalt.Derivation (),
          if n < DerivationLaw.height τ then
            DerivationLaw.derivMass (branchOrHalt.rowsLaw branchOrHaltLaw hQ) τ
          else 0).toReal) atTop (𝓝 2) ∧
      ∀ (hcons : ∀ T, DerivationLaw.mass (branchOrHalt.rowsLaw branchOrHaltLaw hQ) T = 1)
        (f : BoundedContinuousFunction ℝ ℝ),
        Tendsto (fun n : ℕ => ∫ τ, f ((DerivationLaw.derivCensus τ n () : ℝ) / n)
            ∂(ProbabilityTheory.cond
              (CriticalSize.derivPMFOfConsistent
                (branchOrHalt.rowsLaw branchOrHaltLaw hQ) hcons ()).toMeasure
              {τ | n < DerivationLaw.height τ})) atTop
          (𝓝 (∫ x, f x ∂(ProbabilityTheory.expMeasure 2))) := by
  intro one
  have hmv : branchOrHalt.meanMatrix branchOrHaltLaw *ᵥ one = one := by
    rw [meanMatrix_branchOrHaltLaw]; funext i; simp [one, Matrix.mulVec, dotProduct]
  have hvm : one ᵥ* branchOrHalt.meanMatrix branchOrHaltLaw = one := by
    rw [meanMatrix_branchOrHaltLaw]; funext i; simp [one, Matrix.vecMul, dotProduct]
  have huv : one ⬝ᵥ one = 1 := by simp [one, dotProduct]
  have hB : (∑ T, one T * ∑ p : branchOrHalt.Production T, branchOrHaltLaw T p *
      ((∑ S, (branchOrHalt.mult T p S : ℝ) * one S) ^ 2 -
        ∑ S, (branchOrHalt.mult T p S : ℝ) * one S ^ 2)) / 2 = 1 / 2 := by
    simp [one, Fin.sum_univ_two]
    norm_num
  have hnl : ∃ R, ∃ p : branchOrHalt.Production R, 0 < branchOrHaltLaw R p ∧
      2 ≤ ∑ S, branchOrHalt.mult R p S := ⟨(), (0 : Fin 2), by norm_num, by simp⟩
  have hcrit : (branchOrHalt.meanMatrix branchOrHaltLaw).realRadius = 1 := by
    rw [meanMatrix_branchOrHaltLaw, Matrix.realRadius_unit (by simp)]
    simp
  refine ⟨hmv, hvm, huv, hB, fun hQ => ⟨?_, fun hcons f => ?_⟩⟩
  · have h := Skeleton.tendsto_mul_tsum_lt_height_rowsLaw hQ
      isIrreducible_meanMatrix_branchOrHaltLaw (u := one) (v := one) (fun _ => one_pos)
      (fun _ => one_pos) hvm hmv huv hnl ()
    rw [hB] at h
    convert h using 2
    norm_num [one]
  · have h := (Skeleton.tendsto_cond_lt_height_dotProduct_div_critical hQ
      isIrreducible_meanMatrix_branchOrHaltLaw hcrit hnl (u := one) (v := one) (fun _ => one_pos)
      (fun _ => one_pos) hvm hmv huv ()).2.1 f
    rw [hB] at h
    convert h using 4
    · simp [one, dotProduct]
    · norm_num

/-- **The alternating pair**: rules `0 = A` and `1 = B`, each with two productions;
`A → ⟨B⟩⟨B⟩` (production `0`) and `A → a` (production `1`), `B → ⟨A⟩` (production `0`) and
`B → b` (production `1`). -/
abbrev alternatingPair : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if (p : ℕ) = 0 ∧ S ≠ R then (if R = 0 then 2 else 1) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The alternating law**: `(1, 0)` on the productions of `A`, `(1/2, 1/2)` on those of `B`, on
the alternating pair. -/
noncomputable abbrev alternatingPairLaw : alternatingPair.ProdFun :=
  fun R p => if R = 0 then (if (p : ℕ) = 0 then 1 else 0) else 1 / 2

/-- On the alternating pair a rule at depth `n` of a derivation is its root rule exactly
when `n` is even. -/
theorem alternatingPair_derivCensus_ne_zero {R : Fin 2} (τ : alternatingPair.Derivation R)
    (n : ℕ) (S : Fin 2) (h : DerivationLaw.derivCensus τ n S ≠ 0) : (S = R ↔ Even n) := by
  induction τ generalizing n S with
  | @node R p ch ih =>
    cases n with
    | zero =>
      rw [DerivationLaw.derivCensus_zero] at h
      simp only [DerivationLaw.single] at h
      simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
      simp [h]
    | succ n =>
      rw [DerivationLaw.derivCensus_node_succ, Finset.sum_apply] at h
      obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [Finset.sum_apply] at hU
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU
      have hm : 0 < alternatingPair.mult R p U := lt_of_le_of_lt (Nat.zero_le _) i.2
      have hUR : U ≠ R := by
        by_contra hUR
        simp [hUR] at hm
      have key : S = R ↔ ¬ S = U := by
        fin_cases R <;> fin_cases U <;> fin_cases S <;> simp_all
      rw [key, ih U i n S hi, Nat.even_add_one]

/-- **Without primitivity the direction of a deep generation need not have a limit.** On the
alternating pair at the alternating law: a proper law, an irreducible critical periodic mean matrix,
a production of positive probability with two references, total masses one; from `A`, a generation
at even depth has no `B` and one at odd depth no `A`; and the law, from `A`, of the vector of node
counts at depth `n`, divided by `n`, given a node at depth `n` converges to no measure against
bounded continuous functions. -/
theorem alternatingPair_witness :
    alternatingPair.IsProperLaw alternatingPairLaw ∧
    (alternatingPair.meanMatrix alternatingPairLaw).IsIrreducible ∧
    (alternatingPair.meanMatrix alternatingPairLaw).realRadius = 1 ∧
    ¬ (alternatingPair.meanMatrix alternatingPairLaw).IsPrimitive ∧
    (∃ R, ∃ p : alternatingPair.Production R,
      0 < alternatingPairLaw R p ∧ 2 ≤ ∑ S, alternatingPair.mult R p S) ∧
    (∀ (hQ : alternatingPair.IsProperLaw alternatingPairLaw) (T : Fin 2),
      DerivationLaw.mass (alternatingPair.rowsLaw alternatingPairLaw hQ) T = 1) ∧
    (∀ (τ : alternatingPair.Derivation 0) (n : ℕ),
      (Even n → DerivationLaw.derivCensus τ n 1 = 0) ∧
      (Odd n → DerivationLaw.derivCensus τ n 0 = 0)) ∧
    ∀ (hQ : alternatingPair.IsProperLaw alternatingPairLaw)
      (hcons : ∀ T, DerivationLaw.mass (alternatingPair.rowsLaw alternatingPairLaw hQ) T = 1),
      ¬ ∃ ν : Measure (Fin 2 → ℝ), ∀ f : BoundedContinuousFunction (Fin 2 → ℝ) ℝ,
        Tendsto (fun n : ℕ =>
            ∫ τ, f ((n : ℝ)⁻¹ • fun S => (DerivationLaw.derivCensus τ n S : ℝ))
              ∂(ProbabilityTheory.cond
                (CriticalSize.derivPMFOfConsistent
                  (alternatingPair.rowsLaw alternatingPairLaw hQ) hcons 0).toMeasure
                {τ | n < DerivationLaw.height τ})) atTop
          (𝓝 (∫ x, f x ∂ν)) := by
  have hQ : alternatingPair.IsProperLaw alternatingPairLaw := by
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · fin_cases R <;> fin_cases p <;> norm_num [alternatingPairLaw]
    · change ∑ p : Fin 2, alternatingPairLaw R p = 1
      fin_cases R <;> norm_num [alternatingPairLaw, Fin.sum_univ_two]
  have hM : alternatingPair.meanMatrix alternatingPairLaw = !![0, 2; 1 / 2, 0] := by
    ext R S
    rw [meanMatrix_apply]
    fin_cases R <;> fin_cases S <;> norm_num [Fin.sum_univ_two, alternatingPairLaw]
  have hnn : ∀ i j, 0 ≤ (!![0, 2; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num
  have hirr : (alternatingPair.meanMatrix alternatingPairLaw).IsIrreducible := by
    rw [hM, Matrix.isIrreducible_iff_exists_pow_pos hnn]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨2, by norm_num, by norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  set v : Fin 2 → ℝ := ![2, 1] with hvdef
  set u : Fin 2 → ℝ := ![1 / 4, 1 / 2] with hudef
  have hv : ∀ R, 0 < v R := fun R => by fin_cases R <;> norm_num [v]
  have hu : ∀ R, 0 < u R := fun R => by fin_cases R <;> norm_num [u]
  have hvm : alternatingPair.meanMatrix alternatingPairLaw *ᵥ v = v := by
    rw [hM]; ext i; fin_cases i <;> norm_num [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hum : u ᵥ* alternatingPair.meanMatrix alternatingPairLaw = u := by
    rw [hM]; ext i; fin_cases i <;> norm_num [u, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have huv : u ⬝ᵥ v = 1 := by norm_num [u, v, dotProduct, Fin.sum_univ_two]
  have hρ : (alternatingPair.meanMatrix alternatingPairLaw).realRadius = 1 :=
    Matrix.realRadius_eq_of_mulVec_eq hirr.nonneg hv zero_le_one fun i => by rw [hvm, one_mul]
  have hprim : ¬ (alternatingPair.meanMatrix alternatingPairLaw).IsPrimitive := by
    rw [hM, Matrix.isPrimitive_iff_pow_wielandt_pos hnn]
    intro h
    have := h 0 1
    norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two] at this
  have hnl : ∃ R, ∃ p : alternatingPair.Production R,
      0 < alternatingPairLaw R p ∧ 2 ≤ ∑ S, alternatingPair.mult R p S :=
    ⟨0, (0 : Fin 2), by norm_num [alternatingPairLaw], by simp [Fin.sum_univ_two]⟩
  have hpar : ∀ (τ : alternatingPair.Derivation 0) (n : ℕ),
      (Even n → DerivationLaw.derivCensus τ n 1 = 0) ∧
      (Odd n → DerivationLaw.derivCensus τ n 0 = 0) := fun τ n =>
    ⟨fun he => by_contra fun h => absurd ((alternatingPair_derivCensus_ne_zero τ n 1 h).2 he)
      (by decide),
     fun ho => by_contra fun h => (Nat.not_even_iff_odd.2 ho)
      ((alternatingPair_derivCensus_ne_zero τ n 0 h).1 rfl)⟩
  refine ⟨hQ, hirr, hρ, hprim, hnl,
    fun hQ' T => forall_mass_rowsLaw_eq_one_of_isIrreducible hQ' hirr hρ.le hnl T, hpar, ?_⟩
  rintro hQ' hcons ⟨ν, hν⟩
  have hY := Skeleton.tendsto_cond_lt_height_dotProduct_div_critical hQ' hirr hρ hnl hu hv
    hum hvm huv 0
  set F := alternatingPair.offspringSystem alternatingPairLaw hQ'.1
  have hB : 0 < u ⬝ᵥ F.hessianOne v / 2 := half_pos (F.dotProduct_hessianOne_pos hu hv hnl)
  set P : ℕ → Measure (alternatingPair.Derivation 0) := fun n => ProbabilityTheory.cond
    (CriticalSize.derivPMFOfConsistent (alternatingPair.rowsLaw alternatingPairLaw hQ') hcons
      0).toMeasure {τ | n < DerivationLaw.height τ} with hP
  have h1 : Tendsto (fun n : ℕ => ∫ τ, Real.exp (-1 *
      ((fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ v / n)) ∂P n) atTop
      (𝓝 (1 / (1 + 1 * (u ⬝ᵥ F.hessianOne v / 2)))) := hY.1 1 zero_le_one
  have h0 : Tendsto (fun n : ℕ => ∫ τ, Real.exp (-0 *
      ((fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ v / n)) ∂P n) atTop
      (𝓝 (1 / (1 + 0 * (u ⬝ᵥ F.hessianOne v / 2)))) := hY.1 0 le_rfl
  let f : BoundedContinuousFunction (Fin 2 → ℝ) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun y => Real.exp (-(2 * max (y 0) 0)))
      (by fun_prop) 1 fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg zero_le_two (le_max_right _ _)
  have hf := hν f
  have hev : ∀ m, ∫ τ, f ((((2 * m : ℕ) : ℝ))⁻¹ • fun S =>
        (DerivationLaw.derivCensus τ (2 * m) S : ℝ)) ∂P (2 * m) =
      ∫ τ, Real.exp (-1 * ((fun S => (DerivationLaw.derivCensus τ (2 * m) S : ℝ)) ⬝ᵥ v /
        ((2 * m : ℕ) : ℝ))) ∂P (2 * m) := fun m => by
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    have h1 := (hpar τ (2 * m)).1 (even_two_mul m)
    simp only [f, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Pi.smul_apply,
      smul_eq_mul, dotProduct, Fin.sum_univ_two, h1, v]
    rw [max_eq_left (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Nat.cast_nonneg _))]
    congr 1
    simp
    ring
  have hodd : ∀ m, ∫ τ, f ((((2 * m + 1 : ℕ) : ℝ))⁻¹ • fun S =>
        (DerivationLaw.derivCensus τ (2 * m + 1) S : ℝ)) ∂P (2 * m + 1) =
      ∫ τ, Real.exp (-0 * ((fun S => (DerivationLaw.derivCensus τ (2 * m + 1) S : ℝ)) ⬝ᵥ v /
        ((2 * m + 1 : ℕ) : ℝ))) ∂P (2 * m + 1) := fun m => by
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    have h0 := (hpar τ (2 * m + 1)).2 (odd_two_mul_add_one m)
    simp [f, h0]
  have htwo : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have htwo1 : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have hL1 := tendsto_nhds_unique (hf.comp htwo)
    ((h1.comp htwo).congr fun m => (hev m).symm)
  have hL0 := tendsto_nhds_unique (hf.comp htwo1)
    ((h0.comp htwo1).congr fun m => (hodd m).symm)
  rw [hL0] at hL1
  have hlt : 1 / (1 + 1 * (u ⬝ᵥ F.hessianOne v / 2)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  rw [zero_mul, add_zero, div_one] at hL1
  linarith

end PricedGrammars.YaglomWitness
