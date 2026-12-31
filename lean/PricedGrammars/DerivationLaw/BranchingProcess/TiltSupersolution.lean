/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
public import PricedGrammars.DerivationLaw.BranchingProcess.TiltOperator
public import PricedGrammars.DerivationLaw.Census.GradedCensusStratum
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.DerivationLaw.Census.GradedMass
import PricedGrammars.DerivationLaw.Census.GradedStratumFamily

/-!
# The shared tilt supersolution: subcriticality buys a finite tilt past `1`

A **finite tilt supersolution at some multiplier strictly above one** gives a finite generating
function of derivation size there (`DerivationLaw.mgf_ne_top`). This file constructs one for
every nonnegative row-normalized assignment whose mean matrix is subcritical, cyclic or not, and
reads off a finite exponential moment of derivation size at some multiplier `z > 1`. It also
gives bounds on single derivations and on a grade's census under a production floor.

## Main definitions

* `TiltSupersolution.neumannOneAssign` — the Neumann vector `v = Σ_k M^k·𝟙` of an assignment's
  mean matrix.
* `TiltSupersolution.superConstAssign` — the grammar's total second-order coefficient at that
  vector.

## Main results

### The construction

Let `M` be the mean matrix and `v = Σ_k M^k·𝟙` the Neumann vector, so
`M·v + 𝟙 = v` and `v ≥ 0` (`neumannOneAssign_eq`, `neumannOneAssign_nonneg`; summability is the
converse Neumann statement `Matrix.summable_pow_apply_of_spectralRadius_lt_one`). Take

    `Z = 𝟙 + t·v`,   `z = 1 + δ`.

For `0 ≤ t ≤ 1` the height product obeys the quadratic bound of `MonomialBounds`,

    `Π_S (1 + t·v_S)^{c_p(S)} ≤ 1 + t·Σ_S c_p(S)v_S + t²·(Σ_S c_p(S)v_S)·Π_S(1+v_S)^{c_p(S)}`,

so summing against the probability row and using `M·v = v − 𝟙`,

    `T_z(Z)(R) ≤ (1 + δ)·(1 + t·(v_R − 1) + t²·C)`

with `C` a single constant read off the grammar (the total, over *all*
productions, of the second-order coefficient — a sum, not a maximum, so the constant needs
no nonemptiness hypothesis). Choosing `t` so small that `t·C ≤ 1/2` makes
`−t + t²C ≤ −t/2`, and then `δ = t/(2·B₀)` with `B₀` a crude bound on the
bracket spends exactly that slack. No implicit function theorem and no fixed-point index
is used.

### The statements

* `exists_tiltSupersolution_assign` — the object itself, for an **arbitrary
  nonnegative row-normalized assignment** with `ρ(meanMatrix Pr) < 1`: some `z > 1` and
  `Z ≥ 1` with `tiltOp Pr z Z ≤ Z`.
* `isTiltSupersolution_ofReal_assign` — such a real supersolution is an `ℝ≥0∞` tilt
  supersolution of the offspring law `ResidualLedger.lawOf G Pr` (`productionLaw_lawOf`:
  its production weights are the assignment).
* `exists_mgf_ne_top_gt_one_assign` — a finite exponential moment of the total progeny at some
  `z > 1`, at every rule, for the offspring law of any such assignment.
* `superConstAssign_nonneg`, `sum_superTermAssign_le` — the second-order constant is nonnegative
  and dominates every rule's second-order total.
* `pow_nodeCount_le_weight`, `pow_le_stratumMax`, `gradedSum_zero_mul_pow_le` — the production
  floor's bounds, read on a single derivation, on the peak weight of a grade, and on the grade's
  census.
* `PressureWeightForm.gradedSum_zero_le_pow_inv`, `PressureWeightForm.rpow_weight_le_pow`,
  `PressureWeightForm.gradedSum_le_mul_pow`, `PressureWeightForm.gradedSum_le_pow`,
  `PressureWeightForm.pow_le_gradedSum` — the two-sided estimate on a grade's census under a
  production floor `P_min` (`qmin` in the statements; all but the first also assume `P_min ≤ 1`;
  the lower bound needs a nonempty grade).

## Modeling decisions

* **Rows as input.** The statements take an arbitrary nonnegative row-normalized assignment `Pr` on
  a `Skeleton` whose mean matrix is subcritical (`ρ(meanMatrix Pr) < 1`); the law priced at a
  nonnegative fixed point `Γ̄` of `Φ` (`G.P Γ`, uniform share vector) is an instance, subcritical by
  `Skeleton.isSubcriticalLaw_pricingOutput_of_isClosedShare`. The law on derivations is
  `ResidualLedger.lawOf G Pr`.
* **Size and tilt.** Size is the node count of a complete derivation (`nodeCount`); the tilt is
  the multiplier `z` of the `ℝ≥0∞`-valued generating function `mgf`. It is a measurement: no law
  is changed.
* **Floors.** The last sections take an arbitrary offspring law with a lower bound `P_min`
  (`pmin`, resp. `qmin`, in the statements) on every production's probability.

## Scope

Subcriticality is a hypothesis, not derived. A multiplier `z > 1` is only shown to exist; no
explicit margin is given and it is not the critical value. No tail bound on derivation size, no
positivity statement for the critical tilt and no divergence of the generating function are
stated here. The census bounds are exponential in the grade with bases read off the floor, not
sharp. Of the `PressureWeightForm` estimates all but
`PressureWeightForm.gradedSum_zero_le_pow_inv` assume `P_min ≤ 1`; the floor bounds
`pow_le_stratumMax` and `gradedSum_zero_mul_pow_le` do not.

## Implementation notes

`TiltSupersolution.superConstAssign` is a **sum** over all productions rather than a
maximum over rules, so it exists with no nonemptiness hypothesis and still
dominates the total at every rule (`TiltSupersolution.sum_superTermAssign_le`). The whole
construction is carried at the level of an arbitrary nonnegative row-normalized
assignment, and strict positivity of the rows is not needed.

## Tags

exponential tilt, supersolution, Neumann series, subcriticality, total progeny
-/

@[expose] public section

open scoped BigOperators Topology ENNReal NNReal

open Matrix Filter

namespace PricedGrammars

namespace TiltSupersolution

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : Skeleton V}

/-! ### The construction, at an arbitrary normalized assignment

The construction uses only **nonnegativity** and **row-normalization** of the
assignment, plus subcriticality of its mean matrix: an arbitrary assignment
`Pr` with `Pr ≥ 0`, rows summing to one at every rule, and
`ρ(meanMatrix Pr) < 1`. (Strict positivity is *not* needed.) -/

/-- The Neumann vector `Σ_k M^k·𝟙` of an arbitrary assignment's mean matrix `M`. JUNK VALUE: `0` at
a coordinate where the series is not summable. -/
noncomputable def neumannOneAssign (G : Skeleton V)
    (Pr : ∀ R : V, G.Production R → ℝ) : V → ℝ :=
  neumannSolve (G.meanMatrix Pr) (fun _ => 1)

/-- The Neumann vector of a nonnegative assignment is nonnegative. -/
theorem neumannOneAssign_nonneg {Pr : ∀ R : V, G.Production R → ℝ}
    (hP0 : ∀ (R : V) (p : G.Production R), 0 ≤ Pr R p) (i : V) :
    0 ≤ neumannOneAssign G Pr i := by
  rw [neumannOneAssign, neumannSolve]
  refine tsum_nonneg fun k => ?_
  have hM0 : ∀ a b : V, 0 ≤ G.meanMatrix Pr a b := fun a b => by
    rw [G.meanMatrix_apply]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hP0 a p) (Nat.cast_nonneg _)
  exact Matrix.mulVec_nonneg (Matrix.pow_apply_nonneg hM0 k) (fun _ => zero_le_one) i

/-- The defining identity `M·v + 𝟙 = v` of the Neumann vector `v` of an assignment whose mean matrix
`M` has spectral radius below one. -/
theorem neumannOneAssign_eq {Pr : ∀ R : V, G.Production R → ℝ}
    (hsubc : spectralRadius ℂ ((G.meanMatrix Pr).map Complex.ofReal) < 1)
    (i : V) :
    1 + (G.meanMatrix Pr *ᵥ neumannOneAssign G Pr) i
      = neumannOneAssign G Pr i := by
  have hsum : ∀ a b : V, Summable fun k => ((G.meanMatrix Pr) ^ k) a b :=
    fun a b => Matrix.summable_pow_apply_of_spectralRadius_lt_one hsubc a b
  have h := congrFun
    (neumannSolve_eq (M := G.meanMatrix Pr) hsum (fun _ => 1)) i
  rw [Pi.add_apply] at h
  exact h.symm

/-- The total second-order coefficient at the assignment's Neumann vector. -/
noncomputable def superConstAssign (G : Skeleton V)
    (Pr : ∀ R : V, G.Production R → ℝ) : ℝ :=
  ∑ e : Σ T : V, G.Production T,
    (∑ S, (G.mult e.1 e.2 S : ℝ) * neumannOneAssign G Pr S)
      * ∏ S, (1 + neumannOneAssign G Pr S) ^ (G.mult e.1 e.2 S)

/-- Each production's second-order term at a nonnegative assignment is nonnegative. -/
theorem superTermAssign_nonneg {Pr : ∀ R : V, G.Production R → ℝ}
    (hP0 : ∀ (R : V) (p : G.Production R), 0 ≤ Pr R p) (T : V) (q : G.Production T) :
    0 ≤ (∑ S, (G.mult T q S : ℝ) * neumannOneAssign G Pr S)
      * ∏ S, (1 + neumannOneAssign G Pr S) ^ (G.mult T q S) :=
  mul_nonneg
    (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _)
      (neumannOneAssign_nonneg hP0 S))
    (Finset.prod_nonneg fun S _ => pow_nonneg
      (by linarith [neumannOneAssign_nonneg (G := G) (Pr := Pr) hP0 S]) _)

/-- A nonnegative assignment's second-order constant is nonnegative. -/
theorem superConstAssign_nonneg {Pr : ∀ R : V, G.Production R → ℝ}
    (hP0 : ∀ (R : V) (p : G.Production R), 0 ≤ Pr R p) :
    0 ≤ superConstAssign G Pr :=
  Finset.sum_nonneg fun e _ => superTermAssign_nonneg hP0 e.1 e.2

/-- Every single rule's second-order total is at most the constant, at a nonnegative assignment. -/
theorem sum_superTermAssign_le {Pr : ∀ R : V, G.Production R → ℝ}
    (hP0 : ∀ (R : V) (p : G.Production R), 0 ≤ Pr R p) (R : V) :
    (∑ q : G.Production R, (∑ S, (G.mult R q S : ℝ) * neumannOneAssign G Pr S)
        * ∏ S, (1 + neumannOneAssign G Pr S) ^ (G.mult R q S))
      ≤ superConstAssign G Pr := by
  classical
  rw [superConstAssign, Fintype.sum_sigma]
  exact Finset.single_le_sum
    (f := fun T => ∑ q : G.Production T,
      (∑ S, (G.mult T q S : ℝ) * neumannOneAssign G Pr S)
        * ∏ S, (1 + neumannOneAssign G Pr S) ^ (G.mult T q S))
    (fun T _ => Finset.sum_nonneg fun q _ => superTermAssign_nonneg hP0 T q)
    (Finset.mem_univ R)

/-- **The tilt supersolution of an arbitrary normalized subcritical
assignment.** No fixed point, no solved charge — nonnegativity,
row-normalization, and `ρ < 1` on the induced mean matrix are all the construction
uses. -/
theorem exists_tiltSupersolution_assign (Pr : ∀ R : V, G.Production R → ℝ)
    (hP0 : ∀ (R : V) (p : G.Production R), 0 ≤ Pr R p)
    (hnorm : ∀ R : V, ∑ p : G.Production R, Pr R p = 1)
    (hsubc : spectralRadius ℂ ((G.meanMatrix Pr).map Complex.ofReal) < 1) :
    ∃ z : ℝ, 1 < z ∧ ∃ Z : V → ℝ, (∀ S, 1 ≤ Z S) ∧
      ∀ R, G.tiltOp Pr z Z R ≤ Z R := by
  classical
  set v : V → ℝ := neumannOneAssign G Pr with hvdef
  have hv0 : ∀ i, 0 ≤ v i := neumannOneAssign_nonneg hP0
  have hveq : ∀ i, 1 + (G.meanMatrix Pr *ᵥ v) i = v i :=
    neumannOneAssign_eq hsubc
  set C : ℝ := superConstAssign G Pr with hCdef
  have hC0 : 0 ≤ C := superConstAssign_nonneg hP0
  set Vs : ℝ := ∑ S, v S with hVsdef
  have hVs0 : 0 ≤ Vs := Finset.sum_nonneg fun S _ => hv0 S
  have hvVs : ∀ R, v R ≤ Vs := fun R =>
    Finset.single_le_sum (f := v) (fun S _ => hv0 S) (Finset.mem_univ R)
  set t : ℝ := min 1 (1 / (2 * (C + 1))) with htdef
  have hCp : (0 : ℝ) < 2 * (C + 1) := by linarith
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htC : t * C ≤ 1 / 2 := by
    have h := min_le_right (1 : ℝ) (1 / (2 * (C + 1)))
    rw [← htdef] at h
    have h1 : t * C ≤ (1 / (2 * (C + 1))) * C := mul_le_mul_of_nonneg_right h hC0
    have h2 : (1 / (2 * (C + 1))) * C ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul,
        div_le_div_iff₀ hCp (by norm_num : (0:ℝ) < 2)]
      linarith
    linarith
  set B₀ : ℝ := 2 + Vs with hB₀def
  have hB₀ : (0 : ℝ) < B₀ := by rw [hB₀def]; linarith
  set δ : ℝ := t / (2 * B₀) with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  refine ⟨1 + δ, by linarith, fun S => 1 + t * v S,
    fun S => by nlinarith [hv0 S], ?_⟩
  intro R
  rw [tiltOp]
  -- the height product, bounded to second order
  have hstep : ∀ p : G.Production R,
      Pr R p * (1 + δ) * ∏ S, (1 + t * v S) ^ (G.mult R p S)
        ≤ (1 + δ) * (Pr R p * (1 + t * (∑ S, (G.mult R p S : ℝ) * v S)
            + t ^ 2 * ((∑ S, (G.mult R p S : ℝ) * v S)
              * ∏ S, (1 + v S) ^ (G.mult R p S)))) := by
    intro p
    have hb := Finset.prod_pow_one_add_smul_le (v := v) hv0 (G.mult R p) ht0.le ht1
    have hP := hP0 R p
    have hfac : (0 : ℝ) ≤ (1 + δ) * Pr R p := by positivity
    calc Pr R p * (1 + δ) * ∏ S, (1 + t * v S) ^ (G.mult R p S)
        = ((1 + δ) * Pr R p) * ∏ S, (1 + t * v S) ^ (G.mult R p S) := by ring
      _ ≤ ((1 + δ) * Pr R p) * (1 + t * (∑ S, (G.mult R p S : ℝ) * v S)
            + t ^ 2 * ((∑ S, (G.mult R p S : ℝ) * v S)
              * ∏ S, (1 + v S) ^ (G.mult R p S))) :=
          mul_le_mul_of_nonneg_left hb hfac
      _ = (1 + δ) * (Pr R p * (1 + t * (∑ S, (G.mult R p S : ℝ) * v S)
            + t ^ 2 * ((∑ S, (G.mult R p S : ℝ) * v S)
              * ∏ S, (1 + v S) ^ (G.mult R p S)))) := by ring
  have hsum1 : ∑ p : G.Production R,
      Pr R p * (1 + δ) * ∏ S, (1 + t * v S) ^ (G.mult R p S)
      ≤ (1 + δ) * ((∑ p : G.Production R, Pr R p)
          + t * (∑ p : G.Production R, Pr R p * (∑ S, (G.mult R p S : ℝ) * v S))
          + t ^ 2 * (∑ p : G.Production R, Pr R p
              * ((∑ S, (G.mult R p S : ℝ) * v S)
                  * ∏ S, (1 + v S) ^ (G.mult R p S)))) := by
    refine le_trans (Finset.sum_le_sum fun p _ => hstep p) ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by linarith)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hone : ∑ p : G.Production R, Pr R p = 1 := hnorm R
  have hlin : (∑ p : G.Production R, Pr R p * (∑ S, (G.mult R p S : ℝ) * v S))
      = (G.meanMatrix Pr *ᵥ v) R := by
    calc ∑ p : G.Production R, Pr R p * (∑ S, (G.mult R p S : ℝ) * v S)
        = ∑ p : G.Production R, ∑ S, Pr R p * ((G.mult R p S : ℝ) * v S) :=
          Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      _ = ∑ S, ∑ p : G.Production R, Pr R p * ((G.mult R p S : ℝ) * v S) :=
          Finset.sum_comm
      _ = ∑ S, (∑ p : G.Production R, Pr R p * (G.mult R p S : ℝ)) * v S :=
          Finset.sum_congr rfl fun S _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ S, G.meanMatrix Pr R S * v S :=
          Finset.sum_congr rfl fun S _ => by
            rw [G.meanMatrix_apply Pr R S]
      _ = (G.meanMatrix Pr *ᵥ v) R := by rw [Matrix.mulVec_apply_eq_sum]
  have hquad : (∑ p : G.Production R, Pr R p
      * ((∑ S, (G.mult R p S : ℝ) * v S)
          * ∏ S, (1 + v S) ^ (G.mult R p S))) ≤ C := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_)
      (sum_superTermAssign_le hP0 R)
    have hPle : Pr R p ≤ 1 := by
      rw [← hone]
      exact Finset.single_le_sum (f := fun q : G.Production R => Pr R q)
        (fun q _ => hP0 R q) (Finset.mem_univ p)
    nlinarith [superTermAssign_nonneg (G := G) (Pr := Pr) hP0 R p]
  -- assemble
  have hMv : (G.meanMatrix Pr *ᵥ v) R = v R - 1 := by linarith [hveq R]
  have hE : (1 : ℝ) + t * (v R - 1) + t ^ 2 * C ≤ 1 + t * v R - t / 2 := by
    nlinarith [htC, ht0.le]
  have hEB : (1 : ℝ) + t * (v R - 1) + t ^ 2 * C ≤ B₀ := by
    rw [hB₀def]
    nlinarith [hvVs R, htC, ht0.le, ht1, hv0 R]
  have hδE : δ * ((1 : ℝ) + t * (v R - 1) + t ^ 2 * C) ≤ t / 2 := by
    have h1 : δ * ((1 : ℝ) + t * (v R - 1) + t ^ 2 * C) ≤ δ * B₀ :=
      mul_le_mul_of_nonneg_left hEB hδ0.le
    have h2 : δ * B₀ = t / 2 := by
      rw [hδdef]; field_simp
    linarith
  refine le_trans hsum1 ?_
  rw [hone, hlin, hMv]
  have hbound : (1 + δ) * (1 + t * (v R - 1)
      + t ^ 2 * (∑ p : G.Production R, Pr R p
          * ((∑ S, (G.mult R p S : ℝ) * v S)
              * ∏ S, (1 + v S) ^ (G.mult R p S))))
      ≤ (1 + δ) * (1 + t * (v R - 1) + t ^ 2 * C) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith [hquad, ht0.le]
  refine le_trans hbound ?_
  nlinarith [hE, hδE, hδ0.le]

/-! ### The finite exponential moment -/

omit [DecidableEq V] in
/-- The production weights of `ResidualLedger.lawOf` at a normalized nonnegative
assignment are the assignment itself. -/
theorem productionLaw_lawOf {Pr : ∀ R : V, G.Production R → ℝ}
    (hP0 : ∀ (R : V) (p : G.Production R), 0 ≤ Pr R p)
    (hnorm : ∀ R : V, ∑ p : G.Production R, Pr R p = 1)
    {R : V} (p : G.Production R) :
    (ResidualLedger.lawOf G Pr).productionLaw R p = ENNReal.ofReal (Pr R p) := by
  have hs : ∑ q : G.Production R, ENNReal.ofReal (Pr R q) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => hP0 R q, hnorm R,
      ENNReal.ofReal_one]
  change (ResidualLedger.rowLaw G Pr R) p = _
  rw [ResidualLedger.rowLaw, dif_pos hs, PMF.ofFintype_apply]

omit [DecidableEq V] in
/-- A real tilt supersolution of an arbitrary normalized assignment transports to the `ℝ≥0∞`
supersolution predicate the finiteness theorems consume. Here the assignment is nonnegative, `z ≥ 0`
and the real supersolution is at least `1`. -/
theorem isTiltSupersolution_ofReal_assign {Pr : ∀ R : V, G.Production R → ℝ}
    (hP0 : ∀ (R : V) (p : G.Production R), 0 ≤ Pr R p)
    (hnorm : ∀ R : V, ∑ p : G.Production R, Pr R p = 1)
    {z : ℝ} (hz : 0 ≤ z) {Z : V → ℝ} (hZ1 : ∀ S, 1 ≤ Z S)
    (hsuper : ∀ R, G.tiltOp Pr z Z R ≤ Z R) :
    IsTiltSupersolution (ResidualLedger.lawOf G Pr) (ENNReal.ofReal z)
      (fun R => ENNReal.ofReal (Z R)) := by
  have hZ0 : ∀ S, 0 ≤ Z S := fun S => le_trans zero_le_one (hZ1 S)
  intro R
  have hreal : ∑ p : G.Production R, Pr R p * z * ∏ S, (Z S) ^ (G.mult R p S)
      ≤ Z R := hsuper R
  have hterm : ∀ p : G.Production R,
      ((ResidualLedger.lawOf G Pr).productionLaw R p * ENNReal.ofReal z)
          * ∏ S : V, (ENNReal.ofReal (Z S)) ^ (G.mult R p S)
        = ENNReal.ofReal (Pr R p * z * ∏ S, (Z S) ^ (G.mult R p S)) := by
    intro p
    have hprod : (∏ S : V, (ENNReal.ofReal (Z S)) ^ (G.mult R p S))
        = ENNReal.ofReal (∏ S, (Z S) ^ (G.mult R p S)) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg (hZ0 S) _]
      exact Finset.prod_congr rfl fun S _ => (ENNReal.ofReal_pow (hZ0 S) _).symm
    rw [productionLaw_lawOf hP0 hnorm, ← ENNReal.ofReal_mul (hP0 R p), hprod,
      ← ENNReal.ofReal_mul (mul_nonneg (hP0 R p) hz)]
  calc ∑ p : G.Production R, ((ResidualLedger.lawOf G Pr).productionLaw R p
          * ENNReal.ofReal z)
        * ∏ S : V, (ENNReal.ofReal (Z S)) ^ (G.mult R p S)
      = ∑ p : G.Production R,
          ENNReal.ofReal (Pr R p * z * ∏ S, (Z S) ^ (G.mult R p S)) :=
        Finset.sum_congr rfl fun p _ => hterm p
    _ = ENNReal.ofReal (∑ p : G.Production R,
          Pr R p * z * ∏ S, (Z S) ^ (G.mult R p S)) :=
        (ENNReal.ofReal_sum_of_nonneg fun p _ =>
          mul_nonneg (mul_nonneg (hP0 R p) hz)
            (Finset.prod_nonneg fun S _ => pow_nonneg (hZ0 S) _)).symm
    _ ≤ ENNReal.ofReal (Z R) := ENNReal.ofReal_le_ofReal hreal

/-- **A finite exponential moment at some `z > 1`, for an arbitrary nonnegative normalized
subcritical assignment.** No fixed point and no strict positivity is assumed. -/
theorem exists_mgf_ne_top_gt_one_assign (Pr : ∀ R : V, G.Production R → ℝ)
    (hP0 : ∀ (R : V) (p : G.Production R), 0 ≤ Pr R p)
    (hnorm : ∀ R : V, ∑ p : G.Production R, Pr R p = 1)
    (hsubc : spectralRadius ℂ ((G.meanMatrix Pr).map Complex.ofReal) < 1) :
    ∃ z : ℝ, 1 < z ∧
      ∀ R, mgf (ResidualLedger.lawOf G Pr) (ENNReal.ofReal z) R ≠ ⊤ := by
  obtain ⟨z, hz1, Z, hZ1, hZsuper⟩ :=
    exists_tiltSupersolution_assign Pr hP0 hnorm hsubc
  refine ⟨z, hz1, fun R => ?_⟩
  exact mgf_ne_top _ _
    (isTiltSupersolution_ofReal_assign hP0 hnorm (by linarith) hZ1 hZsuper)
    (fun S => ENNReal.ofReal_ne_top) R

/-! ### Bounds under a production floor

A complete derivation of total progeny `k` weighs at least `p_min^k` when every production has
probability at least `p_min`; read on a grade, this bounds the peak weight and the census of the
grade from below. -/

omit [DecidableEq V] in
/-- **A derivation weighs at least `p_min` to its total progeny.** Each expanding node
of a complete derivation contributes one factor `productionLaw ≥ p_min`; the leaves
contribute `1`. -/
theorem pow_nodeCount_le_weight (L : ProperLaw G) {pmin : ℝ≥0∞}
    (hedge : ∀ (T : V) (q : G.Production T), pmin ≤ L.productionLaw T q) :
    ∀ {R : V} (w : G.Derivation R), pmin ^ nodeCount w ≤ derivMass L w
  | R, .node p ch => by
      rw [nodeCount_node]
      have hrec : ∀ c : Σ S : V, Fin (G.mult R p S),
          pmin ^ nodeCount (ch c.1 c.2) ≤ derivMass L (ch c.1 c.2) :=
        fun c => pow_nodeCount_le_weight L hedge (ch c.1 c.2)
      calc pmin ^ (1 + ∑ c : Σ S : V, Fin (G.mult R p S), nodeCount (ch c.1 c.2))
          = pmin * ∏ c : Σ S : V, Fin (G.mult R p S), pmin ^ nodeCount (ch c.1 c.2) := by
            rw [pow_add, pow_one, ← Finset.prod_pow_eq_pow_sum]
        _ ≤ L.productionLaw R p * ∏ c : Σ S : V, Fin (G.mult R p S), derivMass L (ch c.1 c.2) :=
            mul_le_mul' (hedge R p) (Finset.prod_le_prod' fun c _ => hrec c)
        _ = derivMass L (.node p ch) := rfl

omit [DecidableEq V] in
/-- **A production floor makes every achievable grade peak at least at the floor's power.**
If no production carries less than `qmin`, a derivation of `n` productions weighs at least
`qmin ^ n`, so the peak of an achievable grade does too. -/
theorem pow_le_stratumMax (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q) {n : ℕ} {R : V}
    (hne : Nonempty (GradedCensusStratum.Stratum G n R)) :
    qmin ^ n ≤ GradedCensusStratum.stratumMax L n R := by
  obtain ⟨σ⟩ := hne
  calc qmin ^ n = qmin ^ nodeCount σ.derivation := by rw [σ.nodeCount_derivation]
    _ ≤ derivMass L σ.derivation := pow_nodeCount_le_weight L hq σ.derivation
    _ ≤ GradedCensusStratum.stratumMax L n R := GradedCensusStratum.le_stratumMax L σ

omit [DecidableEq V] in
/-- **The census is at least the count times the power of the production floor** — the comparison
the floor supplies, and the one that keeps the census from decaying faster than the floor. Here
`qmin` is a lower bound on every production's probability and `β ≥ 0`. -/
theorem gradedSum_zero_mul_pow_le (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    (R : V) : gradedSum L 0 n R * (qmin ^ β) ^ n ≤ gradedSum L β n R := by
  have hpow : (qmin ^ β) ^ n = (qmin ^ n) ^ β := by
    rw [← ENNReal.rpow_natCast (qmin ^ β) n, ← ENNReal.rpow_natCast qmin n,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm]
  have hfloor : ∀ w : GradedCensusStratum.Stratum G n R, qmin ^ n ≤ derivMass L w.derivation
      := fun w
      => by
    calc qmin ^ n = qmin ^ nodeCount w.derivation := by rw [w.nodeCount_derivation]
      _ ≤ derivMass L w.derivation := pow_nodeCount_le_weight L hq w.derivation
  rw [GradedStratumFamily.gradedSum_eq_sum L β, GradedStratumFamily.gradedSum_zero_eq_card]
  calc (Fintype.card (GradedCensusStratum.Stratum G n R) : ℝ≥0∞) * (qmin ^ β) ^ n
      = ∑ _w : GradedCensusStratum.Stratum G n R, (qmin ^ n) ^ β := by
        rw [hpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ w : GradedCensusStratum.Stratum G n R, (derivMass L w.derivation) ^ β :=
        Finset.sum_le_sum fun w _ => ENNReal.rpow_le_rpow (hfloor w) hβ

end TiltSupersolution

namespace PressureWeightForm

open DerivationLaw GradedCensusStratum GradedStratumFamily

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### A power with a nonpositive exponent -/

/-! ### The census of a grade under a production floor -/

variable (L : ProperLaw G) {qmin : ℝ≥0∞}

/-- **The floor caps the count of a grade.** Each derivation of `n` productions weighs at least
`qmin ^ n` and the total weight is at most one, so a grade holds at most `qmin⁻¹ ^ n`
derivations. -/
theorem gradedSum_zero_le_pow_inv (hq : ∀ (T : V) (p : G.Production T), qmin ≤ L.productionLaw T p)
    (n : ℕ) (R : V) : gradedSum L 0 n R ≤ (qmin⁻¹) ^ n := by
  have hkey : gradedSum L 0 n R * (qmin ^ (1 : ℝ)) ^ n ≤ 1 :=
    le_trans (TiltSupersolution.gradedSum_zero_mul_pow_le L hq zero_le_one n R)
      ((gradedSum_one_le_mass L n R).trans (mass_le_one L R))
  rw [ENNReal.rpow_one] at hkey
  rw [← ENNReal.inv_pow]
  exact ENNReal.le_inv_iff_mul_le.2 hkey

/-! ### The two-sided estimate on a grade's census -/

/-- **A derivation's weight, at any real grade, is at most a geometric factor.** At a nonnegative
grade the weight is at most one; at a negative grade the floor's power under the weight inverts into
an upper bound. Both are the same geometric sequence in the derivation's size. Here `qmin ≤ 1` is a
lower bound on every production's probability. -/
theorem rpow_weight_le_pow (hq : ∀ (T : V) (p : G.Production T), qmin ≤ L.productionLaw T p)
    (hq1 : qmin ≤ 1) (β : ℝ) {R : V} (w : G.Derivation R) :
    (derivMass L w) ^ β ≤ (qmin ^ (-|β|)) ^ nodeCount w := by
  rcases le_or_gt 0 β with hβ | hβ
  · calc (derivMass L w) ^ β ≤ (1 : ℝ≥0∞) ^ β := ENNReal.rpow_le_rpow (weight_le_one L w) hβ
      _ = 1 := ENNReal.one_rpow β
      _ ≤ (qmin ^ (-|β|)) ^ nodeCount w :=
          one_le_pow₀ (ENNReal.one_le_rpow_of_le_one hq1 (neg_nonpos.2 (abs_nonneg β)))
  · have habs : -|β| = β := by rw [abs_of_neg hβ, neg_neg]
    have hpow : (qmin ^ β) ^ nodeCount w = (qmin ^ nodeCount w) ^ β := by
      rw [← ENNReal.rpow_natCast (qmin ^ β) (nodeCount w),
        ← ENNReal.rpow_natCast qmin (nodeCount w), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_comm]
    rw [habs, hpow]
    exact ENNReal.rpow_le_rpow_of_nonpos (TiltSupersolution.pow_nodeCount_le_weight L hq w) hβ.le

/-- **The census of a grade is at most the count times a geometric factor**, at every real grade.
Here `qmin ≤ 1` is a lower bound on every production's probability. -/
theorem gradedSum_le_mul_pow (hq : ∀ (T : V) (p : G.Production T), qmin ≤ L.productionLaw T p)
    (hq1 : qmin ≤ 1) (β : ℝ) (n : ℕ) (R : V) :
    gradedSum L β n R ≤ gradedSum L 0 n R * (qmin ^ (-|β|)) ^ n := by
  rw [gradedSum_eq_sum L β, gradedSum_zero_eq_card]
  calc ∑ w : Stratum G n R, (derivMass L w.derivation) ^ β
      ≤ ∑ _w : Stratum G n R, (qmin ^ (-|β|)) ^ n := by
        refine Finset.sum_le_sum fun w _ => ?_
        simpa [w.nodeCount_derivation] using rpow_weight_le_pow L hq hq1 β w.derivation
    _ = (Fintype.card (Stratum G n R) : ℝ≥0∞) * (qmin ^ (-|β|)) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The census of a grade is under a single geometric sequence**, at every real grade: the floor
caps both the count and the weight of every derivation of the grade. Here `qmin ≤ 1` is a lower
bound on every production's probability. -/
theorem gradedSum_le_pow (hq : ∀ (T : V) (p : G.Production T), qmin ≤ L.productionLaw T p)
    (hq1 : qmin
    ≤ 1)
    (β : ℝ) (n : ℕ) (R : V) : gradedSum L β n R ≤ (qmin⁻¹ * qmin ^ (-|β|)) ^ n := by
  rw [mul_pow]
  refine (gradedSum_le_mul_pow L hq hq1 β n R).trans ?_
  gcongr
  exact gradedSum_zero_le_pow_inv L hq n R

/-- **An achievable grade's census dominates a geometric sequence**, at every real grade. Here
`qmin ≤ 1` is a lower bound on every production's probability. -/
theorem pow_le_gradedSum (hq : ∀ (T : V) (p : G.Production T), qmin ≤ L.productionLaw T p)
    (hq1 : qmin
    ≤ 1)
    (β : ℝ) {n : ℕ} {R : V} (hne : Nonempty (Stratum G n R)) :
    (qmin ^ |β|) ^ n ≤ gradedSum L β n R := by
  rcases le_or_gt 0 β with hβ | hβ
  · have habs : |β| = β := abs_of_nonneg hβ
    calc (qmin ^ |β|) ^ n ≤ gradedSum L 0 n R * (qmin ^ β) ^ n := by
          rw [habs]
          exact le_mul_of_one_le_left' (one_le_gradedSum_zero L hne)
      _ ≤ gradedSum L β n R := TiltSupersolution.gradedSum_zero_mul_pow_le L hq hβ n R
  · calc (qmin ^ |β|) ^ n ≤ (1 : ℝ≥0∞) ^ n :=
          pow_le_pow_left' (by simpa using ENNReal.rpow_le_rpow hq1 (abs_nonneg β)) n
      _ = 1 := one_pow n
      _ ≤ gradedSum L 0 n R := one_le_gradedSum_zero L hne
      _ ≤ gradedSum L β n R :=
          GradedMass.gradedSum_antitone L n hβ.le

end PressureWeightForm

end PricedGrammars
