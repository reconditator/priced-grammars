/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Process
public import PricedGrammars.Witness.CountableFamilyOfALawWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import PricedGrammars.Classical.Probability.GaltonWatson.KestenStigum
import PricedGrammars.Classical.Probability.GaltonWatson.KestenStigumVariance
import PricedGrammars.Countable.PhaseCertificates
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.RowMoments
import PricedGrammars.Witness.CountableChartWitness

/-!
# Witnesses: moment conditions are not free on a rule with infinitely many productions

Two laws on the one-rule skeleton `R → ε | ⟨R⟩^k` (`k ≥ 1`), whose rule has infinitely many
productions.

* **A priced law of infinite variance.** At the unit charge and the share profile
  `sp(ε) = 1/2`, `sp(⟨R⟩^k) = 3/(π²k²)`, the least fixed point `x` of the charged operator is a
  solved charge (finite and positive), and the priced law `P(⟨R⟩^k) = sp_k·x/(1 + k·x)` has infinite
  second moment of the number of references: `P(⟨R⟩^k) ≥ sp_k·x/((1 + x)·k)` and `Σ_k sp_k·k = ∞`.
* **A law with infinite `ξ log ξ` moment at mean above one.** The law
  `Q(⟨R⟩^{2^j}) = 2^{−j}/j²` (`j ≥ 1`), `Q(ε) = 1 − Σ_j 2^{−j}/j²`, zero elsewhere, has mean
  `π²/6 > 1` and `Σ_k Q(k)·k·log k = ∞`. The single-type Galton–Watson process whose offspring
  law is this row survives with positive probability, yet its Kesten–Stigum limit `W` vanishes
  almost surely.

## Main definitions

* `CountableSkeleton.MomentConditionsWitness.inverseSquareShares` — the share profile `1/2`,
  `3/(π²k²)` on `CountableSkeleton.FamilyOfALawWitness.powerSkeleton`.
* `CountableSkeleton.MomentConditionsWitness.pricedLaw` — the law priced at the unit charge and
  that profile.
* `CountableSkeleton.MomentConditionsWitness.dyadicRow` — the row `2^{−j}/j²` at `2^j`, the rest
  at `0`, in `ℝ`.
* `CountableSkeleton.MomentConditionsWitness.dyadicLaw` — that row as a law on the power skeleton.

## Main results

* `CountableSkeleton.MomentConditionsWitness.isSolvedCharge_inverseSquareShares` — at the unit
  charge the least fixed point of the charged operator of the profile is a solved charge.
* `CountableSkeleton.MomentConditionsWitness.le_pricedLaw_rows` — for `k ≥ 1`,
  `P(⟨R⟩^k) ≥ sp_k·x/((1 + x)·k)`.
* `CountableSkeleton.MomentConditionsWitness.tsum_pricedLaw_mul_refCount_sq` — the priced law
  has infinite second moment of the number of references.
* `CountableSkeleton.MomentConditionsWitness.meanMatrix_dyadicLaw`,
  `CountableSkeleton.MomentConditionsWitness.tsum_dyadicLaw_mul_refCount_mul_log` — the mean of
  the second law is `π²/6`, and its moment `Σ_k Q(k)·k·log(1 + k)` is infinite.
* `CountableSkeleton.MomentConditionsWitness.dyadicLaw_kestenStigum_limit_eq_zero` — for the
  single-type process with offspring law the row of `dyadicLaw`: extinction has probability
  below one, and the limit of `Z_n/(π²/6)^n` is zero almost surely.

## Modeling decisions

* The skeleton is the library's one-rule power skeleton: production `k` has `k` references to the
  rule, so the number of references of a production is its index.
* The priced law is the pricing output at the least fixed point (`IsSolvedCharge.pricedLaw`),
  the output of a charge and a share profile; the second law is read, not formed.
* The process is `GaltonWatson.offspringArrayLaw` at the offspring measure
  `(dyadicLaw.productionLaw ()).toMeasure`: production `k` of the one rule has `k` children, so
  the offspring law of the one-rule grammar is its row.

## Scope

* Two witnesses on one skeleton. The identification of the generation sizes of the process with
  the generation sizes of the derivations of the one-rule grammar is not restated here.
* The first moment of the priced law, and the exact value of `x`, are not stated.

## Tags

witness, countable skeleton, rule with infinitely many productions, priced law, second moment,
Kesten–Stigum, `L log L`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open MeasureTheory

namespace PricedGrammars

namespace CountableSkeleton

namespace MomentConditionsWitness

open FamilyOfALawWitness ChartWitness

/-! ### A priced law of infinite variance -/

/-- **The share profile** `sp(ε) = 1/2`, `sp(⟨R⟩^k) = 3/(π²k²)` on the power skeleton. -/
def inverseSquareShares : ∀ R, powerSkeleton.Production R → ℝ≥0∞ := fun _ k => inverseSquareRow k

/-- The number of references of production `k` of the power skeleton is `k`. -/
theorem refCount_powerSkeleton (k : ℕ) : powerSkeleton.refCount (R := ()) k = k := by
  simp [refCount]

/-- The shares `1/2`, `3/(π²k²)` on the power skeleton form a share profile: positive, finite,
summing to one. -/
theorem isShareProfile_inverseSquareShares : powerSkeleton.IsShareProfile inverseSquareShares := by
  refine ⟨fun R k => ⟨isPositiveLaw_inverseSquareLaw R k, ?_⟩, fun R => tsum_inverseSquareRow⟩
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  rw [← tsum_inverseSquareRow]
  exact ENNReal.le_tsum (f := inverseSquareRow) k

/-- **At the unit charge the least fixed point of the profile `1/2`, `3/(π²k²)` is a solved
charge**, on the power skeleton. -/
theorem isSolvedCharge_inverseSquareShares :
    powerSkeleton.IsSolvedCharge powerSkeleton.unitCharge inverseSquareShares
      (powerSkeleton.chargedLfp powerSkeleton.unitCharge inverseSquareShares) :=
  isSolvedCharge_chargedLfp_of_hasChargeFloor productive_powerSkeleton
    isShareProfile_inverseSquareShares hasChargeFloor_unitCharge

/-- **The priced law** of the profile `1/2`, `3/(π²k²)` at the unit charge: the priced law
`CountableSkeleton.IsSolvedCharge.pricedLaw` of the least solved charge, under a short name. -/
abbrev pricedLaw : powerSkeleton.ProperLaw := isSolvedCharge_inverseSquareShares.pricedLaw

/-- At the unit charge the charge of production `k` of the power skeleton at `x` is `1 + k·x(R)`. -/
theorem prodCharge_powerSkeleton (x : Unit → ℝ≥0∞) (k : ℕ) :
    powerSkeleton.prodCharge powerSkeleton.unitCharge x (R := ()) k = 1 + k * x () := by
  rw [prodCharge]
  change ((1 : ℝ≥0) : ℝ≥0∞) + ∑ S ∈ (Finsupp.single () k).support,
    ((Finsupp.single () k S : ℕ) : ℝ≥0∞) * x S = _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp [Finsupp.support_single, hk.ne']

/-- **The priced law is bounded below**: for `k ≥ 1`, `P(⟨R⟩^k) ≥ sp_k·x/((1 + x)·k)`, with `x` the
solved charge. Here, on the power skeleton, the priced law `P` and `x` are those of the profile `sp`
with the shares `1/2`, `3/(π²k²)`, at the unit charge. -/
theorem le_pricedLaw_rows {k : ℕ} (hk : 1 ≤ k) :
    inverseSquareShares () k *
        powerSkeleton.chargedLfp powerSkeleton.unitCharge inverseSquareShares () /
        ((1 + powerSkeleton.chargedLfp powerSkeleton.unitCharge inverseSquareShares ()) * k) ≤
      pricedLaw.rows () k := by
  set x := powerSkeleton.chargedLfp powerSkeleton.unitCharge inverseSquareShares
  change _ ≤ powerSkeleton.pricingOutput powerSkeleton.unitCharge inverseSquareShares x () k
  rw [pricingOutput_apply, prodCharge_powerSkeleton]
  refine ENNReal.div_le_div_left ?_ _
  rw [add_mul, one_mul, mul_comm (x ())]
  gcongr
  exact_mod_cast hk

/-- **The priced law has infinite second moment of the number of references**:
`Σ_k P(⟨R⟩^k)·k² = ∞`. Here, on the power skeleton, `P` is priced at the unit charge and the profile
`1/2`, `3/(π²k²)`. -/
theorem tsum_pricedLaw_mul_refCount_sq :
    ∑' k, pricedLaw.rows () k * (powerSkeleton.refCount (R := ()) k : ℝ≥0∞) ^ 2 = ⊤ := by
  have hx := isSolvedCharge_inverseSquareShares
  by_contra h
  have h1 := tsum_mul_refCount_ne_top_of_pricingOutput (m := inverseSquareShares)
    (fun _ _ => one_pos) isBoundedCharge_unitCharge hx.ne_top (hx.pos ()).ne' h
  refine h1 ?_
  have h2 := meanMatrix_inverseSquareLaw () ()
  rw [meanMatrix_apply] at h2
  rw [← h2]
  refine tsum_congr fun k => ?_
  rw [refCount_powerSkeleton]
  change inverseSquareRow k * _ = inverseSquareRow k * ((Finsupp.single () k () : ℕ) : ℝ≥0∞)
  simp

/-! ### A law of infinite `ξ log ξ` moment at mean above one -/

/-- The numbers of references `2^{j+1}` of the charged productions are distinct. -/
theorem two_pow_succ_injective : Function.Injective fun j : ℕ => 2 ^ (j + 1) := fun a b h => by
  have := Nat.pow_right_injective le_rfl h
  omega

/-- The mass `2^{−(j+1)}/(j+1)²` at `2^{j+1}` references. -/
def dyadicMass (j : ℕ) : ℝ := 1 / (2 ^ (j + 1) * ((j : ℝ) + 1) ^ 2)

theorem dyadicMass_nonneg (j : ℕ) : 0 ≤ dyadicMass j := by unfold dyadicMass; positivity

theorem dyadicMass_le (j : ℕ) : dyadicMass j ≤ (1 / 2) ^ (j + 1) := by
  unfold dyadicMass
  rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
  have : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
  nlinarith [(by positivity : (0 : ℝ) < 2 ^ (j + 1))]

theorem summable_dyadicMass : Summable dyadicMass :=
  Summable.of_nonneg_of_le dyadicMass_nonneg dyadicMass_le
    ((summable_geometric_two).comp_injective (add_left_injective 1) |>.congr fun j => by simp)

theorem tsum_dyadicMass_le_one : ∑' j, dyadicMass j ≤ 1 := by
  refine (summable_dyadicMass.tsum_le_tsum dyadicMass_le ?_).trans_eq ?_
  · exact (summable_geometric_two).comp_injective (add_left_injective 1) |>.congr fun j => by simp
  · rw [show (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) = fun j => (1 / 2) * (1 / 2) ^ j by
      funext j; ring, tsum_mul_left, tsum_geometric_two]
    norm_num

/-- **The row** `2^{−j}/j²` at `2^j` references (`j ≥ 1`), the remaining mass at `0`. -/
def dyadicRow (k : ℕ) : ℝ :=
  Function.extend (fun j : ℕ => 2 ^ (j + 1)) dyadicMass 0 k +
    if k = 0 then 1 - ∑' j, dyadicMass j else 0

theorem dyadicRow_dyadicRefCount (j : ℕ) : dyadicRow (2 ^ (j + 1)) = dyadicMass j := by
  rw [dyadicRow, two_pow_succ_injective.extend_apply, if_neg (pow_ne_zero _ two_ne_zero), add_zero]

theorem dyadicRow_of_not_mem {k : ℕ} (hk : k ∉ Set.range fun j : ℕ => 2 ^ (j + 1)) :
    dyadicRow k = if k = 0 then 1 - ∑' j, dyadicMass j else 0 := by
  rw [dyadicRow, Function.extend_apply' _ _ _ (by simpa using hk), Pi.zero_apply, zero_add]

theorem dyadicRow_nonneg (k : ℕ) : 0 ≤ dyadicRow k := by
  by_cases hk : k ∈ Set.range fun j : ℕ => 2 ^ (j + 1)
  · obtain ⟨j, rfl⟩ := hk
    rw [dyadicRow_dyadicRefCount]; exact dyadicMass_nonneg j
  · rw [dyadicRow_of_not_mem hk]
    split_ifs
    · linarith [tsum_dyadicMass_le_one]
    · exact le_rfl

theorem hasSum_dyadicRow : HasSum dyadicRow 1 := by
  have h1 : HasSum (Function.extend (fun j : ℕ => 2 ^ (j + 1)) dyadicMass 0) (∑' j, dyadicMass j) :=
    (hasSum_extend_zero two_pow_succ_injective).2 summable_dyadicMass.hasSum
  have h2 := hasSum_ite_eq 0 (1 - ∑' j, dyadicMass j)
  have h := h1.add h2
  rw [add_sub_cancel] at h
  refine h.congr_fun fun k => ?_
  simp [dyadicRow]

/-- The row weighted by the number of references is `1/(j+1)²` at `2^{j+1}` references and zero
elsewhere. -/
theorem mul_dyadicRow_eq (k : ℕ) :
    (k : ℝ) * dyadicRow k =
      Function.extend (fun j : ℕ => 2 ^ (j + 1)) (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) 0 k := by
  by_cases hk : k ∈ Set.range fun j : ℕ => 2 ^ (j + 1)
  · obtain ⟨j, rfl⟩ := hk
    rw [dyadicRow_dyadicRefCount, two_pow_succ_injective.extend_apply, dyadicMass]
    push_cast
    field_simp
  · rw [dyadicRow_of_not_mem hk, Function.extend_apply' _ _ _ (by simpa using hk)]
    split_ifs with h0 <;> simp [h0]

theorem hasSum_mul_dyadicRow : HasSum (fun k : ℕ => (k : ℝ) * dyadicRow k) (Real.pi ^ 2 / 6) := by
  rw [funext mul_dyadicRow_eq, hasSum_extend_zero two_pow_succ_injective]
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa using h

theorem one_lt_pi_sq_div_six : 1 < Real.pi ^ 2 / 6 := by
  have := Real.pi_gt_three
  rw [lt_div_iff₀ (by norm_num)]
  nlinarith

/-- The `ξ log ξ` series of the row diverges: `Σ_k k·log k·Q(k) = ∞`. -/
theorem not_summable_mul_log_mul_dyadicRow :
    ¬ Summable fun k : ℕ => (k : ℝ) * Real.log k * dyadicRow k := by
  have h : (fun k : ℕ => (k : ℝ) * Real.log k * dyadicRow k) =
      Function.extend (fun j : ℕ => 2 ^ (j + 1))
        (fun j : ℕ => Real.log 2 * (1 / ((j : ℝ) + 1))) 0 := by
    funext k
    rw [mul_comm ((k : ℝ)), mul_assoc, mul_dyadicRow_eq]
    by_cases hk : k ∈ Set.range fun j : ℕ => 2 ^ (j + 1)
    · obtain ⟨j, rfl⟩ := hk
      rw [two_pow_succ_injective.extend_apply, two_pow_succ_injective.extend_apply]
      push_cast
      rw [Real.log_pow]
      push_cast
      field_simp
    · rw [Function.extend_apply' _ _ _ (by simpa using hk),
        Function.extend_apply' _ _ _ (by simpa using hk)]
      simp
  rw [h]
  intro hs
  obtain ⟨a, ha⟩ := hs
  have h2 := ((hasSum_extend_zero two_pow_succ_injective).1 ha).summable
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have h3 : Summable fun j : ℕ => 1 / ((j + 1 : ℕ) : ℝ) :=
    (h2.mul_left (Real.log 2)⁻¹).congr fun j => by push_cast; field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h3)

/-- **The law** `Q(⟨R⟩^{2^j}) = 2^{−j}/j²` (`j ≥ 1`), `Q(ε) = 1 − Σ_j 2^{−j}/j²`, on the power
skeleton. -/
def dyadicLaw : powerSkeleton.ProperLaw :=
  ⟨fun _ => ⟨fun k => ENNReal.ofReal (dyadicRow k), by
    refine ENNReal.summable.hasSum_iff.mpr ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg dyadicRow_nonneg hasSum_dyadicRow.summable,
      hasSum_dyadicRow.tsum_eq, ENNReal.ofReal_one]⟩⟩

theorem dyadicLaw_rows (k : ℕ) : dyadicLaw.rows () k = ENNReal.ofReal (dyadicRow k) := rfl

/-- **The mean of the law `Q(⟨R⟩^{2^j}) = 2^{−j}/j²` is `π²/6`**, above one. Here, on the power
skeleton, `j ≥ 1` and the rest of the mass is at `ε`. -/
theorem meanMatrix_dyadicLaw :
    powerSkeleton.meanMatrix dyadicLaw.rows () () = ENNReal.ofReal (Real.pi ^ 2 / 6) := by
  rw [meanMatrix_apply, ← hasSum_mul_dyadicRow.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg k.cast_nonneg (dyadicRow_nonneg k))
      hasSum_mul_dyadicRow.summable]
  refine tsum_congr fun k => ?_
  change ENNReal.ofReal (dyadicRow k) * ((Finsupp.single () k () : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.single_eq_same, mul_comm, ENNReal.ofReal_mul k.cast_nonneg, ENNReal.ofReal_natCast]

/-- **The `ξ log ξ` moment of the law `Q(⟨R⟩^{2^j}) = 2^{−j}/j²` is infinite**:
`Σ_k Q(k)·k·log(1 + k) = ∞`. Here, on the power skeleton, `j ≥ 1` and the rest of the mass is at
`ε`. -/
theorem tsum_dyadicLaw_mul_refCount_mul_log :
    ∑' k, dyadicLaw.rows () k * powerSkeleton.refCount (R := ()) k *
      ENNReal.ofReal (Real.log (1 + powerSkeleton.refCount (R := ()) k)) = ⊤ := by
  by_contra hne
  have hle : ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * Real.log k * dyadicRow k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hne (ENNReal.tsum_le_tsum fun k => ?_)
    rw [refCount_powerSkeleton, dyadicLaw_rows]
    rw [show (k : ℝ) * Real.log k * dyadicRow k = dyadicRow k * k * Real.log k by ring]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hlog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
    rw [ENNReal.ofReal_mul (mul_nonneg (dyadicRow_nonneg k) k.cast_nonneg),
      ENNReal.ofReal_mul (dyadicRow_nonneg k), ENNReal.ofReal_natCast]
    gcongr
    · linarith
  have hsum := ENNReal.summable_toReal hle
  have hnn : ∀ k : ℕ, 0 ≤ (k : ℝ) * Real.log k * dyadicRow k := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    exact mul_nonneg (mul_nonneg k.cast_nonneg (Real.log_nonneg (by exact_mod_cast hk)))
      (dyadicRow_nonneg k)
  simp only [ENNReal.toReal_ofReal (hnn _)] at hsum
  exact not_summable_mul_log_mul_dyadicRow hsum

/-- The offspring measure of the one-rule grammar: the row of `dyadicLaw`, production `k`
having `k` children. -/
theorem measureReal_dyadicLaw (k : ℕ) :
    ((dyadicLaw.productionLaw ()).toMeasure).real {k} = dyadicRow k := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton k)]
  change (ENNReal.ofReal (dyadicRow k)).toReal = _
  exact ENNReal.toReal_ofReal (dyadicRow_nonneg k)

/-- **Survival with `W = 0`**: for the single-type Galton–Watson process whose offspring law is
the row of `dyadicLaw` (mean `π²/6 > 1`, infinite `ξ log ξ` moment), extinction has probability
below one, and the Kesten–Stigum limit of `Z_n/(π²/6)^n` is zero almost surely. -/
theorem dyadicLaw_kestenStigum_limit_eq_zero :
    GaltonWatson.extinctionProb dyadicRow < 1 ∧
      Filtration.limitProcess
          (fun n ω => (GaltonWatson.generationSize n ω : ℝ) / (Real.pi ^ 2 / 6) ^ n)
          GaltonWatson.filtration
          (GaltonWatson.offspringArrayLaw (dyadicLaw.productionLaw ()).toMeasure) =ᵐ[
        GaltonWatson.offspringArrayLaw (dyadicLaw.productionLaw ()).toMeasure] 0 :=
  ⟨GaltonWatson.extinctionProb_lt_one dyadicRow_nonneg hasSum_dyadicRow hasSum_mul_dyadicRow
      one_lt_pi_sq_div_six,
    GaltonWatson.limitProcess_generationSize_div_ae_eq_zero measureReal_dyadicLaw
      hasSum_mul_dyadicRow one_lt_pi_sq_div_six not_summable_mul_log_mul_dyadicRow⟩

end MomentConditionsWitness

end CountableSkeleton

end PricedGrammars
