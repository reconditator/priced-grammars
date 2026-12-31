/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.DerivationLaw.Growth.LeadingClasses
public import PricedGrammars.Witness.ReducibleDeepRootWitness
import PricedGrammars.Classical.MeasureTheory.AlmostSureLimits
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SingleStart
import PricedGrammars.DerivationLaw.Growth.LimitsByFirstProduction

/-!
# Witness: two leading classes that do not reach each other

The grammar `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩⟨B⟩ | b` at probabilities `1/2`, `1/2`
at `s` and at `B`, `3/4`, `1/4` at `A`. The classes `{A}` and `{B}` both have rate `3/2` and neither
reaches the other. From `s` the counts over `(3/2) ^ n` converge to a random vector that is not a
random multiple of one vector.

## Main definitions

* `sideLaw` — the law on the skeleton `twoCritical`.
* `sideMatrix` — the mean matrix over its radius.

## Main results

* `isLeadingClass`: the two leading classes.
* `exists_limits`: the limit exists and has no one direction.

## Modeling decisions

* The rules are `0 = s`, `1 = A`, `2 = B` in `Fin 3`.

## Scope

* One grammar at one law.

## Tags

witness, grammar, leading class, direction
-/

@[expose] public section

open PricedGrammars.DepthTail Matrix Filter MeasureTheory MultitypeGaltonWatson
  PricedGrammars.Skeleton PricedGrammars.ReducibleDeepRootWitness
open scoped Topology

namespace PricedGrammars.TwoLeadingClassesWitness

/-- The witness law on the skeleton `twoCritical` (`s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`,
`B → ⟨B⟩⟨B⟩⟨B⟩ | b`): `3/4`, `1/4` at `A`, and `1/2` on each production at `s` and at `B`. -/
@[reducible] noncomputable def sideLaw : twoCritical.ProdFun :=
  fun R p => if R = 1 then (if p.val = 0 then 3 / 4 else 1 / 4) else 1 / 2

/-- The witness law is proper on the skeleton `twoCritical`. -/
theorem isProperLaw_sideLaw : twoCritical.IsProperLaw sideLaw := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · fin_cases R <;> fin_cases p <;> norm_num [sideLaw, Fin.ext_iff]
  · rw [Fin.sum_univ_two (fun p : Fin 2 => sideLaw R p)]
    fin_cases R <;> norm_num [sideLaw, Fin.ext_iff]

/-- The mean matrix of the witness law on the skeleton `twoCritical`. -/
theorem meanMatrix_sideLaw :
    twoCritical.meanMatrix sideLaw = !![0, 1 / 2, 1 / 2; 0, 3 / 2, 0; 0, 0, 3 / 2] := by
  ext i j
  rw [meanMatrix_twoCritical_apply]
  fin_cases i <;> fin_cases j <;> norm_num [sideLaw, Fin.ext_iff]

/-- The mean matrix of the witness law on the skeleton `twoCritical` has radius `3/2`. -/
theorem realRadius_sideLaw : (twoCritical.meanMatrix sideLaw).realRadius = 3 / 2 := by
  refine Matrix.realRadius_eq_of_mulVec_eq (v := ![2 / 3, 1, 1]) (fun i j => ?_) (fun i => ?_)
    (by norm_num) fun i => ?_
  · rw [meanMatrix_sideLaw]
    fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num
  · rw [meanMatrix_sideLaw]
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

/-- The mean matrix of the witness law over its radius. -/
noncomputable def sideMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1 / 3, 1 / 3; 0, 1, 0; 0, 0, 1]

/-- The mean matrix of the witness law on the skeleton `twoCritical`, over `3/2`, is `sideMatrix`.
-/
theorem inv_smul_meanMatrix_sideLaw : (3 / 2 : ℝ)⁻¹ • twoCritical.meanMatrix sideLaw = sideMatrix :=
    by
  rw [meanMatrix_sideLaw]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sideMatrix, Matrix.smul_apply]

/-- The matrix `sideMatrix` is nonnegative. -/
theorem sideMatrix_nonneg : ∀ i j, 0 ≤ sideMatrix i j := fun i j => by
  fin_cases i <;> fin_cases j <;> norm_num [sideMatrix]

/-- The matrix `sideMatrix` is idempotent. -/
theorem sideMatrix_mul_self : sideMatrix * sideMatrix = sideMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
      norm_num [sideMatrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]

/-- Every positive power of `sideMatrix` is `sideMatrix`. -/
theorem sideMatrix_pow {k : ℕ} (hk : 0 < k) : sideMatrix ^ k = sideMatrix := by
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, zero_add, pow_one]
    · rw [pow_succ, ih h, sideMatrix_mul_self]

/-- In `sideMatrix`, reachability is a positive entry. -/
theorem reachable_sideMatrix {a b : Fin 3} : sideMatrix.Reachable a b ↔ 0 < sideMatrix a b :=
  ⟨fun ⟨k, hk, h⟩ => by rwa [sideMatrix_pow hk] at h, Matrix.reachable_of_apply_pos⟩

/-- In `sideMatrix`, from a rule with a positive diagonal entry the only successor is itself. -/
theorem sideMatrix_row {c S : Fin 3} (hcc : 0 < sideMatrix c c) (hcS : 0 < sideMatrix c S) : S =
    c := by
  fin_cases c <;> fin_cases S <;> first | rfl | (exfalso; revert hcc hcS; norm_num [sideMatrix])

/-- Every rule has critical height at most one in `sideMatrix`. -/
theorem ruleHeight_sideMatrix_le_one (R : Fin 3) : ruleHeight sideMatrix R ≤ 1 := by
  by_contra hh
  have h :=
    (add_one_le_ruleHeight_iff sideMatrix_nonneg (M := sideMatrix) (k := 1) (R := R)).1 (by omega)
  obtain ⟨C, hC, c, hc, -, h1 | ⟨S, hS, hcS, -⟩⟩ := h
  · exact absurd h1 one_ne_zero
  · have hcc := reachable_sideMatrix.1 (hC.1.connected c hc c hc)
    have e := sideMatrix_row hcc (reachable_sideMatrix.1 hcS)
    rw [e] at hS
    exact hS hc

/-- The matrix `sideMatrix` has spectral radius at most one. -/
theorem spectralRadius_sideMatrix_le : spectralRadius ℂ (sideMatrix.map Complex.ofReal) ≤ 1 := by
  rw [← Matrix.realRadius_le_one_iff]
  refine Matrix.realRadius_le_of_mulVec_le (v := fun _ => 1) sideMatrix_nonneg (fun _ => one_pos)
    zero_le_one fun i => ?_
  fin_cases i <;>
      norm_num [sideMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

/-- One is a period of the powers of `sideMatrix`. -/
theorem hasPowerLimitsMod_sideMatrix : HasPowerLimitsMod sideMatrix 1 :=
  hasPowerLimitsMod_one_of_aperiodic sideMatrix_nonneg spectralRadius_sideMatrix_le fun C hC =>
    ⟨1, one_pos, fun a ha b hb => by
      rw [pow_one]
      exact reachable_sideMatrix.1 (hC.1.connected a ha b hb)⟩

/-- The offspring laws of the witness law on the skeleton `twoCritical`. -/
noncomputable abbrev offspring : Fin 3 → Measure (Fin 3 → ℕ) :=
  (twoCritical.offspringSystem sideLaw isProperLaw_sideLaw.1).offspringMeasure

/-- They are probability measures. -/
instance isProbabilityMeasure_offspring (R : Fin 3) : IsProbabilityMeasure (offspring R) :=
  MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
    (isProbabilistic_offspringSystem isProperLaw_sideLaw) R

/-- The mean matrix of the offspring laws of the witness law on the skeleton `twoCritical`. -/
theorem meanMatrix_offspring :
    (twoCritical.offspringSystem sideLaw isProperLaw_sideLaw.1).meanMatrix =
      !![0, 1 / 2, 1 / 2; 0, 3 / 2, 0; 0, 0, 3 / 2] :=
  (meanMatrix_offspringSystem sideLaw isProperLaw_sideLaw.1).trans meanMatrix_sideLaw

/-- In the mean matrix of the witness law on the skeleton `twoCritical`, `A` calls only `A`, and `B`
only `B`. -/
theorem apply_eq_zero {c S : Fin 3} (hc : c ≠ 0) (hS : S ≠ c) :
    (!![0, 1 / 2, 1 / 2; 0, 3 / 2, 0; 0, 0, 3 / 2] : Matrix (Fin 3) (Fin 3) ℝ) c S = 0 := by
  rcases Fin.fin3_cases c with rfl | rfl | rfl <;> rcases Fin.fin3_cases S with rfl | rfl | rfl <;>
    first | exact absurd rfl hc | exact absurd rfl hS | rfl

/-- Under the offspring laws of the witness, almost surely the first generation from `s` is one `A`
or one `B`. -/
theorem ae_first_eq : ∀ᵐ ω ∂offspringArrayLaw offspring,
    generationVector (Pi.single 0 1) 1 ω = Pi.single 1 1 ∨
      generationVector (Pi.single 0 1) 1 ω = Pi.single 2 1 := by
  have h : ∀ᵐ x ∂offspring 0, x = Pi.single 1 1 ∨ x = Pi.single 2 1 := by
    rw [MonotonePolySystem.ae_offspringMeasure_iff]
    intro k _
    have hk : ∀ k : Fin 2, twoCritical.mult 0 k = Pi.single 1 1 ∨
        twoCritical.mult 0 k = Pi.single 2 1 := by decide
    exact hk k
  rw [← map_offspring (μ := offspring) 0 (0 : Fin 3) 0] at h
  have h1 := ae_of_ae_map ((measurable_pi_apply ((0 : Fin 3), 0)).comp
    (measurable_pi_apply 0)).aemeasurable h
  filter_upwards [h1] with ω hω
  have e : generationVector (Pi.single 0 1) 1 ω = ω 0 (0, 0) :=
    funext fun S => generationVector_single_one 0 ω S
  rw [e]
  exact hω

/-- **The two leading classes** of the witness law on the skeleton `twoCritical`: `{A}` and `{B}`
are leading classes of `s`, of radius `3/2`, and neither rule reaches the other. -/
theorem isLeadingClass :
    ownRate (twoCritical.meanMatrix sideLaw) 0 = 3 / 2 ∧
    IsLeadingClass (twoCritical.meanMatrix sideLaw) 0 {1} ∧
    IsLeadingClass (twoCritical.meanMatrix sideLaw) 0 {2} ∧
    ¬ (twoCritical.meanMatrix sideLaw).Reachable 1 2 ∧
    ¬ (twoCritical.meanMatrix sideLaw).Reachable 2 1 := by
  obtain ⟨M, hM⟩ : ∃ M, M = twoCritical.meanMatrix sideLaw := ⟨_, rfl⟩
  have hME := hM.trans meanMatrix_sideLaw
  have hMnn : ∀ i j, 0 ≤ M i j := fun i j => by
    rw [hME]
    fin_cases i <;> fin_cases j <;> norm_num
  have hrow : ∀ c, c ≠ 0 → ∀ (n : ℕ) (S : Fin 3), S ≠ c → (M ^ n) c S = 0 := fun c hc n S hS =>
    pow_apply_eq_zero_of_row (fun T hT => by rw [hME]; exact apply_eq_zero hc hT) n hS
  have hself : ∀ c, c ≠ 0 → M c c = 3 / 2 := fun c hc => by
    rw [hME]
    rcases Fin.fin3_cases c with rfl | rfl | rfl
    · exact absurd rfl hc
    · rfl
    · rfl
  have hcol : ∀ c, c ≠ 0 → 0 < M 0 c := fun c hc => by
    rw [hME]
    rcases Fin.fin3_cases c with rfl | rfl | rfl
    · exact absurd rfl hc
    · norm_num
    · norm_num [Matrix.cons_val_two]
  have hcl : ∀ c, c ≠ 0 → M.IsClass {c} := fun c hc => by
    have hcc : M.Reachable c c := Matrix.reachable_of_apply_pos (by rw [hself c hc]; norm_num)
    refine ⟨Set.singleton_nonempty c, ?_, ?_⟩
    · rintro a rfl b rfl
      exact hcc
    · rintro v - ⟨b, rfl, n, -, hn⟩
      by_contra hv
      rw [hrow _ hc n v hv] at hn
      exact lt_irrefl _ hn
  have hrad : ∀ c, c ≠ 0 → (M.blockOn {c}).realRadius = 3 / 2 := fun c hc => by
    have h := Matrix.componentRadius_singleton hMnn c
    rwa [Matrix.componentRadius_eq, Finset.coe_singleton, hself c hc] at h
  have hreach : ∀ c, c ≠ 0 → ∃ d ∈ ({c} : Set (Fin 3)), d = 0 ∨ M.Reachable 0 d := fun c hc =>
    ⟨c, rfl, Or.inr (Matrix.reachable_of_apply_pos (hcol c hc))⟩
  have hown : ownRate M 0 = 3 / 2 := by
    refine le_antisymm ?_ ?_
    · have h := Matrix.realRadius_mono (Matrix.blockOn_nonneg hMnn (M.reachFinset 0 : Set (Fin 3)))
        (Matrix.blockOn_le hMnn _)
      rw [← reachedMatrix_eq_blockOn hMnn] at h
      refine h.trans_eq ?_
      rw [hM]
      exact realRadius_sideLaw
    · rw [← hrad 1 (by decide)]
      obtain ⟨d, hd, h⟩ := hreach 1 (by decide)
      exact realRadius_blockOn_le_ownRate hMnn (hcl 1 (by decide)) hd h
  rw [← hM]
  refine ⟨hown, ⟨hcl 1 (by decide), (hrad 1 (by decide)).trans hown.symm, hreach 1 (by decide)⟩,
    ⟨hcl 2 (by decide), (hrad 2 (by decide)).trans hown.symm, hreach 2 (by decide)⟩, ?_, ?_⟩
  · rintro ⟨n, -, hn⟩
    rw [hrow 1 (by decide) n 2 (by decide)] at hn
    exact lt_irrefl _ hn
  · rintro ⟨n, -, hn⟩
    rw [hrow 2 (by decide) n 1 (by decide)] at hn
    exact lt_irrefl _ hn

/-- **The limit exists and has a random direction.** Under the offspring laws of the witness, from
`s`, almost surely, the counts of generation `n` divided by `(3/2) ^ n` converge to a random vector
`Y`. After `s → ⟨A⟩` it is zero off `A`, after `s → ⟨B⟩` zero off `B`; almost surely one of the two
productions starts the run; `Y` is positive at `A` with positive probability, and positive at `B`
with positive probability. It is almost surely equal to `W • u` for no random `W` and no one vector
`u`. -/
theorem exists_limits : ∃ Y : (ℕ → Fin 3 × ℕ → Fin 3 → ℕ) → Fin 3 → ℝ,
    (∀ᵐ ω ∂offspringArrayLaw offspring, ∀ S, 0 ≤ Y ω S ∧ Tendsto (fun n : ℕ =>
      (generationVector (Pi.single 0 1) n ω S : ℝ) / (3 / 2) ^ n) atTop (𝓝 (Y ω S))) ∧
    (∀ᵐ ω ∂offspringArrayLaw offspring,
      (generationVector (Pi.single 0 1) 1 ω = Pi.single 1 1 ∧ ∀ S, S ≠ 1 → Y ω S = 0) ∨
        (generationVector (Pi.single 0 1) 1 ω = Pi.single 2 1 ∧ ∀ S, S ≠ 2 → Y ω S = 0)) ∧
    0 < offspringArrayLaw offspring {ω | Y ω 1 ≠ 0} ∧
    0 < offspringArrayLaw offspring {ω | Y ω 2 ≠ 0} ∧
    ¬ ∃ (u : Fin 3 → ℝ) (W : (ℕ → Fin 3 × ℕ → Fin 3 → ℕ) → ℝ),
      ∀ᵐ ω ∂offspringArrayLaw offspring, ∀ S, Y ω S = W ω * u S := by
  have hA' : (3 / 2 : ℝ)⁻¹ •
      (twoCritical.offspringSystem sideLaw isProperLaw_sideLaw.1).meanMatrix = sideMatrix := by
    rw [meanMatrix_offspringSystem sideLaw isProperLaw_sideLaw.1, inv_smul_meanMatrix_sideLaw]
  obtain ⟨Y, -, h1, h2, h3⟩ := exists_limits_of_first_eq_single
    (F := twoCritical.offspringSystem sideLaw isProperLaw_sideLaw.1) (ρ := 3 / 2) (by norm_num)
    one_pos (by rw [hA']; exact hasPowerLimitsMod_sideMatrix)
      (by rw [hA']; exact ruleHeight_sideMatrix_le_one) 0 0
  simp only [one_mul, add_zero, hA'] at h1 h2 h3
  have hzero : ∀ᵐ ω ∂offspringArrayLaw offspring,
      (generationVector (Pi.single 0 1) 1 ω = Pi.single 1 1 ∧ ∀ S, S ≠ 1 → Y ω S = 0) ∨
        (generationVector (Pi.single 0 1) 1 ω = Pi.single 2 1 ∧ ∀ S, S ≠ 2 → Y ω S = 0) := by
    filter_upwards [ae_first_eq, h3] with ω hf hω
    have key : ∀ c, c ≠ 0 → generationVector (Pi.single 0 1) 1 ω = Pi.single c 1 →
        ∀ S, S ≠ c → Y ω S = 0 := fun c hc hfc S hS =>
      hω c S hfc (Eventually.of_forall fun m => pow_apply_eq_zero_of_row (fun T hT => by
        rw [meanMatrix_offspring]; exact apply_eq_zero hc hT) _ hS)
    exact hf.imp (fun h => ⟨h, key 1 (by decide) h⟩) fun h => ⟨h, key 2 (by decide) h⟩
  have hpos : ∀ S, S ≠ 0 → 0 < offspringArrayLaw offspring {ω | Y ω S ≠ 0} := fun S hS => by
    refine measure_ne_zero_pos_of_integral_ne_zero (f := fun ω => Y ω S) ?_
    rw [h2 S (1 / 3) (tendsto_const_nhds.congr' ?_)]
    · norm_num
    · filter_upwards [eventually_ge_atTop 1] with m hm
      rw [sideMatrix_pow hm]
      rcases Fin.fin3_cases S with rfl | rfl | rfl
      · exact absurd rfl hS
      · rfl
      · rfl
  refine ⟨Y, h1, hzero, hpos 1 (by decide), hpos 2 (by decide),
    not_exists_ae_eq_mul_of_disjoint (hpos 1 (by decide)) (hpos 2 (by decide)) ?_⟩
  filter_upwards [hzero] with ω hω
  exact hω.symm.imp (fun h => h.2 1 (by decide)) fun h => h.2 2 (by decide)

end PricedGrammars.TwoLeadingClassesWitness
