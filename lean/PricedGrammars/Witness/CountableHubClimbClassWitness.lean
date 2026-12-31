/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Witness.CountableHubClimbWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.DoeblinObstruction
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Countable.LocalSurvival

/-!
# A hub and a climb: light-block, outside class D

The hub and the climb of `PricedGrammars.CountableSkeleton.HubClimbWitness` (`o → ⟨o⟩⟨o⟩ | ⟨C_1⟩ |
a` at `(3/10, 2/5, 3/10)`, `C_k → ⟨C_{k+1}⟩ | ⟨o⟩ | a` at `(1/2, 2^{−(k+1)}, 1/2 − 2^{−(k+1)})`).
Every production has positive probability, the mean matrix is irreducible, every production has at
most two references and every rule stops at once with probability at least `1/4`. The law is
light-block at `o`: the block growth rate `1/2` lies below the local rate `(17 + √209)/40` and the
column of `o` is bounded. It is not in class D: from `C_k` the climb carries mass `2^{−n}` away and
the returns to `o` carry at most `n·2^{−(k+1)}`, so every entry `Mⁿ(C_k, S)` tends to zero as `k →
∞` and the Doeblin condition fails; and no bounded eigenvector bounded below exists at any
eigenvalue. For the same reason the probability of a node at depth `n` is not bounded below by a
constant times `ρ_locⁿ` uniformly in the rule. The block series at `o` is `1 + (4/5)z/(2 − z)`, and
at `1/ρ_loc` it is `(31 + 2√209)/25`.

## Main results

* `CountableSkeleton.HubClimbWitness.isPositiveLaw_hubLaw`,
  `CountableSkeleton.HubClimbWitness.isIrreducible_meanMatrix`,
  `CountableSkeleton.HubClimbWitness.refsBoundedBy_two`,
  `CountableSkeleton.HubClimbWitness.quarter_le_hubRow_two`,
  `CountableSkeleton.HubClimbWitness.hasFinishingFloor_hubLaw` — positive, irreducible, at
  most two references per production, a stop floor `1/4`, a finishing floor at height one.
* `CountableSkeleton.HubClimbWitness.isLightBlock_hubLaw` — light-block at `o`.
* `CountableSkeleton.HubClimbWitness.tendsto_meanMatrix_pow_succ` — `Mⁿ(C_k, S) → 0` as
  `k → ∞`, at every `n` and `S`; `CountableSkeleton.HubClimbWitness.not_isDoeblin` — the Doeblin
  condition fails; `CountableSkeleton.HubClimbWitness.isEmpty_boundedPerronVector` — no bounded
  Perron vector; `CountableSkeleton.HubClimbWitness.not_isClassD`,
  `CountableSkeleton.HubClimbWitness.isLightBlock_and_not_isClassD` — not in class D.
* `CountableSkeleton.HubClimbWitness.not_exists_uniform_lower_bound` — no `c > 0` with
  `c ρ_locⁿ ≤ Q_R(a node at depth n)` at every `n` and `R`.
* `CountableSkeleton.HubClimbWitness.evalENNReal_tabooRowSumSeries`,
  `CountableSkeleton.HubClimbWitness.evalENNReal_tabooRowSumSeries_inv_localRate` — the block
  series at `o`, and its value `(31 + 2√209)/25` at `1/ρ_loc`.

## Modeling decisions

* The probability of a node at depth `n` from `R` is `1 − Q_R(height ≤ n)`, through
  `CountableSkeleton.heightMass` (a single node has height one); it is bounded by the mean number
  of nodes at depth `n` (`CountableSkeleton.one_sub_generatingMap_iterate_zero_le`).
* The Doeblin failure goes through `NonnegKernel.not_isDoeblin_of_tendsto`.

## Scope

A witness at one law. The derivative of the first-return series at `1/ρ_loc`, the limit of the
expected charge near the local rate, the read-off near the local rate and its failure to converge
uniformly, and the two-sided bound pointwise, are not stated here.

## Tags

witness, countable skeleton, hub, climb, light-block, class D, Doeblin, Perron vector
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HubClimbWitness

/-- The law of the hub and the climb gives every production positive probability. -/
theorem isPositiveLaw_hubLaw : IsPositiveLaw hubLaw := by
  intro n p
  change 0 < ENNReal.ofReal (hubRow n p)
  rw [ENNReal.ofReal_pos]
  cases n with
  | zero => fin_cases p <;> norm_num [hubRow]
  | succ k =>
    have h' : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    fin_cases p
    · change (0 : ℝ) < 1 / 2; norm_num
    · change (0 : ℝ) < (1 / 2) ^ (k + 2); positivity
    · change (0 : ℝ) < 1 / 2 - (1 / 2) ^ (k + 2); linarith

theorem half_pow_le_quarter (k : ℕ) : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
  calc (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 4 := by norm_num

/-- **A stop floor**: the terminal production has probability at least `1/4` at every rule. -/
theorem quarter_le_hubRow_two (n : ℕ) : (1 / 4 : ℝ) ≤ hubRow n 2 := by
  cases n with
  | zero => change (1 / 4 : ℝ) ≤ 3 / 10; norm_num
  | succ k =>
    change (1 / 4 : ℝ) ≤ 1 / 2 - (1 / 2) ^ (k + 2)
    linarith [half_pow_le_quarter k]

theorem mult_two (n : ℕ) : hubClimb.mult n 2 = 0 := by
  cases n <;> rfl

/-- **A finishing floor**: a derivation of height one (a terminal production at the root) has
probability at least `1/4` from every rule under the law of the hub and the climb. -/
theorem quarter_le_heightMass_one (n : ℕ) :
    ENNReal.ofReal (1 / 4) ≤ hubClimb.heightMass hubLaw.rows 1 n := by
  rw [heightMass_eq_iterate, Function.iterate_one, generatingMap_apply]
  refine le_trans ?_ (ENNReal.le_tsum (2 : Fin 3))
  rw [mult_two, Finsupp.prod_zero_index, mul_one, hubLaw_rows]
  exact ENNReal.ofReal_le_ofReal (quarter_le_hubRow_two n)

/-- **The law of the hub and the climb has a finishing floor** (T3) at height one and `c = 1/4`. -/
theorem hasFinishingFloor_hubLaw : hubClimb.HasFinishingFloor hubLaw.rows :=
  ⟨1, ENNReal.ofReal (1 / 4), by simp, quarter_le_heightMass_one⟩

/-- **At most two references per production of the hub and the climb.** -/
theorem refsBoundedBy_two : hubClimb.RefsBoundedBy 2 := by
  intro n p
  cases n with
  | zero =>
    change ((![Finsupp.single 0 2, Finsupp.single 1 1, 0] : Fin 3 → ℕ →₀ ℕ) p).degree ≤ 2
    fin_cases p <;> simp
  | succ k =>
    change ((![Finsupp.single (k + 2) 1, Finsupp.single 0 1, 0] : Fin 3 → ℕ →₀ ℕ) p).degree ≤ 2
    fin_cases p <;> simp

theorem refs_zero (n : ℕ) : hubClimb.Refs n 0 := by
  cases n with
  | zero => exact ⟨(0 : Fin 3), by simp⟩
  | succ k => exact ⟨(1 : Fin 3), by simp⟩

theorem reach_zero (S : ℕ) : hubClimb.Reach 0 S := by
  induction S with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine ih.tail ?_
    cases k with
    | zero => exact ⟨(1 : Fin 3), by simp⟩
    | succ j => exact ⟨(0 : Fin 3), by simp⟩

/-- **The mean matrix of the law of the hub and the climb is irreducible**: every rule references
`o`, which reaches every rule. -/
theorem isIrreducible_meanMatrix : (hubClimb.meanMatrix hubLaw.rows).IsIrreducible :=
  (isIrreducible_meanMatrix_iff isPositiveLaw_hubLaw).2 fun R S =>
    Relation.TransGen.head' (refs_zero R) (reach_zero S)

/-- **Light-block at `o`**: the block growth rate `1/2` lies below the local rate, and the column of
`o` is bounded (by one). Here the law is that of the hub and the climb. -/
theorem isLightBlock_hubLaw : hubClimb.IsLightBlock hubLaw.rows 0 := by
  refine ⟨?_, lt_of_le_of_lt (iSup_le fun i => ?_) ENNReal.one_lt_top⟩
  · rw [← blockGrowthRate_eq, ← localRate_eq]
    exact blockGrowthRate_lt_localRate
  · cases i with
    | zero => rw [meanMatrix_zero_zero]; exact ENNReal.ofReal_le_one.2 (by norm_num)
    | succ k =>
      rw [meanMatrix_succ_zero]
      exact ENNReal.ofReal_le_one.2 (pow_le_one₀ (by norm_num) (by norm_num))

/-! ### The kernel acting on vectors -/

theorem meanMatrix_smul_zero (y : ℕ → ℝ≥0∞) :
    (hubClimb.meanMatrix hubLaw.rows • y) 0 =
      ENNReal.ofReal (3 / 5) * y 0 + ENNReal.ofReal (2 / 5) * y 1 := by
  rw [NonnegKernel.smul_apply]
  have h : ∀ j, hubClimb.meanMatrix hubLaw.rows 0 j * y j =
      (if j = 0 then ENNReal.ofReal (3 / 5) * y 0 else 0) +
        (if j = 1 then ENNReal.ofReal (2 / 5) * y 1 else 0) := by
    intro j
    rcases eq_or_ne j 0 with rfl | h0
    · simp [meanMatrix_zero_zero]
    rcases eq_or_ne j 1 with rfl | h1
    · simp [meanMatrix_zero_one]
    · simp [meanMatrix_zero_of h0 h1, h0, h1]
  simp_rw [h]
  rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq]

theorem ofReal_half_pow (k : ℕ) : ENNReal.ofReal ((1 / 2) ^ k) = 2⁻¹ ^ k := by
  rw [ENNReal.ofReal_pow (by norm_num), ← two_inv_eq_ofReal]

theorem meanMatrix_smul_succ (k : ℕ) (y : ℕ → ℝ≥0∞) :
    (hubClimb.meanMatrix hubLaw.rows • y) (k + 1) = 2⁻¹ * y (k + 2) + 2⁻¹ ^ (k + 2) * y 0 := by
  rw [NonnegKernel.smul_apply]
  have h : ∀ j, hubClimb.meanMatrix hubLaw.rows (k + 1) j * y j =
      (if j = k + 2 then 2⁻¹ * y (k + 2) else 0) +
        (if j = 0 then 2⁻¹ ^ (k + 2) * y 0 else 0) := by
    intro j
    rcases eq_or_ne j 0 with rfl | h0
    · rw [meanMatrix_succ_zero, ofReal_half_pow]; simp
    rcases eq_or_ne j (k + 2) with rfl | h1
    · rw [meanMatrix_succ_succ, ← two_inv_eq_ofReal]; simp
    · simp [meanMatrix_succ_of h0 h1, h0, h1]
  simp_rw [h]
  rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq]

/-- **The row sums of the mean matrix of the law of the hub and the climb are at most one.** -/
theorem meanMatrix_smul_one_le :
    hubClimb.meanMatrix hubLaw.rows • (fun _ : ℕ => (1 : ℝ≥0∞)) ≤ 1 := by
  intro n
  cases n with
  | zero =>
    rw [meanMatrix_smul_zero, mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  | succ k =>
    rw [meanMatrix_smul_succ, mul_one, mul_one, Pi.one_apply, ← ENNReal.inv_two_add_inv_two]
    gcongr
    exact pow_le_of_le_one zero_le (by norm_num) (by omega)

theorem pow_smul_one_le_one (n : ℕ) :
    hubClimb.meanMatrix hubLaw.rows ^ n • (fun _ : ℕ => (1 : ℝ≥0∞)) ≤ 1 := by
  have h := NonnegKernel.pow_smul_le_pow_smul_of_smul_le (K := hubClimb.meanMatrix hubLaw.rows)
    (r := 1) (x := fun _ : ℕ => (1 : ℝ≥0∞)) (by rw [one_smul]; exact meanMatrix_smul_one_le) n
  rwa [one_pow, one_smul] at h

/-- **Mass along the climb**: from `C_{k+1}`, `n` steps of the kernel applied to `y ≤ 1` give at
most `2^{−n} y(C_{k+1+n})` (the climb) plus `n·2^{−(k+2)}` (the returns to `o`). Here the law is
that of the hub and the climb. -/
theorem pow_smul_succ_le {y : ℕ → ℝ≥0∞} (hy : y ≤ 1) (n k : ℕ) :
    (hubClimb.meanMatrix hubLaw.rows ^ n • y) (k + 1) ≤
      2⁻¹ ^ n * y (k + 1 + n) + n * 2⁻¹ ^ (k + 2) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [(NonnegKernel.pow_succ_smul _ n y).2, meanMatrix_smul_succ]
    have h0 : (hubClimb.meanMatrix hubLaw.rows ^ n • y) 0 ≤ 1 :=
      (NonnegKernel.smul_mono_right _ hy).trans (pow_smul_one_le_one n) 0
    have h1 := ih (k + 1)
    rw [show k + 1 + 1 = k + 2 by omega, show k + 2 + n = k + 1 + (n + 1) by omega] at h1
    calc 2⁻¹ * (hubClimb.meanMatrix hubLaw.rows ^ n • y) (k + 2) +
          2⁻¹ ^ (k + 2) * (hubClimb.meanMatrix hubLaw.rows ^ n • y) 0
        ≤ 2⁻¹ * (2⁻¹ ^ n * y (k + 1 + (n + 1)) + n * 2⁻¹ ^ (k + 1 + 2)) + 2⁻¹ ^ (k + 2) * 1 := by
          gcongr
      _ ≤ 2⁻¹ ^ (n + 1) * y (k + 1 + (n + 1)) + (n + 1 : ℕ) * 2⁻¹ ^ (k + 2) := by
          rw [mul_add, ← mul_assoc, ← pow_succ', mul_one, Nat.cast_succ, add_mul, one_mul,
            add_assoc]
          refine add_le_add le_rfl (add_le_add ?_ le_rfl)
          have hk : (2⁻¹ : ℝ≥0∞) ^ (k + 1 + 2) ≤ 2⁻¹ ^ (k + 2) :=
            pow_le_pow_right_of_le_one' (by norm_num) (by omega)
          calc (2⁻¹ : ℝ≥0∞) * (n * 2⁻¹ ^ (k + 1 + 2)) ≤ n * 2⁻¹ ^ (k + 1 + 2) :=
                mul_le_of_le_one_left' (by norm_num)
            _ ≤ n * 2⁻¹ ^ (k + 2) := by gcongr

theorem pow_apply_succ_le (n k S : ℕ) :
    (hubClimb.meanMatrix hubLaw.rows ^ n) (k + 1) S ≤
      2⁻¹ ^ n * (if k + 1 + n = S then 1 else 0) + n * 2⁻¹ ^ (k + 2) := by
  have h := pow_smul_succ_le (y := fun j => if j = S then 1 else 0)
    (fun j => by dsimp only; split_ifs <;> simp) n k
  rw [NonnegKernel.smul_apply] at h
  simpa using h

/-- **The climb forgets every rule**: at every power `n` and every rule `S`, `M^n(C_k, S) → 0` as
`k → ∞`. Here the law is that of the hub and the climb. -/
theorem tendsto_meanMatrix_pow_succ (n S : ℕ) :
    Tendsto (fun k => (hubClimb.meanMatrix hubLaw.rows ^ n) (k + 1) S) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ => (n : ℝ≥0∞) * 2⁻¹ ^ (k + 2)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
    simpa using ENNReal.Tendsto.const_mul this (Or.inr (ENNReal.natCast_ne_top n))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop S] with k hk
  refine (pow_apply_succ_le n k S).trans_eq ?_
  rw [if_neg (by omega), mul_zero, zero_add]

/-- **The Doeblin condition fails** for the mean matrix of the law of the hub and the climb at every
power, constant and probability. -/
theorem not_isDoeblin (n : ℕ) (c : ℝ≥0∞) (𝔡 : PMF ℕ) :
    ¬ (hubClimb.meanMatrix hubLaw.rows).IsDoeblin n c 𝔡 :=
  NonnegKernel.not_isDoeblin_of_tendsto
    (fun S => ⟨fun k => k + 1, tendsto_meanMatrix_pow_succ n S⟩) c 𝔡

/-- **The law of the hub and the climb is not in class D**: the Doeblin condition (Dn) fails. -/
theorem not_isClassD : ¬ hubClimb.IsClassD hubLaw.rows := fun ⟨_, _, _, _, n, c, 𝔡, h⟩ =>
  not_isDoeblin n c 𝔡 h

/-- **The law of the hub and the climb is light-block at `o` and not in class D.** -/
theorem isLightBlock_and_not_isClassD :
    hubClimb.IsLightBlock hubLaw.rows 0 ∧ ¬ hubClimb.IsClassD hubLaw.rows :=
  ⟨isLightBlock_hubLaw, not_isClassD⟩

/-! ### No bounded Perron vector -/

/-- **T1 fails at every eigenvalue**: the mean matrix of the law of the hub and the climb has no
bounded eigenvector bounded below. The equation at `o` forces the eigenvalue above `3/5`; along the
climb the equation at `C_{k+1}` then makes the eigenvector grow by at least a fixed amount per step,
beyond any bound. -/
theorem isEmpty_boundedPerronVector :
    IsEmpty (hubClimb.meanMatrix hubLaw.rows).BoundedPerronVector := by
  refine ⟨fun P => ?_⟩
  obtain ⟨a, ha0, ha⟩ := P.lower
  obtain ⟨b, hb⟩ := P.upper
  have heq : ∀ i, (hubClimb.meanMatrix hubLaw.rows • P.vec) i = P.radius * P.vec i :=
    fun i => congrFun P.eq i
  have hfin : ∀ i, P.vec i ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.coe_ne_top (hb i)
  have hpos : ∀ i, P.vec i ≠ 0 := fun i => (lt_of_lt_of_le (ENNReal.coe_pos.2 ha0) (ha i)).ne'
  have hρ : P.radius ≠ ⊤ := by
    intro h
    have h1 := heq (0 + 1)
    rw [h, ENNReal.top_mul (hpos _), meanMatrix_smul_succ] at h1
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (hfin _),
      ENNReal.mul_ne_top (by simp) (hfin _)⟩ h1
  set r := P.radius.toReal with hr
  set w : ℕ → ℝ := fun i => (P.vec i).toReal with hw
  have e0 : r * w 0 = 3 / 5 * w 0 + 2 / 5 * w 1 := by
    have h := congrArg ENNReal.toReal (heq 0)
    rw [meanMatrix_smul_zero, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hfin 0)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin 1)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)] at h
    rw [hr, hw]
    linarith
  have es : ∀ k, r * w (k + 1) = 1 / 2 * w (k + 2) + (1 / 2) ^ (k + 2) * w 0 := by
    intro k
    have h := congrArg ENNReal.toReal (heq (k + 1))
    rw [meanMatrix_smul_succ, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (hfin _))
      (ENNReal.mul_ne_top (by simp) (hfin _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] at h
    simp only [ENNReal.toReal_ofNat] at h
    rw [hr, hw]
    linarith
  have wa : ∀ i, (a : ℝ) ≤ w i := fun i => by
    simpa using ENNReal.toReal_mono (hfin i) (ha i)
  have wb : ∀ i, w i ≤ b := fun i => by
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hb i)
  have ha' : (0 : ℝ) < a := ha0
  have hr35 : 3 / 5 < r := by
    by_contra h
    push Not at h
    nlinarith [wa 0, wa 1, mul_le_mul_of_nonneg_right h (ha'.le.trans (wa 0))]
  have step : ∀ k, w (k + 1) + a / 5 - (1 / 2) ^ (k + 1) * b ≤ w (k + 2) := by
    intro k
    have h1 := es k
    have h2 : (1 / 2 : ℝ) ^ (k + 2) * w 0 ≤ (1 / 2) ^ (k + 2) * b :=
      mul_le_mul_of_nonneg_left (wb 0) (by positivity)
    have h3 : 0 ≤ (r - 3 / 5) * w (k + 1) :=
      mul_nonneg (by linarith) (ha'.le.trans (wa _))
    have hp : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2) ^ (k + 1) / 2 := by ring
    rw [hp] at h1 h2
    linarith [wa (k + 1)]
  have hb0 : (0 : ℝ) < b := ha'.trans_le ((wa 0).trans (wb 0))
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos ha' (by positivity : (0 : ℝ) < 10 * b))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hK' : (1 / 2 : ℝ) ^ K * b < a / 10 := by
    rw [lt_div_iff₀ (by positivity)] at hK
    linarith
  have grow : ∀ m : ℕ, w (K + 1) + m * (a / 10) ≤ w (K + 1 + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := step (K + m)
      rw [show K + m + 1 = K + 1 + m by omega, show K + m + 2 = K + 1 + (m + 1) by omega] at h
      have hle : (1 / 2 : ℝ) ^ (K + 1 + m) * b ≤ (1 / 2) ^ K * b :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
          hb0.le
      push_cast
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (b / (a / 10))
  have hm' : (b : ℝ) < m * (a / 10) := by
    rwa [div_lt_iff₀ (by positivity)] at hm
  linarith [grow m, wb (K + 1 + m), wa (K + 1)]

/-! ### The uniform lower bound fails -/

/-- **No uniform lower bound at the local rate**: there is no `c > 0` with
`c ρ_locⁿ ≤ Q_R(a node at depth n)` at every depth `n` and every rule `R`, where
`Q_R(a node at depth n) = 1 − Q_R(height ≤ n)`. From `C_{n+1}` the probability is at most the mean
number of nodes at depth `n`, at most `2^{−n}(1 + n/4)`, and `2ρ_loc > 1`. Here the law is that of
the hub and the climb. -/
theorem not_exists_uniform_lower_bound :
    ¬ ∃ c : ℝ≥0∞, 0 < c ∧ ∀ n R, c * hubClimb.localRate hubLaw.rows 0 ^ n ≤
      1 - hubClimb.heightMass hubLaw.rows n R := by
  rintro ⟨c, hc, h⟩
  rw [localRate_hubLaw] at h
  have key : ∀ n : ℕ, c * ENNReal.ofReal ((17 + √209) / 40) ^ n ≤
      2⁻¹ ^ n * 1 + n * 2⁻¹ ^ (n + 2) := fun n => by
    refine (h n (n + 1)).trans ?_
    rw [heightMass_eq_iterate]
    exact (one_sub_generatingMap_iterate_zero_le hubLaw n (n + 1)).trans
      (pow_smul_succ_le (y := fun _ => 1) (fun _ => le_rfl) n n)
  have hc1 : c ≠ ⊤ := by
    have := (h 0 0).trans tsub_le_self
    rw [pow_zero, mul_one] at this
    exact ne_top_of_le_ne_top ENNReal.one_ne_top this
  set c' := c.toReal with hc'
  have hc'0 : 0 < c' := ENNReal.toReal_pos hc.ne' hc1
  obtain ⟨-, h2⟩ := root_bounds
  set ρ := (17 + √209) / 40 with hρ
  have hρ34 : 3 / 4 ≤ ρ := by rw [hρ]; linarith
  have keyR : ∀ n : ℕ, c' * (3 / 4) ^ n ≤ (1 / 2) ^ n + n * (1 / 2) ^ (n + 2) := fun n => by
    have k := key n
    rw [← ENNReal.ofReal_toReal hc1, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_one, ← ofReal_half_pow, ← ofReal_half_pow,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at k
    refine le_trans ?_ k
    gcongr
  have hg : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n + 1 / 4 * (n * (2 / 3) ^ n)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num)
    have h2 := (tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num)).const_mul (1 / 4)
    simpa using h1.add h2
  obtain ⟨n, hn⟩ := (hg.eventually (gt_mem_nhds hc'0)).exists
  have hk := keyR n
  have hsplit : (1 / 2 : ℝ) ^ n + n * (1 / 2) ^ (n + 2) =
      ((2 / 3) ^ n + 1 / 4 * (n * (2 / 3) ^ n)) * (3 / 4) ^ n := by
    have : (1 / 2 : ℝ) ^ n = (2 / 3) ^ n * (3 / 4) ^ n := by rw [← mul_pow]; norm_num
    rw [pow_add, this]
    ring
  rw [hsplit] at hk
  have := le_of_mul_le_mul_right hk (by positivity)
  linarith

/-! ### The block series at the local rate -/

/-- **The block series at `o`**: for real `0 ≤ z < 2`, `bg_o(z) = 1 + (4/5)z/(2 − z)`. Here the law
is that of the hub and the climb. -/
theorem evalENNReal_tabooRowSumSeries {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z < 2) :
    evalENNReal ((hubClimb.meanMatrix hubLaw.rows).tabooRowSumSeries 0) (ENNReal.ofReal z) =
      ENNReal.ofReal (1 + 4 / 5 * z / (2 - z)) := by
  have hq : 0 ≤ z / 2 := by positivity
  have hq1 : z / 2 < 1 := by linarith
  rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable]
  have htail : ∀ m : ℕ,
      coeff (m + 1) ((hubClimb.meanMatrix hubLaw.rows).tabooRowSumSeries 0) *
        ENNReal.ofReal z ^ (m + 1) =
      ENNReal.ofReal (2 / 5 * z) * ENNReal.ofReal (z / 2) ^ m := fun m => by
    rw [coeff_tabooRowSumSeries_succ, two_inv_eq_ofReal, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_pow hz0, ← ENNReal.ofReal_pow hq, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [htail]
  have h0 : coeff 0 ((hubClimb.meanMatrix hubLaw.rows).tabooRowSumSeries 0) = 1 := by
    simp [NonnegKernel.coeff_tabooRowSumSeries]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, h0, pow_zero, mul_one,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq,
    ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by norm_num) (by have : 0 < 1 - z / 2 := (by linarith); positivity)]
  congr 1
  have hd : (2 - z) ≠ 0 := by linarith
  have hd' : (1 - z / 2) ≠ 0 := by linarith
  field_simp
  ring

/-- **The block series at `1/ρ_loc`**: `bg_o(1/ρ_loc) = (31 + 2√209)/25`. Here the law is that of
the hub and the climb. -/
theorem evalENNReal_tabooRowSumSeries_inv_localRate :
    evalENNReal ((hubClimb.meanMatrix hubLaw.rows).tabooRowSumSeries 0)
      (hubClimb.localRate hubLaw.rows 0)⁻¹ = ENNReal.ofReal ((31 + 2 * √209) / 25) := by
  obtain ⟨h1, h2⟩ := root_bounds
  rw [localRate_eq, NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one
    evalENNReal_firstReturnSeries_root, inv_inv,
    evalENNReal_tabooRowSumSeries (by linarith) (by linarith)]
  congr 1
  have hs : √209 ^ 2 = 209 := Real.sq_sqrt (by norm_num)
  have hd : (2 - (17 - √209) / 2) ≠ 0 := by linarith
  have hd2 : √209 - 13 ≠ 0 := by linarith
  rw [show 2 - (17 - √209) / 2 = (√209 - 13) / 2 by ring]
  field_simp
  linear_combination (-10) * hs

end HubClimbWitness

end CountableSkeleton

end PricedGrammars
