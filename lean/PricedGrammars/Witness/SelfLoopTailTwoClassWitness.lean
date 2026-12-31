/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.ExactRepeatMeasure
public import PricedGrammars.Sweep.Ramp.RampBudgetStages
public import PricedGrammars.Witness.SelfLoopTailWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Sweep.Ramp.RampRepeatStrength

/-!
# The grammar `s → a | ⟨A⟩`, `A → ⟨A⟩ | b` at level `2`: a block and a sea

On the grammar `s → a | ⟨A⟩`, `A → ⟨A⟩ | b` (`SelfLoopTailWitness.skeleton`) the family of a base
law truncated at the level `2` has two classes: the one derivation `s → a` (the *block*, class `1`)
and every other derivation (the *sea*, class `2`). When the base puts most of its mass on the block
and spreads the rest so thinly that every sea derivation has mass at most `10⁻³¹`, the ramp over the
exact measure is determined by one number, its block mass `q`, and its reading is the block's excess
repeats up to a sea error of order `N² ε`. This module proves the first of these reductions; the
second is the bracket `Ramp.reading_exactMeasure_mem_of_point`, which with
`Occupancy.DrawFamily.repeatFraction_mem_of_point` is in `PricedGrammars.Sweep.PointBrackets`.

It supplies the reductions `SelfLoopTailStrengthDipWitness` reads to show that the strength of the
sweep is not monotone.

## Main results

* `SelfLoopTailWitness.preimage_truncatedSize_two_one`, `preimage_truncatedSize_two_two`,
  `truncatedSize_one_eq` — the classes at levels `2` and `1`.
* `SelfLoopTailWitness.eq_of_isMember_one` — at level `1` the family of a probability base is the
  base alone.
* `SelfLoopTailWitness.isPositiveLaw_of_rows`, `SelfLoopTailWitness.base_masses` — the rows
  `(9/10, 1/10)`, `(1 − 10⁻³⁰, 10⁻³⁰)` are strictly positive, and their derivation law gives mass
  `9/10` to `s → a` and at most `10⁻³¹` to every other derivation.
* `SelfLoopTailWitness.truncatedProjection_two_spec` — for such a base, a history of probability
  laws each putting at most `ε ≥ 10⁻³⁰` on every sea derivation, a stage of `m ≥ 1` draws and any
  strength `λ`: the ramp at level `2` puts `10 (1 − q)` times the base's mass on each sea
  derivation, and `q e^{−λς} = 9 (1 − q) e^{−λφ}` with `φ` the block's gradient and the sea's
  staleness `ς ∈ [0, (N_F + m − 1) ε]`.

## Modeling decisions

* **The ramp is the one.** The ramp at level `2` is `Ramp.truncatedProjection`
  over `ClassInvariantLaw.truncatedSize nodeCount 2` at `Ramp.exactMeasure`; its
  stationarity form is read from `Ramp.IsMinimizer.exists_factor`. Nothing here names a
  new law: the ramp is named by its extremal property and realised through the share vector the
  chart reads off its law, never by editing rows. The staleness of a one-point class (the gradient
  at the point) and the bound of a class's staleness by a bound of the gradient are another module's
  lemmas (`Ramp.staleness_of_preimage_eq_singleton`,
  `Ramp.staleness_le_ofReal_of_grad_le`, of `RampRepeatPenalty`), used here.
* **The base enters through two numbers.** The witness statements take the base law `Pm` with the
  hypotheses `Pm(s → a) = 9/10` and `Pm(τ) ≤ 10⁻³¹` off `s → a`, in `ℝ` through `toReal`;
  `base_masses` derives them from the rows.
* **Brackets in `ℝ`.** Readings, masses and staleness are read in `ℝ`; the sea error uses
  `1 − Π(1 − x_k)^{n_k} ≥ s − s²` for `s = Σ n_k x_k ≤ 1`.

## Scope

This module serves a witness: reductions on one hand-built grammar, read by
`SelfLoopTailStrengthDipWitness` to show that the strength of the sweep need not be nondecreasing;
nothing here is a result about every admissible grammar.

One witness grammar at one level, and one repeat measure (the exact one) for the witness facts.
Nothing here computes a frontier or a least strength: that is `SelfLoopTailStrengthDipWitness`.

## Tags

witness, cyclic component, truncated family, block, staleness, exact measure, repeat fraction
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Occupancy.DrawFamily

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {ι : Type*}

end Occupancy.DrawFamily

namespace Ramp

open Occupancy

variable {T : Type*} [MeasurableSpace T] {ι κ : Type*}

end Ramp

namespace SelfLoopTailWitness

open Skeleton DerivationLaw ClassInvariantLaw Occupancy Ramp

/-! ### The two classes at level `2` -/

/-- Every derivation from the start other than `s → a` has size at least `2`. Here the grammar is
`SelfLoopTailWitness.skeleton`. -/
lemma two_le_nodeCount_of_ne {τ : skeleton.Derivation 0} (hτ : τ ≠ tailDeriv 0) :
    2 ≤ nodeCount τ := by
  obtain ⟨n, rfl⟩ : ∃ n, τ = tailDeriv n := ⟨_, eq_tailDeriv τ⟩
  cases n with
  | zero => exact absurd rfl hτ
  | succ k => rw [nodeCount_tailDeriv]; omega

/-- At level `2` the derivation `s → a` is the only one of class `1`. Here the grammar is
`SelfLoopTailWitness.skeleton`. -/
lemma preimage_truncatedSize_two_one :
    truncatedSize (nodeCount : skeleton.Derivation 0 → ℕ) 2 ⁻¹' {1} = {tailDeriv 0} := by
  ext τ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, truncatedSize_eq]
  constructor
  · intro h
    by_contra hτ
    have h2 := two_le_nodeCount_of_ne hτ
    rw [min_eq_right (by exact_mod_cast h2)] at h
    exact absurd h (by decide)
  · rintro rfl
    rw [nodeCount_tailDeriv]
    norm_num

/-- At level `2` every derivation other than `s → a` is of class `2`. Here the grammar is
`SelfLoopTailWitness.skeleton`. -/
lemma preimage_truncatedSize_two_two :
    truncatedSize (nodeCount : skeleton.Derivation 0 → ℕ) 2 ⁻¹' {2} = {tailDeriv 0}ᶜ := by
  ext τ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, truncatedSize_eq]
  constructor
  · rintro h rfl
    rw [nodeCount_tailDeriv] at h
    norm_num at h
  · intro hτ
    exact min_eq_right (by exact_mod_cast two_le_nodeCount_of_ne hτ)

/-- At level `1` every derivation is of class `1`. Here the grammar is
`SelfLoopTailWitness.skeleton`. -/
lemma truncatedSize_one_eq (τ : skeleton.Derivation 0) :
    truncatedSize (nodeCount : skeleton.Derivation 0 → ℕ) 1 τ = 1 := by
  rw [truncatedSize_eq, eq_tailDeriv τ, nodeCount_tailDeriv]
  exact min_eq_right (by exact_mod_cast Nat.le_add_left 1 _)

/-- **At level `1` the family is the base alone**: every derivation is of the one class `1`. Here
the grammar is `SelfLoopTailWitness.skeleton`, the base `Pm` is a probability law and `Q` is a
member of its family at level `1`. -/
theorem eq_of_isMember_one {Pm : Measure (skeleton.Derivation 0)} [IsProbabilityMeasure Pm]
    {Q : Measure (skeleton.Derivation 0)}
    (hQ : ClassInvariantLaw.IsMember Pm (truncatedSize (nodeCount : skeleton.Derivation 0 → ℕ) 1) Q)
        :
    Q = Pm := by
  obtain ⟨d, hd, hpt, hcls⟩ := (ClassInvariantLaw.IsMember.exists_density
      hQ)
  have huniv : truncatedSize (nodeCount : skeleton.Derivation 0 → ℕ) 1 ⁻¹' {1} = Set.univ :=
    Set.eq_univ_of_forall fun τ => truncatedSize_one_eq τ
  have hQp := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQ)
  have h1 : d 1 = 1 := by
    have := hcls 1
    rwa [huniv, measure_univ, measure_univ, mul_one, eq_comm] at this
  refine Measure.ext_of_singleton fun τ => ?_
  rw [hpt, truncatedSize_one_eq, h1, one_mul]

/-- The dip rows `(9/10, 1/10)`, `(1 − 10⁻³⁰, 10⁻³⁰)` are strictly positive. Here the grammar is
`SelfLoopTailWitness.skeleton`. -/
theorem isPositiveLaw_of_rows {P : skeleton.ProdFun} (hP0 : P 0 = ![9 / 10, 1 / 10])
    (hP1 : P 1 = ![1 - 1 / 10 ^ 30, 1 / 10 ^ 30]) : skeleton.IsPositiveLaw P := fun R e => by
  fin_cases R <;> fin_cases e
  · change 0 < P 0 0; rw [hP0]; norm_num
  · change 0 < P 0 1; rw [hP0]; norm_num
  · change 0 < P 1 0; rw [hP1]; norm_num
  · change 0 < P 1 1; rw [hP1]; norm_num

/-! ### The base -/

/-- **The base law of the dip witness** on `SelfLoopTailWitness.skeleton`: rows `(9/10, 1/10)` at
the start and `(1 − u, u)` at `A`, `u = 10⁻³⁰`, give mass `9/10` to `s → a` and at most `u/10` to
every other derivation. -/
theorem base_masses (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P)
    (hP0 : P 0 = ![9 / 10, 1 / 10]) (hP1 : P 1 = ![1 - 1 / 10 ^ 30, 1 / 10 ^ 30])
    (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0) :
    ((Pm : Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal = 9 / 10 ∧
      ∀ τ, τ ≠ tailDeriv 0 →
        ((Pm : Measure (skeleton.Derivation 0)) {τ}).toReal ≤ 1 / 10 ^ 31 := by
  have hpos := isPositiveLaw_of_rows hP0 hP1
  have hsub := isSubcriticalLaw_of_isPositiveLaw P hPp hpos
  have hpt : ∀ τ, ((Pm : Measure (skeleton.Derivation 0)) {τ}).toReal = τ.prob P := fun τ => by
    rw [hPm, RootConditioning.derivationMeasure_singleton skeleton hPp hsub,
      ENNReal.toReal_ofReal (RootConditioning.prob_pos hpos τ).le]
  refine ⟨by rw [hpt, prob_tailDeriv_zero, hP0]; simp, fun τ hτ => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, τ = tailDeriv n := ⟨_, eq_tailDeriv τ⟩
  cases n with
  | zero => exact absurd rfl hτ
  | succ k =>
    rw [hpt, prob_tailDeriv_succ, hP0, hP1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (1 - 1 / 10 ^ 30 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h0 : 0 ≤ (1 - 1 / 10 ^ 30 : ℝ) ^ k := pow_nonneg (by norm_num) _
    nlinarith

/-! ### The ramp at level `2` -/

/-- **The ramp at level `2` on the dip witness, at the exact measure.** Let the base give mass
`9/10` to `s → a` and at most `10⁻³¹` to every other derivation, and let the history's laws give at
most `ε ≥ 10⁻³⁰` to every derivation other than `s → a`. Then the ramp `Q` at any strength `λ` has
block mass `q = Q(s → a)`, puts `10 (1 − q)` times the base's mass on every other derivation, and
satisfies the stationarity relation `q e^{−λ ς} = 9 (1 − q) e^{−λ φ}` with
`φ = 1 − h (1 − q)^{m − 1}` the block's gradient (`h` the history's miss probability of `s → a`) and
`ς ∈ [0, (N_F + m − 1) ε]` the sea's staleness. Here the grammar is `SelfLoopTailWitness.skeleton`,
the base and every history law are probability laws, `m ≥ 1` is the number of draws of the stage and
`N_F` that of the history. -/
theorem truncatedProjection_two_spec (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hb : ((Pm : Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal = 9 / 10)
    (hsea : ∀ τ, τ ≠ tailDeriv 0 →
      ((Pm : Measure (skeleton.Derivation 0)) {τ}).toReal ≤ 1 / 10 ^ 31)
    {κ : Type*} {F : DrawFamily (skeleton.Derivation 0) κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    {ε : ℝ} (hu : 1 / 10 ^ 30 ≤ ε)
    (hε : ∀ k ∈ F.stages, ∀ τ, τ ≠ tailDeriv 0 → (F.law k {τ}).toReal ≤ ε) :
    (∀ τ, τ ≠ tailDeriv 0 →
      ((truncatedProjection Pm nodeCount 2 exactMeasure F m lam :
          Measure (skeleton.Derivation 0)) {τ}).toReal =
        10 * (1 - ((truncatedProjection Pm nodeCount 2 exactMeasure F m lam :
          Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal) *
          ((Pm : Measure (skeleton.Derivation 0)) {τ}).toReal) ∧
    ∃ ς : ℝ, 0 ≤ ς ∧ ς ≤ (F.drawCount + (m - 1 : ℕ)) * ε ∧
      ((truncatedProjection Pm nodeCount 2 exactMeasure F m lam :
          Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal * Real.exp (-(lam * ς)) =
        9 * (1 - ((truncatedProjection Pm nodeCount 2 exactMeasure F m lam :
          Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal) *
          Real.exp (-(lam * (1 - (F.missProb (tailDeriv 0)).toReal *
            (1 - ((truncatedProjection Pm nodeCount 2 exactMeasure F m lam :
              Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal) ^ (m - 1)))) := by
  classical
  set b := tailDeriv 0 with hbdef
  obtain ⟨Z, hZl, -, hpt, hc⟩ :=
    (isMinimizer_truncatedProjection Pm exactMeasure nodeCount 2 hF hm lam).exists_factor hF hm
  set cls := truncatedSize (nodeCount : skeleton.Derivation 0 → ℕ) 2 with hcls
  set Q : Measure (skeleton.Derivation 0) :=
    ((truncatedProjection Pm nodeCount 2 exactMeasure F m lam :
      ProbabilityMeasure (skeleton.Derivation 0)) : Measure (skeleton.Derivation 0)) with hQ
  have hZ : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZl
  have hcb : cls b = 1 := by
    have : b ∈ cls ⁻¹' {1} := by rw [preimage_truncatedSize_two_one]; rfl
    exact this
  have hcτ : ∀ τ, τ ≠ b → cls τ = 2 := fun τ hτ => by
    have : τ ∈ cls ⁻¹' {2} := by rw [preimage_truncatedSize_two_two]; exact hτ
    exact this
  set q := (Q {b}).toReal with hqdef
  have hq1 : q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  set E1 := Real.exp (-(lam * (staleness (Pm : Measure _) cls exactMeasure F Q m 1).toReal))
  set E2 := Real.exp (-(lam * (staleness (Pm : Measure _) cls exactMeasure F Q m 2).toReal))
  have hq : q = 9 / 10 * E1 / Z := by rw [hqdef, hpt b, hb, hcb]
  have hPc : ((Pm : Measure (skeleton.Derivation 0)) {b}ᶜ).toReal = 1 / 10 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton _),
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, hb]
    norm_num
  have h1q : 1 - q = 1 / 10 * E2 / Z := by
    have h := hc 2
    rw [preimage_truncatedSize_two_two, hPc,
      prob_compl_eq_one_sub (measurableSet_singleton _),
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at h
    exact h
  have hpt' : ∀ τ, τ ≠ b →
      (Q {τ}).toReal = 10 * (1 - q) * ((Pm : Measure (skeleton.Derivation 0)) {τ}).toReal :=
    fun τ hτ => by
      rw [hpt τ, hcτ τ hτ, h1q]
      field_simp
      rfl
  refine ⟨hpt', ?_⟩
  -- the block's staleness is its gradient
  have hs1 : (staleness (Pm : Measure _) cls exactMeasure F Q m 1).toReal =
      1 - (F.missProb b).toReal * (1 - q) ^ (m - 1) := by
    have hPb : (Pm : Measure (skeleton.Derivation 0)) {b} ≠ 0 := fun h => by
      rw [h, ENNReal.toReal_zero] at hb
      norm_num at hb
    rw [staleness_of_preimage_eq_singleton _ cls _ F Q m preimage_truncatedSize_two_one hPb,
      grad_exactMeasure, ENNReal.toReal_ofReal]
    have hm1 : (F.missProb b).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using F.missProb_le_one b)
    have hp1 : (1 - q) ^ (m - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have := mul_le_one₀ hm1 (pow_nonneg (by linarith) _) hp1
    linarith
  -- the sea's staleness is small
  set a : ℝ := (F.drawCount + (m - 1 : ℕ)) * ε with ha
  have hε0 : 0 ≤ ε := le_trans (by norm_num) hu
  have hgrad : ∀ τ, cls τ = 2 → exactMeasure.grad F m τ (Q {τ}).toReal ≤ a := by
    intro τ hτ
    have hτb : τ ≠ b := fun h => by rw [h, hcb] at hτ; exact absurd hτ (by decide)
    have hQτ : (Q {τ}).toReal ≤ ε := by
      rw [hpt' τ hτb]
      have := hsea τ hτb
      have h0 : 0 ≤ 1 - q := by linarith
      have h1 : 1 - q ≤ 1 := by linarith
      nlinarith [ENNReal.toReal_nonneg (a := (Pm : Measure (skeleton.Derivation 0)) {τ})]
    refine (exactMeasure.grad_le hF m τ ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))).trans ?_
    have hsum : ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {τ}).toReal ≤ F.drawCount * ε := by
      calc ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {τ}).toReal
          ≤ ∑ k ∈ F.stages, (F.count k : ℝ) * ε :=
            Finset.sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_left (hε k hk τ hτb) (Nat.cast_nonneg _)
        _ = F.drawCount * ε := by rw [← Finset.sum_mul]; simp [DrawFamily.drawCount]
    have := mul_le_mul_of_nonneg_left hQτ (Nat.cast_nonneg (m - 1))
    rw [ha]
    linarith
  refine ⟨(staleness (Pm : Measure _) cls exactMeasure F Q m 2).toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      (staleness_le_ofReal_of_grad_le _ cls _ F Q m 2 hgrad), ?_⟩
  rw [← hs1]
  change q * E2 = 9 * (1 - q) * E1
  rw [h1q, hq]
  field_simp

end SelfLoopTailWitness

end PricedGrammars
