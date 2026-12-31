/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.ChainPathLaw
public import PricedGrammars.Classical.NonnegKernel.MartinKernel
public import PricedGrammars.Classical.NonnegKernel.Transpose

/-!
# Last exit and time reversal

For the chain of a substochastic kernel `K` on a countable type (`NonnegKernel.pathLaw`, `none` the
cemetery) and a set `B` of states, a path makes its *last exit* from `B` at time `n` when it is in
`B` at time `n` and never afterwards (it may die). This module computes the law of the last exit
through the Green kernel and the probability of no return to `B`, factorises it through the Martin
kernel, and reads the path backwards from its last exit: the reversed segment is the chain of the
*reversed kernel* `(y, w) ↦ (π G)(w) K(w, y) / (π G)(y)` (the transpose of `K` transformed by the
Green measure of the initial masses `π`), started from the last-exit law and killed at the rate
`π / (π G)`. Excessive measures of `K` become excessive functions of the reversed kernel; in
particular every row of the Martin kernel is.

## Main definitions

* `NonnegKernel.reversedKernel K π` — the transpose of `K` transformed by `refGreen K π`.
* `NonnegKernel.IsLastExit B ω n` — the path `ω` is in `B` at time `n` and never after.
* `NonnegKernel.noReturnProb K hK B b` — the probability `e_B(b)` from `b` of never being in `B`
  after time zero (death counts as no return).
* `NonnegKernel.lastExitLaw K hK π B` — the measure with mass `(π G)(b) · e_B(b)` at `b ∈ B`.

## Main results

* `NonnegKernel.isSubstochastic_reversedKernel` — the reversed kernel is substochastic at every
  reference measure `π`; `NonnegKernel.one_sub_tsum_reversedKernel` — its killing rate at `y` is
  `π y / (π G)(y)` where `(π G)(y)` is positive and finite.
* `NonnegKernel.green_reversedKernel_apply` — under a Martin reference its Green kernel is
  `(π G)(w) G(w, y) / (π G)(y)`.
* `NonnegKernel.IsExcessive.div_refGreen_reversedKernel` — `m / (π G)` is excessive for the
  reversed kernel for every `m` excessive for the transpose, at every `π`;
  `NonnegKernel.isExcessive_reversedKernel_martinKernel` — so is every row `K_π(z, ·)` of the
  Martin kernel, harmonic away from `z` under a Martin reference
  (`NonnegKernel.reversedKernel_smul_martinKernel_apply_of_ne`).
* `NonnegKernel.pathLaw_exists_isLastExit_eval` — from any initial measure `μ` with masses `π`,
  the last exit from `B` is at `b ∈ B` with mass `(π G)(b) · e_B(b)`;
  `NonnegKernel.pathLaw_dirac_exists_isLastExit_eval` — from `some x`, `G(x, b) · e_B(b)`;
  `NonnegKernel.pathLaw_dirac_exists_isLastExit_eval_eq_mul` — under a Martin reference this is
  `K_π(x, b)` times the mass from `μ`.
* `NonnegKernel.ae_exists_isLastExit` — a finite set `B` on which the Green measure is finite is
  left for good: almost every path that visits it has a last exit (unique by
  `NonnegKernel.IsLastExit.eq`).
* `NonnegKernel.pathLaw_isLastExit_reverse` — time reversal on finite paths: the paths from `μ`
  with last exit at time `n` reading `p 0, …, p n` backwards have the mass of the reversed chain
  from the last-exit law following `p 0, …, p n` and dying at time `n + 1` (Green measure of the
  masses of `μ` finite at every state); `NonnegKernel.setLIntegral_isLastExit_reverse` — the same
  integrated against any functional of the first `n + 1` states.
* `NonnegKernel.lastExitLaw_univ_le`, `NonnegKernel.lintegral_lastExitLaw_elim_div_refGreen_le` —
  the last-exit law has mass at most that of `μ`, and integrates `m / (π G)` to at most the mass
  of `m` on `B`.

## Modeling decisions

* The last exit is the pair (time, state): `IsLastExit B ω n` with the state `ω n`. Death after the
  last visit is allowed, so the probability of no return counts the paths that die before returning.
  On a finite set with finite Green measure almost every visiting path has exactly one last exit,
  and the segment before it is a path from the initial state that ends in `B`; read backwards it
  starts in `B` and ends, by dying, at the initial state.
* The reference masses are the masses `μ {some i}` of the initial measure, so one statement covers
  a start at a state (`dirac (some x)`, Green measure `G(x, ·)`) and a reference measure of
  possibly infinite total mass; `NonnegKernel.sum_smul_dirac_some_apply` builds an initial measure
  with prescribed masses.
* The reversed kernel is the Doob transform of the transpose
  (`NonnegKernel.doobTransform`), with `[0, ∞]` division; substochasticity and the excessiveness
  statements hold with no hypothesis on `π`.

## Scope

* Every probabilistic statement assumes `[Countable ι]`, through the Markov property of the path
  law it uses; the kernel identities do not.
* Time reversal assumes the Green measure of the initial masses finite at every state; the
  factorisation through the Martin kernel assumes a Martin reference.
* No strong Markov property is used or stated: the last exit is split over fixed times.
* Crossing counts and convergence along the path are not treated here.

## References

G. A. Hunt, *Markoff chains and Martin boundaries*, Illinois J. Math. 4 (1960) 313–340;
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

Markov chain, last exit, no return, time reversal, reversed kernel, Martin kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory ProbabilityTheory Finset

namespace NonnegKernel

variable {ι : Type*}

/-! ### The reversed kernel -/

/-- The Green measure of `π` is `π` plus the mass it sends one step further:
`π G = π + (π G) K`. -/
theorem refGreen_eq_add_tsum (K : NonnegKernel ι) (π : ι → ℝ≥0∞) (y : ι) :
    refGreen K π y = π y + ∑' w, refGreen K π w * K w y := by
  have h : ∀ o, green K o y = (1 : NonnegKernel ι) o y + ∑' w, green K o w * K w y := fun o => by
    conv_lhs => rw [green_eq_one_add_green_mul]
    rfl
  simp only [refGreen_apply, h, mul_add, ENNReal.tsum_add, tsum_mul_one]
  congr 1
  exact (ENNReal.tsum_tsum_mul_assoc π (green K) (fun w => K w y)).symm

/-- The Green measure of `π` is excessive for the transposed kernel. -/
theorem isExcessive_transpose_refGreen (K : NonnegKernel ι) (π : ι → ℝ≥0∞) :
    IsExcessive (transpose K) (refGreen K π) := fun y => by
  rw [smul_apply, refGreen_eq_add_tsum K π y]
  simp only [transpose_apply, mul_comm (K _ _)]
  exact le_add_self

/-- A row of the Green kernel is excessive for the transposed kernel. -/
theorem isExcessive_transpose_green_row (K : NonnegKernel ι) (z : ι) :
    IsExcessive (transpose K) (green K z) := fun y => by
  rw [smul_apply]
  conv_rhs => rw [green_eq_one_add_green_mul]
  simp only [transpose_apply, mul_comm (K _ _)]
  exact le_add_self

variable {K : NonnegKernel ι}

variable (K) in
/-- The **reversed kernel** of `K` at the reference measure `π`: the transpose of `K` transformed by
the Green measure of `π`, `(y, w) ↦ (π G)(w) K(w, y) / (π G)(y)`. It is the transition kernel of the
chain started from `π` read backwards in time (`pathLaw_isLastExit_reverse`, for a substochastic `K`
and `π G` finite). Its row at `y` is zero where `(π G)(y)` is `0` or `∞`. -/
def reversedKernel (π : ι → ℝ≥0∞) : NonnegKernel ι :=
  (transpose K).doobTransform (refGreen K π)

theorem reversedKernel_apply (π : ι → ℝ≥0∞) (y w : ι) :
    reversedKernel K π y w = K w y * refGreen K π w / refGreen K π y := rfl

/-- The reversed kernel is substochastic at every reference measure. -/
theorem isSubstochastic_reversedKernel (K : NonnegKernel ι) (π : ι → ℝ≥0∞) :
    IsSubstochastic (reversedKernel K π) :=
  (isExcessive_transpose_refGreen K π).isSubstochastic_doobTransform

/-- The row sum of the reversed kernel at a state where the Green measure of `π` is positive and
finite is one minus the killing rate `π y / (π G)(y)`. -/
theorem tsum_reversedKernel (π : ι → ℝ≥0∞) {y : ι} (h0 : refGreen K π y ≠ 0)
    (htop : refGreen K π y ≠ ⊤) :
    ∑' w, reversedKernel K π y w = 1 - π y / refGreen K π y := by
  have hle : π y ≤ refGreen K π y := le_refGreen K π y
  have hπtop : π y ≠ ⊤ := ne_top_of_le_ne_top htop hle
  rw [reversedKernel, tsum_doobTransform]
  have hs : (transpose K • refGreen K π) y = refGreen K π y - π y := by
    rw [smul_apply, refGreen_eq_add_tsum K π y, ENNReal.add_sub_cancel_left hπtop]
    simp only [transpose_apply, mul_comm (K _ _)]
  rw [hs, ENNReal.sub_div (fun _ _ => h0), ENNReal.div_self h0 htop]

/-- The killing rate of the reversed kernel: one step from `y` dies with probability
`π y / (π G)(y)`. -/
theorem one_sub_tsum_reversedKernel (π : ι → ℝ≥0∞) {y : ι} (h0 : refGreen K π y ≠ 0)
    (htop : refGreen K π y ≠ ⊤) :
    1 - ∑' w, reversedKernel K π y w = π y / refGreen K π y := by
  rw [tsum_reversedKernel π h0 htop, ENNReal.sub_sub_cancel ENNReal.one_ne_top
    (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_refGreen K π y))]

/-- **Excessive measures become excessive functions of the reversed kernel**: if `m` is excessive
for the transposed kernel, `m / (π G)` is excessive for the reversed kernel, at every reference
measure `π`. -/
theorem IsExcessive.div_refGreen_reversedKernel {m : ι → ℝ≥0∞} (hm : IsExcessive (transpose K) m)
    (π : ι → ℝ≥0∞) : IsExcessive (reversedKernel K π) (fun y => m y / refGreen K π y) := by
  intro y
  rw [smul_apply]
  calc ∑' w, reversedKernel K π y w * (m w / refGreen K π w)
      ≤ ∑' w, K w y * m w / refGreen K π y := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        rw [reversedKernel_apply]
        by_cases h0 : refGreen K π w = 0
        · simp [h0]
        by_cases htop : refGreen K π w = ⊤
        · simp [htop]
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        calc K w y * refGreen K π w * (refGreen K π y)⁻¹ * (m w * (refGreen K π w)⁻¹)
            = K w y * m w * (refGreen K π y)⁻¹ * (refGreen K π w * (refGreen K π w)⁻¹) := by
              ring
          _ ≤ K w y * m w * (refGreen K π y)⁻¹ := by
              rw [ENNReal.mul_inv_cancel h0 htop, mul_one]
    _ = (∑' w, K w y * m w) / refGreen K π y := by
        simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    _ ≤ m y / refGreen K π y := by
        refine ENNReal.div_le_div_right ?_ _
        have := hm y
        simpa [smul_apply, transpose_apply] using this

/-- The Green kernel of the transpose is the transpose of the Green kernel. -/
theorem green_transpose_apply (K : NonnegKernel ι) (i j : ι) :
    green (transpose K) i j = green K j i := by
  simp only [green_apply, pow_transpose_apply]

/-- **The Green kernel of the reversed kernel**: under a Martin reference `π`,
`Ĝ(y, w) = (π G)(w) G(w, y) / (π G)(y)`. -/
theorem green_reversedKernel_apply {π : ι → ℝ≥0∞} (hπ : IsMartinReference K π) (y w : ι) :
    green (reversedKernel K π) y w = green K w y * refGreen K π w / refGreen K π y := by
  rw [reversedKernel, green_doobTransform (fun i => hπ.refGreen_ne_zero i)
    (fun i => hπ.refGreen_ne_top i), doobTransform_apply, green_transpose_apply]

/-- **A row of the Martin kernel is excessive for the reversed kernel**: `y ↦ K_π(z, y)`, at every
reference measure `π`. -/
theorem isExcessive_reversedKernel_martinKernel (π : ι → ℝ≥0∞) (z : ι) :
    IsExcessive (reversedKernel K π) (fun y => martinKernel K π z y) :=
  (isExcessive_transpose_green_row K z).div_refGreen_reversedKernel π

/-- Under a Martin reference `π` a row of the Martin kernel is harmonic for the reversed kernel away
from its own state: `(K̂ • K_π(z, ·))(y) = K_π(z, y)` for `y ≠ z`. -/
theorem reversedKernel_smul_martinKernel_apply_of_ne {π : ι → ℝ≥0∞} (hπ : IsMartinReference K π)
    {z y : ι} (hzy : z ≠ y) :
    (reversedKernel K π • fun y => martinKernel K π z y) y = martinKernel K π z y := by
  rw [smul_apply]
  have hw : ∀ w, reversedKernel K π y w * martinKernel K π z w =
      green K z w * K w y / refGreen K π y := fun w => by
    rw [reversedKernel_apply, martinKernel_apply, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc K w y * refGreen K π w * (refGreen K π y)⁻¹ * (green K z w * (refGreen K π w)⁻¹)
        = green K z w * K w y * (refGreen K π y)⁻¹ *
            (refGreen K π w * (refGreen K π w)⁻¹) := by ring
      _ = green K z w * K w y * (refGreen K π y)⁻¹ := by
          rw [ENNReal.mul_inv_cancel (hπ.refGreen_ne_zero w) (hπ.refGreen_ne_top w), mul_one]
  simp_rw [hw, div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [martinKernel_apply, div_eq_mul_inv]
  congr 1
  conv_rhs => rw [green_eq_one_add_green_mul]
  change _ = (1 : NonnegKernel ι) z y + ∑' w, green K z w * K w y
  rw [one_apply_of_ne hzy, zero_add]

/-! ### Sets of paths -/

/-- A set of paths described by one condition per time is measurable. -/
theorem measurableSet_setOf_forall_eval (Q : ℕ → Option ι → Prop) :
    MeasurableSet {ω : ℕ → Option ι | ∀ k, Q k (ω k)} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k =>
    measurable_pi_apply k (MeasurableSet.of_discrete (s := {o : Option ι | Q k o}))

/-- Integrating a function of the state (zero at the cemetery) against a measure on `Option ι`
is summing it against the masses of the states. -/
theorem lintegral_elim_eq_tsum [Countable ι] (μ : Measure (Option ι)) (v : ι → ℝ≥0∞) :
    ∫⁻ o, o.elim 0 v ∂μ = ∑' i, μ {some i} * v i := by
  classical
  have h : ∀ o : Option ι, o.elim 0 v = ∑' i, v i * ({some i} : Set (Option ι)).indicator 1 o :=
    fun o => by
      cases o with
      | none => simp
      | some j =>
        rw [tsum_eq_single j (fun b hb => by simp [Set.indicator, Ne.symm hb])]
        simp
  simp_rw [h]
  rw [lintegral_tsum fun i => (Measurable.of_discrete).aemeasurable]
  refine tsum_congr fun i => ?_
  rw [lintegral_const_mul _ (Measurable.of_discrete), lintegral_indicator_one (.of_discrete),
    mul_comm]

/-- The Green measure of the masses of `dirac (some x)` is the row of the Green kernel at `x`. -/
theorem refGreen_dirac_some (K : NonnegKernel ι) (x : ι) :
    refGreen K (fun i => Measure.dirac (some x) {some i}) = green K x := by
  classical
  funext y
  rw [refGreen_apply, tsum_eq_single x (fun i hi => by
    simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete), Set.indicator, Ne.symm hi])]
  simp

/-- The masses of `∑ i, π i • dirac (some i)` are `π`. -/
theorem sum_smul_dirac_some_apply (π : ι → ℝ≥0∞) (j : ι) :
    Measure.sum (fun i => π i • Measure.dirac (some i)) {some j} = π j := by
  classical
  rw [Measure.sum_apply _ (.of_discrete), tsum_eq_single j (fun i hi => by
    simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete), Set.indicator, hi])]
  simp

variable (hK : IsSubstochastic K)

/-- From the initial measure `μ`, the chain is at `some y` at time `n` with mass
`∑' i, μ {some i} * K ^ n (i, y)`. Here `K` is substochastic. -/
theorem pathLaw_eval_eq_some [Countable ι] (μ : Measure (Option ι)) (n : ℕ) (y : ι) :
    pathLaw K hK μ {ω | ω n = some y} = ∑' i, μ {some i} * (K ^ n) i y := by
  classical
  have h := lintegral_pathLaw_eval_elim hK μ n (fun j => (1 : NonnegKernel ι) j y)
  rw [lintegral_elim_eq_tsum] at h
  simp only [smul_apply, tsum_mul_one] at h
  have hm : MeasurableSet {ω : ℕ → Option ι | ω n = some y} :=
    measurable_pi_apply n (measurableSet_singleton _)
  rw [← h, ← lintegral_indicator_one hm]
  refine lintegral_congr fun ω => ?_
  cases hω : ω n with
  | none => simp [Set.indicator, hω]
  | some j =>
    by_cases hj : j = y
    · simp [Set.indicator, hω, hj, one_apply_self]
    · simp [Set.indicator, hω, hj, one_apply_of_ne hj]

/-- Summed over time, the mass at `some y` is the Green measure of the masses of `μ`. Here `K` is
substochastic. -/
theorem tsum_pathLaw_eval_eq_some [Countable ι] (μ : Measure (Option ι)) (y : ι) :
    ∑' n, pathLaw K hK μ {ω | ω n = some y} = refGreen K (fun i => μ {some i}) y := by
  simp_rw [pathLaw_eval_eq_some, refGreen_apply, green_apply, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

/-! ### The last exit from a set -/

/-- The path `ω` makes its **last exit** from the set `B` at time `n`: it is in `B` at time `n` and
at no later time (it may die later). -/
def IsLastExit (B : Set ι) (ω : ℕ → Option ι) (n : ℕ) : Prop :=
  (∃ b ∈ B, ω n = some b) ∧ ∀ k, n < k → ∀ c ∈ B, ω k ≠ some c

/-- A path makes its last exit from `B` at most once. -/
theorem IsLastExit.eq {B : Set ι} {ω : ℕ → Option ι} {n m : ℕ} (hn : IsLastExit B ω n)
    (hm : IsLastExit B ω m) : n = m := by
  obtain ⟨⟨b, hb, hωb⟩, hn'⟩ := hn
  obtain ⟨⟨c, hc, hωc⟩, hm'⟩ := hm
  rcases lt_trichotomy n m with h | h | h
  · exact absurd hωc (hn' m h c hc)
  · exact h
  · exact absurd hωb (hm' n h b hb)

theorem measurableSet_isLastExit (B : Set ι) (n : ℕ) :
    MeasurableSet {ω : ℕ → Option ι | IsLastExit B ω n} := by
  have : {ω : ℕ → Option ι | IsLastExit B ω n} = {ω | ∀ k, (k = n → ∃ b ∈ B, ω k = some b) ∧
      (n < k → ∀ c ∈ B, ω k ≠ some c)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, IsLastExit]
    constructor
    · rintro ⟨h1, h2⟩ k
      exact ⟨fun hk => hk ▸ h1, h2 k⟩
    · intro h
      exact ⟨(h n).1 rfl, fun k hk => (h k).2 hk⟩
  rw [this]
  exact measurableSet_setOf_forall_eval
    (fun k o => (k = n → ∃ b ∈ B, o = some b) ∧ (n < k → ∀ c ∈ B, o ≠ some c))

theorem measurableSet_setOf_forall_pos_ne (B : Set ι) :
    MeasurableSet {η : ℕ → Option ι | ∀ k, 0 < k → ∀ c ∈ B, η k ≠ some c} :=
  measurableSet_setOf_forall_eval (fun k o => 0 < k → ∀ c ∈ B, o ≠ some c)

variable (K) in
/-- The **probability of no return** to the set `B` from the state `b` (classically, the escape
probability of `B`): the probability that the chain started at `b` is never in `B` after time zero
(dying counts as no return). Here `K` is substochastic. -/
def noReturnProb (B : Set ι) (b : ι) : ℝ≥0∞ :=
  pathLaw K hK (Measure.dirac (some b)) {η | ∀ k, 0 < k → ∀ c ∈ B, η k ≠ some c}

theorem setOf_isLastExit_eval_eq {B : Set ι} {b : ι} (hb : b ∈ B) (n : ℕ) :
    {ω : ℕ → Option ι | IsLastExit B ω n ∧ ω n = some b} =
      {ω | ω n = some b} ∩ (fun ω k => ω (n + k)) ⁻¹'
        {η | ∀ k, 0 < k → ∀ c ∈ B, η k ≠ some c} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, IsLastExit]
  constructor
  · rintro ⟨⟨-, h⟩, hω⟩
    exact ⟨hω, fun k hk c hc => h (n + k) (by omega) c hc⟩
  · rintro ⟨hω, h⟩
    refine ⟨⟨⟨b, hb, hω⟩, fun k hk c hc => ?_⟩, hω⟩
    have := h (k - n) (by omega) c hc
    rwa [Nat.add_sub_cancel' hk.le] at this

/-- **The last exit at a fixed time**: the paths making their last exit from `B` at time `n` at
`b ∈ B` have the mass of being at `b` at time `n` times the probability of no return to `B` from
`b`. -/
theorem pathLaw_isLastExit_eval [Countable ι] (μ : Measure (Option ι)) {B : Set ι} {b : ι}
    (hb : b ∈ B) (n : ℕ) :
    pathLaw K hK μ {ω | IsLastExit B ω n ∧ ω n = some b} =
      pathLaw K hK μ {ω | ω n = some b} * noReturnProb K hK B b := by
  rw [setOf_isLastExit_eval_eq hb n,
    pathLaw_eval_eq_inter_shift hK μ n (some b) (measurableSet_setOf_forall_pos_ne B)]
  rfl

/-- **The law of the last exit**: the paths whose last exit from `B` is at `b ∈ B` have mass
`(π G)(b) · e_B(b)`, the Green measure at `b` of the masses `π` of the initial measure times the
probability of no return to `B` from `b`. Any initial measure, any set `B`. Here `K` is
substochastic. -/
theorem pathLaw_exists_isLastExit_eval [Countable ι] (μ : Measure (Option ι)) {B : Set ι}
    {b : ι} (hb : b ∈ B) :
    pathLaw K hK μ {ω | ∃ n, IsLastExit B ω n ∧ ω n = some b} =
      refGreen K (fun i => μ {some i}) b * noReturnProb K hK B b := by
  have hset : {ω : ℕ → Option ι | ∃ n, IsLastExit B ω n ∧ ω n = some b} =
      ⋃ n, {ω | IsLastExit B ω n ∧ ω n = some b} := by
    ext ω; simp
  have hdisj : Pairwise (Function.onFun Disjoint
      fun n => {ω : ℕ → Option ι | IsLastExit B ω n ∧ ω n = some b}) := fun n m hnm =>
    Set.disjoint_left.2 fun ω h h' => hnm (h.1.eq h'.1)
  rw [hset, measure_iUnion hdisj fun n => (measurableSet_isLastExit B n).inter
    (measurable_pi_apply n (measurableSet_singleton _))]
  simp_rw [pathLaw_isLastExit_eval hK μ hb]
  rw [ENNReal.tsum_mul_right, tsum_pathLaw_eval_eq_some]

/-- The last-exit law from a state: from `some x`, the last exit from `B` is at `b ∈ B` with
probability `G(x, b) · e_B(b)`. Here `K` is substochastic. -/
theorem pathLaw_dirac_exists_isLastExit_eval [Countable ι] (x : ι) {B : Set ι} {b : ι}
    (hb : b ∈ B) :
    pathLaw K hK (Measure.dirac (some x)) {ω | ∃ n, IsLastExit B ω n ∧ ω n = some b} =
      green K x b * noReturnProb K hK B b := by
  rw [pathLaw_exists_isLastExit_eval hK _ hb, refGreen_dirac_some]

/-- **The last exit factorises through the Martin kernel**: at an initial measure `μ` whose masses
form a Martin reference `π`, the last exit from `B` at `b` from `some x` has probability `K_π(x, b)`
times its mass under the path law from `μ`. Here `K` is substochastic. -/
theorem pathLaw_dirac_exists_isLastExit_eval_eq_mul [Countable ι] (μ : Measure (Option ι))
    (hπ : IsMartinReference K (fun i => μ {some i})) (x : ι) {B : Set ι} {b : ι} (hb : b ∈ B) :
    pathLaw K hK (Measure.dirac (some x)) {ω | ∃ n, IsLastExit B ω n ∧ ω n = some b} =
      martinKernel K (fun i => μ {some i}) x b *
        pathLaw K hK μ {ω | ∃ n, IsLastExit B ω n ∧ ω n = some b} := by
  rw [pathLaw_dirac_exists_isLastExit_eval hK x hb, pathLaw_exists_isLastExit_eval hK μ hb,
    martinKernel_apply, ← mul_assoc, ENNReal.div_mul_cancel (hπ.refGreen_ne_zero b)
      (hπ.refGreen_ne_top b)]

/-- A set of paths described by a condition on the state at one time is measurable. -/
theorem measurableSet_setOf_eval (n : ℕ) (Q : Option ι → Prop) :
    MeasurableSet {ω : ℕ → Option ι | Q (ω n)} := by
  have : {ω : ℕ → Option ι | Q (ω n)} = {ω | ∀ k, k = n → Q (ω k)} := by
    ext ω; simp
  rw [this]
  exact measurableSet_setOf_forall_eval (fun k o => k = n → Q o)

/-- **A finite set is left for good**: if the Green measure of the masses of `μ` is finite on a
finite set `B`, almost every path that visits `B` makes a last exit from it. Here `K` is
substochastic. -/
theorem ae_exists_isLastExit [Countable ι] (μ : Measure (Option ι)) {B : Set ι} (hB : B.Finite)
    (hfin : ∀ b ∈ B, refGreen K (fun i => μ {some i}) b ≠ ⊤) :
    ∀ᵐ ω ∂pathLaw K hK μ, (∃ n, ∃ b ∈ B, ω n = some b) → ∃ n, IsLastExit B ω n := by
  set A : ℕ → Set (ℕ → Option ι) := fun n => {ω | ∃ b ∈ B, ω n = some b} with hA
  have hmeas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_setOf_eval n (fun o => ∃ b ∈ B, o = some b)
  have hcount : ∫⁻ ω, ∑' n, (A n).indicator 1 ω ∂pathLaw K hK μ ≠ ⊤ := by
    rw [lintegral_tsum fun n => (measurable_one.indicator (hmeas n)).aemeasurable]
    simp_rw [lintegral_indicator_one (hmeas _)]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n =>
      (measure_mono (s := A n) (t := ⋃ b ∈ hB.toFinset, {ω : ℕ → Option ι | ω n = some b})
        (fun ω (h : ω ∈ A n) => by
          obtain ⟨b, hb, hω⟩ := h
          exact Set.mem_biUnion (hB.mem_toFinset.2 hb) hω)).trans
      (measure_biUnion_finset_le _ _))
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact (ENNReal.sum_lt_top.2 fun b hb => by
      rw [tsum_pathLaw_eval_eq_some]
      exact (hfin b (hB.mem_toFinset.1 hb)).lt_top).ne
  filter_upwards [ae_lt_top' (Measurable.tsum fun n =>
    measurable_one.indicator (hmeas n)).aemeasurable hcount] with ω hω hvis
  have hfinS : {n | (1 : ℝ≥0∞) ≤ (A n).indicator 1 ω}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top hω.ne one_ne_zero
  have hS : {n | (1 : ℝ≥0∞) ≤ (A n).indicator 1 ω} = {n | ∃ b ∈ B, ω n = some b} := by
    ext n
    by_cases h : ω ∈ A n
    · simp only [Set.indicator_of_mem h, Pi.one_apply, le_refl, Set.mem_ofPred_eq, true_iff]
      exact h
    · simp only [Set.indicator_of_notMem h, Set.mem_ofPred_eq]
      exact iff_of_false (by simp) h
  rw [hS] at hfinS
  obtain ⟨n, hn⟩ := hvis
  have hm := Nat.sSup_mem ⟨n, hn⟩ hfinS.bddAbove
  refine ⟨_, hm, fun k hk c hc hωk => ?_⟩
  have := le_csSup hfinS.bddAbove (show k ∈ {n | ∃ b ∈ B, ω n = some b} from ⟨c, hc, hωk⟩)
  omega

/-! ### Time reversal from the last exit -/

/-- **Telescoping along a path**: where the Green measure of `π` is positive and finite along the
path, the reversed kernel's product along `p 0, …, p n`, weighted by `(π G)(p 0)`, is the product of
`K` along the path read backwards, weighted by `(π G)(p n)`. -/
theorem refGreen_mul_prod_reversedKernel (π : ι → ℝ≥0∞) (p : ℕ → ι) (n : ℕ)
    (h : ∀ k < n, refGreen K π (p k) ≠ 0 ∧ refGreen K π (p k) ≠ ⊤) :
    refGreen K π (p 0) * ∏ k ∈ range n, reversedKernel K π (p k) (p (k + 1)) =
      (∏ k ∈ range n, K (p (k + 1)) (p k)) * refGreen K π (p n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, ← mul_assoc, ih fun k hk => h k (by omega),
      reversedKernel_apply, mul_assoc, mul_assoc]
    congr 1
    obtain ⟨h0, htop⟩ := h n (by omega)
    rw [mul_div_assoc, ← mul_assoc, mul_comm (refGreen K π (p n)), mul_assoc,
      ENNReal.mul_div_cancel h0 htop]

variable (K) in
/-- **The last-exit law** of `B` from the reference masses `π`: the measure on `Option ι` with mass
`(π G)(b) · e_B(b)` at each `b ∈ B` and no other mass. It is the law of the position of the last
exit from `B` of the chain started from `π`, and the initial measure of the chain read backwards
from that exit (`lastExitLaw_apply_some_eq`; `pathLaw_isLastExit_reverse`, for `π G` finite). Here
`K` is substochastic. -/
def lastExitLaw (π : ι → ℝ≥0∞) (B : Set ι) : Measure (Option ι) :=
  Measure.sum fun b => B.indicator (fun b => refGreen K π b * noReturnProb K hK B b) b •
    Measure.dirac (some b)

theorem lastExitLaw_apply_some (π : ι → ℝ≥0∞) (B : Set ι) (b : ι) :
    lastExitLaw K hK π B {some b} =
      B.indicator (fun b => refGreen K π b * noReturnProb K hK B b) b :=
  sum_smul_dirac_some_apply _ b

/-- The last-exit law is the law of the position of the last exit: its mass at `b ∈ B` is the mass
of the paths from `μ` whose last exit from `B` is at `b`. Here `K` is substochastic. -/
theorem lastExitLaw_apply_some_eq [Countable ι] (μ : Measure (Option ι)) {B : Set ι} {b : ι}
    (hb : b ∈ B) :
    lastExitLaw K hK (fun i => μ {some i}) B {some b} =
      pathLaw K hK μ {ω | ∃ n, IsLastExit B ω n ∧ ω n = some b} := by
  rw [lastExitLaw_apply_some, Set.indicator_of_mem hb, pathLaw_exists_isLastExit_eval hK μ hb]

theorem noReturnProb_le_one (B : Set ι) (b : ι) : noReturnProb K hK B b ≤ 1 := prob_le_one

/-- The total mass of the last-exit law from the masses of `μ` is at most the total mass of `μ`: it
is the mass of the paths that make a last exit from `B`. Here `K` is substochastic. -/
theorem lastExitLaw_univ_le [Countable ι] (μ : Measure (Option ι)) (B : Set ι) :
    lastExitLaw K hK (fun i => μ {some i}) B Set.univ ≤ μ Set.univ := by
  set E : ι → Set (ℕ → Option ι) := fun b => {ω | ∃ n, IsLastExit B ω n ∧ ω n = some b}
  have hEm : ∀ b, MeasurableSet (E b) := fun b => by
    have : E b = ⋃ n, {ω | IsLastExit B ω n} ∩ {ω | ω n = some b} := by ext ω; simp [E]
    rw [this]
    exact MeasurableSet.iUnion fun n => (measurableSet_isLastExit B n).inter
      (measurable_pi_apply n (measurableSet_singleton _))
  have hEd : Pairwise (Function.onFun Disjoint E) := fun b c hbc =>
    Set.disjoint_left.2 fun ω ⟨n, hn, hωn⟩ ⟨m, hm, hωm⟩ => by
      rw [hn.eq hm, hωm, Option.some.injEq] at hωn
      exact hbc hωn.symm
  have hterm : ∀ b, B.indicator (fun b => refGreen K (fun i => μ {some i}) b *
      noReturnProb K hK B b) b = pathLaw K hK μ (E b) := fun b => by
    by_cases hb : b ∈ B
    · rw [Set.indicator_of_mem hb, pathLaw_exists_isLastExit_eval hK μ hb]
    · rw [Set.indicator_of_notMem hb]
      have : E b = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        obtain ⟨n, ⟨⟨c, hc, hωc⟩, -⟩, hωn⟩ := hω
        rw [hωn, Option.some.injEq] at hωc
        exact hb (hωc ▸ hc)
      rw [this, measure_empty]
  rw [lastExitLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, hterm]
  rw [← measure_iUnion hEd hEm, ← pathLaw_univ hK μ]
  exact measure_mono (Set.subset_univ _)

/-- From a finite initial measure the last-exit law is finite. -/
instance isFiniteMeasure_lastExitLaw [Countable ι] (μ : Measure (Option ι)) [IsFiniteMeasure μ]
    (B : Set ι) : IsFiniteMeasure (lastExitLaw K hK (fun i => μ {some i}) B) :=
  ⟨(lastExitLaw_univ_le hK μ B).trans_lt (measure_lt_top μ _)⟩

/-- Integrating `m / (π G)` (zero at the cemetery) against the last-exit law costs at most the mass
of `m` on `B`. Here `K` is substochastic. -/
theorem lintegral_lastExitLaw_elim_div_refGreen_le [Countable ι] (π : ι → ℝ≥0∞) (B : Set ι)
    (m : ι → ℝ≥0∞) :
    ∫⁻ o, o.elim 0 (fun y => m y / refGreen K π y) ∂lastExitLaw K hK π B ≤
      ∑' b, B.indicator m b := by
  rw [lintegral_elim_eq_tsum]
  refine ENNReal.tsum_le_tsum fun b => ?_
  rw [lastExitLaw_apply_some]
  by_cases hb : b ∈ B
  · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb, mul_comm (refGreen K π b), mul_assoc]
    calc noReturnProb K hK B b * (refGreen K π b * (m b / refGreen K π b))
        ≤ 1 * m b := mul_le_mul' (noReturnProb_le_one hK B b) ENNReal.mul_div_le
      _ = m b := one_mul _
  · simp [Set.indicator_of_notMem hb]

/-- **Time reversal from the last exit**: for an initial measure `μ` with masses `π` whose Green
measure is finite at every state, the paths from `μ` that make their last exit from `B` at time `n`
and read, backwards from that exit, the states `p 0, p 1, …, p n` (so the chain is at `p 0` at time
`n` and at `p n` at time `0`) have the mass of the paths of the chain of the reversed kernel started
from the last-exit law that follow `p 0, …, p n` and then die. Here `K` is substochastic. -/
theorem pathLaw_isLastExit_reverse [Countable ι] (μ : Measure (Option ι))
    (hfin : ∀ y, refGreen K (fun i => μ {some i}) y ≠ ⊤) (B : Set ι) (n : ℕ) (p : ℕ → ι) :
    pathLaw K hK μ {ω | IsLastExit B ω n ∧ ∀ k ≤ n, ω k = some (p (n - k))} =
      pathLaw (reversedKernel K fun i => μ {some i})
        (isSubstochastic_reversedKernel K fun i => μ {some i})
        (lastExitLaw K hK (fun i => μ {some i}) B)
        {η | (∀ k ≤ n, η k = some (p k)) ∧ η (n + 1) = none} := by
  set π : ι → ℝ≥0∞ := fun i => μ {some i} with hπdef
  set hR := isSubstochastic_reversedKernel K π
  -- the reversed side as a cylinder of length `n + 1`
  set r : ℕ → Option ι := fun k => if k ≤ n then some (p k) else none with hr
  have hRset : {η : ℕ → Option ι | (∀ k ≤ n, η k = some (p k)) ∧ η (n + 1) = none} =
      {η | ∀ k ≤ n + 1, η k = r k} := by
    ext η
    simp only [Set.mem_ofPred_eq, hr]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · simp [show k ≤ n by omega, h1 k (by omega)]
      · simp [h2]
    · intro h
      exact ⟨fun k hk => by simpa [hk] using h k (by omega), by simpa using h (n + 1) le_rfl⟩
  have hRmass : pathLaw (reversedKernel K π) hR (lastExitLaw K hK π B)
      {η | (∀ k ≤ n, η k = some (p k)) ∧ η (n + 1) = none} =
      B.indicator (fun b => refGreen K π b * noReturnProb K hK B b) (p 0) *
        ((∏ k ∈ range n, reversedKernel K π (p k) (p (k + 1))) *
          (1 - ∑' w, reversedKernel K π (p n) w)) := by
    rw [hRset, pathLaw_setOf_forall_le_eq, prod_range_succ]
    have h0 : r 0 = some (p 0) := by simp [hr]
    rw [h0, lastExitLaw_apply_some]
    congr 2
    · refine prod_congr rfl fun k hk => ?_
      have hk := mem_range.1 hk
      simp [hr, show k ≤ n by omega, show k + 1 ≤ n by omega]
    · simp [hr]
  -- the forward side: a cylinder times the probability of no return
  by_cases hb : p 0 ∈ B
  swap
  · have hempty : {ω : ℕ → Option ι | IsLastExit B ω n ∧ ∀ k ≤ n, ω k = some (p (n - k))} =
        ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨⟨b, hbB, hωb⟩, -⟩ h
      have := h n le_rfl
      rw [Nat.sub_self, hωb, Option.some.injEq] at this
      exact hb (this ▸ hbB)
    rw [hempty, measure_empty, hRmass, Set.indicator_of_notMem hb, zero_mul]
  have hEm := measurableSet_setOf_forall_pos_ne (ι := ι) B
  set q : ℕ → Option ι := fun k => some (p (n - k)) with hq
  have hLset : {ω : ℕ → Option ι | IsLastExit B ω n ∧ ∀ k ≤ n, ω k = some (p (n - k))} =
      {ω | ∀ k ≤ n, ω k = q k} ∩ (fun ω k => ω (n + k)) ⁻¹'
        {η | ∀ k, 0 < k → ∀ c ∈ B, η k ≠ some c} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, IsLastExit, hq]
    constructor
    · rintro ⟨⟨-, h⟩, hω⟩
      exact ⟨hω, fun k hk c hc => h (n + k) (by omega) c hc⟩
    · rintro ⟨hω, h⟩
      refine ⟨⟨⟨p 0, hb, by simpa using hω n le_rfl⟩, fun k hk c hc => ?_⟩, hω⟩
      have := h (k - n) (by omega) c hc
      rwa [Nat.add_sub_cancel' hk.le] at this
  have hcyl : pathLaw K hK μ {ω | ∀ k ≤ n, ω k = q k} =
      π (p n) * ∏ k ∈ range n, K (p (k + 1)) (p k) := by
    have := pathLaw_setOf_forall_le_eq_some hK μ n (fun k => p (n - k))
    simp only [Nat.sub_zero] at this
    rw [hq, this, ← prod_range_reflect (fun k => K (p (k + 1)) (p k)) n]
    congr 1
    refine prod_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    rw [show n - 1 - k + 1 = n - k by omega, show n - (k + 1) = n - 1 - k by omega]
  rw [hLset, pathLaw_inter_shift hK μ n q hEm, hcyl, hRmass, Set.indicator_of_mem hb]
  have hqn : q n = some (p 0) := by simp [hq]
  rw [hqn]
  change (π (p n) * ∏ k ∈ range n, K (p (k + 1)) (p k)) * noReturnProb K hK B (p 0) = _
  by_cases hpos : ∀ k ≤ n, refGreen K π (p k) ≠ 0
  · rw [one_sub_tsum_reversedKernel π (hpos n le_rfl) (hfin _)]
    have htel := refGreen_mul_prod_reversedKernel π p n fun k hk => ⟨hpos k hk.le, hfin _⟩
    calc (π (p n) * ∏ k ∈ range n, K (p (k + 1)) (p k)) * noReturnProb K hK B (p 0)
        = noReturnProb K hK B (p 0) * ((∏ k ∈ range n, K (p (k + 1)) (p k)) *
            (refGreen K π (p n) * (π (p n) / refGreen K π (p n)))) := by
          rw [ENNReal.mul_div_cancel (hpos n le_rfl) (hfin _)]; ring
      _ = noReturnProb K hK B (p 0) * ((refGreen K π (p 0) *
            ∏ k ∈ range n, reversedKernel K π (p k) (p (k + 1))) *
              (π (p n) / refGreen K π (p n))) := by rw [htel]; ring
      _ = _ := by ring
  · push Not at hpos
    obtain ⟨j, hj, hj0⟩ := hpos
    have hfwd : pathLaw K hK μ {ω | ∀ k ≤ n, ω k = q k} = 0 := by
      refine measure_mono_null (t := {ω | ω (n - j) = some (p j)}) (fun ω hω => ?_) ?_
      · have := hω (n - j) (Nat.sub_le n j)
        simpa [hq, show n - (n - j) = j by omega] using this
      · refine le_antisymm ?_ zero_le
        rw [← hj0, ← tsum_pathLaw_eval_eq_some hK μ (p j)]
        exact ENNReal.le_tsum (n - j)
    rw [hcyl] at hfwd
    rw [hfwd, zero_mul]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [hj0, zero_mul, zero_mul]
    · have hz : ∏ k ∈ range n, reversedKernel K π (p k) (p (k + 1)) = 0 := by
        refine prod_eq_zero (i := j - 1) (mem_range.2 (by omega)) ?_
        rw [reversedKernel_apply, show j - 1 + 1 = j by omega, hj0, mul_zero, ENNReal.zero_div]
      rw [hz, zero_mul, mul_zero]

/-- **Time reversal, integrated**: for a functional `Φ` of a path depending only on its first
`n + 1` states, integrating `Φ` of the path read backwards from its last exit from `B` at time `n`
under the path law from `μ` is integrating `Φ` under the chain of the reversed kernel from the
last-exit law over the paths alive up to time `n` and dead at `n + 1`. Here `K` is substochastic and
the Green measure of the masses of `μ` is finite at every state. -/
theorem setLIntegral_isLastExit_reverse [Countable ι] (μ : Measure (Option ι))
    (hfin : ∀ y, refGreen K (fun i => μ {some i}) y ≠ ⊤) (B : Set ι) (n : ℕ)
    {Φ : (ℕ → Option ι) → ℝ≥0∞} (hΦ : ∀ η η', (∀ k ≤ n, η k = η' k) → Φ η = Φ η') :
    ∫⁻ ω in {ω | IsLastExit B ω n}, Φ (fun k => ω (n - k)) ∂pathLaw K hK μ =
      ∫⁻ η in {η | (∀ k ≤ n, η k ≠ none) ∧ η (n + 1) = none}, Φ η
        ∂pathLaw (reversedKernel K fun i => μ {some i})
          (isSubstochastic_reversedKernel K fun i => μ {some i})
          (lastExitLaw K hK (fun i => μ {some i}) B) := by
  set π : ι → ℝ≥0∞ := fun i => μ {some i}
  set e : (Fin (n + 1) → ι) → ℕ → ι := fun p k => p ⟨min k n, by omega⟩ with he
  have he_val : ∀ (p : Fin (n + 1) → ι) (i : Fin (n + 1)), e p i = p i := fun p i => by
    change p ⟨min (i : ℕ) n, _⟩ = p i
    congr 1
    exact Fin.ext (min_eq_left (Nat.lt_succ_iff.1 i.2))
  set F : (Fin (n + 1) → ι) → Set (ℕ → Option ι) :=
    fun p => {ω | IsLastExit B ω n ∧ ∀ k ≤ n, ω k = some (e p (n - k))} with hF
  set R : (Fin (n + 1) → ι) → Set (ℕ → Option ι) :=
    fun p => {η | (∀ k ≤ n, η k = some (e p k)) ∧ η (n + 1) = none} with hRdef
  have hFm : ∀ p, MeasurableSet (F p) := fun p =>
    (measurableSet_isLastExit B n).inter
      (measurableSet_setOf_forall_le_eq n fun k => some (e p (n - k)))
  have hRm : ∀ p, MeasurableSet (R p) := fun p =>
    (measurableSet_setOf_forall_le_eq n (fun k => some (e p k))).inter
      (measurableSet_setOf_eval (n + 1) (fun o => o = none))
  have hFd : Pairwise (Function.onFun Disjoint F) := by
    intro p p' hpp'
    refine Set.disjoint_left.2 fun ω h h' => hpp' (funext fun i => ?_)
    have h1 := h.2 (n - i) (Nat.sub_le n i)
    have h2 := h'.2 (n - i) (Nat.sub_le n i)
    rw [h1, Option.some.injEq, show n - (n - (i : ℕ)) = i by omega] at h2
    rw [← he_val p i, ← he_val p' i, h2]
  have hRd : Pairwise (Function.onFun Disjoint R) := by
    intro p p' hpp'
    refine Set.disjoint_left.2 fun η h h' => hpp' (funext fun i => ?_)
    have h1 := h.1 i (Nat.lt_succ_iff.1 i.2)
    have h2 := h'.1 i (Nat.lt_succ_iff.1 i.2)
    rw [h1, Option.some.injEq] at h2
    rw [← he_val p i, ← he_val p' i, h2]
  have hRU : (⋃ p, R p) = {η : ℕ → Option ι | (∀ k ≤ n, η k ≠ none) ∧ η (n + 1) = none} := by
    ext η
    simp only [Set.mem_iUnion, hRdef, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, h1, h2⟩
      exact ⟨fun k hk => by simp [h1 k hk], h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => (η i).get (Option.isSome_iff_ne_none.2 (h1 i (Nat.lt_succ_iff.1 i.2))),
        fun k hk => ?_, h2⟩
      simp [he, min_eq_left hk]
  have hFU : {ω : ℕ → Option ι | IsLastExit B ω n} =ᵐ[pathLaw K hK μ] ⋃ p, F p := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_pathLaw_eval_succ_eq_none hK μ] with ω hω
    have halive : IsLastExit B ω n → ∀ k ≤ n, ω k ≠ none := by
      rintro ⟨⟨b, -, hωb⟩, -⟩ k hk hk0
      have : ∀ j, ω (k + j) = none := fun j => by
        induction j with
        | zero => exact hk0
        | succ j ih => exact hω _ ih
      have := this (n - k)
      rw [Nat.add_sub_cancel' hk, hωb] at this
      exact Option.some_ne_none _ this
    rw [Set.mem_iUnion]
    simp only [hF, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨fun i => (ω (n - i)).get (Option.isSome_iff_ne_none.2
        (halive h _ (Nat.sub_le n i))), h, fun k hk => ?_⟩
      simp [he, show n - (n - k) = k by omega]
    · rintro ⟨p, h, -⟩
      exact h
  rw [setLIntegral_congr hFU, lintegral_iUnion hFm hFd, ← hRU, lintegral_iUnion hRm hRd]
  refine tsum_congr fun p => ?_
  set c := Φ (fun k => some (e p k))
  rw [setLIntegral_congr_fun (hFm p) (g := fun _ => c) (fun ω hω => hΦ _ _ fun k hk => by
      rw [hω.2 (n - k) (Nat.sub_le n k), show n - (n - k) = k by omega]),
    setLIntegral_congr_fun (hRm p) (g := fun _ => c) (fun η hη => hΦ _ _ fun k hk => hη.1 k hk),
    setLIntegral_const, setLIntegral_const]
  congr 1
  exact pathLaw_isLastExit_reverse hK μ hfin B n (e p)

end NonnegKernel
