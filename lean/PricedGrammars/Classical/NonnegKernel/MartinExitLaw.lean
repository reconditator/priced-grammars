/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MartinConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The exit law of the chain in the Martin compactification

For the chain of a substochastic kernel `K` on a countable nonempty type and a reference measure
`π`, the *exit law* from an initial measure `μ` is the law of the Martin limit
`NonnegKernel.martinLimit K π` under the path law: a measure on the Martin compactification. Under a
Martin reference it gives mass to the Martin boundary exactly through the surviving paths, and the
embedded index exactly through the paths that die, an atom at the last state before death. From a
state `x` the atom at `y` is `G(x, y) · (1 - ∑' j, K y j)` and the boundary mass is the survival
probability `harmonicPart K 1 x`. When `π` is a Martin reference of finite total mass, the exit law
from `x` has density `K_π(x, ·)` with respect to the exit law `ν_π` from the masses `π` (Hunt's
theorem); hence the survival probability is the integral of `K_π(x, ·)` over the boundary against
`ν_π`.

## Main definitions

* `NonnegKernel.martinExitLaw K π hK μ` — the image of the path law under the Martin limit.
* `NonnegKernel.lastExitState B ω` — the state of the last visit of the path to `B`.

## Main results

* `NonnegKernel.martinExitLaw_univ` — the exit law has the mass of `μ`; finite and probability
  instances.
* `NonnegKernel.martinExitLaw_martinBoundary` — under a Martin reference, from every initial
  measure, the boundary mass is the mass of the surviving paths;
  `NonnegKernel.martinExitLaw_dirac_martinBoundary` — from `x` it is `harmonicPart K 1 x`.
* `NonnegKernel.martinExitLaw_singleton_ofIndex` — under a Martin reference, from an initial
  measure with no mass at the cemetery, the atom at the embedded `y` is the mass of the paths dying
  right after `y`; `NonnegKernel.martinExitLaw_dirac_singleton_ofIndex`,
  `NonnegKernel.pathLaw_dirac_dies_after` — from `x` it is `G(x, y) · (1 - ∑' j, K y j)`;
  `NonnegKernel.martinExitLaw_dirac_range_ofIndex` — the index mass from `x`;
  `NonnegKernel.martinExitLaw_sum_singleton_ofIndex`,
  `NonnegKernel.martinExitLaw_sum_martinBoundary` — the atoms and the boundary mass of `ν_π`.
* `NonnegKernel.tsum_green_mul_one_sub_add_harmonicPart` — `1 = ∑' y, G(x, y) · (1 - ∑' j, K y j)
  + harmonicPart K 1 x` (the Riesz decomposition of `1`, read as the two halves of the exit law).
* `NonnegKernel.martinExitLaw_dirac_eq_withDensity` — **the density theorem**: under a Martin
  reference of finite total mass, the exit law from `x` is `ν_π.withDensity K_π(x, ·)`;
  `NonnegKernel.harmonicPart_one_eq_setLIntegral_martinBoundary` and
  `NonnegKernel.tsum_green_mul_one_sub_eq_setLIntegral_range` — its two halves.
* `NonnegKernel.potential_eq_tsum_martinKernelAt_ofIndex`,
  `NonnegKernel.lintegral_martinKernelAt_sum_dirac_ofIndex` — under a Martin reference, the
  potential of `d` is the integral of `K_π(x, ·)` against the atoms `(π G)(y) · d y` at the
  embedded states.
* `NonnegKernel.ae_exists_tendsto_lastExitState`, `NonnegKernel.lintegral_lastExitState_dirac_eq` —
  under a Martin reference, the last exit states from an exhausting sequence of finite sets tend to
  the Martin limit almost surely (from an initial measure with no mass at the cemetery), and
  integrals of functions of the last exit state factor through `K_π(x, ·)`.

## Modeling decisions

* The exit law is the image measure `(pathLaw K hK μ).map (martinLimit K π)`, defined for every
  initial measure; on a path that dies the Martin limit is the embedded last state, so the killed
  part of the exit law sits on the embedded index.
* The reference's exit law `ν_π` is the exit law from the measure
  `Measure.sum fun i => π i • Measure.dirac (some i)`, the masses `π` at the states and nothing at
  the cemetery.
* The density theorem is proved on bounded continuous test functions: last exits from the finite
  sets `{i | encode i < j}`, the last-exit factorisation through `K_π(x, ·)`, dominated convergence
  with the bound of `K_π(x, ·)`, and uniqueness of finite measures on the metrisable
  compactification.

## Scope

* The density theorem and its two halves assume `∑' i, π i < ∞`, and the hypothesis cannot be
  dropped: `NonnegKernel.MartinReferenceWitness.natRay_martinExitLaw_ne_withDensity` is a Martin
  reference of infinite total mass at which the density identity fails.
* The atom formula for a general initial measure assumes no mass at the cemetery (paths started
  at the cemetery have an arbitrary embedded state as Martin limit).
* The exit law is not shown to be carried by a minimal part of the boundary, and no
  representation of harmonic functions is given here.

## References

G. A. Hunt, *Markoff chains and Martin boundaries*, Illinois J. Math. 4 (1960) 313–340;
E. B. Dynkin, *Boundary theory of Markov processes (the discrete case)*, Russian Math. Surveys 24
(1969); W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

Martin boundary, exit law, last exit, Hunt's theorem, killing, survival probability
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace NonnegKernel

variable {ι : Type*}

open MartinCompactification

/-! ### Pathwise facts on the Martin limit -/

theorem lastStateUpTo_eq_none_of_forall {ω : ℕ → Option ι} (h : ∀ n, ω n = none) (n : ℕ) :
    lastStateUpTo ω n = none := by
  induction n with
  | zero => exact h 0
  | succ n ih => rw [lastStateUpTo_succ_of_eq_none (h _), ih]

/-- On a path that reaches the cemetery and stays there, the Martin limit is an embedded state. -/
theorem martinLimit_mem_range_of_eval_eq_none [Nonempty ι] (K : NonnegKernel ι)
    (π : ι → ℝ≥0∞) {ω : ℕ → Option ι} (habs : ∀ n, ω n = none → ω (n + 1) = none)
    (h : ∃ n, ω n = none) : ∃ y, martinLimit K π ω = ofIndex K π y := by
  classical
  have hstay : ∀ n, ω n = none → ∀ k, n ≤ k → ω k = none := fun n hn k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction j with
    | zero => exact hn
    | succ j ih => exact habs _ (ih (by omega))
  rcases hd : Nat.find h with _ | k
  · have h0 : ω 0 = none := hd ▸ Nat.find_spec h
    refine ⟨Classical.arbitrary ι, Tendsto.limUnder_eq ?_⟩
    refine tendsto_const_nhds.congr fun n => ?_
    rw [lastStateUpTo_eq_none_of_forall (fun m => hstay 0 h0 m (Nat.zero_le m)) n,
      Option.getD_none]
  · have hk : ω k ≠ none := Nat.find_min h (by omega)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hk
    exact ⟨y, martinLimit_of_dies hy fun m hm =>
      hstay (k + 1) (hd ▸ Nat.find_spec h) m hm⟩

variable {K : NonnegKernel ι} (hK : IsSubstochastic K)

/-! ### The exit law -/

variable (K) in
/-- The **exit law** of the chain of a substochastic kernel `K` from the initial measure `μ` in the
Martin compactification at the reference `π`: the law of the Martin limit
`NonnegKernel.martinLimit K π` under the path law. -/
def martinExitLaw [Nonempty ι] (π : ι → ℝ≥0∞) (hK : IsSubstochastic K)
    (μ : Measure (Option ι)) : Measure (MartinCompactification K π) :=
  (pathLaw K hK μ).map (martinLimit K π)

theorem martinExitLaw_apply [Countable ι] [Nonempty ι] (π : ι → ℝ≥0∞) (μ : Measure (Option ι))
    {s : Set (MartinCompactification K π)} (hs : MeasurableSet s) :
    martinExitLaw K π hK μ s = pathLaw K hK μ (martinLimit K π ⁻¹' s) :=
  Measure.map_apply (measurable_martinLimit π) hs

theorem lintegral_martinExitLaw [Countable ι] [Nonempty ι] (π : ι → ℝ≥0∞)
    (μ : Measure (Option ι)) {f : MartinCompactification K π → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ, f ξ ∂martinExitLaw K π hK μ = ∫⁻ ω, f (martinLimit K π ω) ∂pathLaw K hK μ :=
  lintegral_map hf (measurable_martinLimit π)

/-- The exit law has the mass of the initial measure. Here `K` is substochastic. -/
theorem martinExitLaw_univ [Countable ι] [Nonempty ι] (π : ι → ℝ≥0∞) (μ : Measure (Option ι)) :
    martinExitLaw K π hK μ Set.univ = μ Set.univ := by
  rw [martinExitLaw_apply hK π μ MeasurableSet.univ, Set.preimage_univ, pathLaw_univ]

/-- The exit law from a finite initial measure is a finite measure. Here `K` is substochastic. -/
instance isFiniteMeasure_martinExitLaw [Countable ι] [Nonempty ι] (π : ι → ℝ≥0∞)
    (μ : Measure (Option ι)) [IsFiniteMeasure μ] : IsFiniteMeasure (martinExitLaw K π hK μ) :=
  ⟨by rw [martinExitLaw_univ]; exact measure_lt_top μ _⟩

/-- The exit law from a probability initial measure is a probability measure. Here `K` is
substochastic. -/
instance isProbabilityMeasure_martinExitLaw [Countable ι] [Nonempty ι] (π : ι → ℝ≥0∞)
    (μ : Measure (Option ι)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (martinExitLaw K π hK μ) :=
  ⟨by rw [martinExitLaw_univ, measure_univ]⟩

/-- **The boundary half of the exit law**: under a Martin reference, from every initial measure the
exit law of the Martin boundary is the mass of the surviving paths. Here `K` is substochastic. -/
theorem martinExitLaw_martinBoundary [Countable ι] [Nonempty ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (μ : Measure (Option ι)) :
    martinExitLaw K π hK μ (martinBoundary K π) =
      pathLaw K hK μ {ω | ∀ n, ω n ≠ none} := by
  rw [martinExitLaw_apply hK π μ isClosed_martinBoundary.measurableSet]
  refine measure_congr ?_
  filter_upwards [ae_tendsto_martinBoundary hK hπ μ, ae_pathLaw_eval_succ_eq_none hK μ]
    with ω hω habs
  change (martinLimit K π ω ∈ martinBoundary K π) = (∀ n, ω n ≠ none)
  refine propext ⟨fun hb => ?_, fun hs => (hω hs).1⟩
  by_contra hs
  push Not at hs
  obtain ⟨y, hy⟩ := martinLimit_mem_range_of_eval_eq_none K π habs hs
  exact ofIndex_notMem_martinBoundary y (hy ▸ hb)

/-- From a state, the exit law of the Martin boundary is the survival probability
`harmonicPart K 1 x`, with `x` the starting state. Here `π` is a Martin reference of `K` and `K` is
substochastic. -/
theorem martinExitLaw_dirac_martinBoundary [Countable ι] [Nonempty ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (x : ι) :
    martinExitLaw K π hK (Measure.dirac (some x)) (martinBoundary K π) = harmonicPart K 1 x := by
  rw [martinExitLaw_martinBoundary hK hπ, pathLaw_dirac_some_survives]

/-! ### The index half: atoms where the chain dies -/

/-- **The atoms of the exit law on the index**: from an initial measure with no mass at the
cemetery, under a Martin reference, the exit law of the embedded state `y` is the mass of the paths
that die right after a visit to `y`. Here `K` is substochastic. -/
theorem martinExitLaw_singleton_ofIndex [Countable ι] [Nonempty ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (μ : Measure (Option ι)) (h0 : μ {none} = 0) (y : ι) :
    martinExitLaw K π hK μ {ofIndex K π y} =
      pathLaw K hK μ {ω | ∃ n, ω n = some y ∧ ω (n + 1) = none} := by
  classical
  rw [martinExitLaw_apply hK π μ (isOpen_singleton_ofIndex y).measurableSet]
  have hstart : ∀ᵐ ω ∂pathLaw K hK μ, ω 0 ≠ none := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    have : pathLaw K hK μ ((fun ω : ℕ → Option ι => ω 0) ⁻¹' {none}) = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.of_discrete),
        pathLaw_map_eval_zero, h0]
    exact this
  refine measure_congr ?_
  filter_upwards [ae_tendsto_martinBoundary hK hπ μ, ae_pathLaw_eval_succ_eq_none hK μ, hstart]
    with ω hω habs hω0
  change (martinLimit K π ω ∈ ({ofIndex K π y} : Set _)) =
    (∃ n, ω n = some y ∧ ω (n + 1) = none)
  refine propext ⟨fun hM => ?_, fun ⟨n, hn, hn1⟩ => ?_⟩
  · rw [Set.mem_singleton_iff] at hM
    have hs : ∃ n, ω n = none := by
      by_contra hs
      push Not at hs
      exact ofIndex_notMem_martinBoundary y (hM ▸ (hω hs).1)
    rcases hd : Nat.find hs with _ | k
    · exact absurd (hd ▸ Nat.find_spec hs) hω0
    · have hk : ω k ≠ none := Nat.find_min hs (by omega)
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hk
      have hk1 : ω (k + 1) = none := hd ▸ Nat.find_spec hs
      have hdies : martinLimit K π ω = ofIndex K π z := by
        obtain ⟨y', hy'⟩ := martinLimit_mem_range_of_eval_eq_none K π habs ⟨k + 1, hk1⟩
        refine martinLimit_of_dies hz fun m hm => ?_
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
        induction j with
        | zero => exact hk1
        | succ j ih => exact habs _ (ih (by omega))
      rw [hM] at hdies
      exact ⟨k, ofIndex_injective hdies ▸ hz, hk1⟩
  · refine Set.mem_singleton_iff.2 (martinLimit_of_dies hn fun m hm => ?_)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
    induction j with
    | zero => exact hn1
    | succ j ih => exact habs _ (ih (by omega))

/-- **The atoms from a state**: the chain started at `x` dies right after a visit to `y` with
probability `G(x, y) · (1 - ∑' j, K y j)`. Here `K` is substochastic. -/
theorem pathLaw_dirac_dies_after [Countable ι] (x y : ι) :
    pathLaw K hK (Measure.dirac (some x)) {ω | ∃ n, ω n = some y ∧ ω (n + 1) = none} =
      green K x y * (1 - ∑' j, K y j) := by
  set P := pathLaw K hK (Measure.dirac (some x))
  set A : ℕ → Set (ℕ → Option ι) := fun n =>
    {ω | ω n = some y} ∩ (fun ω k => ω (n + k)) ⁻¹' {η | η 1 = none} with hA
  have hset : {ω : ℕ → Option ι | ∃ n, ω n = some y ∧ ω (n + 1) = none} = ⋃ n, A n := by
    ext ω; simp [hA]
  have hB : MeasurableSet {η : ℕ → Option ι | η 1 = none} := measurableSet_setOf_eval 1 (· = none)
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    (measurableSet_setOf_eval n (· = some y)).inter (measurable_shift n hB)
  have hterm : ∀ n, P (A n) = (K ^ n) x y * (1 - ∑' j, K y j) := fun n => by
    have h1 : {η : ℕ → Option ι | η 1 = none} = (fun η => η 1) ⁻¹' {none} := rfl
    rw [hA, pathLaw_eval_eq_inter_shift hK _ n (some y) hB, pathLaw_dirac_some_eval_eq_some, h1,
      ← Measure.map_apply (measurable_pi_apply 1) (MeasurableSet.of_discrete),
      map_eval_one_pathLaw_dirac, stepKernel_some_apply_none]
  have hdisj : Pairwise (Function.onFun (AEDisjoint P) A) := by
    intro n m hnm
    have habs := ae_pathLaw_eval_succ_eq_none hK (Measure.dirac (some x))
    wlog hlt : n < m generalizing n m
    · exact (this hnm.symm (by omega)).symm
    change P (A n ∩ A m) = 0
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 habs)
    obtain ⟨⟨hn, hn1⟩, hm, -⟩ := hω
    simp only [Set.mem_ofPred_eq, not_forall]
    by_contra hall
    push Not at hall
    have hstay : ∀ j, ω (n + 1 + j) = none := fun j => by
      induction j with
      | zero => exact hn1
      | succ j ih => exact hall _ ih
    have := hstay (m - (n + 1))
    rw [show n + 1 + (m - (n + 1)) = m by omega, hm] at this
    exact Option.some_ne_none y this
  rw [hset, measure_iUnion₀ hdisj fun n => (hAm n).nullMeasurableSet]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, green_apply]

/-- From a state, the exit law of the embedded state `y` is `G(x, y) · (1 - ∑' j, K y j)`, with `x`
the starting state. Here `π` is a Martin reference of `K` and `K` is substochastic. -/
theorem martinExitLaw_dirac_singleton_ofIndex [Countable ι] [Nonempty ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (x y : ι) :
    martinExitLaw K π hK (Measure.dirac (some x)) {ofIndex K π y} =
      green K x y * (1 - ∑' j, K y j) := by
  rw [martinExitLaw_singleton_ofIndex hK hπ _ (by simp), pathLaw_dirac_dies_after]

/-- From a state, the exit law of the embedded index is `∑' y, G(x, y) · (1 - ∑' j, K y j)`, with
`x` the starting state. Here `π` is a Martin reference of `K` and `K` is substochastic. -/
theorem martinExitLaw_dirac_range_ofIndex [Countable ι] [Nonempty ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (x : ι) :
    martinExitLaw K π hK (Measure.dirac (some x)) (Set.range (ofIndex K π)) =
      ∑' y, green K x y * (1 - ∑' j, K y j) := by
  have hr : Set.range (ofIndex K π) = ⋃ y, {ofIndex K π y} :=
    (Set.iUnion_singleton_eq_range _).symm
  rw [hr, measure_iUnion
    (fun y z hyz => Set.disjoint_singleton.2 fun h => hyz (ofIndex_injective h))
    fun y => (isOpen_singleton_ofIndex y).measurableSet]
  exact tsum_congr fun y => martinExitLaw_dirac_singleton_ofIndex hK hπ x y

include hK in
/-- **The two halves of the survival function**:
`1 = ∑' y, G(x, y) · (1 - ∑' j, K y j) + harmonicPart K 1 x`, the mass the chain from `x` leaves on
the index (where it dies) and on the Martin boundary (where it survives); it is the Riesz
decomposition of the excessive function `1`. Here `K` is substochastic. -/
theorem tsum_green_mul_one_sub_add_harmonicPart (x : ι) :
    ∑' y, green K x y * (1 - ∑' j, K y j) + harmonicPart K 1 x = 1 := by
  have h := congrFun (potential_sub_add_harmonicPart
    (isSubstochastic_iff_smul_one_le.1 hK)) x
  rw [Pi.add_apply, ← green_smul, smul_apply, Pi.one_apply] at h
  conv_rhs => rw [← h]
  congr 1
  refine tsum_congr fun y => ?_
  simp [smul_apply]

/-! ### The last exit state from a set -/

open Classical in
/-- The **last exit state** of a path from a set `B`: the state at the last time the path is in
`B`, `none` when there is no such time. -/
def lastExitState (B : Set ι) (ω : ℕ → Option ι) : Option ι :=
  if h : ∃ n, IsLastExit B ω n then ω (Nat.find h) else none

theorem lastExitState_eq_some_iff {B : Set ι} {ω : ℕ → Option ι} {b : ι} :
    lastExitState B ω = some b ↔ ∃ n, IsLastExit B ω n ∧ ω n = some b := by
  classical
  unfold lastExitState
  split_ifs with h
  · constructor
    · exact fun hb => ⟨Nat.find h, Nat.find_spec h, hb⟩
    · rintro ⟨n, hn, hb⟩
      rw [(Nat.find_spec h).eq hn, hb]
  · simp only [false_iff]
    exact fun ⟨n, hn, _⟩ => h ⟨n, hn⟩

theorem lastExitState_eq_none_iff {B : Set ι} {ω : ℕ → Option ι} :
    lastExitState B ω = none ↔ ¬∃ n, IsLastExit B ω n := by
  classical
  unfold lastExitState
  split_ifs with h
  · obtain ⟨⟨b, -, hb⟩, -⟩ := Nat.find_spec h
    simp only [hb, reduceCtorEq, false_iff, not_not]
    exact h
  · simp [h]

theorem measurable_lastExitState [Countable ι] (B : Set ι) :
    Measurable (lastExitState B) := by
  refine measurable_to_countable' fun o => ?_
  cases o with
  | none =>
    have : lastExitState B ⁻¹' {none} = (⋃ n, {ω | IsLastExit B ω n})ᶜ := by
      ext ω
      simp [lastExitState_eq_none_iff]
    rw [this]
    exact (MeasurableSet.iUnion fun n => measurableSet_isLastExit B n).compl
  | some b =>
    have : lastExitState B ⁻¹' {some b} = ⋃ n, {ω | IsLastExit B ω n} ∩ {ω | ω n = some b} := by
      ext ω
      simp [lastExitState_eq_some_iff]
    rw [this]
    exact MeasurableSet.iUnion fun n =>
      (measurableSet_isLastExit B n).inter (measurableSet_setOf_eval n (· = some b))

/-- The integral of a function of the last exit state is the sum over the states of the mass of the
paths whose last exit is there times the value of the function there; a path with no last exit
counts as zero. Here `K` is substochastic. -/
theorem lintegral_lastExitState_elim [Countable ι] (μ : Measure (Option ι)) (B : Set ι)
    (g : ι → ℝ≥0∞) :
    ∫⁻ ω, (lastExitState B ω).elim 0 g ∂pathLaw K hK μ =
      ∑' b, pathLaw K hK μ {ω | ∃ n, IsLastExit B ω n ∧ ω n = some b} * g b := by
  rw [← lintegral_map (f := fun o : Option ι => o.elim 0 g) Measurable.of_discrete
    (measurable_lastExitState B), lintegral_elim_eq_tsum]
  refine tsum_congr fun b => ?_
  rw [Measure.map_apply (measurable_lastExitState B) (MeasurableSet.of_discrete)]
  congr 2
  ext ω
  simp [lastExitState_eq_some_iff]

/-- A path that visits `B` and is eventually outside `B` has a last exit from `B`. -/
theorem exists_isLastExit_of_eventually {B : Set ι} {ω : ℕ → Option ι}
    (hv : ∃ n, ∃ b ∈ B, ω n = some b) (hfin : ∀ᶠ n in atTop, ∀ b ∈ B, ω n ≠ some b) :
    ∃ n, IsLastExit B ω n := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfin
  obtain ⟨n₀, hn₀⟩ := hv
  have hn₀N : n₀ ≤ N := by
    by_contra h
    obtain ⟨b, hb, hωb⟩ := hn₀
    exact hN n₀ (by omega) b hb hωb
  refine ⟨Nat.findGreatest (fun n => ∃ b ∈ B, ω n = some b) N,
    Nat.findGreatest_spec (P := fun n => ∃ b ∈ B, ω n = some b) hn₀N hn₀,
    fun k hk c hc hωc => ?_⟩
  by_cases hkN : k ≤ N
  · exact Nat.findGreatest_is_greatest hk hkN ⟨c, hc, hωc⟩
  · exact hN k (by omega) c hc hωc

/-- **The last exit states tend to the Martin limit** along an exhausting sequence of finite sets,
on a path that starts at a state, stays at the cemetery once there, and (when it survives) visits
each state finitely often with embedded states tending to the Martin limit. -/
theorem exists_tendsto_lastExitState [Nonempty ι] (K : NonnegKernel ι) (π : ι → ℝ≥0∞)
    {B : ℕ → Set ι} (hB : ∀ i, ∀ᶠ j in atTop, i ∈ B j) (hBfin : ∀ j, (B j).Finite)
    {ω : ℕ → Option ι} (hω0 : ω 0 ≠ none) (habs : ∀ n, ω n = none → ω (n + 1) = none)
    (hreg : (∀ n, ω n ≠ none) → (∀ y, ∀ᶠ n in atTop, ω n ≠ some y) ∧
      ∀ y : ℕ → ι, (∀ n, ω n = some (y n)) →
        Tendsto (fun n => ofIndex K π (y n)) atTop (𝓝 (martinLimit K π ω))) :
    ∃ b : ℕ → ι, (∀ᶠ j in atTop, lastExitState (B j) ω = some (b j)) ∧
      Tendsto (fun j => ofIndex K π (b j)) atTop (𝓝 (martinLimit K π ω)) := by
  classical
  by_cases hs : ∀ n, ω n ≠ none
  · obtain ⟨hvis, hlim⟩ := hreg hs
    have hy : ∀ n, ∃ y, ω n = some y := fun n => Option.ne_none_iff_exists'.1 (hs n)
    choose y hy using hy
    have hex : ∀ j, ∃ n, IsLastExit (B j) ω n ∨ y 0 ∉ B j := fun j => by
      by_cases h0 : y 0 ∈ B j
      · obtain ⟨n, hn⟩ := exists_isLastExit_of_eventually ⟨0, y 0, h0, hy 0⟩
          ((eventually_all_finite (hBfin j)).2 fun b _ => hvis b)
        exact ⟨n, Or.inl hn⟩
      · exact ⟨0, Or.inr h0⟩
    choose t ht using hex
    have hlast : ∀ᶠ j in atTop, IsLastExit (B j) ω (t j) := by
      filter_upwards [hB (y 0)] with j hj
      exact (ht j).resolve_right (not_not.2 hj)
    have htend : Tendsto t atTop atTop := by
      refine tendsto_atTop.2 fun m => ?_
      filter_upwards [hlast, hB (y m)] with j hj hjm
      by_contra hlt
      exact hj.2 m (by omega) (y m) hjm (hy m)
    refine ⟨fun j => y (t j), ?_, (hlim y hy).comp htend⟩
    filter_upwards [hlast] with j hj
    exact lastExitState_eq_some_iff.2 ⟨t j, hj, hy (t j)⟩
  · push Not at hs
    rcases hd : Nat.find hs with _ | k
    · exact absurd (hd ▸ Nat.find_spec hs) hω0
    · have hk : ω k ≠ none := Nat.find_min hs (by omega)
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hk
      have hk1 : ω (k + 1) = none := hd ▸ Nat.find_spec hs
      have hdead : ∀ m, k < m → ω m = none := fun m hm => by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
        induction j with
        | zero => exact hk1
        | succ j ih => exact habs _ (ih (by omega))
      refine ⟨fun _ => z, ?_, by rw [martinLimit_of_dies hz hdead]; exact tendsto_const_nhds⟩
      filter_upwards [hB z] with j hj
      refine lastExitState_eq_some_iff.2 ⟨k, ⟨⟨z, hj, hz⟩, fun m hm c _ hc => ?_⟩, hz⟩
      rw [hdead m hm] at hc
      exact Option.some_ne_none c hc.symm

/-! ### The density of the exit law -/

/-- The initial measure with masses `π` at the states has no mass at the cemetery. -/
theorem sum_smul_dirac_some_none (π : ι → ℝ≥0∞) :
    Measure.sum (fun i => π i • Measure.dirac (some i)) {none} = 0 := by
  rw [Measure.sum_apply _ (MeasurableSet.of_discrete)]
  simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]

/-- From an initial measure with no mass at the cemetery, almost every path starts at a state. Here
`K` is substochastic. -/
theorem ae_eval_zero_ne_none (μ : Measure (Option ι)) (h0 : μ {none} = 0) :
    ∀ᵐ ω ∂pathLaw K hK μ, ω 0 ≠ none := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have : pathLaw K hK μ ((fun ω : ℕ → Option ι => ω 0) ⁻¹' {none}) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.of_discrete),
      pathLaw_map_eval_zero, h0]
  exact this

/-- **Almost surely the last exit states tend to the Martin limit**, along any sequence of finite
sets eventually containing each state, from an initial measure with no mass at the cemetery, under a
Martin reference. Here `K` is substochastic. -/
theorem ae_exists_tendsto_lastExitState [Countable ι] [Nonempty ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (μ : Measure (Option ι)) (h0 : μ {none} = 0)
    {B : ℕ → Set ι} (hB : ∀ i, ∀ᶠ j in atTop, i ∈ B j) (hBfin : ∀ j, (B j).Finite) :
    ∀ᵐ ω ∂pathLaw K hK μ, ∃ b : ℕ → ι, (∀ᶠ j in atTop, lastExitState (B j) ω = some (b j)) ∧
      Tendsto (fun j => ofIndex K π (b j)) atTop (𝓝 (martinLimit K π ω)) := by
  filter_upwards [ae_eval_zero_ne_none hK μ h0, ae_pathLaw_eval_succ_eq_none hK μ,
    ae_survives_imp_regular hK hπ μ, ae_tendsto_martinBoundary hK hπ μ] with ω hω0 habs hreg hlim
  exact exists_tendsto_lastExitState K π hB hBfin hω0 habs fun hs => ⟨(hreg hs).1, (hlim hs).2⟩

/-- **The last-exit identity against test functions**: under a Martin reference `π`, a function of
the last exit state from `B` has the same integral under the chain from `x` as the same function
weighted by `K_π(x, ·)` under the chain from the masses `π`. Here `K` is substochastic. -/
theorem lintegral_lastExitState_dirac_eq [Countable ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (x : ι) (B : Set ι) (g : ι → ℝ≥0∞) :
    ∫⁻ ω, (lastExitState B ω).elim 0 g ∂pathLaw K hK (Measure.dirac (some x)) =
      ∫⁻ ω, (lastExitState B ω).elim 0 (fun b => martinKernel K π x b * g b)
        ∂pathLaw K hK (Measure.sum fun i => π i • Measure.dirac (some i)) := by
  rw [lintegral_lastExitState_elim, lintegral_lastExitState_elim]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ B
  · have hm := masses_sum_smul_dirac_some π
    have h := pathLaw_dirac_exists_isLastExit_eval_eq_mul hK
      (Measure.sum fun i => π i • Measure.dirac (some i)) (by rw [hm]; exact hπ) x hb
    rw [hm] at h
    rw [h]
    ring
  · have hempty : {ω : ℕ → Option ι | ∃ n, IsLastExit B ω n ∧ ω n = some b} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨n, ⟨⟨c, hc, hωc⟩, -⟩, hωb⟩
      rw [hωb, Option.some_inj] at hωc
      exact hb (hωc ▸ hc)
    rw [hempty, measure_empty, measure_empty, zero_mul, zero_mul]

/-- **The density of the exit law** (Hunt's theorem): under a Martin reference `π` of finite total
mass, the exit law from the state `x` has density `K_π(x, ·)` with respect to the exit law `ν_π`
from the masses `π`, on the boundary and on the index alike. Here `K` is substochastic. -/
theorem martinExitLaw_dirac_eq_withDensity [Countable ι] [Nonempty ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (hsum : ∑' i, π i ≠ ⊤) (x : ι) :
    martinExitLaw K π hK (Measure.dirac (some x)) =
      (martinExitLaw K π hK (Measure.sum fun i => π i • Measure.dirac (some i))).withDensity
        fun ξ => martinKernelAt x ξ := by
  set μπ := Measure.sum fun i => π i • Measure.dirac (some i) with hμπ
  have hfinμ : IsFiniteMeasure μπ := by
    refine ⟨?_⟩
    rw [hμπ, Measure.sum_apply _ MeasurableSet.univ]
    simpa using hsum.lt_top
  let _ : Encodable ι := Encodable.ofCountable ι
  set B : ℕ → Set ι := fun j => {i | Encodable.encode i < j} with hBdef
  have hB : ∀ i, ∀ᶠ j in atTop, i ∈ B j := fun i => eventually_gt_atTop (Encodable.encode i)
  have hBfin : ∀ j, (B j).Finite := fun j =>
    (Set.finite_lt_nat j).preimage Encodable.encode_injective.injOn
  have hk : Measurable fun ξ : MartinCompactification K π => martinKernelAt x ξ :=
    measurable_martinKernelAt x
  have hC := green_apply_self_div_refGreen_ne_top hπ x
  have key : ∀ F : MartinCompactification K π → ℝ≥0∞, Continuous F → ∀ c : ℝ≥0∞, c ≠ ⊤ →
      (∀ ξ, F ξ ≤ c) → ∫⁻ ξ, F ξ ∂martinExitLaw K π hK (Measure.dirac (some x)) =
        ∫⁻ ξ, martinKernelAt x ξ * F ξ ∂martinExitLaw K π hK μπ := by
    intro F hF c hc hFc
    rw [lintegral_martinExitLaw hK π _ hF.measurable,
      lintegral_martinExitLaw hK π _ (f := fun ξ => martinKernelAt x ξ * F ξ)
        (hk.mul hF.measurable)]
    have heq : ∀ j, ∫⁻ ω, (lastExitState (B j) ω).elim 0 (fun b => F (ofIndex K π b))
        ∂pathLaw K hK (Measure.dirac (some x)) =
        ∫⁻ ω, (lastExitState (B j) ω).elim 0
          (fun b => martinKernelAt x (ofIndex K π b) * F (ofIndex K π b)) ∂pathLaw K hK μπ :=
      fun j => lintegral_lastExitState_dirac_eq hK hπ x (B j) _
    have hlim1 := tendsto_lintegral_of_dominated_convergence (μ := pathLaw K hK
        (Measure.dirac (some x))) (fun _ => c)
      (F := fun j ω => (lastExitState (B j) ω).elim 0 (fun b => F (ofIndex K π b)))
      (f := fun ω => F (martinLimit K π ω))
      (fun j => (Measurable.of_discrete (f := fun o : Option ι =>
        o.elim 0 (fun b => F (ofIndex K π b)))).comp (measurable_lastExitState _))
      (fun j => Eventually.of_forall fun ω => by
        change (lastExitState (B j) ω).elim 0 _ ≤ c
        cases lastExitState (B j) ω with
        | none => exact zero_le
        | some b => exact hFc _)
      (by simp [hc])
      (by
        filter_upwards [ae_exists_tendsto_lastExitState hK hπ _ (by simp) hB hBfin]
          with ω ⟨b, hb, hlim⟩
        refine ((hF.tendsto _).comp hlim).congr' ?_
        filter_upwards [hb] with j hj
        rw [hj]
        rfl)
    have hlim2 := tendsto_lintegral_of_dominated_convergence (μ := pathLaw K hK μπ)
      (fun _ => green K x x / refGreen K π x * c)
      (F := fun j ω => (lastExitState (B j) ω).elim 0
        (fun b => martinKernelAt x (ofIndex K π b) * F (ofIndex K π b)))
      (f := fun ω => martinKernelAt x (martinLimit K π ω) * F (martinLimit K π ω))
      (fun j => (Measurable.of_discrete (f := fun o : Option ι => o.elim 0
        (fun b => martinKernelAt x (ofIndex K π b) * F (ofIndex K π b)))).comp
          (measurable_lastExitState _))
      (fun j => Eventually.of_forall fun ω => by
        change (lastExitState (B j) ω).elim 0 _ ≤ _
        cases lastExitState (B j) ω with
        | none => exact zero_le
        | some b => exact mul_le_mul' (martinKernelAt_le hπ x _) (hFc _))
      (by
        rw [lintegral_const]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hc) (measure_ne_top _ _))
      (by
        filter_upwards [ae_exists_tendsto_lastExitState hK hπ _
          (sum_smul_dirac_some_none π) hB hBfin] with ω ⟨b, hb, hlim⟩
        have hkM := martinKernelAt_ne_top hπ x (martinLimit K π ω)
        have hFM := ne_top_of_le_ne_top hc (hFc (martinLimit K π ω))
        refine (ENNReal.Tendsto.mul (((continuous_martinKernelAt x).tendsto _).comp hlim)
          (Or.inr hFM) ((hF.tendsto _).comp hlim) (Or.inr hkM)).congr' ?_
        filter_upwards [hb] with j hj
        rw [hj]
        rfl)
    simp_rw [← heq] at hlim2
    exact tendsto_nhds_unique hlim1 hlim2
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hk (g := fun ξ => (f ξ : ℝ≥0∞))
    (ENNReal.continuous_coe.comp f.continuous).measurable]
  obtain ⟨C, hCf⟩ := (isCompact_range f.continuous).bddAbove
  exact key (fun ξ => f ξ) (ENNReal.continuous_coe.comp f.continuous) C ENNReal.coe_ne_top
    fun ξ => ENNReal.coe_le_coe.2 (hCf ⟨ξ, rfl⟩)

/-- **The survival probability over the boundary**: under a Martin reference `π` of finite total
mass, `harmonicPart K 1 x = ∫⁻ ξ in martinBoundary K π, K_π(x, ξ) ∂ν_π`, with `ν_π` the exit law
from the masses `π`. Here `K` is substochastic. -/
theorem harmonicPart_one_eq_setLIntegral_martinBoundary [Countable ι] [Nonempty ι]
    {π : ι → ℝ≥0∞} (hπ : IsMartinReference K π) (hsum : ∑' i, π i ≠ ⊤) (x : ι) :
    harmonicPart K 1 x = ∫⁻ ξ in martinBoundary K π, martinKernelAt x ξ
      ∂martinExitLaw K π hK (Measure.sum fun i => π i • Measure.dirac (some i)) := by
  rw [← martinExitLaw_dirac_martinBoundary hK hπ x, martinExitLaw_dirac_eq_withDensity hK hπ hsum x,
    withDensity_apply _ isClosed_martinBoundary.measurableSet]

/-- **The potential part over the index**: under a Martin reference `π` of finite total mass,
`∑' y, G(x, y) · (1 - ∑' j, K y j) = ∫⁻ ξ in range ofIndex, K_π(x, ξ) ∂ν_π`, with `ν_π` the exit law
from the masses `π`. Here `K` is substochastic. -/
theorem tsum_green_mul_one_sub_eq_setLIntegral_range [Countable ι] [Nonempty ι]
    {π : ι → ℝ≥0∞} (hπ : IsMartinReference K π) (hsum : ∑' i, π i ≠ ⊤) (x : ι) :
    ∑' y, green K x y * (1 - ∑' j, K y j) = ∫⁻ ξ in Set.range (ofIndex K π), martinKernelAt x ξ
      ∂martinExitLaw K π hK (Measure.sum fun i => π i • Measure.dirac (some i)) := by
  rw [← martinExitLaw_dirac_range_ofIndex hK hπ x, martinExitLaw_dirac_eq_withDensity hK hπ hsum x,
    withDensity_apply _ isOpen_range_ofIndex.measurableSet]

/-- **The atoms of the reference's exit law**: under a Martin reference, the exit law from the
masses `π` gives the embedded state `y` the mass `(π G)(y) · (1 - ∑' j, K y j)`. Here `K` is
substochastic. -/
theorem martinExitLaw_sum_singleton_ofIndex [Countable ι] [Nonempty ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (y : ι) :
    martinExitLaw K π hK (Measure.sum fun i => π i • Measure.dirac (some i)) {ofIndex K π y} =
      refGreen K π y * (1 - ∑' j, K y j) := by
  have hS : MeasurableSet {ω : ℕ → Option ι | ∃ n, ω n = some y ∧ ω (n + 1) = none} := by
    have : {ω : ℕ → Option ι | ∃ n, ω n = some y ∧ ω (n + 1) = none} =
        ⋃ n, {ω | ω n = some y} ∩ {ω | ω (n + 1) = none} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun n => (measurableSet_setOf_eval n (· = some y)).inter
      (measurableSet_setOf_eval (n + 1) (· = none))
  rw [martinExitLaw_singleton_ofIndex hK hπ _ (sum_smul_dirac_some_none π), pathLaw_apply hK _ hS,
    lintegral_sum_measure, refGreen_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun i => ?_
  rw [lintegral_smul_measure, lintegral_dirac, pathLaw_dirac_dies_after, smul_eq_mul, mul_assoc]

/-- The boundary mass of the reference's exit law is `∑' i, π i * harmonicPart K 1 i`. Here `π` is a
Martin reference of `K` and `K` is substochastic. -/
theorem martinExitLaw_sum_martinBoundary [Countable ι] [Nonempty ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) :
    martinExitLaw K π hK (Measure.sum fun i => π i • Measure.dirac (some i))
      (martinBoundary K π) = ∑' i, π i * harmonicPart K 1 i := by
  have hS : MeasurableSet {ω : ℕ → Option ι | ∀ n, ω n ≠ none} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_setOf_eval n (· ≠ none)
  rw [martinExitLaw_martinBoundary hK hπ, pathLaw_apply hK _ hS, lintegral_sum_measure]
  refine tsum_congr fun i => ?_
  rw [lintegral_smul_measure, lintegral_dirac, pathLaw_dirac_some_survives, smul_eq_mul]

/-! ### The potential part as atoms on the index -/

/-- **A potential as atoms on the index**: under a Martin reference, the potential of `d` is
the integral of `K_π(x, ·)` against the atoms `(π G)(y) · d y` at the embedded states:
`potential K d x = ∑' y, K_π(x, y) · ((π G)(y) · d y)`. -/
theorem potential_eq_tsum_martinKernelAt_ofIndex {π : ι → ℝ≥0∞} (hπ : IsMartinReference K π)
    (d : ι → ℝ≥0∞) (x : ι) :
    potential K d x = ∑' y, martinKernelAt x (ofIndex K π y) * (refGreen K π y * d y) := by
  rw [← green_smul, smul_apply]
  refine tsum_congr fun y => ?_
  rw [martinKernelAt_ofIndex, martinKernel_apply, ← mul_assoc,
    ENNReal.div_mul_cancel (hπ.refGreen_ne_zero y) (hπ.refGreen_ne_top y)]

/-- **A potential as an integral over the compactification**: under a Martin reference, the
potential of `d` at `x` is the integral of `K_π(x, ·)` against the measure of atoms `(π G)(y) · d y`
at the embedded states. -/
theorem lintegral_martinKernelAt_sum_dirac_ofIndex {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (d : ι → ℝ≥0∞) (x : ι) :
    ∫⁻ ξ, martinKernelAt x ξ
      ∂Measure.sum (fun y => (refGreen K π y * d y) • Measure.dirac (ofIndex K π y)) =
        potential K d x := by
  rw [potential_eq_tsum_martinKernelAt_ofIndex hπ, lintegral_sum_measure]
  refine tsum_congr fun y => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_martinKernelAt x), smul_eq_mul,
    mul_comm]

end NonnegKernel
