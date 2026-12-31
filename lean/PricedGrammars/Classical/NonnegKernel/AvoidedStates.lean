/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.ChainPathLaw
public import PricedGrammars.Classical.NonnegKernel.TabooSeries
import PricedGrammars.Classical.NonnegKernel.TabooAction

/-!
# The path of a substochastic kernel that keeps off a set of states

Under the path law of a substochastic kernel, the probability that the path from a state outside a
set `B` is at a given state at time `n` and has kept off `B` until then is an entry of the `n`-th
power of the taboo kernel, the kernel with the columns of `B` set to zero. After a state whose row
is zero the path stops, so it is there at one time at most, and the probability of coming to it
without entering `B` is an entry of the Green function of the taboo kernel.

## Main results

* `NonnegKernel.lintegral_pathLaw_forall_notMem` — from a state off `B`, the integral of a function
  of the state at time `n` over the paths that keep off `B` up to `n` is the `n`-th power of the
  taboo kernel applied to it.
* `NonnegKernel.pathLaw_exists_eq_forall_notMem` — from a state off `B`, the probability of coming
  to a state whose row is zero by a path that keeps off `B` is the entry of the Green function of
  the taboo kernel.
* `NonnegKernel.ae_pathLaw_eq_none_of_row_eq_zero` — after a state whose row is zero the path has
  stopped, almost surely.
* `NonnegKernel.pow_smul_eq_taboo_pow_smul` — two kernels joined by a map of their indices: if one
  step of the second, on functions that vanish on a set `D`, vanishes on `D` and is one step of the
  taboo kernel of the first off `B`, the same holds of every power.
* `NonnegKernel.smul_single_one` — a kernel applied to the function that is one at a state and zero
  elsewhere.

## Modeling decisions

* A path is a function `ℕ → Option ι`, `none` once it has stopped; it keeps off `B` up to `n` when
  no `ω m` with `m ≤ n` is `some b` with `b ∈ B`.
* The taboo kernel is `NonnegKernel.taboo`, with the columns of `B` set to zero.

## Scope

The statements on the path law are on a countable index type, for a substochastic kernel and a start
at one state; the others are on any index type and any kernel.

## Tags

nonnegative kernel, taboo kernel, path law, avoided set, Green function
-/

@[expose] public section

open scoped ENNReal
open MeasureTheory

namespace NonnegKernel

variable {ι κ : Type*} {K : NonnegKernel ι}

/-- **A kernel applied to the function at one state**: applied to the function that is one at `b`
and zero elsewhere, `K` gives at `a` the entry `K a b`. -/
theorem smul_single_one [DecidableEq ι] (K : NonnegKernel ι) (a b : ι) :
    (K • (Pi.single b 1 : ι → ℝ≥0∞)) a = K a b := by
  rw [NonnegKernel.smul_apply, tsum_eq_single b fun j hj => by rw [Pi.single_eq_of_ne hj,
    mul_zero], Pi.single_eq_same, mul_one]

/-- **The paths that keep off a set up to a time**: from a state `a` outside `B`, the integral of
`u` at the state at time `n`, over the paths that keep off `B` up to `n`, is the `n`-th power of the
taboo kernel applied to `u`, at `a`. A path that has stopped by time `n` contributes zero. Here `K`
is substochastic. -/
theorem lintegral_pathLaw_forall_notMem [Countable ι] (hK : IsSubstochastic K) (B : Set ι) {a : ι}
    (ha : a ∉ B) (n : ℕ) (u : ι → ℝ≥0∞) :
    ∫⁻ ω, ({ω : ℕ → Option ι | ∀ m ≤ n, ∀ b ∈ B, ω m ≠ some b}.indicator 1 ω : ℝ≥0∞) *
      (ω n).elim 0 u ∂pathLaw K hK (Measure.dirac (some a)) = (taboo K B ^ n • u) a := by
  classical
  induction n generalizing u with
  | zero =>
    have h0 := lintegral_pathLaw_eval_elim hK (Measure.dirac (some a)) 0 (Bᶜ.indicator u)
    rw [lintegral_dirac] at h0
    simp only [pow_zero, one_smul, Option.elim_some] at h0 ⊢
    rw [Set.indicator_of_mem (show a ∈ Bᶜ from ha)] at h0
    rw [← h0]
    refine lintegral_congr fun ω => ?_
    rcases h : ω 0 with _ | b
    · simp
    · by_cases hb : b ∈ B
      · rw [Set.indicator_of_notMem (show ω ∉
          {ω : ℕ → Option ι | ∀ m ≤ 0, ∀ b ∈ B, ω m ≠ some b} from fun hω => hω 0 le_rfl b hb h)]
        simp [hb]
      · rw [Set.indicator_of_mem]
        · simp [hb]
        · rintro m hm c hc h'
          obtain rfl := Nat.le_zero.1 hm
          exact hb (Option.some.inj (h.symm.trans h') ▸ hc)
  | succ n ih =>
    have h1 := lintegral_pathLaw_mul_eval_succ hK (Measure.dirac (some a)) n
      (g := {ω : ℕ → Option ι | ∀ m ≤ n, ∀ b ∈ B, ω m ≠ some b}.indicator 1)
      (fun ω ω' h => by
        have : ω ∈ {ω : ℕ → Option ι | ∀ m ≤ n, ∀ b ∈ B, ω m ≠ some b} ↔
            ω' ∈ {ω : ℕ → Option ι | ∀ m ≤ n, ∀ b ∈ B, ω m ≠ some b} :=
          forall₂_congr fun m hm => by rw [h m hm]
        simp only [Set.indicator, this, Pi.one_apply]) (fun o => o.elim 0 (Bᶜ.indicator u))
    rw [pow_succ, mul_smul, ← ih, taboo_smul_eq_smul_indicator_compl]
    simp only [lintegral_stepKernel_elim] at h1
    rw [← h1]
    refine lintegral_congr fun ω => ?_
    rcases h : ω (n + 1) with _ | b
    · simp
    · by_cases hb : b ∈ B
      · rw [Set.indicator_of_notMem (show ω ∉
          {ω : ℕ → Option ι | ∀ m ≤ n + 1, ∀ b ∈ B, ω m ≠ some b} from
            fun hω => hω (n + 1) le_rfl b hb h)]
        simp [hb]
      · simp only [Option.elim_some, Set.indicator_of_mem (show b ∈ Bᶜ from hb)]
        congr 1
        refine Set.indicator_eq_indicator ⟨fun hω m hm => hω m (hm.trans n.le_succ),
          fun hω m hm c hc h' => ?_⟩ rfl
        rcases Nat.le_succ_iff.1 hm with hm | rfl
        · exact hω m hm c hc h'
        · exact hb (Option.some.inj (h.symm.trans h') ▸ hc)

/-- After a state whose row is zero the path has stopped, almost surely. Here `K` is substochastic.
-/
theorem ae_pathLaw_eq_none_of_row_eq_zero [Countable ι] (hK : IsSubstochastic K) (a : ι) {b : ι}
    (hb : ∀ j, K b j = 0) : ∀ᵐ ω ∂pathLaw K hK (Measure.dirac (some a)), ∀ n, ω n = some b →
      ∀ k, ω (n + 1 + k) = none := by
  have hm : ∀ (n : ℕ) (o : Option ι), MeasurableSet {ω : ℕ → Option ι | ω n = o} := fun n o =>
    measurable_pi_apply n (measurableSet_singleton _)
  have hz : ∀ᵐ ω ∂pathLaw K hK (Measure.dirac (some a)), ∀ n, ω n = some b →
      ω (n + 1) = none := by
    rw [ae_all_iff]
    intro n
    have h0 : ∀ j : ι, pathLaw K hK (Measure.dirac (some a))
        ({ω | ω n = some b} ∩ {ω | ω (n + 1) = some j}) = 0 := by
      intro j
      refine (pathLaw_eval_eq_inter_shift hK (Measure.dirac (some a)) n (some b)
        (B := {ω | ω 1 = some j}) (hm 1 _)).trans (mul_eq_zero_of_right _ ?_)
      rw [pathLaw_dirac_some_eval_eq_some hK 1 b j, pow_one]
      exact hb j
    have h1 : ∀ᵐ ω ∂pathLaw K hK (Measure.dirac (some a)), ∀ j : ι,
        ¬(ω n = some b ∧ ω (n + 1) = some j) := by
      rw [ae_all_iff]
      intro j
      rw [ae_iff]
      simpa [Set.ofPred_and] using h0 j
    filter_upwards [h1] with ω hω hb
    cases h : ω (n + 1) with
    | none => rfl
    | some j => exact absurd ⟨hb, h⟩ (hω j)
  filter_upwards [hz, ae_pathLaw_eval_succ_eq_none hK (Measure.dirac (some a))]
    with ω h1 h2 n hn k
  induction k with
  | zero => exact h1 n hn
  | succ k ih => exact h2 _ ih

/-- **Coming to a state without entering a set**: from `a` outside `B`, the probability of coming to
`b`, whose row is zero, by a path that keeps off `B`, is the entry at `(a, b)` of the Green function
of the taboo kernel. Here `K` is substochastic. -/
theorem pathLaw_exists_eq_forall_notMem [Countable ι] (hK : IsSubstochastic K) (B : Set ι) {a b : ι}
    (ha : a ∉ B) (hb : ∀ j, K b j = 0) :
    pathLaw K hK (Measure.dirac (some a))
      {ω | ∃ n, ω n = some b ∧ ∀ m ≤ n, ∀ c ∈ B, ω m ≠ some c} = green (taboo K B) a b := by
  classical
  have hm : ∀ (n : ℕ) (o : Option ι), MeasurableSet {ω : ℕ → Option ι | ω n = o} := fun n o =>
    measurable_pi_apply n (measurableSet_singleton _)
  have hE : ∀ n, MeasurableSet {ω : ℕ → Option ι | ∀ m ≤ n, ∀ c ∈ B, ω m ≠ some c} := fun n => by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun m => .iInter fun _ => .iInter fun c => .iInter fun _ =>
      (hm m (some c)).compl
  set S : ℕ → Set (ℕ → Option ι) := fun n =>
    {ω | ω n = some b ∧ ∀ m ≤ n, ∀ c ∈ B, ω m ≠ some c} with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n => (hm n _).inter (hE n)
  have hval : ∀ n, pathLaw K hK (Measure.dirac (some a)) (S n) = (taboo K B ^ n) a b := by
    intro n
    have h := lintegral_pathLaw_forall_notMem hK B ha n (Pi.single b 1)
    rw [smul_single_one] at h
    rw [← h, ← lintegral_indicator_one (hSm n)]
    refine lintegral_congr fun ω => ?_
    by_cases h1 : ω n = some b
    · by_cases h2 : ω ∈ {ω : ℕ → Option ι | ∀ m ≤ n, ∀ c ∈ B, ω m ≠ some c}
      · rw [Set.indicator_of_mem (show ω ∈ S n from ⟨h1, h2⟩), Set.indicator_of_mem h2, h1]
        simp
      · rw [Set.indicator_of_notMem fun h : ω ∈ S n => h2 h.2, Set.indicator_of_notMem h2,
          zero_mul]
    · rw [Set.indicator_of_notMem fun h : ω ∈ S n => h1 h.1]
      rcases h3 : ω n with _ | d
      · simp
      · rw [h3] at h1
        simp [Pi.single_eq_of_ne fun h : d = b => h1 (h ▸ rfl)]
  have hnext := ae_pathLaw_eq_none_of_row_eq_zero hK a hb
  rw [show {ω : ℕ → Option ι | ∃ n, ω n = some b ∧ ∀ m ≤ n, ∀ c ∈ B, ω m ≠ some c} = ⋃ n, S n by
    ext; simp [hS], measure_iUnion₀ ?_ fun n => (hSm n).nullMeasurableSet]
  · simp only [hval]; rfl
  · have hdis : ∀ i j, i < j → AEDisjoint (pathLaw K hK (Measure.dirac (some a))) (S i) (S j) := by
      intro i j hij
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hnext)
      intro hall
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
      exact absurd (hω.2.1.symm.trans (hall i hω.1.1 k)) (by simp)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdis i j h
    · exact (hdis j i h).symm

/-- **One step passes to every power**: let `Φ` map the indices of `K` to those of `K'`, and suppose
that `K'`, applied to a function that vanishes on `D`, gives a function that vanishes on `D` and
that reads, through `Φ` and off `B`, as the taboo kernel of `K` applied to the function read through
`Φ`. Then every power of `K'` does the same with the power of the taboo kernel. -/
theorem pow_smul_eq_taboo_pow_smul {K' : NonnegKernel κ} (B : Set ι) (D : Set κ) (Φ : ι → κ)
    (hD : ∀ w : κ → ℝ≥0∞, (∀ d ∈ D, w d = 0) → ∀ d ∈ D, (K' • w) d = 0)
    (hΦ : ∀ w : κ → ℝ≥0∞, (∀ d ∈ D, w d = 0) → ∀ a ∉ B,
      (K' • w) (Φ a) = (taboo K B • fun i => w (Φ i)) a)
    {u : κ → ℝ≥0∞} (hu : ∀ d ∈ D, u d = 0) (n : ℕ) :
    (∀ d ∈ D, (K' ^ n • u) d = 0) ∧
      ∀ a ∉ B, (K' ^ n • u) (Φ a) = (taboo K B ^ n • fun i => u (Φ i)) a := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_smul, mul_smul]
    refine ⟨hD _ ih.1, fun a ha => ?_⟩
    rw [hΦ _ ih.1 a ha, taboo_smul_eq_smul_indicator_compl,
      taboo_smul_eq_smul_indicator_compl]
    refine congrArg (fun w : ι → ℝ≥0∞ => (K • w) a) (funext fun i => ?_)
    by_cases hi : i ∈ B
    · rw [Set.indicator_of_notMem (by simpa using hi), Set.indicator_of_notMem (by simpa using hi)]
    · rw [Set.indicator_of_mem (show i ∈ Bᶜ from hi), Set.indicator_of_mem (show i ∈ Bᶜ from hi),
        ih.2 i hi]

end NonnegKernel
