/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainReturnRunCharge
public import PricedGrammars.Countable.RecursiveMarkovChainReturnTable
import PricedGrammars.Classical.NonnegKernel.AvoidedStates
import PricedGrammars.Classical.NonnegKernel.TabooAction
import PricedGrammars.Countable.ChargePerNodeRecovery
import PricedGrammars.Countable.RecursiveMarkovChainStackRunCharge

/-!
# The matrix of the visits counts the visits of the run

Let `𝔠` be a recursive Markov chain on countably many vertices, run on its stack configurations, and
let `M` be the matrix of the visits at the return probabilities. The entry of `M` at `(v, w)` is the
expected number of visits to `w` that the start of the run at `v` leads to directly: the next vertex
at an ordinary vertex, and at a call the inlet and then the return vertex. The sum of the powers of
`M` gives the expected number of visits of the whole run, whether the chain returns or not, and the
expected total charge of the run at every charge of the steps.

## Main definitions

* `RecursiveMarkovChain.directVisits` — the number of visits to a vertex that the start of a run
  leads to directly.
* `RecursiveMarkovChain.stackPotential` — the potential of the matrix of the visits summed along the
  pending calls.

## Main results

* `RecursiveMarkovChain.lintegral_directVisits` — an entry of the matrix of the visits is an
  expected number of direct visits.
* `RecursiveMarkovChain.lintegral_visits_eq_green` — the expected number of visits of the run to a
  vertex.
* `RecursiveMarkovChain.lintegral_visits_eq_potential_chargePerNode` — the same as the potential of
  a charge of the steps.
* `RecursiveMarkovChain.lintegral_visits_eq_potential_visitKernel` — the expected sum over the
  visits of the run of a function of the vertex.
* `RecursiveMarkovChain.lintegral_stackRunCharge` — the expected total charge of the run at a charge
  of the steps.

## Modeling decisions

* A visit is a time at which the run is at the vertex, whatever calls are pending; the start is a
  visit, and is not a direct visit.
* The direct visits are read on the path: the time one, and the first time from one on at which no
  call is pending. At an ordinary vertex the two times are the same and are counted once.
* All expectations are in `[0, ∞]` and may be infinite.

## Scope

The vertices are countable, with any number of outlets, and nothing is asked of the return
probabilities. The matrix of the visits is read here at the return probabilities only, not at
another table.

## Tags

recursive Markov chain, matrix of the visits, expected number of visits, Green function, total
charge
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton NonnegKernel

universe u

variable {V : Type u} {Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}

/-! ### The direct visits -/

open scoped Classical in
/-- **The direct visits to `w`** on a run: the times `n + 1` at which the run is at `w`, where
either `n = 0`, or no call is pending at the time `n + 1` while one was pending at every time from
`1` to `n`. From an ordinary vertex these are the visits at the next vertex; from a call they are
the visits at its inlet and at the vertex the run is at when the call has returned. -/
def directVisits (w : V) (ω : ℕ → Option (List V × V)) : ℝ≥0∞ :=
  ∑' n : ℕ, if (∃ σ, ω (n + 1) = some (σ, w)) ∧ (n = 0 ∨ ω (n + 1) = some ([], w)) ∧
    ∀ m, 0 < m → m ≤ n → ∀ y, ω m ≠ some ([], y) then 1 else 0

variable (V) in
/-- The configurations with no call pending. -/
def noPendingConfigs : Set (List V × V) := {a | a.1 = []}

variable (𝔠) in
open scoped Classical in
/-- One at the configurations with no call pending, at an outlet whose return vertex for the call
`c` is `w`, and zero elsewhere. -/
def returnsToIndicator (c w : V) (a : List V × V) : ℝ≥0∞ :=
  if a.1 = [] ∧ 𝔠.kind a.2 = .outlet ∧ 𝔠.returnVertex c a.2 = w then 1 else 0

omit [Countable V] in
open scoped Classical in
/-- **A run above a pending call is a run of its own**: from a configuration over the call `c`, the
weight of being at `w` with no call pending at the time `n + 1`, for the first time, is that of the
run without `c` being at the time `n` at an outlet that `c` returns to `w`. -/
theorem taboo_pow_smul_single (c w : V) (n : ℕ) : ∀ (σ : List V) (z : V),
    (taboo 𝔠.stackKernel (noPendingConfigs V) ^ n •
        (𝔠.stackKernel • (Pi.single ([], w) 1 : List V × V → ℝ≥0∞))) (σ ++ [c], z) =
      (𝔠.stackKernel ^ n • 𝔠.returnsToIndicator c w) (σ, z) := by
  induction n with
  | zero =>
    intro σ z
    simp only [pow_zero, one_smul]
    rcases hk : 𝔠.kind z with _ | _ | _
    · cases σ with
      | nil =>
        rw [List.nil_append, stackKernel_smul_outlet_cons hk]
        simp [returnsToIndicator, hk, Pi.single_apply]
      | cons d σ =>
        rw [List.cons_append, stackKernel_smul_outlet_cons hk]
        simp [returnsToIndicator]
    · rw [stackKernel_smul_ordinary hk]
      simp [returnsToIndicator, hk]
    · rw [stackKernel_smul_call hk]
      simp [returnsToIndicator, hk]
  | succ n ih =>
    intro σ z
    rw [pow_succ', pow_succ', mul_smul, mul_smul, taboo_smul_eq_smul_indicator_compl]
    have hmem : ∀ (σ : List V) (z : V), (σ ++ [c], z) ∈ (noPendingConfigs V)ᶜ := fun σ z => by
      simp [noPendingConfigs]
    rcases hk : 𝔠.kind z with _ | _ | _
    · cases σ with
      | nil =>
        rw [List.nil_append, stackKernel_smul_outlet_cons hk, stackKernel_smul_outlet_nil hk]
        exact Set.indicator_of_notMem (by simp [noPendingConfigs]) _
      | cons d σ =>
        rw [List.cons_append, stackKernel_smul_outlet_cons hk, stackKernel_smul_outlet_cons hk,
          Set.indicator_of_mem (hmem _ _), ih]
    · rw [stackKernel_smul_ordinary hk, stackKernel_smul_ordinary hk]
      exact tsum_congr fun u => by rw [Set.indicator_of_mem (hmem _ _), ih]
    · rw [stackKernel_smul_call hk, stackKernel_smul_call hk, ← List.cons_append,
        Set.indicator_of_mem (hmem _ _), ih]

open scoped Classical in
/-- The direct visits to `w`, read on the path from the time one on. -/
def directVisitsFromOne (w : V) (η : ℕ → Option (List V × V)) : ℝ≥0∞ :=
  ∑' n : ℕ, if (∃ σ, η n = some (σ, w)) ∧ (n = 0 ∨ η n = some ([], w)) ∧
    ∀ m, m < n → ∀ y, η m ≠ some ([], y) then 1 else 0

omit [Countable V] in
theorem directVisits_eq (w : V) (ω : ℕ → Option (List V × V)) :
    directVisits w ω = directVisitsFromOne w fun k => ω (1 + k) := by
  classical
  refine tsum_congr fun n => ?_
  simp only [add_comm 1]
  refine if_congr (and_congr Iff.rfl (and_congr Iff.rfl ?_)) rfl rfl
  exact ⟨fun h m hm => h (m + 1) (Nat.succ_pos _) hm, fun h m h0 hm => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    exact h k hm⟩

theorem measurable_directVisitsFromOne (w : V) : Measurable (directVisitsFromOne (V := V) w) := by
  classical
  refine Measurable.tsum fun n => Measurable.ite ?_ measurable_const measurable_const
  have hm : ∀ (n : ℕ) (o : Option (List V × V)), MeasurableSet {ω : ℕ → Option (List V × V) |
    ω n = o} := fun n o => measurable_pi_apply n (measurableSet_singleton _)
  simp only [Set.ofPred_and, Set.ofPred_exists, Set.ofPred_or, Set.ofPred_forall]
  exact (MeasurableSet.iUnion fun σ => hm _ _).inter (((MeasurableSet.const _).union (hm _ _)).inter
    (.iInter fun m => .iInter fun _ => .iInter fun y => (hm _ _).compl))

variable (𝔠) in
/-- The law of the run on stack configurations from any configuration, or stopped. -/
abbrev stackRunFrom (o : Option (List V × V)) : Measure (ℕ → Option (List V × V)) :=
  pathLaw 𝔠.stackKernel isSubstochastic_stackKernel (Measure.dirac o)

theorem lintegral_directVisits_eq (v w : V) (h : ¬𝔠.kind v = .outlet) :
    ∫⁻ ω, directVisits w ω ∂𝔠.stackRun v =
      ∑' j, 𝔠.stackKernel ([], v) j * ∫⁻ η, directVisitsFromOne w η ∂𝔠.stackRunFrom (some j) := by
  simp_rw [directVisits_eq]
  refine (lintegral_pathLaw_shift (isSubstochastic_stackKernel (𝔠 := 𝔠))
    (Measure.dirac (some ([], v))) 1 (F := fun _ η => directVisitsFromOne w η)
    (fun _ => measurable_directVisitsFromOne w) fun _ _ _ => rfl).trans ?_
  have h1 := map_eval_one_pathLaw_dirac (isSubstochastic_stackKernel (𝔠 := 𝔠)) (some ([], v))
  have h2 := lintegral_map (μ := pathLaw 𝔠.stackKernel isSubstochastic_stackKernel
    (Measure.dirac (some ([], v)))) (f := fun o => ∫⁻ η, directVisitsFromOne w η ∂𝔠.stackRunFrom o)
    Measurable.of_discrete (measurable_pi_apply 1)
  rw [← h2, h1, lintegral_stepKernel_some, (𝔠.tsum_stackKernel ([], v)).2 fun h' => h h'.2,
    tsub_self, zero_mul, add_zero]

open scoped Classical in
/-- With no call pending at `z`, the direct visits from the time one on are the one at `z`. -/
theorem lintegral_directVisitsFromOne_nil (z w : V) :
    ∫⁻ η, directVisitsFromOne w η ∂𝔠.stackRunFrom (some ([], z)) = if z = w then 1 else 0 := by
  have h : ∀ᵐ η ∂𝔠.stackRunFrom (some ([], z)), directVisitsFromOne w η =
      if z = w then 1 else 0 := by
    filter_upwards [ae_pathLaw_dirac_eval_zero (𝔠 := 𝔠) (some ([], z))] with η hη
    unfold directVisitsFromOne
    rw [tsum_eq_single 0 fun n hn => if_neg fun h => h.2.2 0 (Nat.pos_of_ne_zero hn) z hη]
    simp [hη]
  rw [lintegral_congr_ae h]
  simp

omit [Countable V] in
open scoped Classical in
/-- Along a path that starts over one pending call, the direct visits to `w` are that at the start
and those at the first time with no call pending. -/
theorem directVisitsFromOne_eq_add {c z w : V} {η : ℕ → Option (List V × V)}
    (hη : η 0 = some ([c], z)) :
    directVisitsFromOne w η = (if z = w then 1 else 0) + ∑' n : ℕ,
      {ω : ℕ → Option (List V × V) |
        ∀ m ≤ n, ∀ b ∈ noPendingConfigs V, ω m ≠ some b}.indicator 1 η *
          if η (n + 1) = some ([], w) then 1 else 0 := by
  unfold directVisitsFromOne
  rw [tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · simp [hη]
  · refine tsum_congr fun n => ?_
    have h1 : (∀ m, m < n + 1 → ∀ y, η m ≠ some ([], y)) ↔
        ∀ m ≤ n, ∀ b ∈ noPendingConfigs V, η m ≠ some b :=
      ⟨fun h m hm b hb => by
        obtain ⟨σ, y⟩ := b
        obtain rfl : σ = [] := hb
        exact h m (Nat.lt_succ_of_le hm) y,
      fun h m hm y => h m (Nat.le_of_lt_succ hm) _ rfl⟩
    rw [Set.indicator_apply, ite_zero_mul_ite_zero, Pi.one_apply, one_mul]
    refine if_congr ?_ rfl rfl
    rw [h1, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.2.2, h.2.1.resolve_left (Nat.succ_ne_zero n)⟩,
      fun h => ⟨⟨_, h.2⟩, Or.inr h.2, h.1⟩⟩

open scoped Classical in
/-- The probability that the run from `z` over the pending call `c` is at `w` with no call pending
at the time `n + 1`, for the first time. -/
theorem lintegral_first_noPending (c z w : V) (n : ℕ) :
    ∫⁻ η, {ω : ℕ → Option (List V × V) | ∀ m ≤ n, ∀ b ∈ noPendingConfigs V, ω m ≠ some b}.indicator
        1 η * (if η (n + 1) = some ([], w) then 1 else 0) ∂𝔠.stackRunFrom (some ([c], z)) =
      (𝔠.stackKernel ^ n • 𝔠.returnsToIndicator c w) ([], z) := by
  let f : Option (List V × V) → ℝ≥0∞ := fun o => if o = some ([], w) then 1 else 0
  refine (lintegral_pathLaw_mul_eval_succ _ _ n
    (g := {ω : ℕ → Option (List V × V) |
      ∀ m ≤ n, ∀ b ∈ noPendingConfigs V, ω m ≠ some b}.indicator 1) (fun ω ω' h => ?_) f).trans ?_
  · rw [Set.indicator_apply, Set.indicator_apply, Pi.one_apply, Pi.one_apply]
    exact if_congr (forall₂_congr fun m hm => by rw [h m hm]) rfl rfl
  have h1 : ∀ o : Option (List V × V), ∫⁻ b, f b ∂stepKernel 𝔠.stackKernel
      isSubstochastic_stackKernel o =
      o.elim 0 (𝔠.stackKernel • (Pi.single ([], w) 1 : List V × V → ℝ≥0∞)) := fun o => by
    cases o with
    | none => rw [stepKernel_none, lintegral_dirac]; simp [f]
    | some a =>
      rw [lintegral_stepKernel_some, Option.elim_some, smul_single_one]
      simp [f]
  simp_rw [h1]
  refine (lintegral_pathLaw_forall_notMem (isSubstochastic_stackKernel (𝔠 := 𝔠))
    (noPendingConfigs V) (a := ([c], z)) (by simp [noPendingConfigs]) n _).trans ?_
  exact taboo_pow_smul_single c w n [] z

open scoped Classical in
theorem measurable_indicator_noPending (w : V) (n : ℕ) :
    Measurable fun η : ℕ → Option (List V × V) =>
      ({ω | ∀ m ≤ n, ∀ b ∈ noPendingConfigs V, ω m ≠ some b}.indicator 1 η : ℝ≥0∞) *
        if η (n + 1) = some ([], w) then 1 else 0 := by
  have hm : ∀ (n : ℕ) (o : Option (List V × V)), MeasurableSet {ω : ℕ → Option (List V × V) |
    ω n = o} := fun n o => measurable_pi_apply n (measurableSet_singleton _)
  refine (measurable_one.indicator ?_).mul
    (Measurable.ite (hm _ _) measurable_const measurable_const)
  simp only [Set.ofPred_forall]
  exact .iInter fun m => .iInter fun _ => .iInter fun b => .iInter fun _ => (hm _ _).compl

open scoped Classical in
/-- From `z` over the pending call `c`, the direct visits to `w` are one where `z` is `w`, and the
probability of returning from `z` by an outlet that `c` returns to `w`. -/
theorem lintegral_directVisitsFromOne_call (c z w : V) :
    ∫⁻ η, directVisitsFromOne w η ∂𝔠.stackRunFrom (some ([c], z)) = (if z = w then 1 else 0) +
      ∑' y, if 𝔠.returnVertex c y = w then 𝔠.returnProb z y else 0 := by
  rw [lintegral_congr_ae ((ae_pathLaw_dirac_eval_zero (𝔠 := 𝔠) (some ([c], z))).mono
      fun η hη => directVisitsFromOne_eq_add hη),
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun n => (measurable_indicator_noPending w n).aemeasurable]
  congr 1
  simp_rw [lintegral_first_noPending, NonnegKernel.smul_apply]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_prod', tsum_eq_single []]
  · refine tsum_congr fun y => ?_
    by_cases hy : 𝔠.kind y = .outlet
    · have h2 : ∑' n, (𝔠.stackKernel ^ n) ([], z) ([], y) = 𝔠.returnProb z y :=
        green_eq_returnProb hy
      rw [h2]
      by_cases hr : 𝔠.returnVertex c y = w <;> simp [returnsToIndicator, hy, hr]
    · have h2 : 𝔠.returnProb z y = 0 := by
        by_contra h3
        exact hy (returnProb_ne_zero_iff.1 h3).kind
      simp [returnsToIndicator, hy, h2]
  · intro σ hσ
    simp [returnsToIndicator, hσ]

/-- **The matrix of the visits counts the direct visits**: at the return probabilities, its entry at
`(v, w)` is the expected number of direct visits to `w` of the run from `v`, at every chain. -/
theorem lintegral_directVisits (v w : V) :
    ∫⁻ ω, directVisits w ω ∂𝔠.stackRun v = 𝔠.visitKernel 𝔠.returnProb v w := by
  classical
  rcases hk : 𝔠.kind v with _ | _ | _
  · have h : ∀ᵐ ω ∂𝔠.stackRun v, directVisits w ω = 0 := by
      filter_upwards [ae_pathLaw_dirac_eval_zero (𝔠 := 𝔠) (some ([], v)),
        ae_pathLaw_eq_none_of_row_eq_zero (isSubstochastic_stackKernel (𝔠 := 𝔠)) ([], v)
          (b := ([], v)) (fun j => by simp [stackKernel, hk])] with ω h0 h1
      refine ENNReal.tsum_eq_zero.2 fun n => if_neg fun h2 => ?_
      obtain ⟨⟨σ, h3⟩, -⟩ := h2
      have := h1 0 h0 n
      rw [show 0 + 1 + n = n + 1 by omega, h3] at this
      cases this
    rw [lintegral_congr_ae h]
    simp [visitKernel, hk]
  · rw [lintegral_directVisits_eq v w (by rw [hk]; exact nofun)]
    refine (NonnegKernel.smul_apply 𝔠.stackKernel
      (fun j => ∫⁻ η, directVisitsFromOne w η ∂𝔠.stackRunFrom (some j)) _).symm.trans ?_
    rw [stackKernel_smul_ordinary hk]
    simp_rw [lintegral_directVisitsFromOne_nil]
    simp [visitKernel, hk]
  · rw [lintegral_directVisits_eq v w (by rw [hk]; exact nofun)]
    refine (NonnegKernel.smul_apply 𝔠.stackKernel
      (fun j => ∫⁻ η, directVisitsFromOne w η ∂𝔠.stackRunFrom (some j)) _).symm.trans ?_
    rw [stackKernel_smul_call hk]
    refine (lintegral_directVisitsFromOne_call v (𝔠.inlet v) w).trans ?_
    simp [visitKernel, hk, eq_comm]

/-! ### The visits of the whole run -/

variable (𝔠) in
/-- **The potential of the matrix of the visits along the pending calls**: at the vertex `v` with
the calls `σ` pending, the potential at `v`, plus, for each outlet, the probability that the run
from `v` returns by it times the same at the return vertex of the innermost pending call. -/
def stackPotential (g : V → ℝ≥0∞) : List V → V → ℝ≥0∞
  | [], v => (𝔠.visitKernel 𝔠.returnProb).potential g v
  | c :: σ, v => (𝔠.visitKernel 𝔠.returnProb).potential g v +
      ∑' y, 𝔠.returnProb v y * stackPotential g σ (𝔠.returnVertex c y)

/-- The potential along the pending calls solves the equation of the visits of the run. -/
theorem stackPotential_step (g : V → ℝ≥0∞) (a : List V × V) :
    g a.2 + (𝔠.stackKernel • fun b => 𝔠.stackPotential g b.1 b.2) a =
      𝔠.stackPotential g a.1 a.2 := by
  classical
  obtain ⟨σ, v⟩ := a
  set E := (𝔠.visitKernel 𝔠.returnProb).potential g with hE
  have hEv : ∀ v, E v = g v + (𝔠.visitKernel 𝔠.returnProb • E) v := fun v =>
    congrFun (potential_eq (𝔠.visitKernel 𝔠.returnProb) g) v
  rcases hk : 𝔠.kind v with _ | _ | _
  · cases σ with
    | nil =>
      rw [stackKernel_smul_outlet_nil hk, add_zero]
      exact ((hEv v).trans (by rw [visitKernel_smul_outlet hk, add_zero])).symm
    | cons c σ =>
      rw [stackKernel_smul_outlet_cons hk]
      simp only [stackPotential, ← hE, returnProb_outlet hk]
      rw [hEv v, visitKernel_smul_outlet hk, add_zero]
      simp
  · rw [stackKernel_smul_ordinary hk]
    cases σ with
    | nil => exact ((hEv v).trans (congrArg _ (visitKernel_smul_ordinary hk E))).symm
    | cons c σ =>
      simp only [stackPotential, ← hE]
      rw [hEv v, visitKernel_smul_ordinary hk, add_assoc]
      congr 1
      simp_rw [mul_add, ENNReal.tsum_add, returnProb_ordinary hk, ← ENNReal.tsum_mul_left,
        ← ENNReal.tsum_mul_right]
      congr 1
      rw [ENNReal.tsum_comm]
      simp_rw [mul_assoc]
  · rw [stackKernel_smul_call hk]
    cases σ with
    | nil =>
      simp only [stackPotential, ← hE]
      rw [hEv v, visitKernel_smul_call hk]
    | cons c σ =>
      simp only [stackPotential, ← hE]
      rw [hEv v, visitKernel_smul_call hk, add_assoc, add_assoc]
      congr 2
      simp_rw [mul_add, ENNReal.tsum_add, returnProb_call hk, ← ENNReal.tsum_mul_left,
        ← ENNReal.tsum_mul_right]
      congr 1
      rw [ENNReal.tsum_comm]
      simp_rw [mul_assoc]

/-- The visits of the run from `z` over one pending call `c` are at least those of the run from `z`
without it, and after its return by `y` those from the return vertex of `y`. -/
theorem potential_stackKernel_append_ge (g : V → ℝ≥0∞) (c z : V) :
    𝔠.stackKernel.potential (fun a => g a.2) ([], z) + ∑' y, 𝔠.returnProb z y *
        𝔠.stackKernel.potential (fun a => g a.2) ([], 𝔠.returnVertex c y) ≤
      𝔠.stackKernel.potential (fun a => g a.2) ([c], z) := by
  classical
  set P := 𝔠.stackKernel.potential (fun a => g a.2) with hP
  let q : List V × V → ℝ≥0∞ := fun a =>
    if a.1 = [] ∧ 𝔠.kind a.2 = .outlet then P ([], 𝔠.returnVertex c a.2) else 0
  have hPv : ∀ a, P a = g a.2 + (𝔠.stackKernel • P) a := fun a =>
    congrFun (potential_eq 𝔠.stackKernel fun a : List V × V => g a.2) a
  have h1 : 𝔠.stackKernel.potential ((fun a => g a.2) + q) ≤ fun a => P (a.1 ++ [c], a.2) := by
    refine potential_le_of_le _ (le_of_eq ?_)
    funext ⟨σ, v⟩
    rw [Pi.add_apply, Pi.add_apply, hPv (σ ++ [c], v), add_assoc]
    congr 1
    rcases hk : 𝔠.kind v with _ | _ | _
    · cases σ with
      | nil =>
        rw [List.nil_append, stackKernel_smul_outlet_cons hk, stackKernel_smul_outlet_nil hk]
        simp [q, hk]
      | cons d σ =>
        rw [List.cons_append, stackKernel_smul_outlet_cons hk, stackKernel_smul_outlet_cons hk]
        simp [q]
    · rw [stackKernel_smul_ordinary hk, stackKernel_smul_ordinary hk]
      simp [q, hk]
    · rw [stackKernel_smul_call hk, stackKernel_smul_call hk]
      simp [q, hk]
  refine le_trans (le_of_eq ?_) (h1 ([], z))
  rw [← green_smul, smul_add, Pi.add_apply, green_smul, ← hP]
  congr 1
  rw [NonnegKernel.smul_apply, ENNReal.tsum_prod', tsum_eq_single []]
  · refine tsum_congr fun y => ?_
    by_cases hy : 𝔠.kind y = .outlet
    · rw [green_eq_returnProb hy]; simp [q, hy]
    · have h2 : 𝔠.returnProb z y = 0 := by
        by_contra h3
        exact hy (returnProb_ne_zero_iff.1 h3).kind
      simp [q, hy, h2]
  · intro σ hσ
    simp [q, hσ]

/-- **The matrix of the visits gives the expected total over the visits of the run**: at every
chain, returning or not, a function `g ≥ 0` of the vertex, summed over all visits of the run from
`v`, has as its expectation the potential of `g` at `v` under the matrix of the visits at the return
probabilities. -/
theorem lintegral_visits_eq_potential_visitKernel (g : V → ℝ≥0∞) (v : V) :
    ∫⁻ ω, ∑' n, (ω n).elim 0 (fun a => g a.2) ∂𝔠.stackRun v =
      (𝔠.visitKernel 𝔠.returnProb).potential g v := by
  rw [stackRun, lintegral_tsum_pathLaw_eval_elim, lintegral_dirac, Option.elim_some]
  refine le_antisymm ?_ ?_
  · exact potential_le_of_le 𝔠.stackKernel (y := fun a => 𝔠.stackPotential g a.1 a.2)
      (fun a => (stackPotential_step g a).le) ([], v)
  · refine potential_le_of_le (𝔠.visitKernel 𝔠.returnProb)
      (y := fun v => 𝔠.stackKernel.potential (fun a => g a.2) ([], v)) (fun v => ?_) v
    have hPv := congrFun (potential_eq 𝔠.stackKernel fun a : List V × V => g a.2) ([], v)
    refine le_trans ?_ hPv.ge
    rw [Pi.add_apply, Pi.add_apply]
    refine add_le_add le_rfl ?_
    rcases hk : 𝔠.kind v with _ | _ | _
    · rw [visitKernel_smul_outlet hk]; exact zero_le
    · rw [visitKernel_smul_ordinary hk, stackKernel_smul_ordinary hk]
    · rw [visitKernel_smul_call hk, stackKernel_smul_call hk]
      exact potential_stackKernel_append_ge g v _

open scoped Classical in
/-- **The expected number of visits to a vertex**: at every chain, returning or not, the expected
number of visits to `w` of the run from `v` is the sum of the entries at `(v, w)` of the powers of
the matrix of the visits at the return probabilities. -/
theorem lintegral_visits_eq_green (v w : V) :
    ∫⁻ ω, ∑' n, (ω n).elim 0 (fun a => if a.2 = w then 1 else 0) ∂𝔠.stackRun v =
      green (𝔠.visitKernel 𝔠.returnProb) v w := by
  refine (lintegral_visits_eq_potential_visitKernel (fun u => if u = w then 1 else 0) v).trans ?_
  rw [green_apply_eq_potential]
  rfl

open scoped Classical in
/-- **The expected number of visits to a vertex, as a charge of the steps**: it is the potential of
the expected charge of a step at the charge that is one at the steps of `w` and zero elsewhere. -/
theorem lintegral_visits_eq_potential_chargePerNode (v w : V) :
    ∫⁻ ω, ∑' n, (ω n).elim 0 (fun a => if a.2 = w then 1 else 0) ∂𝔠.stackRun v =
      (𝔠.visitKernel 𝔠.returnProb).potential (𝔠.vertexSkeleton.chargePerNode
        (fun u _ => if u = w then 1 else 0) 𝔠.vertexLaw.rows) v := by
  refine (lintegral_visits_eq_potential_visitKernel (fun u => if u = w then 1 else 0) v).trans ?_
  refine congrArg (fun d => (𝔠.visitKernel 𝔠.returnProb).potential d v) (funext fun u => ?_)
  exact ((chargePerNode_ruleConst 𝔠.vertexLaw (fun u => if u = w then 1 else 0) u).trans
    (apply_ite _ _ _ _)).symm

/-- **The expected total charge of the run** at a charge of the steps: at every chain, returning or
not, it is the potential of the expected charge of a step under the matrix of the visits at the
return probabilities. Where the chain returns with probability one from every vertex this is the
returning charge, by `RecursiveMarkovChain.returningCharge_eq_potential`. -/
theorem lintegral_stackRunCharge (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) (v : V) :
    ∫⁻ ω, stackRunCharge γ ω ∂𝔠.stackRun v = (𝔠.visitKernel 𝔠.returnProb).potential
      (𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows) v := by
  classical
  rw [← lintegral_visits_eq_potential_visitKernel]
  have hm : ∀ n, Measurable fun ω : ℕ → Option (List V × V) =>
      configStepCharge γ (ω n) (ω (n + 1)) :=
    fun n => (Measurable.of_discrete (f := fun p : Option (List V × V) × Option (List V × V) =>
      configStepCharge γ p.1 p.2)).comp ((measurable_pi_apply (X := fun _ => Option (List V × V))
        n).prodMk (measurable_pi_apply (X := fun _ => Option (List V × V)) (n + 1)))
  have hm' : ∀ n, Measurable fun ω : ℕ → Option (List V × V) => (ω n).elim 0
      (fun a => 𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows a.2) := fun n =>
    (Measurable.of_discrete (f := fun o : Option (List V × V) => o.elim 0
      (fun a => 𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows a.2))).comp
      (measurable_pi_apply n)
  unfold stackRunCharge
  rw [lintegral_tsum fun n => (hm n).aemeasurable, lintegral_tsum fun n => (hm' n).aemeasurable]
  refine tsum_congr fun n => ?_
  refine (lintegral_pathLaw_shift (isSubstochastic_stackKernel (𝔠 := 𝔠))
    (Measure.dirac (some ([], v))) n (F := fun ω η => configStepCharge γ (ω n) (η 1))
    (fun ω => (Measurable.of_discrete (f := configStepCharge γ (ω n))).comp (measurable_pi_apply 1))
    fun ω ω' h => by simp only [h n le_rfl]).trans ?_
  refine lintegral_congr fun ω => ?_
  cases ω n with
  | none => simp [configStepCharge]
  | some a =>
    obtain ⟨σ, u⟩ := a
    rw [Option.elim_some, chargePerNode_apply]
    by_cases hu : 𝔠.kind u = .ordinary
    · have h1 := lintegral_map (μ := pathLaw 𝔠.stackKernel isSubstochastic_stackKernel
        (Measure.dirac (some (σ, u)))) (f := configStepCharge γ (some (σ, u)))
        Measurable.of_discrete (measurable_pi_apply 1)
      rw [← h1, map_eval_one_pathLaw_dirac, lintegral_stepKernel_some]
      have hs : ∑' j, 𝔠.stackKernel (σ, u) j = 1 :=
        (𝔠.tsum_stackKernel (σ, u)).2 fun h' => by rw [hu] at h'; exact nomatch h'.2
      have h0 : (1 - ∑' j, 𝔠.stackKernel (σ, u) j) * configStepCharge γ (some (σ, u)) none = 0 := by
        rw [hs, tsub_self (1 : ℝ≥0∞), zero_mul]
      refine (congrArg (_ + ·) h0).trans ((add_zero _).trans ?_)
      refine (NonnegKernel.smul_apply 𝔠.stackKernel
        (fun j => configStepCharge γ (some (σ, u)) (some j)) _).symm.trans ?_
      rw [stackKernel_smul_ordinary hu]
      simp_rw [vertexLaw_rows_ordinary hu]
      let F : V → ℝ≥0∞ := fun w => 𝔠.transition u w * configStepCharge γ (some (σ, u)) (some (σ, w))
      have hF : ∀ w, F w ≠ 0 → 𝔠.IsVertexStep u w := fun w hw =>
        Or.inl ⟨hu, fun h => hw (by simp only [F]; rw [h, zero_mul])⟩
      refine (tsum_subtype_eq_of_support_subset (s := {w | 𝔠.IsVertexStep u w}) (f := F)
        fun w hw => hF w hw).symm.trans (tsum_congr fun p => ?_)
      exact congrArg (𝔠.transition u p.1 * ·) ((dif_pos hu).trans (dif_pos p.2))
    · have h1 : ∀ o, configStepCharge γ (some (σ, u)) o = γ u ⟨u, Or.inr ⟨hu, rfl⟩⟩ := fun o =>
        dif_neg hu
      simp_rw [h1]
      rw [lintegral_const, measure_univ, mul_one]
      have h2 : ∀ p : 𝔠.vertexSkeleton.Production u, γ u p = γ u ⟨u, Or.inr ⟨hu, rfl⟩⟩ := by
        rintro ⟨w, h | h⟩
        · exact absurd h.1 hu
        · obtain ⟨-, rfl⟩ := h; rfl
      simp_rw [h2]
      rw [ENNReal.tsum_mul_right, 𝔠.vertexLaw.tsum_rows, one_mul]

end RecursiveMarkovChain

end PricedGrammars
