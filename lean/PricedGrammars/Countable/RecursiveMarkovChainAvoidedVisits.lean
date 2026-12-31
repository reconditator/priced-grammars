/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairSkeleton
import PricedGrammars.Classical.NonnegKernel.AvoidedStates
import PricedGrammars.Classical.NonnegKernel.TabooAction

/-!
# Returning without a visit, and with few pending calls

A run of a recursive Markov chain that returns without visiting a set of vertices is a returning run
of the chain in which the vertices of the set are traps, vertices that step to themselves. A run
that returns with at most `m` calls pending is a returning run of the chain whose vertices carry the
number of calls still allowed. So both probabilities are return probabilities of a second chain.

## Main definitions

* `RecursiveMarkovChain.withTraps` — the chain in which every vertex of a set steps to itself.
* `RecursiveMarkovChain.withCallCount` — the chain on the vertices with a number of calls still
  allowed; a call at the number zero steps to itself.

## Main results

* `RecursiveMarkovChain.stackRun_returnPathsAvoiding` — the probability of returning by an outlet
  with no visit to a set of vertices, from a vertex outside it.
* `RecursiveMarkovChain.stackRun_visitPaths` — from a vertex outside the set from which the chain
  returns with probability one, the probability of ever visiting the set.
* `RecursiveMarkovChain.stackRun_returnPathsPending` — the probability of returning by an outlet
  with at most `m` calls pending at every step.

## Modeling decisions

* A visit is a configuration whose current vertex lies in the set, at any depth of the stack of
  pending calls; the outlet counts as visited when the run returns by it.
* A trap is an ordinary vertex that steps to itself, so a run that comes to it never returns.
* The number of calls pending is the length of the stack of the configuration.

## Scope

Any chain on countably many vertices. The probability of ever visiting a set is stated from a vertex
from which the run returns with probability one. Averages along an infinite run are not treated.

## Tags

recursive Markov chain, avoided set, pending calls, stack of calls, taboo
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace PricedGrammars

namespace RecursiveMarkovChain

open NonnegKernel

variable {V : Type*} {Rt : Type*} (𝔠 : RecursiveMarkovChain V Rt)

/-! ### Returning without visiting a set of vertices -/

open scoped Classical in
/-- **The chain with traps**: every vertex of `W` steps to itself, the others are unchanged. -/
def withTraps (W : Set V) : RecursiveMarkovChain V Rt where
  routine := 𝔠.routine
  kind v := if v ∈ W then .ordinary else 𝔠.kind v
  transition v := if v ∈ W then PMF.pure v else 𝔠.transition v
  inlet := 𝔠.inlet
  returnVertex := 𝔠.returnVertex
  transition_routine v hv v' hv' := by
    by_cases h : v ∈ W
    · rw [if_pos h, PMF.pure_apply] at hv'
      rw [of_not_not fun hne => hv' (if_neg hne)]
    · rw [if_neg h] at hv hv'
      exact 𝔠.transition_routine v hv v' hv'
  returnVertex_routine c hc x hx := by
    have hc' : 𝔠.kind c = .call := by
      by_contra h
      split_ifs at hc
      exact h hc
    have hx' : 𝔠.kind x = .outlet := by
      by_contra h
      split_ifs at hx
      exact h hx
    exact 𝔠.returnVertex_routine c hc' x hx'

/-! ### Returning with few pending calls -/

open scoped Classical in
/-- **The chain with a count of the calls still allowed**: the vertices carry a number, a call
lowers it by one inside the called routine, the return vertex carries the number of the call, and a
call at zero steps to itself. -/
def withCallCount : RecursiveMarkovChain (V × ℕ) (Rt × ℕ) where
  routine v := (𝔠.routine v.1, v.2)
  kind v := if 𝔠.kind v.1 = .call ∧ v.2 = 0 then .ordinary else 𝔠.kind v.1
  transition v := if 𝔠.kind v.1 = .call then PMF.pure v else
    (𝔠.transition v.1).map fun w => (w, v.2)
  inlet c := (𝔠.inlet c.1, c.2 - 1)
  returnVertex c x := (𝔠.returnVertex c.1 x.1, c.2)
  transition_routine v hv v' hv' := by
    by_cases h : 𝔠.kind v.1 = .call
    · rw [if_pos h, PMF.pure_apply] at hv'
      rw [of_not_not fun hne => hv' (if_neg hne)]
    · rw [if_neg fun h' => h h'.1] at hv
      rw [if_neg h] at hv'
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hv')
      exact Prod.ext (𝔠.transition_routine v.1 hv w ((PMF.mem_support_iff _ _).1 hw)) rfl
  returnVertex_routine c hc x hx hr := by
    have hc' : 𝔠.kind c.1 = .call := by
      by_contra h
      split_ifs at hc
      exact h hc
    have hx' : 𝔠.kind x.1 = .outlet := by
      by_contra h
      split_ifs at hx
      exact h hx
    exact Prod.ext (𝔠.returnVertex_routine c.1 hc' x.1 hx' (congrArg Prod.fst hr)) rfl

variable {𝔠}

open scoped Classical in
theorem withTraps_smul {W : Set V} (w : List V × V → ℝ≥0∞)
    (hw : ∀ d : List V × V, d.2 ∈ W → w d = 0)
    (a : List V × V) :
    ((𝔠.withTraps W).stackKernel • w) a = if a.2 ∈ W then 0 else (𝔠.stackKernel • w) a := by
  obtain ⟨σ, v⟩ := a
  split_ifs with h
  · have h : v ∈ W := h
    rw [stackKernel_smul_ordinary (by simp [withTraps, h])]
    refine ENNReal.tsum_eq_zero.2 fun u => ?_
    by_cases hu : u = v
    · rw [hu, hw _ h, mul_zero]
    · simp [withTraps, h, PMF.pure_apply, hu]
  · have h : v ∉ W := h
    have hk : (𝔠.withTraps W).kind v = 𝔠.kind v := if_neg h
    have ht : (𝔠.withTraps W).transition v = 𝔠.transition v := if_neg h
    rcases hv : 𝔠.kind v with _ | _ | _
    · cases σ with
      | nil => rw [stackKernel_smul_outlet_nil (hk.trans hv), stackKernel_smul_outlet_nil hv]
      | cons c σ =>
        rw [stackKernel_smul_outlet_cons (hk.trans hv), stackKernel_smul_outlet_cons hv]; rfl
    · rw [stackKernel_smul_ordinary (hk.trans hv), stackKernel_smul_ordinary hv, ht]
    · rw [stackKernel_smul_call (hk.trans hv), stackKernel_smul_call hv]; rfl

variable [Countable V]

/-- **The runs that return by `x` without a visit to `W`**. -/
def returnPathsAvoiding (W : Set V) (x : V) : Set (ℕ → Option (List V × V)) :=
  {ω | ∃ n, ω n = some ([], x) ∧ ∀ m ≤ n, ∀ c ∈ {c : List V × V | c.2 ∈ W}, ω m ≠ some c}

/-- **The runs that return by `x` with at most `m` calls pending at every step**. -/
def returnPathsPending (m : ℕ) (x : V) : Set (ℕ → Option (List V × V)) :=
  {ω | ∃ n, ω n = some ([], x) ∧ ∀ i ≤ n, ∀ c ∈ {c : List V × V | m < c.1.length}, ω i ≠ some c}

/-- **Returning by the outlet `x` without a visit to `W`**, from a vertex outside `W`, has the
return probability of the chain in which the vertices of `W` are traps. -/
theorem stackRun_returnPathsAvoiding {W : Set V} {v x : V} (hv : v ∉ W) (hx : 𝔠.kind x = .outlet) :
    𝔠.stackRun v (returnPathsAvoiding W x) = (𝔠.withTraps W).returnProb v x := by
  classical
  by_cases hxW : x ∈ W
  · have h1 : (returnPathsAvoiding W x : Set (ℕ → Option (List V × V))) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨n, hn, h⟩ => h n le_rfl ([], x) hxW hn
    have h2 : (𝔠.withTraps W).kind x = .ordinary := if_pos hxW
    rw [h1, measure_empty, returnProb, atOutlet_of_notMem]
    exact fun h => absurd (h2.symm.trans h.1) (by simp)
  have hx' : (𝔠.withTraps W).kind x = .outlet := (if_neg hxW).trans hx
  rw [stackRun, returnPathsAvoiding, pathLaw_exists_eq_forall_notMem isSubstochastic_stackKernel
    {c : List V × V | c.2 ∈ W} (show ([], v) ∉ {c : List V × V | c.2 ∈ W} from hv)
    (by simp [stackKernel, hx]), ← green_eq_returnProb hx']
  refine tsum_congr fun n => ?_
  have h := (pow_smul_eq_taboo_pow_smul (K := 𝔠.stackKernel) (K' := (𝔠.withTraps W).stackKernel)
    {c : List V × V | c.2 ∈ W} {c : List V × V | c.2 ∈ W} id
    (fun w hw d hd => (withTraps_smul w hw d).trans (if_pos hd))
    (fun w hw a ha => (withTraps_smul w hw a).trans ((if_neg ha).trans ?_))
    (u := Pi.single ([], x) 1) (fun d hd => Pi.single_eq_of_ne
      (fun h => hxW (by rw [h] at hd; exact hd)) _) n).2
    ([], v) hv
  · rw [id, smul_single_one] at h
    rw [h]
    exact (smul_single_one _ _ _).symm
  · rw [taboo_smul_eq_smul_indicator_compl]
    refine congrArg (fun w : List V × V → ℝ≥0∞ => (𝔠.stackKernel • w) a) (funext fun i => ?_)
    by_cases hi : i ∈ {c : List V × V | c.2 ∈ W}
    · rw [Set.indicator_of_notMem (by simpa using hi), hw i hi]
    · rw [Set.indicator_of_mem (show i ∈ {c : List V × V | c.2 ∈ W}ᶜ from hi), id]

/-- **The runs that visit `W`**. -/
def visitPaths (W : Set V) : Set (ℕ → Option (List V × V)) :=
  {ω | ∃ n, ∃ c : List V × V, c.2 ∈ W ∧ ω n = some c}

/-- **The probability of ever visiting `W`** from a vertex `v` outside `W` from which the chain
returns with probability one: one minus the probability of returning in the chain in which the
vertices of `W` are traps. -/
theorem stackRun_visitPaths {W : Set V} {v : V} (hv : v ∉ W) (h : ∑' x, 𝔠.returnProb v x = 1) :
    𝔠.stackRun v (visitPaths W) = 1 - ∑' x, (𝔠.withTraps W).returnProb v x := by
  classical
  have hm : ∀ (n : ℕ) (o : Option (List V × V)),
      MeasurableSet {ω : ℕ → Option (List V × V) | ω n = o} := fun n o =>
    measurable_pi_apply n (measurableSet_singleton _)
  have hA : ∀ x, MeasurableSet (returnPathsAvoiding W x : Set (ℕ → Option (List V × V))) := by
    intro x
    simp only [returnPathsAvoiding, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
    exact .iUnion fun n => (hm n _).inter <| .iInter fun m => .iInter fun _ => .iInter fun c =>
      .iInter fun _ => (hm m (some c)).compl
  have hV : MeasurableSet (visitPaths W : Set (ℕ → Option (List V × V))) := by
    simp only [visitPaths, Set.ofPred_exists, Set.ofPred_and]
    exact .iUnion fun n => .iUnion fun c => (MeasurableSet.const _).inter (hm n (some c))
  have hstop : ∀ᵐ ω ∂𝔠.stackRun v, ∀ x : {x // 𝔠.kind x = .outlet}, ∀ n,
      ω n = some ([], x.1) → ∀ k, ω (n + 1 + k) = none := ae_all_iff.2 fun x =>
    ae_pathLaw_eq_none_of_row_eq_zero _ _ (by simp [stackKernel, x.2])
  have hret : ∀ᵐ ω ∂𝔠.stackRun v, ω ∈ 𝔠.returnPaths :=
    (prob_compl_eq_zero_iff measurableSet_returnPaths).2
      ((stackRun_returnPaths_eq_tsum_returnProb v).trans h)
  have hcompl : (visitPaths W : Set (ℕ → Option (List V × V)))ᶜ =ᵐ[𝔠.stackRun v]
      ⋃ x : {x // 𝔠.kind x = .outlet}, returnPathsAvoiding W x.1 := by
    filter_upwards [hstop, hret] with ω h1 h2
    refine propext ⟨fun hω => ?_, fun hω hvis => ?_⟩
    · obtain ⟨x, hx, n, hn⟩ := h2
      exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, n, hn, fun m _ c hc hmc => hω ⟨m, c, hc, hmc⟩⟩
    · obtain ⟨x, n, hn, hav⟩ := Set.mem_iUnion.1 hω
      obtain ⟨m, c, hc, hmc⟩ := hvis
      rcases le_or_gt m n with hmn | hmn
      · exact hav m hmn c hc hmc
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hmn)
        exact absurd (hmc.symm.trans (h1 x n hn k)) (by simp)
  have hdis : Pairwise (Function.onFun (AEDisjoint (𝔠.stackRun v))
      fun x : {x // 𝔠.kind x = .outlet} => returnPathsAvoiding W x.1) := by
    intro x y hxy
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hstop)
    intro hall
    obtain ⟨⟨n, hn, -⟩, ⟨m, hm, -⟩⟩ := hω
    rcases lt_trichotomy n m with hnm | rfl | hnm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hnm)
      exact absurd (hm.symm.trans (hall x n hn k)) (by simp)
    · have := hn.symm.trans hm
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at this
      exact hxy (Subtype.ext this)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hnm)
      exact absurd (hn.symm.trans (hall y m hm k)) (by simp)
  have hsum : 𝔠.stackRun v (visitPaths W)ᶜ = ∑' x, (𝔠.withTraps W).returnProb v x := by
    refine (measure_congr hcompl).trans ?_
    rw [measure_iUnion₀ hdis fun x => (hA x.1).nullMeasurableSet]
    refine (tsum_congr fun x : {x // 𝔠.kind x = .outlet} =>
      stackRun_returnPathsAvoiding hv x.2).trans ?_
    refine tsum_subtype_eq_of_support_subset (f := fun x => (𝔠.withTraps W).returnProb v x)
      (s := {x | 𝔠.kind x = .outlet}) fun x hx => ?_
    by_contra hk
    refine hx (atOutlet_of_notMem _ fun hmem => ?_)
    have h3 : (if x ∈ W then VertexKind.ordinary else 𝔠.kind x) = .outlet := hmem.1
    split_ifs at h3
    exact hk h3
  rw [← hsum, prob_compl_eq_one_sub hV, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

omit [Countable V] in
theorem withCallCount_kind_of_ne_call {v : V} (h : 𝔠.kind v ≠ .call) (k : ℕ) :
    𝔠.withCallCount.kind (v, k) = 𝔠.kind v := if_neg fun h' => h h'.1

/-- The pending calls with the numbers they carry when `m` calls are allowed: the call with `k`
calls below it carries `m − k`, and zero where `k > m`. -/
def countedStack (m : ℕ) : List V → List (V × ℕ)
  | [] => []
  | c :: σ => (c, m - σ.length) :: countedStack m σ

/-- A configuration with the numbers it carries when `m` calls are allowed: the current vertex
carries `m` minus the number of pending calls, and zero where more than `m` are pending. -/
def countedConfig (m : ℕ) (a : List V × V) : List (V × ℕ) × (V × ℕ) :=
  (countedStack m a.1, (a.2, m - a.1.length))

omit [Countable V] in
theorem smul_eq_zero_of_call {w : List (V × ℕ) × (V × ℕ) → ℝ≥0∞}
    (hw : ∀ d ∈ {c : List (V × ℕ) × (V × ℕ) | 𝔠.kind c.2.1 = .call ∧ c.2.2 = 0}, w d = 0) {u : V}
    (hu : 𝔠.kind u = .call) (σ : List (V × ℕ)) {k : ℕ} (hk : k = 0) :
    (𝔠.withCallCount.stackKernel • w) (σ, (u, k)) = 0 := by
  classical
  subst hk
  rw [stackKernel_smul_ordinary (if_pos ⟨hu, rfl⟩)]
  refine ENNReal.tsum_eq_zero.2 fun d => ?_
  by_cases hd : d = (u, 0)
  · rw [hd, hw _ ⟨hu, rfl⟩, mul_zero]
  · rw [show 𝔠.withCallCount.transition (u, 0) = PMF.pure (u, 0) from if_pos hu,
      PMF.pure_apply, if_neg hd, zero_mul]

/-- **Returning by the outlet `x` with at most `m` calls pending at every step** has the return
probability of the chain with a count of the calls still allowed, from the count `m`. -/
theorem stackRun_returnPathsPending (m : ℕ) {v x : V} (hx : 𝔠.kind x = .outlet) :
    𝔠.stackRun v (returnPathsPending m x) = 𝔠.withCallCount.returnProb (v, m) (x, m) := by
  classical
  have hx' : 𝔠.withCallCount.kind (x, m) = .outlet :=
    (withCallCount_kind_of_ne_call (by simp [hx]) m).trans hx
  rw [stackRun, returnPathsPending, pathLaw_exists_eq_forall_notMem isSubstochastic_stackKernel
    {c : List V × V | m < c.1.length} (by simp)
    (by simp [stackKernel, hx]), ← green_eq_returnProb hx']
  refine tsum_congr fun n => ?_
  have h := (pow_smul_eq_taboo_pow_smul (K := 𝔠.stackKernel) (K' := 𝔠.withCallCount.stackKernel)
    {c : List V × V | m < c.1.length}
    {c : List (V × ℕ) × (V × ℕ) | 𝔠.kind c.2.1 = .call ∧ c.2.2 = 0} (countedConfig m)
    ?_ ?_ (u := Pi.single ([], (x, m)) 1)
    (fun d hd => Pi.single_eq_of_ne (fun h => by simp [h, hx] at hd) _) n).2 ([], v) (by simp)
  · change (𝔠.withCallCount.stackKernel ^ n • Pi.single ([], (x, m)) 1) ([], (v, m)) = _ at h
    rw [smul_single_one] at h
    rw [h]
    refine (smul_single_one _ _ _).symm.trans ?_
    refine congrArg (fun w : List V × V → ℝ≥0∞ =>
      (taboo 𝔠.stackKernel {c : List V × V | m < c.1.length} ^ n • w) ([], v)) (funext fun i => ?_)
    obtain ⟨σ, w⟩ := i
    cases σ with
    | nil =>
      by_cases hw : w = x
      · subst hw; simp [countedConfig, countedStack]
      · rw [Pi.single_eq_of_ne (by simpa using hw), Pi.single_eq_of_ne]
        simpa [countedConfig, countedStack] using hw
    | cons c σ =>
      rw [Pi.single_eq_of_ne (by simp), Pi.single_eq_of_ne (by simp [countedConfig, countedStack])]
  · rintro w hw ⟨σ, u, k⟩ ⟨hu, hk⟩
    exact smul_eq_zero_of_call hw hu σ hk
  · rintro w hw ⟨σ, u⟩ ha
    have ha : σ.length ≤ m := not_lt.1 ha
    rw [taboo_smul_eq_smul_indicator_compl]
    rcases hu : 𝔠.kind u with _ | _ | _
    · have hu' : 𝔠.withCallCount.kind (u, m - σ.length) = .outlet :=
        (withCallCount_kind_of_ne_call (by simp [hu]) _).trans hu
      cases σ with
      | nil =>
        exact (stackKernel_smul_outlet_nil hu' _).trans (stackKernel_smul_outlet_nil hu _).symm
      | cons c σ =>
        have hc : σ.length ≤ m := (Nat.le_succ _).trans ha
        refine (stackKernel_smul_outlet_cons hu' _ _ _).trans ?_
        rw [stackKernel_smul_outlet_cons hu, Set.indicator_of_mem (by simpa using hc)]
        rfl
    · have hu' : 𝔠.withCallCount.kind (u, m - σ.length) = .ordinary :=
        (withCallCount_kind_of_ne_call (by simp [hu]) _).trans hu
      refine (stackKernel_smul_ordinary hu' _ _).trans ?_
      rw [stackKernel_smul_ordinary hu, show 𝔠.withCallCount.transition (u, m - σ.length) =
        (𝔠.transition u).map fun w => (w, m - σ.length) from if_neg (by simp [hu])]
      have hmap : ∀ g : V × ℕ → ℝ≥0∞, ∑' d, ((𝔠.transition u).map fun w => (w, m - σ.length)) d *
          g d = ∑' z, 𝔠.transition u z * g (z, m - σ.length) := by
        intro g
        simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun z => ?_
        rw [tsum_eq_single (z, m - σ.length) fun d hd => by rw [if_neg hd, zero_mul], if_pos rfl]
      rw [hmap]
      refine tsum_congr fun z => ?_
      rw [Set.indicator_of_mem (by simpa using ha)]
      rfl
    · rw [stackKernel_smul_call hu]
      rcases ha.eq_or_lt with ha | ha
      · rw [Set.indicator_of_notMem (by simp [ha])]
        exact (smul_eq_zero_of_call hw hu _ (by simp [ha])).trans rfl
      · have hu' : 𝔠.withCallCount.kind (u, m - σ.length) = .call :=
          (if_neg fun h => by have := h.2; dsimp only at this; omega).trans hu
        refine (stackKernel_smul_call hu' _ _).trans ?_
        rw [Set.indicator_of_mem (by simpa using ha)]
        simp [countedConfig, countedStack, withCallCount, Nat.sub_sub]

end RecursiveMarkovChain

end PricedGrammars
