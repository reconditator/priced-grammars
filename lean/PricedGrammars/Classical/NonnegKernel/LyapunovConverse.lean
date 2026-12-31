/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Riesz
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The converse of Foster's criterion for killed nonnegative kernels

Let `K` be a nonnegative kernel on a countable type `ι` with row masses at most one (`K 𝟙 ≤ 𝟙`),
read as a Markov chain killed at rate `1 − (K 𝟙)(i)` at `i`. If the chain is killed almost surely,
`harmonicPart K 𝟙 = inf_n K^n 𝟙 = 0`, then it has a *Lyapunov function*: a function `V` into
`[0, ∞)` with finite sublevel sets `{V ≤ c}` that `K` does not raise, `K V ≤ V`. Together with
Foster's criterion (a Lyapunov function and eventual killing from every state give killing almost
surely) this makes Lyapunov functions a complete certificate of almost-sure killing.

The function is a sum `V = Σ_j h_j` of visiting functions: `h_j` is the least fixed point of the
visiting system `g ↦ max(𝟙_A, K g)` of the complement `A` of a large finite set, which is `1` on
`A`, satisfies `K h_j ≤ h_j`, and is small on a prescribed finite set once that set is far inside
the complement of `A` (the chain, being killed almost surely, rarely travels far).

## Main definitions

* `NonnegKernel.visitSystem K A` — the visiting system `g ↦ max(𝟙_A, K g)` of a set `A`.

## Main results

* `NonnegKernel.exists_lyapunov_of_harmonicPart_one_eq_zero` — at `K 𝟙 ≤ 𝟙` on a countable
  type, `harmonicPart K 𝟙 = 0` gives a finite `V` with finite sublevel sets and `K V ≤ V`.
* `NonnegKernel.iInf_lfp_visitSystem_eq_zero` — at `K 𝟙 ≤ 𝟙` and `harmonicPart K 𝟙 = 0`, for any
  `e : ι → ℕ` the least fixed points of the visiting systems of `{j | k ≤ e j}` tend to `0` at
  every state as `k → ∞` (at an injective `e`, the complements of an increasing sequence of
  finite sets exhausting `ι`).
* Tools: `NonnegKernel.iterate_visitSystem_le`, `NonnegKernel.lfp_visitSystem_le_one`,
  `NonnegKernel.one_le_lfp_visitSystem`, `NonnegKernel.isExcessive_lfp_visitSystem`.

## Modeling decisions

* The chain is the kernel: "killed almost surely" is `harmonicPart K 𝟙 = 0`; no path space is
  built. The visiting system uses `max(𝟙_A, K g)` rather than `𝟙_A + 𝟙_{Aᶜ}·K g`; at row masses at
  most one the two systems have the same least fixed point on the values in `[0, 1]`, and the
  maximum is monotone in `A` with no hypothesis.
* The Lyapunov function takes values in `[0, ∞]`, is finite at every state, and its sublevel sets
  at finite levels are finite: the hypothesis shapes of Foster's criterion
  `NonnegKernel.harmonicPart_one_eq_zero_of_lyapunov`.
* Countability of `ι` is a hypothesis of the converse; on an uncountable type no statement is
  made.

## Scope

* Only existence is proved; the function is not explicit, and no drift of a definite size
  (`K V ≤ V − ε`) is produced, and no bound on the expected killing time is stated.
* The hypothesis `K 𝟙 ≤ 𝟙` is used to bound the visiting functions by one and to pass a
  decreasing limit through `K`.

## References

* J.-F. Mertens, E. Samuel-Cahn and S. Zamir, *Necessary and sufficient conditions for recurrence
  and transience of Markov chains, in terms of inequalities*, J. Appl. Probab. 15 (1978),
  848–851.
* S. Meyn and R. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed., Cambridge 2009,
  Section 8.4.

## Tags

nonnegative kernel, Foster–Lyapunov criterion, converse, killing, hitting probability
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **The visiting system** of a set `A` under a kernel `K`: `g ↦ max(𝟙_A, K g)`. At row masses at
most one its least fixed point is read as the probability that the chain visits `A` at some step
`n ≥ 0` before it is killed. -/
def visitSystem (K : NonnegKernel ι) (A : Set ι) : (ι → ℝ≥0∞) →o (ι → ℝ≥0∞) where
  toFun g := A.indicator 1 ⊔ K • g
  monotone' _ _ h := sup_le_sup_left (smul_mono_right K h) _

theorem visitSystem_apply (K : NonnegKernel ι) (A : Set ι) (g : ι → ℝ≥0∞) :
    visitSystem K A g = A.indicator 1 ⊔ K • g := rfl

/-- The visiting system grows with the set. -/
theorem visitSystem_mono_set (K : NonnegKernel ι) {A A' : Set ι} (h : A ⊆ A') :
    visitSystem K A ≤ visitSystem K A' := fun _ =>
  sup_le_sup_right (Set.indicator_le_indicator_of_subset h fun _ => bot_le) _

/-- **Iterates of the visiting system**: with `Φ` the visiting system of `A`,
`Φ^N(g) ≤ Φ^N(0) + K^N g`. -/
theorem iterate_visitSystem_le (K : NonnegKernel ι) (A : Set ι) (g : ι → ℝ≥0∞) (N : ℕ) :
    (visitSystem K A)^[N] g ≤ (visitSystem K A)^[N] 0 + K ^ N • g := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (pow_succ_smul K N g).2]
    intro i
    calc (visitSystem K A ((visitSystem K A)^[N] g)) i
        ≤ (visitSystem K A ((visitSystem K A)^[N] 0 + K ^ N • g)) i :=
          (visitSystem K A).monotone ih i
      _ ≤ (visitSystem K A ((visitSystem K A)^[N] 0)) i + (K • K ^ N • g) i := by
          simp only [visitSystem_apply, smul_add, Pi.sup_apply, Pi.add_apply]
          exact sup_le (le_add_right le_sup_left) (add_le_add_left le_sup_right _)

/-- At row masses at most one the iterates of the visiting system from `0` are at most one. -/
theorem iterate_visitSystem_zero_le_one {K : NonnegKernel ι} (hK : K • (1 : ι → ℝ≥0∞) ≤ 1)
    (A : Set ι) (N : ℕ) : (visitSystem K A)^[N] 0 ≤ 1 := by
  induction N with
  | zero => exact zero_le_one
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact sup_le (Set.indicator_le_self _ _)
      ((smul_mono_right K ih).trans hK)

/-- At row masses at most one the least fixed point of the visiting system is at most one. -/
theorem lfp_visitSystem_le_one {K : NonnegKernel ι} (hK : K • (1 : ι → ℝ≥0∞) ≤ 1) (A : Set ι) :
    OrderHom.lfp (visitSystem K A) ≤ 1 :=
  OrderHom.lfp_le _ (sup_le (Set.indicator_le_self _ _) hK)

/-- The least fixed point of the visiting system of `A` is at least one on `A`. -/
theorem one_le_lfp_visitSystem (K : NonnegKernel ι) {A : Set ι} {i : ι} (hi : i ∈ A) :
    1 ≤ OrderHom.lfp (visitSystem K A) i := by
  rw [← OrderHom.map_lfp, visitSystem_apply, Pi.sup_apply, Set.indicator_of_mem hi]
  exact le_sup_left

/-- The least fixed point of the visiting system is excessive. -/
theorem isExcessive_lfp_visitSystem (K : NonnegKernel ι) (A : Set ι) :
    IsExcessive K (OrderHom.lfp (visitSystem K A)) :=
  (le_sup_right : K • OrderHom.lfp (visitSystem K A) ≤ visitSystem K A _).trans_eq
    (OrderHom.map_lfp (visitSystem K A))

/-- **The visiting functions of far complements vanish in the limit**: let `K 𝟙 ≤ 𝟙` and
`harmonicPart K 𝟙 = 0`, and let `e : ι → ℕ` be any function. Then the least fixed points of the
visiting systems of `{i | k ≤ e i}` tend to `0` at every state as `k → ∞` (their infimum is `0`). -/
theorem iInf_lfp_visitSystem_eq_zero {K : NonnegKernel ι} (hK : K • (1 : ι → ℝ≥0∞) ≤ 1)
    (hS : harmonicPart K 1 = 0) (e : ι → ℕ) (i : ι) :
    ⨅ k, OrderHom.lfp (visitSystem K {j | k ≤ e j}) i = 0 := by
  set Φ : ℕ → (ι → ℝ≥0∞) →o (ι → ℝ≥0∞) := fun k => visitSystem K {j | k ≤ e j} with hΦ
  have hΦanti : Antitone Φ := fun k k' hkk' =>
    visitSystem_mono_set K fun j (hj : k' ≤ e j) => (hkk'.trans hj : k ≤ e j)
  have hit_anti : ∀ N, Antitone fun k => (Φ k)^[N] 0 := fun N k k' hkk' => by
    induction N with
    | zero => exact le_rfl
    | succ N ih =>
      change (Φ k')^[N + 1] 0 ≤ (Φ k)^[N + 1] 0
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ((Φ k').monotone ih).trans (hΦanti hkk' _)
  -- the iterates from `0` vanish in the limit, by induction on the number of steps
  have hit : ∀ N j, ⨅ k, (Φ k)^[N] 0 j = 0 := by
    intro N
    induction N with
    | zero => intro j; simp
    | succ N ih =>
      intro j
      set m := e j + 1
      refine le_antisymm ?_ bot_le
      have hshift : ⨅ k, (Φ k)^[N + 1] 0 j ≤ ⨅ k, (K • (Φ (k + m))^[N] 0) j := by
        refine le_iInf fun k => (iInf_le _ (k + m)).trans_eq ?_
        rw [Function.iterate_succ_apply', hΦ, visitSystem_apply, Pi.sup_apply,
          Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, m]; omega)]
        exact max_eq_right bot_le
      refine hshift.trans ?_
      have hanti : Antitone fun k => (Φ (k + m))^[N] 0 := fun k k' h =>
        hit_anti N (Nat.add_le_add_right h m)
      have hfin : (K • (Φ (0 + m))^[N] 0) j ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top
          ((smul_mono_right K (iterate_visitSystem_zero_le_one hK _ N)).trans hK j)
      rw [← smul_iInf_apply K hanti j hfin]
      have hzero : (⨅ k, (Φ (k + m))^[N] 0) = 0 := by
        funext j'
        rw [iInf_apply]
        refine le_antisymm ?_ bot_le
        calc ⨅ k, (Φ (k + m))^[N] 0 j' ≤ ⨅ k, (Φ k)^[N] 0 j' :=
              iInf_mono fun k => hit_anti N (Nat.le_add_right k m) j'
          _ = 0 := ih j'
      rw [hzero, smul_zero]
      rfl
  refine le_antisymm ?_ bot_le
  have hS' : harmonicPart K 1 i = 0 := by rw [hS]; rfl
  refine le_trans ?_ hS'.le
  rw [harmonicPart_apply]
  refine le_iInf fun N => ?_
  have hle : ∀ k, OrderHom.lfp (Φ k) i ≤ (Φ k)^[N] 0 i + (K ^ N • (1 : ι → ℝ≥0∞)) i := by
    intro k
    have hfix : (Φ k)^[N] (OrderHom.lfp (Φ k)) = OrderHom.lfp (Φ k) :=
      Function.iterate_fixed (OrderHom.map_lfp (Φ k)) N
    calc OrderHom.lfp (Φ k) i = ((Φ k)^[N] (OrderHom.lfp (Φ k))) i := by rw [hfix]
      _ ≤ ((Φ k)^[N] 0 + K ^ N • OrderHom.lfp (Φ k)) i :=
          iterate_visitSystem_le K _ _ N i
      _ ≤ (Φ k)^[N] 0 i + (K ^ N • (1 : ι → ℝ≥0∞)) i := by
          rw [Pi.add_apply]
          gcongr
          exact smul_mono_right _ (lfp_visitSystem_le_one hK _) i
  calc ⨅ k, OrderHom.lfp (Φ k) i ≤ ⨅ k, ((Φ k)^[N] 0 i + (K ^ N • (1 : ι → ℝ≥0∞)) i) :=
        iInf_mono hle
    _ = (⨅ k, (Φ k)^[N] 0 i) + (K ^ N • (1 : ι → ℝ≥0∞)) i := ENNReal.iInf_add.symm
    _ = (K ^ N • (1 : ι → ℝ≥0∞)) i := by rw [hit N i, zero_add]

/-- **The converse of Foster's criterion**: on a countable type, a kernel of row masses at most
one whose chain is killed almost surely (`harmonicPart K 𝟙 = 0`) has a Lyapunov function: a
finite `V` whose sublevel sets at finite levels are finite and which `K` does not raise. -/
theorem exists_lyapunov_of_harmonicPart_one_eq_zero [Countable ι] {K : NonnegKernel ι}
    (hK : K • (1 : ι → ℝ≥0∞) ≤ 1) (hS : harmonicPart K 1 = 0) :
    ∃ V : ι → ℝ≥0∞, (∀ i, V i ≠ ⊤) ∧ (∀ c, c ≠ ⊤ → {i | V i ≤ c}.Finite) ∧
      K • V ≤ V := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  set h : ℕ → ι → ℝ≥0∞ := fun k => OrderHom.lfp (visitSystem K {j | k ≤ e j}) with hh
  have hanti : Antitone h := fun k k' hkk' => OrderHom.lfp.monotone
    (visitSystem_mono_set K fun j (hj : k' ≤ e j) => (hkk'.trans hj : k ≤ e j))
  have hfinB : ∀ k, {j | e j < k}.Finite := fun k =>
    (Set.finite_lt_nat k).preimage he.injOn
  -- for each `n`, a level `κ n` at which the visiting function is below `2⁻¹ ^ n` on `{e < n}`
  have hchoose : ∀ n, ∃ k, ∀ j ∈ {j | e j < n}, h k j < 2⁻¹ ^ n := by
    intro n
    have hev : ∀ j ∈ {j | e j < n}, ∀ᶠ k in Filter.atTop, h k j < 2⁻¹ ^ n := by
      intro j _
      have h0 : ⨅ k, h k j < 2⁻¹ ^ n := by
        rw [hh, iInf_lfp_visitSystem_eq_zero hK hS e j]
        exact ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n
      obtain ⟨k₀, hk₀⟩ := iInf_lt_iff.1 h0
      exact Filter.eventually_atTop.2 ⟨k₀, fun k hk => (hanti hk j).trans_lt hk₀⟩
    exact ((hfinB n).eventually_all.2 hev).exists
  choose κ hκ using hchoose
  refine ⟨fun i => ∑' n, h (κ n) i, fun i => ?_, fun c hc => ?_, ?_⟩
  · -- finiteness: beyond `n > e i` the terms are below a geometric sequence
    set m := e i + 1
    have hle : ∀ n, h (κ n) i ≤ (if n < m then 1 else 0) + 2⁻¹ ^ n := by
      intro n
      by_cases hn : n < m
      · rw [if_pos hn]
        exact (lfp_visitSystem_le_one hK _ i).trans le_self_add
      · rw [if_neg hn, zero_add]
        exact (hκ n i (by simp only [Set.mem_ofPred_eq, m] at hn ⊢; omega)).le
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_add, ENNReal.tsum_geometric]
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · rw [tsum_eq_sum (s := Finset.range m) fun n hn => by
        rw [if_neg (by simpa using hn)]]
      exact ENNReal.sum_ne_top.2 fun n _ => by split_ifs <;> simp
    · rw [ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
  · -- finite sublevel sets: a state outside the first `m` finite sets has value at least `m`
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hc
    refine (Set.Finite.biUnion (Set.finite_lt_nat m) fun n _ => hfinB (κ n)).subset ?_
    intro i hi
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    by_contra hcon
    push Not at hcon
    have hge : (m : ℝ≥0∞) ≤ ∑' n, h (κ n) i := by
      calc (m : ℝ≥0∞) = ∑ n ∈ Finset.range m, (1 : ℝ≥0∞) := by simp
        _ ≤ ∑ n ∈ Finset.range m, h (κ n) i := Finset.sum_le_sum fun n hn =>
            one_le_lfp_visitSystem K (hcon n (Finset.mem_range.1 hn))
        _ ≤ ∑' n, h (κ n) i := ENNReal.sum_le_tsum _
    exact absurd (hge.trans hi) (not_le.2 hm)
  · -- `K` does not raise a sum of excessive functions
    intro i
    rw [show (fun i => ∑' n, h (κ n) i) = fun i => ∑' n, h (κ n) i from rfl, smul_tsum]
    exact ENNReal.tsum_le_tsum fun n => isExcessive_lfp_visitSystem K _ i

end NonnegKernel
