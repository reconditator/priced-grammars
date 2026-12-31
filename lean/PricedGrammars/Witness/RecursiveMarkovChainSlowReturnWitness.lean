/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainReturnTail
public import PricedGrammars.Witness.RecursiveMarkovChainPassStopWitness
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.PSeries

/-!
# Return times of chains with infinitely many vertices

A chain on finitely many vertices that returns with probability one has a return time whose tail is
geometric when no class is critical, and is otherwise of a power order fixed by the critical
classes. Two chains on infinitely many vertices, each with one outlet, return with probability one,
with a slower tail.

## Main results

* `RecursiveMarkovChain.SlowReturnWitness.exists_height_zero_slow` — a chain with one outlet that
  returns with probability one, visits no vertex twice, and returns at step `n` or later with
  probability at least `1 / (n + 1)`: its expected return time is infinite and its tail is not
  geometric.
* `RecursiveMarkovChain.SlowReturnWitness.exists_height_one_slow` — a chain with one outlet that
  returns with probability one, whose only class with a cycle is critical, and whose tail times the
  square root of `n` tends to infinity.

## Modeling decisions

* Both chains pass down a sequence of ordinary vertices, the vertex `n` going on with probability
  `a (n + 1) / a n` for a positive decreasing sequence `a` with limit zero. The first leaves it at
  the outlet and has `a n = 1 / (n + 1)`; the second leaves it at a vertex that stops or calls
  itself, each with probability one half, and has `a n = (n + 1) ^ (-1/4)`.
* The class is read off the matrix of the visits at the return probabilities: the vertex and its
  call have the entries `1/2` and `2` between them and zero on the diagonal, so the product around
  the cycle is one.

## Scope

The tails are bounded from below only. The two chains show that the exponents of the return time
of a chain with finitely many vertices are not those of a chain with infinitely many; the order of
their tails is not determined here.

## Tags

recursive Markov chain, return time, tail, critical class, witness
-/

@[expose] public section

noncomputable section

open Filter
open scoped ENNReal NNReal Topology

namespace PricedGrammars

open CountableSkeleton

namespace RecursiveMarkovChain

namespace SlowReturnWitness

/-! ### Passing down a sequence of ordinary vertices -/

section Pass

variable {a : ℕ → ℝ}

/-- The probability of leaving the sequence at the vertex `n`: one minus `a (n + 1) / a n`. The
subtraction is truncated at zero, and the quotient is read as zero where it is negative or
`a n = 0`. -/
def leave (a : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ := 1 - ENNReal.ofReal (a (n + 1) / a n)

theorem leave_le_one (n : ℕ) : leave a n ≤ 1 := tsub_le_self

theorem one_sub_leave (h0 : ∀ n, 0 < a n) (ha : Antitone a) (n : ℕ) :
    1 - leave a n = ENNReal.ofReal (a (n + 1) / a n) :=
  ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.ofReal_le_one.2
    ((div_le_one (h0 n)).2 (ha n.le_succ)))

/-- For a positive decreasing sequence `a` with limit zero, a solution of the equations of the
return along the sequence that is at most one is one. -/
theorem eq_one_of_rec (h0 : ∀ n, 0 < a n) (ha : Antitone a) (hlim : Tendsto a atTop (𝓝 0))
    {r : ℕ → ℝ≥0∞} (hr : ∀ n, r n ≤ 1)
    (hrec : ∀ n, r n = (1 - leave a n) * r (n + 1) + leave a n) (n : ℕ) : r n = 1 := by
  have key : ∀ m n, ENNReal.ofReal (a n) ≤ ENNReal.ofReal (a n) * r n +
      ENNReal.ofReal (a (n + m)) := by
    intro m
    induction m with
    | zero => exact fun n => le_add_self
    | succ m ih =>
      intro n
      have hp : ENNReal.ofReal (a n) * ENNReal.ofReal (a (n + 1) / a n) =
          ENNReal.ofReal (a (n + 1)) := by
        rw [← ENNReal.ofReal_mul (h0 n).le, mul_div_cancel₀ _ (h0 n).ne']
      have h1 : ENNReal.ofReal (a n) =
          ENNReal.ofReal (a (n + 1)) + ENNReal.ofReal (a n) * leave a n := by
        rw [← hp, ← one_sub_leave h0 ha, ← mul_add, tsub_add_cancel_of_le (leave_le_one n), mul_one]
      have h2 := ih (n + 1)
      rw [show n + 1 + m = n + (m + 1) by ring] at h2
      calc ENNReal.ofReal (a n)
          = ENNReal.ofReal (a (n + 1)) + ENNReal.ofReal (a n) * leave a n := h1
        _ ≤ ENNReal.ofReal (a (n + 1)) * r (n + 1) + ENNReal.ofReal (a (n + (m + 1))) +
            ENNReal.ofReal (a n) * leave a n := by gcongr
        _ = ENNReal.ofReal (a n) * r n + ENNReal.ofReal (a (n + (m + 1))) := by
          rw [hrec n, one_sub_leave h0 ha, mul_add, ← mul_assoc, hp]; ring
  have hle : ENNReal.ofReal (a n) ≤ ENNReal.ofReal (a n) * r n := by
    refine ge_of_tendsto' (x := atTop) (f := fun m => ENNReal.ofReal (a n) * r n +
      ENNReal.ofReal (a (n + m))) ?_ fun m => key m n
    have h2 := (ENNReal.tendsto_ofReal (hlim.comp (tendsto_add_atTop_nat n))).const_add
      (ENNReal.ofReal (a n) * r n)
    simpa [Function.comp_def, add_comm] using h2
  refine le_antisymm (hr n) ?_
  have hne : ENNReal.ofReal (a n) ≠ 0 := (ENNReal.ofReal_pos.2 (h0 n)).ne'
  rw [← ENNReal.mul_le_mul_iff_right hne ENNReal.ofReal_ne_top, mul_one]
  exact hle

variable {V Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt} {L : ℕ → V}

omit [Countable V] in
/-- For a positive sequence `a`, passing from the vertex `k` of the sequence to the vertex `k + n`
takes `n` steps and has probability at least `a (k + n) / a k`. Here the vertices `L n` of the
sequence are ordinary vertices of a chain, and `L n` steps to `L (n + 1)` with probability
`a (n + 1) / a n`. -/
theorem le_stackKernel_pow (h0 : ∀ n, 0 < a n) (hL : ∀ n, 𝔠.kind (L n) = .ordinary)
    (hs : ∀ n, 𝔠.transition (L n) (L (n + 1)) = ENNReal.ofReal (a (n + 1) / a n)) (n k : ℕ) :
    ENNReal.ofReal (a (k + n) / a k) ≤ (𝔠.stackKernel ^ n) ([], L k) ([], L (k + n)) := by
  induction n generalizing k with
  | zero => simp [div_self (h0 k).ne']
  | succ n ih =>
    rw [pow_succ', NonnegKernel.mul_apply]
    refine le_trans ?_ (ENNReal.le_tsum ([], L (k + 1)))
    have h1 : 𝔠.stackKernel ([], L k) ([], L (k + 1)) = ENNReal.ofReal (a (k + 1) / a k) := by
      simp [stackKernel, hL k, hs k]
    have h2 := ih (k + 1)
    rw [show k + 1 + n = k + (n + 1) by ring] at h2
    refine le_trans (le_of_eq ?_) (mul_le_mul' h1.ge h2)
    rw [← ENNReal.ofReal_mul (div_nonneg (h0 _).le (h0 _).le)]
    congr 1
    have := (h0 k).ne'
    have := (h0 (k + 1)).ne'
    field_simp

/-- **A lower bound of the tail**: the run from the first vertex of the sequence returns at step `n`
or later with probability at least `a n / a 0`, for a positive sequence `a` and an outlet by which
every vertex of the sequence returns with probability one. Here the vertices `L n` of the sequence
are ordinary vertices of a chain, and `L n` steps to `L (n + 1)` with probability `a (n + 1) / a n`.
-/
theorem le_stackRun_lateReturnPaths (h0 : ∀ n, 0 < a n) (hL : ∀ n, 𝔠.kind (L n) = .ordinary)
    (hs : ∀ n, 𝔠.transition (L n) (L (n + 1)) = ENNReal.ofReal (a (n + 1) / a n)) {x : V}
    (hx : ∀ n, 𝔠.returnProb (L n) x = 1) (n : ℕ) :
    ENNReal.ofReal (a n / a 0) ≤ 𝔠.stackRun (L 0) (𝔠.lateReturnPaths n) := by
  have hc : ∀ n, 𝔠.CanReturnBy (L n) x := fun n =>
    canReturnBy_of_returnProb_ne_zero (by rw [hx n]; exact one_ne_zero)
  rw [stackRun_lateReturnPaths]
  refine le_trans ?_ (ENNReal.le_tsum ⟨x, (hc 0).kind⟩)
  rw [stackRun_lateReturnPathsBy (hc 0)]
  calc ENNReal.ofReal (a n / a 0)
      ≤ (𝔠.stackKernel ^ n) ([], L 0) ([], L (0 + n)) := by
        simpa using le_stackKernel_pow h0 hL hs n 0
    _ = ∑' m, (𝔠.stackKernel ^ n) ([], L 0) ([], L (0 + n)) *
          (𝔠.stackKernel ^ m) ([], L (0 + n)) ([], x) := by
        rw [ENNReal.tsum_mul_left, tsum_stackKernel_pow (hc _), hx, mul_one]
    _ ≤ ∑' m, (𝔠.stackKernel ^ (m + n)) ([], L 0) ([], x) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        rw [add_comm m n, pow_add, NonnegKernel.mul_apply]
        exact ENNReal.le_tsum _

end Pass

/-! ### A chain that visits no vertex twice -/

/-- The sequence `1 / (n + 1)`. -/
def harmonic (n : ℕ) : ℝ := 1 / (n + 1)

theorem harmonic_pos (n : ℕ) : 0 < harmonic n := by unfold harmonic; positivity

theorem antitone_harmonic : Antitone harmonic := fun _ _ h => Nat.one_div_le_one_div h

theorem tendsto_harmonic : Tendsto harmonic atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The pass/stop program whose vertex `n` stops with probability `1 / (n + 2)`. -/
def harmonicPassStop : RecursiveMarkovChain (Option ℕ) Unit :=
  PassStopWitness.passStopProgram (leave harmonic) leave_le_one

theorem returnProb_harmonicPassStop (n : ℕ) : harmonicPassStop.returnProb (some n) none = 1 :=
  eq_one_of_rec harmonic_pos antitone_harmonic tendsto_harmonic
    (r := fun n => harmonicPassStop.returnProb (some n) none) (fun _ => returnProb_le_one _ _)
    (fun n => PassStopWitness.returnProb_some n) n

theorem one_div_le_harmonicPassStop (n : ℕ) : ENNReal.ofReal (1 / (n + 1)) ≤
    harmonicPassStop.stackRun (some 0) (harmonicPassStop.lateReturnPaths n) := by
  have h := le_stackRun_lateReturnPaths (𝔠 := harmonicPassStop) (L := some) harmonic_pos
    (fun _ => rfl) (fun n => ?_) returnProb_harmonicPassStop n
  · simpa [harmonic] using h
  · rw [← one_sub_leave harmonic_pos antitone_harmonic]
    exact (PassStopWitness.transition_some n _).trans (by simp)

/-- **Finitely many vertices are needed for the geometric tail**: a chain with one outlet that
returns with probability one from every vertex, in which no vertex is visited twice, that returns
from its first vertex at step `n` or later with probability at least `1 / (n + 1)`; its expected
return time is infinite, and no geometric sequence bounds the tail. -/
theorem exists_height_zero_slow : ∃ 𝔠 : RecursiveMarkovChain (Option ℕ) Unit,
    𝔠.AtMostOneOutlet ∧ (∀ v, ∑' x, 𝔠.returnProb v x = 1) ∧
    (∀ v k, (𝔠.visitKernel 𝔠.returnProb ^ (k + 1)) v v = 0) ∧
    (∀ n : ℕ, ENNReal.ofReal (1 / (n + 1)) ≤ 𝔠.stackRun (some 0) (𝔠.lateReturnPaths n)) ∧
    ∑' n, 𝔠.stackRun (some 0) (𝔠.lateReturnPaths n) = ⊤ ∧
    ¬ ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ K : ℝ, ∀ n,
      (𝔠.stackRun (some 0) (𝔠.lateReturnPaths n)).toReal ≤ K * r ^ n := by
  have hsum : ∑' n, harmonicPassStop.stackRun (some 0) (harmonicPassStop.lateReturnPaths n) = ⊤ :=
      by
    refine top_unique (le_trans (top_le_iff.2 ?_) (ENNReal.tsum_le_tsum
        one_div_le_harmonicPassStop))
    by_contra h
    have h1 := ENNReal.summable_toReal h
    simp only [ENNReal.toReal_ofReal (Nat.one_div_pos_of_nat (α := ℝ)).le] at h1
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (by simpa using h1))
  refine ⟨harmonicPassStop, fun _ _ hx _ hy => (PassStopWitness.mem_outlets_iff.1 hx).trans
    (PassStopWitness.mem_outlets_iff.1 hy).symm, fun v => ?_, fun v k => ?_,
    one_div_le_harmonicPassStop, hsum, ?_⟩
  · refine (PassStopWitness.tsum_returnProb v).trans ?_
    cases v with
    | none => rw [returnProb_outlet (v := none) rfl, if_pos rfl]
    | some n => exact returnProb_harmonicPassStop n
  · by_contra h
    exact lt_irrefl _ (PassStopWitness.visitKernel_pow_ne_zero k v v h)
  · rintro ⟨r, hr0, hr1, K, hK⟩
    have hs : Summable fun n =>
        (harmonicPassStop.stackRun (some 0) (harmonicPassStop.lateReturnPaths n)).toReal :=
      Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hK
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left K)
    refine hs.tsum_ofReal_ne_top ?_
    simpa only [ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)] using hsum

/-! ### A chain with one critical class -/

/-- The chain `passStopThenCall a`: the vertex `inl n` passes to `inl (n + 1)` or, with probability
`leave a n`, steps to `inr 0`; `inr 0` steps to the outlet `inr 2` or to the call `inr 1`, each with
probability one half; the call enters at `inr 0` and returns there. -/
def passStopThenCall (a : ℕ → ℝ) : RecursiveMarkovChain (ℕ ⊕ Fin 3) Unit where
  routine _ := ()
  kind v := match v with
    | .inl _ => .ordinary
    | .inr 0 => .ordinary
    | .inr 1 => .call
    | .inr 2 => .outlet
  transition v := match v with
    | .inl n => (PMF.ofFintype (fun b : Bool => if b then 1 - leave a n else leave a n)
      (by rw [Fintype.sum_bool]; exact tsub_add_cancel_of_le (leave_le_one n))).map
      fun b => if b then .inl (n + 1) else .inr 0
    | .inr _ => (PMF.ofFintype (fun _ : Bool => (2⁻¹ : ℝ≥0∞))
      (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)).map
      fun b => if b then .inr 1 else .inr 2
  inlet _ := .inr 0
  returnVertex _ _ := .inr 0
  transition_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

variable {a : ℕ → ℝ}

theorem transition_inl (n : ℕ) (w : ℕ ⊕ Fin 3) : (passStopThenCall a).transition (.inl n) w =
    (if w = .inl (n + 1) then 1 - leave a n else 0) + (if w = .inr 0 then leave a n else 0) := by
  change (PMF.map _ _) w = _
  rw [PMF.map_apply, tsum_bool, add_comm]
  simp

theorem transition_zero (w : ℕ ⊕ Fin 3) : (passStopThenCall a).transition (.inr 0) w =
    (if w = .inr 1 then 2⁻¹ else 0) + (if w = .inr 2 then 2⁻¹ else 0) := by
  change (PMF.map _ _) w = _
  rw [PMF.map_apply, tsum_bool, add_comm]
  simp

theorem eq_two_of_kind {x : ℕ ⊕ Fin 3} (h : (passStopThenCall a).kind x = .outlet) : x = .inr 2 :=
    by
  rcases x with n | i
  · exact absurd h (by simp [passStopThenCall])
  · fin_cases i
    · exact absurd h (by simp [passStopThenCall])
    · exact absurd h (by simp [passStopThenCall])
    · rfl

theorem tsum_returnProb_mul (v : ℕ ⊕ Fin 3) (f : ℕ ⊕ Fin 3 → ℝ≥0∞) :
    ∑' x, (passStopThenCall a).returnProb v x * f x = (passStopThenCall a).returnProb v (.inr 2) * f
        (.inr 2) :=
  tsum_eq_single _ fun x hx => by
    rw [returnProb_eq_zero fun h => hx (eq_two_of_kind h.kind), zero_mul]

theorem returnProb_two : (passStopThenCall a).returnProb (.inr 2) (.inr 2) = 1 := by
  rw [returnProb_outlet (𝔠 := passStopThenCall a) (v := Sum.inr 2) rfl, if_pos rfl]

theorem returnProb_one : (passStopThenCall a).returnProb (.inr 1) (.inr 2) =
    (passStopThenCall a).returnProb (.inr 0) (.inr 2) * (passStopThenCall a).returnProb (.inr 0)
        (.inr 2) := by
  rw [returnProb_call (𝔠 := passStopThenCall a) (c := Sum.inr 1) rfl]
  exact tsum_returnProb_mul (.inr 0) fun _ => (passStopThenCall a).returnProb (.inr 0) (.inr 2)

/-- The vertex of the chain `passStopThenCall a` that stops or calls itself returns with probability
one. -/
theorem returnProb_zero : (passStopThenCall a).returnProb (.inr 0) (.inr 2) = 1 := by
  have h : (passStopThenCall a).returnProb (.inr 0) (.inr 2) =
      2⁻¹ * (passStopThenCall a).returnProb (.inr 1) (.inr 2) +
        2⁻¹ * (passStopThenCall a).returnProb (.inr 2) (.inr 2) := by
    conv_lhs => rw [returnProb_ordinary (𝔠 := passStopThenCall a) (v := Sum.inr 0) rfl]
    simp only [transition_zero, add_mul, ite_mul, zero_mul]
    rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq]
  rw [returnProb_one, returnProb_two] at h
  have hne := returnProb_ne_top (𝔠 := passStopThenCall a) (.inr 0) (.inr 2)
  generalize (passStopThenCall a).returnProb (.inr 0) (.inr 2) = y at h hne
  lift y to ℝ≥0 using hne
  have h2 : (y : ℝ) = 2⁻¹ * (y * y) + 2⁻¹ * 1 := by
    have := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_one, ENNReal.coe_toReal] at this
  have h3 : ((y : ℝ) - 1) ^ 2 = 0 := by linear_combination -2 * h2
  have h4 : (y : ℝ) = 1 := by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h3]
  exact_mod_cast h4

theorem returnProb_inl_rec (n : ℕ) : (passStopThenCall a).returnProb (.inl n) (.inr 2) =
    (1 - leave a n) * (passStopThenCall a).returnProb (.inl (n + 1)) (.inr 2) + leave a n := by
  rw [returnProb_ordinary (𝔠 := passStopThenCall a) (v := Sum.inl n) rfl]
  simp only [transition_inl, add_mul, ite_mul, zero_mul]
  rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq, returnProb_zero, mul_one]

theorem returnProb_inl (h0 : ∀ n, 0 < a n) (ha : Antitone a) (hlim : Tendsto a atTop (𝓝 0))
    (n : ℕ) : (passStopThenCall a).returnProb (.inl n) (.inr 2) = 1 :=
  eq_one_of_rec h0 ha hlim (r := fun n => (passStopThenCall a).returnProb (.inl n) (.inr 2))
    (fun _ => returnProb_le_one _ _) returnProb_inl_rec n

/-- In the chain `passStopThenCall a` no vertex of the sequence is visited twice: at every table, a
positive power of the matrix of the visits leads to `inl m` only from some `inl n` with `n < m`. -/
theorem visitKernel_pow_inl {t : ℕ ⊕ Fin 3 → ℕ ⊕ Fin 3 → ℝ≥0∞} (k : ℕ) {v : ℕ ⊕ Fin 3} {m : ℕ}
    (h : ((passStopThenCall a).visitKernel t ^ (k + 1)) v (.inl m) ≠ 0) : ∃ n, v = .inl n ∧ n < m :=
        by
  have h1 : ∀ {v m}, (passStopThenCall a).visitKernel t v (.inl m) ≠ 0 → ∃ n, v = .inl n ∧ n < m :=
      by
    intro v m h
    rcases v with n | i
    · change (passStopThenCall a).transition (.inl n) (.inl m) ≠ 0 at h
      rw [transition_inl] at h
      obtain rfl : m = n + 1 := by by_contra hm; simp [hm] at h
      exact ⟨n, rfl, n.lt_succ_self⟩
    · refine absurd ?_ h
      fin_cases i
      · change (passStopThenCall a).transition (.inr 0) (.inl m) = 0
        rw [transition_zero]; simp
      · simp [visitKernel, passStopThenCall]
      · rfl
  induction k generalizing m with
  | zero => rw [zero_add, pow_one] at h; exact h1 h
  | succ k ih =>
    rw [pow_succ, NonnegKernel.mul_apply] at h
    obtain ⟨u, hu⟩ := not_forall.1 (mt ENNReal.tsum_eq_zero.2 h)
    obtain ⟨n, rfl, hn⟩ := h1 (right_ne_zero_of_mul hu)
    obtain ⟨n', hv, hn'⟩ := ih (left_ne_zero_of_mul hu)
    exact ⟨n', hv, hn'.trans hn⟩

/-- In the chain `passStopThenCall a`, the visits at the vertex that stops or calls itself, and at
its call: the call leads to two visits of the vertex, the vertex to half a visit of the call. -/
theorem visitKernel_loop (i : Fin 3) :
    (passStopThenCall a).visitKernel (passStopThenCall a).returnProb (.inr 0) (.inr i) =
      ![0, 2⁻¹, 2⁻¹] i ∧
    (passStopThenCall a).visitKernel (passStopThenCall a).returnProb (.inr 1) (.inr i) =
      ![2, 0, 0] i ∧
    (passStopThenCall a).visitKernel (passStopThenCall a).returnProb (.inr 2) (.inr i) = 0 := by
  refine ⟨?_, ?_, rfl⟩
  · change (passStopThenCall a).transition (.inr 0) (.inr i) = _
    rw [transition_zero]
    fin_cases i <;> simp
  · have h : (passStopThenCall a).visitKernel (passStopThenCall a).returnProb (.inr 1) (.inr i) =
        (if (Sum.inr i : ℕ ⊕ Fin 3) = .inr 0 then 1 else 0) +
          ∑' y, if (Sum.inr 0 : ℕ ⊕ Fin 3) = .inr i then
            (passStopThenCall a).returnProb (.inr 0) y else 0 := by
      have e : ∀ (p : Prop) (d e : Decidable p) (y : ℝ≥0∞),
          @ite _ p d y 0 = @ite _ p e y 0 := fun p d e y => by congr
      exact congrArg₂ (· + ·) (e _ _ _ _) (tsum_congr fun y => e _ _ _ _)
    rw [h]
    have h1 : ∑' y, (passStopThenCall a).returnProb (.inr 0) y = 1 := by
      simpa [returnProb_zero] using tsum_returnProb_mul (a := a) (.inr 0) fun _ => 1
    fin_cases i
    · simp [h1, one_add_one_eq_two]
    · simp
    · simp

/-- The sequence `(n + 1) ^ (-1/4)`. -/
def quarter (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ)

theorem quarter_pos (n : ℕ) : 0 < quarter n := by unfold quarter; positivity

theorem antitone_quarter : Antitone quarter := fun m n h =>
  Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)

theorem tendsto_quarter : Tendsto quarter atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- **Finitely many vertices are needed for the exponent of the tail**: a chain with one outlet that
returns with probability one from every vertex; no vertex `inl n` is visited twice, and the class of
the vertex `inr 0` and its call `inr 1` is critical, the product of the visits around it being one.
The tail of the return time from `inl 0`, times the square root of `n`, tends to infinity. -/
theorem exists_height_one_slow : ∃ 𝔠 : RecursiveMarkovChain (ℕ ⊕ Fin 3) Unit,
    𝔠.AtMostOneOutlet ∧ (∀ v, ∑' x, 𝔠.returnProb v x = 1) ∧
    (∀ n k, (𝔠.visitKernel 𝔠.returnProb ^ (k + 1)) (.inl n) (.inl n) = 0) ∧
    (∀ i n k, (𝔠.visitKernel 𝔠.returnProb ^ (k + 1)) (.inr i) (.inl n) = 0) ∧
    (∀ i j, 𝔠.visitKernel 𝔠.returnProb (.inr i) (.inr j) =
      !![0, 2⁻¹, 2⁻¹; 2, 0, 0; 0, 0, 0] i j) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) *
      (𝔠.stackRun (.inl 0) (𝔠.lateReturnPaths n)).toReal) atTop atTop := by
  refine ⟨passStopThenCall quarter, fun _ _ hx _ hy => (eq_two_of_kind hx.1).trans
    (eq_two_of_kind hy.1).symm, fun v => ?_, fun n k => ?_, fun i n k => ?_, fun i j => ?_, ?_⟩
  · have h : ∑' x, (passStopThenCall quarter).returnProb v x =
        (passStopThenCall quarter).returnProb v (.inr 2) := by
      simpa using tsum_returnProb_mul (a := quarter) v fun _ => 1
    rw [h]
    rcases v with n | i
    · exact returnProb_inl quarter_pos antitone_quarter tendsto_quarter n
    · fin_cases i
      · exact returnProb_zero
      · exact returnProb_one.trans (by rw [returnProb_zero, one_mul])
      · exact returnProb_two
  · by_contra h
    obtain ⟨m, hm, hlt⟩ := visitKernel_pow_inl k h
    exact hlt.ne (Sum.inl.inj hm).symm
  · by_contra h
    obtain ⟨m, hm, -⟩ := visitKernel_pow_inl k h
    exact Sum.inr_ne_inl hm
  · obtain ⟨h1, h2, h3⟩ := visitKernel_loop (a := quarter) j
    fin_cases i
    · exact h1.trans (by fin_cases j <;> rfl)
    · exact h2.trans (by fin_cases j <;> rfl)
    · exact h3.trans (by fin_cases j <;> rfl)
  · have hle : ∀ n : ℕ, quarter n ≤ ((passStopThenCall quarter).stackRun (.inl 0)
        ((passStopThenCall quarter).lateReturnPaths n)).toReal := by
      intro n
      have h := le_stackRun_lateReturnPaths (𝔠 := passStopThenCall quarter) (L := Sum.inl)
          quarter_pos
        (fun _ => rfl) (fun n => ?_)
        (returnProb_inl quarter_pos antitone_quarter tendsto_quarter) n
      · refine (ENNReal.ofReal_le_iff_le_toReal (MeasureTheory.measure_ne_top _ _)).1 ?_
        simpa [show quarter 0 = 1 by simp [quarter]] using h
      · rw [← one_sub_leave quarter_pos antitone_quarter]
        exact (transition_inl n _).trans (by simp)
    have h8 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(1 / 4) : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by positivity)
    refine tendsto_atTop_mono' _ ?_ h8
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hle n) (by positivity))
    have h3 : (2 * (n : ℝ)) ^ (-(1 / 4) : ℝ) ≤ quarter n :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by positivity))
    rw [Real.mul_rpow two_pos.le hn0.le, mul_left_comm, ← Real.rpow_add hn0]
    norm_num

end SlowReturnWitness

end RecursiveMarkovChain

end PricedGrammars

end
