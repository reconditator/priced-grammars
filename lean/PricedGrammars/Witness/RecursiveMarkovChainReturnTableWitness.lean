/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainOfRows
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.RecursiveMarkovChainUnitReturnTableFinite

/-!
# Witnesses for the criterion of return with probability one

A chain on finitely many vertices returns with probability one from every vertex exactly when its
system of equations has a unit return table (a solution zero at the pairs that are not returnable,
with rows summing to one) at which the matrix of the visits has rate (`Matrix.realRadius`) at most
one (`RecursiveMarkovChain.returns_iff_exists_unitReturnTable`). Three chains with rational rows
show how the criterion must be read. A solution that is positive at an outlet by which no run
returns can have rows summing to one and rate one while the chain does not return with probability
one. A chain can have three unit return tables and not return with probability one. The rate read at
the return probabilities, in place of a unit return table, can be one while the chain does not
return with probability one.

## Main definitions

* `RecursiveMarkovChain.SupportClauseWitness.rows`, `RecursiveMarkovChain.MajorityWitness.rows`,
  `RecursiveMarkovChain.TwoCallsWitness.rows` — the rows of the three chains, at variable
  probabilities.

## Main results

* `RecursiveMarkovChain.SupportClauseWitness.exists_solution_of_rate_one` — a chain on five vertices
  with two outlets and a solution of its system of equations, zero off the outlets, with rows
  summing to one and rate one, positive at a pair that is not returnable; the chain does not return
  with probability one.
* `RecursiveMarkovChain.MajorityWitness.exists_three_unitReturnTables` — a chain on seven vertices
  with two outlets and three unit return tables, each of rate above one; the chain does not return
  with probability one.
* `RecursiveMarkovChain.TwoCallsWitness.exists_rate_one_not_returns` — a chain on four vertices with
  one outlet that does not return with probability one, though the matrix of the visits read at its
  return probabilities has rate one.

## Modeling decisions

* The chains are given by their rows (`RecursiveMarkovChain.Rows`) on `Fin n`, with one routine.
  The rate is `Matrix.realRadius` of the real matrix of `RecursiveMarkovChain.visitKernel`.
* The rows and the tables are written at variable probabilities subject to the equation of the first
  vertex, and the rational numbers are put in at the end.
* In the first witness the table is asked to be zero off the outlets of the routine, so that the one
  clause of a unit return table it breaks is the one at the outlets that are not returnable.

## Scope

* Three witnesses, each at one choice of probabilities. No claim is made here on the number of unit
  return tables of a chain in general, nor on the class of chains at which one of the three
  effects occurs.

## Tags

recursive Markov chain, return probability, unit return table, spectral radius, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

/-- The equation `x = p + q x²` at `p + q = 1` has at most one root below one. -/
theorem eq_of_eq_add_mul_sq {p q r x : ℝ} (h : p + q = 1) (hr1 : r < 1) (hr : p + q * r ^ 2 = r)
    (hx : p + q * x ^ 2 = x) (hle : x ≤ r) : x = r := by
  by_contra hne
  have h1 : q * (1 + r) = 1 := by
    have : (1 - r) * (q * (1 + r) - 1) = 0 := by linear_combination h - hr
    rcases mul_eq_zero.1 this with h0 | h0 <;> linarith
  have h2 : q * (x + r) = 1 := by
    have : (x - r) * (q * (x + r) - 1) = 0 := by linear_combination hx - hr
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd (sub_eq_zero.1 h0) hne
    · linarith
  have h3 : q * (1 - x) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.1 h3 with h0 | h0
  · rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  · linarith

/-! ### The support clause is needed -/

namespace SupportClauseWitness

/-- The return vertices of the chain `a → x₁ | c`: `c` returns to `c′` at the outlet `x₁` and to
`x₂` at `x₂`; `c′` returns to the outlet itself. -/
def back : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 2, 4], ![0, 0, 0, 3, 4], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]

/-- The rows of the chain `a → x₁ | c`, the two calls entering at `a`, at the probabilities `p`
and `q`. The vertex `a = 0` is ordinary, `c = 1` and `c′ = 2` are calls, `x₁ = 3` and `x₂ = 4` are
outlets. -/
def rows (p q : ℝ≥0) (h : p + q = 1) : Rows (Fin 5) Unit where
  routine _ := ()
  kind := ![.ordinary, .call, .call, .outlet, .outlet]
  row := ![![0, q, 0, p, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1]]
  inlet _ := 0
  returnVertex := back
  sum_row v := by
    fin_cases v
    · simpa [Fin.sum_univ_five, add_comm] using h
    all_goals simp [Fin.sum_univ_five]
  row_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

/-- The table of the chain `a → x₁ | c` that gives the outlet `x₂`, by which no run from `a`
returns, the rest of every row. -/
def table (r : ℝ) : Fin 5 → Fin 5 → ℝ :=
  ![![0, 0, 0, r, 1 - r], ![0, 0, 0, r ^ 2, 1 - r ^ 2], ![0, 0, 0, r, 1 - r], ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1]]

/-- The table of the return probabilities of the chain `a → x₁ | c` when `a` returns by `x₁` with
probability `r`. -/
def trueTable (r : ℝ) : Fin 5 → Fin 5 → ℝ :=
  ![![0, 0, 0, r, 0], ![0, 0, 0, r ^ 2, 0], ![0, 0, 0, r, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]

variable {p q : ℝ≥0} {h : p + q = 1} {r : ℝ}

/-- The table `table r` solves the system of equations of the chain `a → x₁ | c` at every root `r`
in `[0, 1]` of the equation of `a`. -/
theorem isReturnSolution_table (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr : p + q * r ^ 2 = r) :
    (rows p q h).program.IsReturnSolution fun v x => ENNReal.ofReal (table r v x) := by
  have h' : (p : ℝ) + q = 1 := by exact_mod_cast h
  have h1 : 0 ≤ 1 - r := by linarith
  have h2 : r ^ 2 ≤ 1 := by nlinarith
  refine (rows p q h).isReturnSolution_ofReal (fun v x => ?_) (fun v x hx => ?_)
    (fun v hv x => ?_) (fun x hx => ?_) (fun x hx y hy => ?_) fun c hc x => ?_
  · fin_cases v <;> fin_cases x <;> simp [table, hr0, hr1, h2]
  · have hk : (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) x ≠ .outlet :=
      fun hk => hx ⟨hk, rfl⟩
    fin_cases x <;> first | exact absurd rfl hk | (fin_cases v <;> rfl)
  · change (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) v = _ at hv
    fin_cases v <;> first | exact absurd hv (by decide) | skip
    fin_cases x <;> simp [table, rows, Fin.sum_univ_five] <;> linarith
  · change (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) x = _ at hx
    fin_cases x <;> first | exact absurd hx (by decide) | simp [table]
  · change (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) x = _ at hx
    fin_cases x <;> first | exact absurd hx (by decide) | skip
    all_goals fin_cases y <;> first | exact absurd rfl hy | simp [table]
  · change (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) c = _ at hc
    fin_cases c <;> first | exact absurd hc (by decide) | skip
    all_goals fin_cases x <;> simp [table, rows, back, Fin.sum_univ_five] <;> ring

theorem ret_le_trueTable (hr0 : 0 ≤ r) (hr : p + q * r ^ 2 = r) (v x : Fin 5) :
    (rows p q h).ret v x ≤ trueTable r v x := by
  refine (rows p q h).ret_le (fun v x => ?_) (fun v hv x => ?_) (fun x hx => ?_)
    (fun c hc x => ?_) v x
  · fin_cases v <;> fin_cases x <;> simp [trueTable, hr0]
  · change (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) v = _ at hv
    fin_cases v <;> first | exact absurd hv (by decide) | skip
    fin_cases x <;> simp [trueTable, rows, Fin.sum_univ_five]
    linarith
  · change (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) x = _ at hx
    fin_cases x <;> first | exact absurd hx (by decide) | simp [trueTable]
  · change (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) c = _ at hc
    fin_cases c <;> first | exact absurd hc (by decide) | skip
    all_goals fin_cases x <;> simp [trueTable, rows, back, Fin.sum_univ_five, sq]

theorem ret_zero_four (hr0 : 0 ≤ r) (hr : p + q * r ^ 2 = r) : (rows p q h).ret 0 4 = 0 :=
  le_antisymm (by simpa [trueTable] using ret_le_trueTable (h := h) hr0 hr 0 4)
    ((rows p q h).ret_nonneg _ _)

/-- In the chain `a → x₁ | c` at the probabilities `p`, `q`, the return probability from `a` by `x₁`
is the root `r` in `[0, 1)` of `r = p + q r²`, the equation of `a`. -/
theorem ret_zero_three (hr0 : 0 ≤ r) (hr1 : r < 1) (hr : p + q * r ^ 2 = r) :
    (rows p q h).ret 0 3 = r := by
  have h4 := ret_zero_four (h := h) hr0 hr
  have h3 : (rows p q h).ret 3 3 = 1 := by
    rw [(rows p q h).ret_outlet (v := 3) rfl, if_pos rfl]
  have e0 : (rows p q h).ret 0 3 =
      ∑ w, ((![0, q, 0, p, 0] : Fin 5 → ℝ≥0) w : ℝ) * (rows p q h).ret w 3 :=
    (rows p q h).ret_ordinary (v := 0) rfl 3
  have e1 : (rows p q h).ret 1 3 = ∑ y, (rows p q h).ret 0 y * (rows p q h).ret (back 1 y) 3 :=
    (rows p q h).ret_call (c := 1) rfl 3
  have e2 : (rows p q h).ret 2 3 = ∑ y, (rows p q h).ret 0 y * (rows p q h).ret (back 2 y) 3 :=
    (rows p q h).ret_call (c := 2) rfl 3
  have z : ∀ x : Fin 5,
      (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) x ≠ .outlet →
        (rows p q h).ret 0 x = 0 := fun x hx =>
    (rows p q h).ret_eq_zero_of_kind hx 0
  rw [Fin.sum_univ_five, z 0 (by decide), z 1 (by decide), z 2 (by decide), h4] at e1 e2
  simp only [back, Matrix.cons_val, zero_mul, zero_add, add_zero, h3, mul_one] at e1 e2
  simp only [Fin.sum_univ_five, Matrix.cons_val, h3, e1, e2, NNReal.coe_zero] at e0
  refine eq_of_eq_add_mul_sq (by exact_mod_cast h) hr1 hr ?_
    (by simpa [trueTable] using ret_le_trueTable (h := h) hr0 hr 0 3)
  linear_combination -e0

/-- In the chain `a → x₁ | c` at the probabilities `p`, `q`, the matrix of the visits read at the
table `table r` has rate one, at every root `r` in `[0, 1)` of `r = p + q r²`. -/
theorem realRadius_table (hr0 : 0 ≤ r) (hr1 : r < 1) (hr : p + q * r ^ 2 = r) :
    ((rows p q h).program.visitKernel fun v x =>
      ENNReal.ofReal (table r v x)).toMatrix.realRadius = 1 := by
  have h' : (p : ℝ) + q = 1 := by exact_mod_cast h
  have hp0 : (0 : ℝ) ≤ p := p.2
  have h1 : (q : ℝ) * (1 + r) = 1 := by
    have : (1 - r) * (q * (1 + r) - 1) = 0 := by linear_combination h' - hr
    rcases mul_eq_zero.1 this with h0 | h0 <;> linarith
  have hq0 : (0 : ℝ) < q := by
    refine lt_of_le_of_ne q.2 fun h0 => ?_
    rw [← h0, zero_mul] at h1
    exact zero_ne_one h1
  have hu0 : ∀ v x, 0 ≤ table r v x := fun v x => by
    have h2 : r ^ 2 ≤ 1 := by nlinarith
    fin_cases v <;> fin_cases x <;> simp [table, hr0, hr1.le, h2]
  have key : ∀ e : ℝ, 0 ≤ e →
      ((rows p q h).program.visitKernel fun v x => ENNReal.ofReal (table r v x)).toMatrix.mulVec
        ![(q : ℝ), 1, q, e, e] = ![q + p * e, 1 + (1 - r) * e, q + e, 0, 0] := by
    intro e he
    have hw : ∀ v, 0 ≤ (![(q : ℝ), 1, q, e, e] : Fin 5 → ℝ) v := fun v => by
      fin_cases v <;> simp [he]
    funext v
    fin_cases v
    · refine ((rows p q h).visitKernel_mulVec_ordinary (v := 0) hw rfl).trans ?_
      simp [rows, Fin.sum_univ_five]
    · refine ((rows p q h).visitKernel_mulVec_call (c := 1) hu0 hw rfl).trans ?_
      simp [rows, table, back, Fin.sum_univ_five]
      linear_combination h1
    · refine ((rows p q h).visitKernel_mulVec_call (c := 2) hu0 hw rfl).trans ?_
      simp [rows, table, back, Fin.sum_univ_five]
      ring
    · exact (rows p q h).visitKernel_mulVec_outlet (v := 3) hw rfl
    · exact (rows p q h).visitKernel_mulVec_outlet (v := 4) hw rfl
  refine (rows p q h).realRadius_visitKernel_eq_one (f := ![(q : ℝ), 1, q, 0, 0]) (fun v => ?_)
    (fun h0 => one_ne_zero (congrFun h0 1)) (fun v => ?_) fun σ hσ => ?_
  · fin_cases v <;> simp
  · rw [key 0 le_rfl]
    fin_cases v <;> simp
  · have hq1 : (q : ℝ) ≤ 1 := by linarith
    have he : 0 < (σ - 1) * q / 2 := by have := sub_pos.2 hσ; positivity
    refine ⟨![(q : ℝ), 1, q, (σ - 1) * q / 2, (σ - 1) * q / 2], fun v => ?_, fun v => ?_⟩
    · fin_cases v <;> simp [hq0, hσ]
    · rw [key _ he.le]
      have e1 : p * ((σ - 1) * q / 2) ≤ (σ - 1) * q / 2 :=
        mul_le_of_le_one_left he.le (by linarith)
      have e2 : (1 - r) * ((σ - 1) * q / 2) ≤ (σ - 1) * q / 2 :=
        mul_le_of_le_one_left he.le (by linarith)
      have e3 : (σ - 1) * q ≤ σ - 1 := mul_le_of_le_one_right (by linarith) hq1
      have e4 : 0 < σ * ((σ - 1) * q / 2) := by have := zero_lt_one.trans hσ; positivity
      fin_cases v
      · change q + p * ((σ - 1) * q / 2) < σ * q; linarith
      · change 1 + (1 - r) * ((σ - 1) * q / 2) < σ * 1; linarith
      · change q + (σ - 1) * q / 2 < σ * q; linarith
      · exact e4
      · exact e4

/-- **The support clause is needed**: the chain `a → x₁ | c` at the probabilities `3/10` and `7/10`,
where `c` calls `a` and returns at `x₁` to a second call of `a` and at `x₂` to `x₂`, has a solution
of its system of equations, zero off the outlets, whose rows sum to one and at which the matrix of
the visits has rate one, with row `(3/7, 4/7)` at `a`. No run from `a` returns by `x₂`, the return
probabilities at `a` are `(3/7, 0)`, and the chain does not return with probability one. -/
theorem exists_solution_of_rate_one :
    ∃ (𝔠 : RecursiveMarkovChain (Fin 5) Unit) (t : Fin 5 → Fin 5 → ℝ≥0∞),
      𝔠.IsReturnSolution t ∧ (∀ v x, t v x ≠ 0 → x ∈ 𝔠.outlets (𝔠.routine v)) ∧
      (∀ v, ∑' x, t v x = 1) ∧ (𝔠.visitKernel t).toMatrix.realRadius = 1 ∧
      t 0 3 = ENNReal.ofReal (3 / 7) ∧ t 0 4 = ENNReal.ofReal (4 / 7) ∧
      ¬𝔠.CanReturnBy 0 4 ∧ 𝔠.returnProb 0 3 = ENNReal.ofReal (3 / 7) ∧ 𝔠.returnProb 0 4 = 0 ∧
      ¬∀ v, ∑' x, 𝔠.returnProb v x = 1 := by
  obtain ⟨p, q, h, hp, hq⟩ : ∃ p q : ℝ≥0, p + q = 1 ∧ (p : ℝ) = 3 / 10 ∧ (q : ℝ) = 7 / 10 :=
    ⟨3 / 10, 7 / 10, by rw [← NNReal.coe_inj]; push_cast; norm_num, by push_cast; rfl,
      by push_cast; rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 3 / 7 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; norm_num
  have hr1 : r < 1 := by rw [hr]; norm_num
  have he : p + q * r ^ 2 = r := by rw [hp, hq, hr]; norm_num
  have h4 : (rows p q h).program.returnProb 0 4 = 0 := by
    rw [← Rows.ofReal_ret, ret_zero_four hr0 he, ENNReal.ofReal_zero]
  have h3 : (rows p q h).program.returnProb 0 3 = ENNReal.ofReal r := by
    rw [← Rows.ofReal_ret, ret_zero_three hr0 hr1 he]
  refine ⟨(rows p q h).program, _, isReturnSolution_table hr0 hr1.le he, fun v x hx => ?_,
    fun v => ?_, realRadius_table hr0 hr1 he, ?_, ?_, fun hc => returnProb_ne_zero_iff.2 hc h4,
    hr ▸ h3, h4, fun h1 => ?_⟩
  · refine ⟨show (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) x = .outlet
      from ?_, rfl⟩
    fin_cases x <;> first | rfl | exact absurd (by fin_cases v <;> simp [table]) hx
  · rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ => ?_, ENNReal.ofReal_eq_one]
    · fin_cases v <;> simp [table, Fin.sum_univ_five]
    · have h2 : r ^ 2 ≤ 1 := by nlinarith
      fin_cases v <;> fin_cases x <;> simp [table, hr0, hr1.le, h2]
  · rw [← hr]; rfl
  · rw [show (4 / 7 : ℝ) = 1 - r by rw [hr]; norm_num]; rfl
  · have z : ∀ x : Fin 5,
        (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) x ≠ .outlet →
        (rows p q h).ret 0 x = 0 := fun x hx =>
      (rows p q h).ret_eq_zero_of_kind hx 0
    have h2 := h1 0
    rw [Rows.tsum_returnProb_eq_ofReal, Fin.sum_univ_five, z 0 (by decide), z 1 (by decide),
      z 2 (by decide), ret_zero_three hr0 hr1 he, ret_zero_four hr0 he, ENNReal.ofReal_eq_one] at h2
    linarith

end SupportClauseWitness

/-! ### Unit return tables need not be unique -/

namespace MajorityWitness

/-- The kinds of the seven-vertex chain: `a = 0` is ordinary, `1, 2, 3, 4` are calls, `x₁ = 5` and
`x₂ = 6` are outlets. -/
def kinds : Fin 7 → VertexKind := ![.ordinary, .call, .call, .call, .call, .outlet, .outlet]

/-- The return vertices of the calls of the seven-vertex chain, which count the returns by `x₁` and
by `x₂`: from no return (`1`) to one return by `x₁` (`2`) or by `x₂` (`3`), from there to one return
by each (`4`) or to the outlet returned by twice. -/
def back : Fin 7 → Fin 7 → Fin 7 :=
  ![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 3], ![0, 0, 0, 0, 0, 5, 4],
    ![0, 0, 0, 0, 0, 4, 6], ![0, 0, 0, 0, 0, 5, 6], ![0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0]]

/-- The rows of the seven-vertex chain: `a` steps to the first call with probability `p` and to each
outlet with probability `q`, and every call enters at `a`. -/
def rows (p q : ℝ≥0) (h : p + q + q = 1) : Rows (Fin 7) Unit where
  routine _ := ()
  kind := kinds
  row := ![![0, p, 0, 0, 0, q, q], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1]]
  inlet _ := 0
  returnVertex := back
  sum_row v := by
    fin_cases v
    · simpa [Fin.sum_univ_seven] using h
    all_goals simp [Fin.sum_univ_seven]
  row_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

/-- The table at the probability `r` of returning by `x₁` from `a` in the seven-vertex chain: at the
first call the probability that `x₁` has the majority among three returns. -/
def table (r : ℝ) : Fin 7 → Fin 7 → ℝ :=
  ![![0, 0, 0, 0, 0, r, 1 - r], ![0, 0, 0, 0, 0, r ^ 2 * (3 - 2 * r), 1 - r ^ 2 * (3 - 2 * r)],
    ![0, 0, 0, 0, 0, 1 - (1 - r) ^ 2, (1 - r) ^ 2], ![0, 0, 0, 0, 0, r ^ 2, 1 - r ^ 2],
    ![0, 0, 0, 0, 0, r, 1 - r], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1]]

variable {p q : ℝ≥0} {h : p + q + q = 1} {r : ℝ}

/-- In the seven-vertex chain at the probabilities `p`, `q` with `q ≠ 0`, every vertex that is no
outlet can return by both outlets, and each outlet returns by itself. -/
theorem canReturnBy (hq : q ≠ 0) {v x : Fin 7} (hx : kinds x = .outlet)
    (hv : kinds v ≠ .outlet ∨ v = x) : (rows p q h).program.CanReturnBy v x := by
  have ho : ∀ y, kinds y = .outlet → (rows p q h).program.CanReturnBy y y := fun y hy => .outlet hy
  have ha : ∀ y, kinds y = .outlet → (rows p q h).program.CanReturnBy 0 y := fun y hy => by
    refine .ordinary (w := y) rfl ?_ (ho y hy)
    rw [Rows.program_transition, ENNReal.coe_ne_zero]
    fin_cases y <;> first | exact absurd hy (by decide) | simpa [rows] using hq
  have hc : ∀ c y, kinds c = .call → kinds y = .outlet →
      (rows p q h).program.CanReturnBy (back c y) x → (rows p q h).program.CanReturnBy c x :=
    fun c y hc hy hr => .call hc ⟨hy, rfl⟩ (ha y hy) hr
  have h4 := hc 4 x rfl hx (by
    fin_cases x <;> first | exact absurd hx (by decide) | exact ho _ rfl)
  have h2 : (rows p q h).program.CanReturnBy 2 x := by
    fin_cases x <;> first | exact absurd hx (by decide) | skip
    · exact hc 2 5 rfl rfl (ho 5 rfl)
    · exact hc 2 6 rfl rfl h4
  have h3 : (rows p q h).program.CanReturnBy 3 x := by
    fin_cases x <;> first | exact absurd hx (by decide) | skip
    · exact hc 3 5 rfl rfl h4
    · exact hc 3 6 rfl rfl (ho 6 rfl)
  rcases hv with hv | rfl
  · fin_cases v <;> first | exact absurd rfl hv | skip
    exacts [ha x hx, hc 1 5 rfl rfl h2, h2, h3, h4]
  · exact ho _ hx

/-- In the seven-vertex chain at the probabilities `p`, `q` with `q ≠ 0`, the table at `r` is a unit
return table at every root `r` in `[0, 1]` of the equation `r = p r² (3 − 2 r) + q` of `a`. -/
theorem isUnitReturnTable_table (hq : q ≠ 0) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : p * (r ^ 2 * (3 - 2 * r)) + q = r) :
    (rows p q h).program.IsUnitReturnTable fun v x => ENNReal.ofReal (table r v x) := by
  have h' : (p : ℝ) + q + q = 1 := by exact_mod_cast h
  have h1 : 0 ≤ 1 - r := by linarith
  have h2 : r ^ 2 ≤ 1 := by nlinarith
  have h3 : 0 ≤ r ^ 2 * (3 - 2 * r) := mul_nonneg (sq_nonneg r) (by linarith)
  have h4 : r ^ 2 * (3 - 2 * r) ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg (1 - r)) hr0]
  have h5 : (1 - r) ^ 2 ≤ 1 := by nlinarith
  have hu0 : ∀ v x, 0 ≤ table r v x := fun v x => by
    fin_cases v <;> fin_cases x <;>
      simp [table, hr0, hr1, h2, h3, h4, h5, -sub_nonneg, sub_nonneg.2]
  have hz : ∀ v x, kinds x ≠ .outlet → table r v x = 0 := fun v x hk => by
    fin_cases x <;> first | exact absurd rfl hk | (fin_cases v <;> rfl)
  have ho : ∀ x, kinds x = .outlet → table r x x = 1 := fun x hx => by
    fin_cases x <;> first | exact absurd hx (by decide) | simp [table]
  have ho' : ∀ x, kinds x = .outlet → ∀ y, y ≠ x → table r x y = 0 := fun x hx y hy => by
    fin_cases x <;> first | exact absurd hx (by decide) | skip
    all_goals fin_cases y <;> first | exact absurd rfl hy | simp [table]
  refine ⟨⟨(rows p q h).isReturnSolution_ofReal hu0 (fun v x hx => hz v x fun hk => hx ⟨hk, rfl⟩)
    (fun v hv x => ?_) ho ho' fun c hc x => ?_, fun v x hx => ?_⟩, fun v => ?_⟩
  · change kinds v = _ at hv
    fin_cases v <;> first | exact absurd hv (by decide) | skip
    fin_cases x <;> simp [table, rows, Fin.sum_univ_seven] <;> linarith
  · change kinds c = _ at hc
    fin_cases c <;> first | exact absurd hc (by decide) | skip
    all_goals fin_cases x <;> simp [table, rows, back, Fin.sum_univ_seven] <;> ring
  · have hk : kinds x = .outlet := by
      by_contra hk
      exact hx (by rw [hz v x hk, ENNReal.ofReal_zero])
    exact canReturnBy hq hk (or_iff_not_imp_left.2 fun hv => by
      by_contra hne
      exact hx (by rw [ho' v (not_not.1 hv) x (Ne.symm hne), ENNReal.ofReal_zero]))
  · rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ => hu0 v x, ENNReal.ofReal_eq_one]
    fin_cases v <;> simp [table, Fin.sum_univ_seven]

/-- **Unit return tables need not be unique**: the chain in which `a` steps with probability `8/11`
to a sequence of calls of `a` that returns by the outlet returned by at least twice in three
returns, and with probability `3/22` to each of the two outlets, has unit return tables that return
by `x₁` from `a` with probability `1/4`, `1/2` and `3/4`. The matrix of the visits has rate above
one at each of the three, and the chain does not return with probability one. -/
theorem exists_three_unitReturnTables :
    ∃ (𝔠 : RecursiveMarkovChain (Fin 7) Unit) (t : Fin 3 → Fin 7 → Fin 7 → ℝ≥0∞),
      (∀ i, 𝔠.IsUnitReturnTable (t i)) ∧
      (fun i => t i 0 5) = ![ENNReal.ofReal (1 / 4), ENNReal.ofReal (1 / 2),
        ENNReal.ofReal (3 / 4)] ∧
      (∀ i, 1 < (𝔠.visitKernel (t i)).toMatrix.realRadius) ∧
      ¬∀ v, ∑' x, 𝔠.returnProb v x = 1 := by
  obtain ⟨p, q, h, hp, hq⟩ : ∃ p q : ℝ≥0, p + q + q = 1 ∧ (p : ℝ) = 8 / 11 ∧ (q : ℝ) = 3 / 22 :=
    ⟨8 / 11, 3 / 22, by rw [← NNReal.coe_inj]; push_cast; norm_num, by push_cast; rfl,
      by push_cast; rfl⟩
  have hq0 : q ≠ 0 := fun h0 => by rw [h0] at hq; norm_num at hq
  obtain ⟨r, hr⟩ : ∃ r : Fin 3 → ℝ, r = ![1 / 4, 1 / 2, 3 / 4] := ⟨_, rfl⟩
  have ht : ∀ i, (rows p q h).program.IsUnitReturnTable fun v x =>
      ENNReal.ofReal (table (r i) v x) := fun i => by
    refine isUnitReturnTable_table hq0 ?_ ?_ ?_
    all_goals simp only [hp, hq, hr]; fin_cases i <;> simp <;> norm_num
  have hv : ∀ i, ENNReal.ofReal (table (r i) 0 5) = ENNReal.ofReal (r i) := fun i => rfl
  have hn : ¬∀ v, ∑' x, (rows p q h).program.returnProb v x = 1 :=
    (ht 0).not_returns_of_ne (ht 1) fun h0 => by
      have h1 := congrFun (congrFun h0 0) 5
      rw [hv, hv, ENNReal.ofReal_eq_ofReal_iff] at h1 <;> simp [hr] at *
  refine ⟨(rows p q h).program, fun i v x => ENNReal.ofReal (table (r i) v x), ht, ?_,
    fun i => not_le.1 fun hle => hn ((ht i).returns_iff.2 hle), hn⟩
  funext i
  refine (hv i).trans ?_
  rw [hr]
  fin_cases i <;> rfl

end MajorityWitness

/-! ### The rate is read at the unit return table -/

namespace TwoCallsWitness

/-- The return vertices of the chain `e → c | x`: `c` returns to `c′` and `c′` to the outlet. -/
def back : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 0, 0, 0], ![0, 0, 0, 2], ![0, 0, 0, 3], ![0, 0, 0, 0]]

/-- The rows of the chain `e → c | x`, the two calls entering at `e`, at the probabilities `q`
of the call and `p` of the outlet. The vertex `e = 0` is ordinary, `c = 1` and `c′ = 2` are calls,
`x = 3` is the outlet. -/
def rows (p q : ℝ≥0) (h : p + q = 1) : Rows (Fin 4) Unit where
  routine _ := ()
  kind := ![.ordinary, .call, .call, .outlet]
  row := ![![0, q, 0, p], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  inlet _ := 0
  returnVertex := back
  sum_row v := by
    fin_cases v
    · simpa [Fin.sum_univ_four, add_comm] using h
    all_goals simp [Fin.sum_univ_four]
  row_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

/-- The table of the return probabilities at the probability `r` of returning from `e` in the chain
`e → c | x`. -/
def table (r : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 0, r], ![0, 0, 0, r ^ 2], ![0, 0, 0, r], ![0, 0, 0, 1]]

variable {p q : ℝ≥0} {h : p + q = 1} {r : ℝ}

theorem ret_le_table (hr0 : 0 ≤ r) (hr : p + q * r ^ 2 = r) (v x : Fin 4) :
    (rows p q h).ret v x ≤ table r v x := by
  refine (rows p q h).ret_le (fun v x => ?_) (fun v hv x => ?_) (fun x hx => ?_)
    (fun c hc x => ?_) v x
  · fin_cases v <;> fin_cases x <;> simp [table, hr0]
  · change (![.ordinary, .call, .call, .outlet] : Fin 4 → VertexKind) v = _ at hv
    fin_cases v <;> first | exact absurd hv (by decide) | skip
    fin_cases x <;> simp [table, rows, Fin.sum_univ_four]
    linarith
  · change (![.ordinary, .call, .call, .outlet] : Fin 4 → VertexKind) x = _ at hx
    fin_cases x <;> first | exact absurd hx (by decide) | simp [table]
  · change (![.ordinary, .call, .call, .outlet] : Fin 4 → VertexKind) c = _ at hc
    fin_cases c <;> first | exact absurd hc (by decide) | skip
    all_goals fin_cases x <;> simp [table, rows, back, Fin.sum_univ_four, sq]

/-- In the chain `e → c | x` at the probabilities `p`, `q`, `table r` is the table of the return
probabilities at the root `r` in `[0, 1)` of the equation `r = p + q r²` of `e`. -/
theorem returnProb_eq_table (hr0 : 0 ≤ r) (hr1 : r < 1) (hr : p + q * r ^ 2 = r) :
    (rows p q h).program.returnProb = fun v x => ENNReal.ofReal (table r v x) := by
  have h3 : (rows p q h).ret 3 3 = 1 := by
    rw [(rows p q h).ret_outlet (v := 3) rfl, if_pos rfl]
  have e0 : (rows p q h).ret 0 3 =
      ∑ w, ((![0, q, 0, p] : Fin 4 → ℝ≥0) w : ℝ) * (rows p q h).ret w 3 :=
    (rows p q h).ret_ordinary (v := 0) rfl 3
  have e1 : (rows p q h).ret 1 3 = ∑ y, (rows p q h).ret 0 y * (rows p q h).ret (back 1 y) 3 :=
    (rows p q h).ret_call (c := 1) rfl 3
  have e2 : (rows p q h).ret 2 3 = ∑ y, (rows p q h).ret 0 y * (rows p q h).ret (back 2 y) 3 :=
    (rows p q h).ret_call (c := 2) rfl 3
  have z : ∀ v x : Fin 4,
      (![.ordinary, .call, .call, .outlet] : Fin 4 → VertexKind) x ≠ .outlet →
        (rows p q h).ret v x = 0 := fun v x hx =>
    (rows p q h).ret_eq_zero_of_kind hx v
  rw [Fin.sum_univ_four, z 0 0 (by decide), z 0 1 (by decide), z 0 2 (by decide)] at e1 e2
  simp only [back, Matrix.cons_val, zero_mul, zero_add, h3, mul_one] at e1 e2
  simp only [Fin.sum_univ_four, Matrix.cons_val, h3, e1, e2, NNReal.coe_zero] at e0
  have hx : (rows p q h).ret 0 3 = r := by
    refine eq_of_eq_add_mul_sq (by exact_mod_cast h) hr1 hr ?_
      (by simpa [table] using ret_le_table (h := h) hr0 hr 0 3)
    linear_combination -e0
  rw [e2, hx] at e1
  rw [hx] at e2
  funext v x
  rw [← Rows.ofReal_ret]
  congr 1
  fin_cases x <;> first | (refine (z v _ (by decide)).trans ?_; fin_cases v <;> rfl) | skip
  fin_cases v
  exacts [hx, e1.trans (sq r).symm, e2, h3]

/-- In the chain `e → c | x` at the probabilities `p`, `q`, the matrix of the visits read at the
table `table r` has rate one, at every root `r` in `[0, 1)` of `r = p + q r²`. -/
theorem realRadius_table (hr0 : 0 ≤ r) (hr1 : r < 1) (hr : p + q * r ^ 2 = r) :
    ((rows p q h).program.visitKernel fun v x =>
      ENNReal.ofReal (table r v x)).toMatrix.realRadius = 1 := by
  have h' : (p : ℝ) + q = 1 := by exact_mod_cast h
  have hp0 : (0 : ℝ) ≤ p := p.2
  have h1 : (q : ℝ) * (1 + r) = 1 := by
    have : (1 - r) * (q * (1 + r) - 1) = 0 := by linear_combination h' - hr
    rcases mul_eq_zero.1 this with h0 | h0 <;> linarith
  have hq0 : (0 : ℝ) < q := by
    refine lt_of_le_of_ne q.2 fun h0 => ?_
    rw [← h0, zero_mul] at h1
    exact zero_ne_one h1
  have hu0 : ∀ v x, 0 ≤ table r v x := fun v x => by
    fin_cases v <;> fin_cases x <;> simp [table, hr0]
  have key : ∀ e : ℝ, 0 ≤ e →
      ((rows p q h).program.visitKernel fun v x => ENNReal.ofReal (table r v x)).toMatrix.mulVec
        ![(q : ℝ), 1, q, e] = ![q + p * e, 1, q + r * e, 0] := by
    intro e he
    have hw : ∀ v, 0 ≤ (![(q : ℝ), 1, q, e] : Fin 4 → ℝ) v := fun v => by
      fin_cases v <;> simp [he]
    funext v
    fin_cases v
    · refine ((rows p q h).visitKernel_mulVec_ordinary (v := 0) hw rfl).trans ?_
      simp [rows, Fin.sum_univ_four]
    · refine ((rows p q h).visitKernel_mulVec_call (c := 1) hu0 hw rfl).trans ?_
      simp [rows, table, back, Fin.sum_univ_four]
      linear_combination h1
    · refine ((rows p q h).visitKernel_mulVec_call (c := 2) hu0 hw rfl).trans ?_
      simp [rows, table, back, Fin.sum_univ_four]
    · exact (rows p q h).visitKernel_mulVec_outlet (v := 3) hw rfl
  refine (rows p q h).realRadius_visitKernel_eq_one (f := ![(q : ℝ), 1, q, 0]) (fun v => ?_)
    (fun h0 => one_ne_zero (congrFun h0 1)) (fun v => ?_) fun σ hσ => ?_
  · fin_cases v <;> simp
  · rw [key 0 le_rfl]
    fin_cases v <;> simp
  · have he : 0 < (σ - 1) * q / 2 := by have := sub_pos.2 hσ; positivity
    refine ⟨![(q : ℝ), 1, q, (σ - 1) * q / 2], fun v => ?_, fun v => ?_⟩
    · fin_cases v <;> simp [hq0, hσ]
    · rw [key _ he.le]
      have e1 : p * ((σ - 1) * q / 2) ≤ (σ - 1) * q / 2 :=
        mul_le_of_le_one_left he.le (by linarith)
      have e2 : r * ((σ - 1) * q / 2) ≤ (σ - 1) * q / 2 := mul_le_of_le_one_left he.le hr1.le
      have e4 : 0 < σ * ((σ - 1) * q / 2) := by have := zero_lt_one.trans hσ; positivity
      fin_cases v
      · change q + p * ((σ - 1) * q / 2) < σ * q; linarith
      · change 1 < σ * 1; linarith
      · change q + r * ((σ - 1) * q / 2) < σ * q; linarith
      · exact e4

/-- **The rate is read at the unit return table, not at the return probabilities**: the chain
`e → c | x` at the probabilities `2/3` and `1/3`, where `c` calls `e` and then `e` again, returns
from `e` with probability `1/2`, and the matrix of the visits read at its return probabilities has
rate one. -/
theorem exists_rate_one_not_returns :
    ∃ 𝔠 : RecursiveMarkovChain (Fin 4) Unit,
      (𝔠.visitKernel 𝔠.returnProb).toMatrix.realRadius = 1 ∧
      𝔠.returnProb 0 3 = ENNReal.ofReal (1 / 2) ∧ ¬∀ v, ∑' x, 𝔠.returnProb v x = 1 := by
  obtain ⟨p, q, h, hp, hq⟩ : ∃ p q : ℝ≥0, p + q = 1 ∧ (p : ℝ) = 1 / 3 ∧ (q : ℝ) = 2 / 3 :=
    ⟨1 / 3, 2 / 3, by rw [← NNReal.coe_inj]; push_cast; norm_num, by push_cast; rfl,
      by push_cast; rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / 2 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; norm_num
  have hr1 : r < 1 := by rw [hr]; norm_num
  have he : p + q * r ^ 2 = r := by rw [hp, hq, hr]; norm_num
  have ht := returnProb_eq_table (h := h) hr0 hr1 he
  refine ⟨(rows p q h).program, ?_, ?_, fun h1 => ?_⟩
  · rw [ht]
    exact realRadius_table hr0 hr1 he
  · rw [ht, ← hr]
    rfl
  · have h2 := h1 0
    rw [ht, tsum_fintype, Fin.sum_univ_four] at h2
    simp only [table, Matrix.cons_val, ENNReal.ofReal_zero, zero_add] at h2
    rw [ENNReal.ofReal_eq_one] at h2
    linarith

end TwoCallsWitness

end RecursiveMarkovChain

end PricedGrammars
