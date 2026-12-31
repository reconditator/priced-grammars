/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.RecursiveMarkovChain
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius
import PricedGrammars.Countable.RecursiveMarkovChainCriterion
import PricedGrammars.Countable.RecursiveMarkovChainOutcomes
import PricedGrammars.Countable.RecursiveMarkovChainVertexLaw

/-!
# Two recursive Markov chains: a routine that calls itself twice; a chain with no calls

The recursive Markov chain of one routine with the inlet `e`, the outlet `x` and the call vertices
`c₁`, `c₂` (the vertices `0, 1, 2, 3` of `Fin 4`): from `e` the run steps to `c₁` with probability
`pc` and to `x` with probability `1 − pc`; `c₁` calls `e` with return vertex `c₂`, and `c₂` calls
`e` with return vertex `x`. Its vertex skeleton is `e → ⟨c₁⟩ | ⟨x⟩`, `c₁ → ⟨e⟩⟨c₂⟩`,
`c₂ → ⟨e⟩⟨x⟩`, `x → ε`. The probability of returning satisfies `q(c₂) = q(e)`, `q(c₁) = q(e)²`
and `q(e) = (1 − pc) + pc·q(e)²`, whose least root is `min(1, (1 − pc)/pc)`. At `pc = 2/3` the
chain returns with probability `1/2`, and conditioned on returning it is the chain at
`pc = 1/3`. The expected size from `e` is `(2 + 2pc)/(1 − 2pc)` below `pc = 1/2` and infinite
from `1/2` on; it is `8` at `pc = 1/3`, where the chain returns with probability one. The mean
matrix on `{e, c₁, c₂}` has spectral radius the positive root `ρ` of `ρ³ = pc·ρ + pc`, so `ρ = 1`
exactly at `pc = 1/2`, where the chain returns with probability one at infinite expected size.

The pass/stop chain `R_n → ⟨R_{n+1}⟩ | a` at `p_n = 1 − 4^{-(n+1)}`, read as a chain of one routine
with no calls whose ordinary vertices are the rules `R_n` (`some n` in `Option ℕ`) and whose
production `a` is a step to the outlet (`none`): every vertex can finish and every rate of its
vertex law is at most one, yet from `R_0` it returns with probability at most `1/3`. So the
criterion of returning with probability one at finitely many vertices does not carry to
countably many.

## Main definitions

* `RecursiveMarkovChain.SelfCallWitness.chain` — the chain at `pc ∈ [0, 1]`.
* `RecursiveMarkovChain.SelfCallWitness.interiorMatrix` — its mean matrix on `{e, c₁, c₂}`.
* `RecursiveMarkovChain.PassStopChainWitness.chain` — the pass/stop chain with no calls.

## Main results

* `RecursiveMarkovChain.SelfCallWitness.generatingMap_entry`, `…_firstCall`, `…_secondCall`,
  `…_outlet` — the tree system of the vertex law, read off the vertex skeleton.
* `RecursiveMarkovChain.SelfCallWitness.extinctionVector_equations` — `q(c₂) = q(e)`,
  `q(c₁) = q(e)²`, `q(e) = (1 − pc) + pc·q(e)²`.
* `RecursiveMarkovChain.SelfCallWitness.extinctionVector_entry` — `q(e) = min(1, (1 − pc)/pc)`
  for `0 < pc < 1`.
* `RecursiveMarkovChain.SelfCallWitness.conditioned_two_thirds` — at `pc = 2/3`, `q(e) = 1/2` and
  the conditioned law has the rows of the vertex law at `pc = 1/3`.
* `RecursiveMarkovChain.SelfCallWitness.expectedSize_entry_of_lt`,
  `RecursiveMarkovChain.SelfCallWitness.expectedSize_entry_of_le`,
  `RecursiveMarkovChain.SelfCallWitness.third_values` — the expected size from `e`; `8` and
  `q ≡ 1` at `pc = 1/3`.
* `RecursiveMarkovChain.SelfCallWitness.spectralRadius_eq`,
  `RecursiveMarkovChain.SelfCallWitness.spectralRadius_eq_one_iff`,
  `RecursiveMarkovChain.SelfCallWitness.half_values` — the spectral radius of the mean matrix on
  `{e, c₁, c₂}`; it is one exactly at `pc = 1/2`, where `q ≡ 1` and the expected size is infinite.
* `RecursiveMarkovChain.PassStopChainWitness.criterion_breaks` — no call vertex, `q > 0` at every
  vertex, every rate at most one, and `q(R_0) < 1` (indeed `q(R_0) ≤ 1/3`,
  `RecursiveMarkovChain.PassStopChainWitness.extinctionVector_zero_le`).

## Modeling decisions

* The vertices are `Fin 4` (`e = 0`, `c₁ = 1`, `c₂ = 2`, `x = 3`), one routine (`Unit`). The row of
  every vertex is the row of `e` (read only at `e`); `pc` is a real in `[0, 1]`, entered through
  `ENNReal.ofReal`.
* The mean matrix on `{e, c₁, c₂}` is read on `Fin 3` through `Fin.castSucc`.
* The pass/stop chain's row at every vertex is the row of `R_n` with `n` the vertex's index (read
  only at the ordinary vertices); its call fields are junk, there being no call vertex.

## Scope

* Values at the stated parameters only; the chains are witnesses. For the pass/stop chain only the
  bound `q(R_0) ≤ 1/3` is proved, not the value `1 − Π_{n≥1}(1 − 4^{-n})`.

## Tags

witness, recursive Markov chain, vertex law, finishing, expected size, spectral radius
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

namespace SelfCallWitness

open CountableSkeleton

/-- The kinds of the chain that calls itself twice: `e` ordinary, `c₁` and `c₂` call vertices, `x`
the outlet. -/
def kindOf : Fin 4 → VertexKind := ![.ordinary, .call, .call, .outlet]

/-- The row of `e` in the chain that calls itself twice: `c₁` with probability `pc`, `x` with
probability `1 − pc`. -/
def entryRow (pc : ℝ) (h0 : 0 ≤ pc) (h1 : pc ≤ 1) : PMF (Fin 4) :=
  PMF.ofFintype ![0, ENNReal.ofReal pc, 0, ENNReal.ofReal (1 - pc)] (by
    simp [Fin.sum_univ_four, ← ENNReal.ofReal_add h0 (by linarith : (0 : ℝ) ≤ 1 - pc)])

/-- **The chain that calls itself twice**, at `pc ∈ [0, 1]`: `e` steps to `c₁` or `x`; `c₁` calls
`e` and returns to `c₂`; `c₂` calls `e` and returns to `x`. -/
def chain (pc : ℝ) (h0 : 0 ≤ pc) (h1 : pc ≤ 1) : RecursiveMarkovChain (Fin 4) Unit where
  routine _ := ()
  kind := kindOf
  transition _ := entryRow pc h0 h1
  inlet _ := 0
  returnVertex c _ := if c = 1 then 2 else 3
  transition_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

variable {pc : ℝ} {h0 : 0 ≤ pc} {h1 : pc ≤ 1}

theorem mem_outlets : (3 : Fin 4) ∈ (chain pc h0 h1).outlets () := ⟨rfl, rfl⟩

theorem atMostOneOutlet : (chain pc h0 h1).AtMostOneOutlet := by
  intro r x hx y hy
  have hx' : kindOf x = .outlet := hx.1
  have hy' : kindOf y = .outlet := hy.1
  fin_cases x <;> fin_cases y <;> simp_all [kindOf]

theorem entryRow_apply (v : Fin 4) :
    entryRow pc h0 h1 v = ![0, ENNReal.ofReal pc, 0, ENNReal.ofReal (1 - pc)] v := rfl

/-! ### The tree system -/

/-- The generating map `T` of the vertex law of the chain that calls itself twice at the parameter
`pc`, at a vector `s` and the vertex `e`: `T(s)(e) = pc·s(c₁) + (1 − pc)·s(x)`. -/
theorem generatingMap_entry (s : Fin 4 → ℝ≥0∞) :
    (chain pc h0 h1).vertexSkeleton.generatingMap (chain pc h0 h1).vertexLaw.rows s 0 =
      ENNReal.ofReal pc * s 1 + ENNReal.ofReal (1 - pc) * s 3 := by
  rw [generatingMap_vertexLaw_ordinary rfl, tsum_fintype, Fin.sum_univ_four]
  simp [chain, entryRow_apply]

/-- The generating map `T` of the vertex law of the chain that calls itself twice at the parameter
`pc`, at a vector `s` and the vertex `c₁`: `T(s)(c₁) = s(e)·s(c₂)`. -/
theorem generatingMap_firstCall (s : Fin 4 → ℝ≥0∞) :
    (chain pc h0 h1).vertexSkeleton.generatingMap (chain pc h0 h1).vertexLaw.rows s 1 =
      s 0 * s 2 := by
  rw [generatingMap_vertexLaw_call atMostOneOutlet rfl mem_outlets]
  rfl

/-- At `c₂`: `T(s)(c₂) = s(e)·s(x)`. -/
theorem generatingMap_secondCall (s : Fin 4 → ℝ≥0∞) :
    (chain pc h0 h1).vertexSkeleton.generatingMap (chain pc h0 h1).vertexLaw.rows s 2 =
      s 0 * s 3 := by
  rw [generatingMap_vertexLaw_call atMostOneOutlet rfl mem_outlets]
  rfl

/-- The generating map `T` of the vertex law of the chain that calls itself twice at the parameter
`pc`, at a vector `s` and the vertex `x`: `T(s)(x) = 1`. -/
theorem generatingMap_outlet (s : Fin 4 → ℝ≥0∞) :
    (chain pc h0 h1).vertexSkeleton.generatingMap (chain pc h0 h1).vertexLaw.rows s 3 = 1 :=
  generatingMap_vertexLaw_outlet rfl s

/-! ### Returning -/

/-- The finishing probabilities of the vertex law of the chain that calls itself twice at `pc` (the
probability of returning). -/
abbrev q (pc : ℝ) (h0 : 0 ≤ pc) (h1 : pc ≤ 1) : Fin 4 → ℝ≥0∞ :=
  (chain pc h0 h1).vertexSkeleton.extinctionVector (chain pc h0 h1).vertexLaw.rows

theorem q_fixed (v : Fin 4) :
    (chain pc h0 h1).vertexSkeleton.generatingMap (chain pc h0 h1).vertexLaw.rows
      (q pc h0 h1) v = q pc h0 h1 v :=
  congrFun (generatingMap_extinctionVector _) v

/-- **The equations of returning** for the chain that calls itself twice, `q` the finishing
probabilities of its vertex law: `q(x) = 1`, `q(c₂) = q(e)`, `q(c₁) = q(e)²` and
`q(e) = (1 − pc) + pc·q(e)²`. -/
theorem extinctionVector_equations :
    q pc h0 h1 3 = 1 ∧ q pc h0 h1 2 = q pc h0 h1 0 ∧ q pc h0 h1 1 = q pc h0 h1 0 ^ 2 ∧
      q pc h0 h1 0 = ENNReal.ofReal (1 - pc) + ENNReal.ofReal pc * q pc h0 h1 0 ^ 2 := by
  have h3 : q pc h0 h1 3 = 1 := by rw [← q_fixed, generatingMap_outlet]
  have h2 : q pc h0 h1 2 = q pc h0 h1 0 := by rw [← q_fixed, generatingMap_secondCall, h3, mul_one]
  have h1' : q pc h0 h1 1 = q pc h0 h1 0 ^ 2 := by
    rw [← q_fixed, generatingMap_firstCall, h2, sq]
  refine ⟨h3, h2, h1', ?_⟩
  conv_lhs => rw [← q_fixed, generatingMap_entry, h1', h3]
  ring

/-- **The least root**: for `0 < pc < 1`, the probability `q(e)` of returning from `e` in the chain
that calls itself twice is given by `q(e) = min(1, (1 − pc)/pc)`. -/
theorem extinctionVector_entry (hp : 0 < pc) (hp1 : pc < 1) :
    q pc h0 h1 0 = ENNReal.ofReal (min 1 ((1 - pc) / pc)) := by
  set r := min 1 ((1 - pc) / pc) with hr
  have hr0 : 0 ≤ r := le_min zero_le_one (div_nonneg (by linarith) hp.le)
  have hroot : pc * r ^ 2 + (1 - pc) = r := by
    rcases min_choice 1 ((1 - pc) / pc) with h | h <;> rw [hr, h]
    · ring
    · field_simp; ring
  -- the upper bound: a supersolution with `r` at `e`
  set s : Fin 4 → ℝ≥0∞ := ![ENNReal.ofReal r, ENNReal.ofReal (r ^ 2), ENNReal.ofReal r, 1]
    with hs
  have hsup : (chain pc h0 h1).vertexSkeleton.generatingMap (chain pc h0 h1).vertexLaw.rows s ≤
      s := by
    intro v
    match v with
    | 0 =>
      rw [generatingMap_entry]
      simp only [hs, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, mul_one]
      rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_add (by positivity) (by linarith), hroot]
    | 1 =>
      rw [generatingMap_firstCall]
      simp only [hs, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
      rw [← ENNReal.ofReal_mul hr0, sq]
    | 2 =>
      rw [generatingMap_secondCall]
      simp [hs]
    | 3 =>
      rw [generatingMap_outlet]
      simp [hs]
  have hle : q pc h0 h1 0 ≤ ENNReal.ofReal r := extinctionVector_le_of_generatingMap_le hsup 0
  -- the lower bound: `q(e)` is a root in `[0, 1]`
  obtain ⟨-, -, -, heq⟩ := extinctionVector_equations (pc := pc) (h0 := h0) (h1 := h1)
  have hfin : q pc h0 h1 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  set t := (q pc h0 h1 0).toReal with ht
  have hqt : q pc h0 h1 0 = ENNReal.ofReal t := (ENNReal.ofReal_toReal hfin).symm
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  rw [hqt, ← ENNReal.ofReal_pow ht0, ← ENNReal.ofReal_mul h0,
    ← ENNReal.ofReal_add (by linarith) (by positivity),
    ENNReal.ofReal_eq_ofReal_iff ht0 (by nlinarith)] at heq
  have htr : t ≤ r := (ENNReal.ofReal_le_ofReal_iff hr0).1 (hqt ▸ hle)
  have hrt : r ≤ t := by
    have hfac : (t - 1) * (pc * t - (1 - pc)) = 0 := by nlinarith
    rcases mul_eq_zero.1 hfac with h | h
    · rw [hr]; exact min_le_of_left_le (by linarith)
    · rw [hr]; refine min_le_of_right_le (le_of_eq ?_)
      field_simp; linarith
  rw [hqt, le_antisymm htr hrt]

/-! ### The mean matrix -/

/-- The mean matrix of the vertex law of the chain that calls itself twice. -/
abbrev M (pc : ℝ) (h0 : 0 ≤ pc) (h1 : pc ≤ 1) : NonnegKernel (Fin 4) :=
  (chain pc h0 h1).vertexSkeleton.meanMatrix (chain pc h0 h1).vertexLaw.rows

theorem M_entry (w : Fin 4) : M pc h0 h1 0 w = entryRow pc h0 h1 w :=
  meanMatrix_vertexLaw_ordinary rfl w

theorem M_call {c : Fin 4} (hc : kindOf c = .call) (w : Fin 4) :
    M pc h0 h1 c w = ((Finsupp.single 0 1 + Finsupp.single (if c = 1 then 2 else 3) 1 :
      Fin 4 →₀ ℕ) w : ℝ≥0∞) := by
  rw [M, meanMatrix_vertexLaw_of_not_ordinary (by change kindOf c ≠ _; rw [hc]; decide),
    vertexMult]
  simp only [show (chain pc h0 h1).kind c = .call from hc]
  rw [callReturnMult_eq_of_mem atMostOneOutlet mem_outlets]
  rfl

theorem M_outlet (w : Fin 4) : M pc h0 h1 3 w = 0 := by
  rw [M, meanMatrix_vertexLaw_of_not_ordinary (by change kindOf 3 ≠ _; decide), vertexMult]
  simp [chain, kindOf]

/-- The mean matrix `M` of the chain that calls itself twice acting on a vector `y`:
`(M y)(e) = pc·y(c₁) + (1 − pc)·y(x)`, `(M y)(c₁) = y(e) + y(c₂)`, `(M y)(c₂) = y(e) + y(x)`,
`(M y)(x) = 0`. -/
theorem M_smul (y : Fin 4 → ℝ≥0∞) :
    (M pc h0 h1 • y) 0 = ENNReal.ofReal pc * y 1 + ENNReal.ofReal (1 - pc) * y 3 ∧
      (M pc h0 h1 • y) 1 = y 0 + y 2 ∧ (M pc h0 h1 • y) 2 = y 0 + y 3 ∧
      (M pc h0 h1 • y) 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [NonnegKernel.smul_apply, tsum_fintype, Fin.sum_univ_four]
  · simp [M_entry, entryRow_apply]
  · simp [M_call (c := 1) rfl]
  · simp [M_call (c := 2) rfl]
  · simp [M_outlet]

/-! ### The expected size -/

/-- The expected size of the vertex law of the chain that calls itself twice. -/
abbrev size (pc : ℝ) (h0 : 0 ≤ pc) (h1 : pc ≤ 1) : Fin 4 → ℝ≥0∞ :=
  (chain pc h0 h1).vertexSkeleton.expectedSize (chain pc h0 h1).vertexLaw.rows

/-- The expected size `y(e)` from `e` in the chain that calls itself twice satisfies
`y(e) = (2 + 2pc) + 2pc·y(e)`. -/
theorem size_entry_eq :
    size pc h0 h1 0 = ENNReal.ofReal (2 + 2 * pc) + ENNReal.ofReal (2 * pc) * size pc h0 h1 0 := by
  have hpot := NonnegKernel.potential_eq (M pc h0 h1) 1
  have hy : ∀ v, size pc h0 h1 v = 1 + (M pc h0 h1 • size pc h0 h1) v := fun v =>
    congrFun hpot v
  obtain ⟨m0, m1, m2, m3⟩ := M_smul (pc := pc) (h0 := h0) (h1 := h1) (size pc h0 h1)
  have y3 : size pc h0 h1 3 = 1 := by rw [hy, m3, add_zero]
  have y2 : size pc h0 h1 2 = 1 + (size pc h0 h1 0 + 1) := by rw [hy, m2, y3]
  have y1 : size pc h0 h1 1 = 1 + (size pc h0 h1 0 + (1 + (size pc h0 h1 0 + 1))) := by
    rw [hy, m1, y2]
  have hp : ENNReal.ofReal pc + ENNReal.ofReal (1 - pc) = 1 := by
    rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  have h2 : ENNReal.ofReal (2 + 2 * pc) = 2 + 2 * ENNReal.ofReal pc := by
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h2' : ENNReal.ofReal (2 * pc) = 2 * ENNReal.ofReal pc := by
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  conv_lhs => rw [hy, m0, y1, y3]
  rw [h2, h2']
  calc 1 + (ENNReal.ofReal pc * (1 + (size pc h0 h1 0 + (1 + (size pc h0 h1 0 + 1)))) +
        ENNReal.ofReal (1 - pc) * 1)
      = (1 + (ENNReal.ofReal pc + ENNReal.ofReal (1 - pc))) + 2 * ENNReal.ofReal pc +
          2 * ENNReal.ofReal pc * size pc h0 h1 0 := by ring
    _ = _ := by rw [hp]; ring

/-- **The expected size below one half**: `(2 + 2pc)/(1 − 2pc)` from `e` in the chain that calls
itself twice, for `pc < 1/2`. -/
theorem expectedSize_entry_of_lt (hlt : pc < 1 / 2) :
    size pc h0 h1 0 = ENNReal.ofReal ((2 + 2 * pc) / (1 - 2 * pc)) := by
  set a := (2 + 2 * pc) / (1 - 2 * pc) with ha
  have hd : 0 < 1 - 2 * pc := by linarith
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hd.le
  have haeq : a = 2 + 2 * pc + 2 * pc * a := by rw [ha]; field_simp; ring
  -- the upper bound
  set Y : Fin 4 → ℝ≥0∞ := ![ENNReal.ofReal a, ENNReal.ofReal (3 + 2 * a),
    ENNReal.ofReal (2 + a), 1] with hY
  have hle : size pc h0 h1 ≤ Y := by
    refine NonnegKernel.potential_le_of_le _ fun v => ?_
    obtain ⟨m0, m1, m2, m3⟩ := M_smul (pc := pc) (h0 := h0) (h1 := h1) Y
    rw [Pi.add_apply, Pi.one_apply]
    match v with
    | 0 =>
      rw [m0]
      simp only [hY, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, mul_one]
      rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_add (by positivity) (by linarith),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    | 1 =>
      rw [m1]
      simp only [hY, Matrix.cons_val_zero, Matrix.cons_val]
      rw [← ENNReal.ofReal_add ha0 (by positivity), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    | 2 =>
      rw [m2]
      simp only [hY, Matrix.cons_val_zero, Matrix.cons_val]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add ha0 zero_le_one,
        ← ENNReal.ofReal_add zero_le_one (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    | 3 =>
      rw [m3]
      simp [hY]
  -- the value
  have hfin : size pc h0 h1 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle 0)
  set t := (size pc h0 h1 0).toReal with ht
  have hyt : size pc h0 h1 0 = ENNReal.ofReal t := (ENNReal.ofReal_toReal hfin).symm
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have heq := size_entry_eq (pc := pc) (h0 := h0) (h1 := h1)
  rw [hyt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_eq_ofReal_iff ht0 (by positivity)] at heq
  rw [hyt]
  congr 1
  rw [ha, eq_div_iff hd.ne']
  linarith

/-- **The expected size from one half on** is infinite: from `e` in the chain that calls itself
twice, for `pc ≥ 1/2`. -/
theorem expectedSize_entry_of_le (hle : 1 / 2 ≤ pc) : size pc h0 h1 0 = ⊤ := by
  by_contra hfin
  set t := (size pc h0 h1 0).toReal with ht
  have hyt : size pc h0 h1 0 = ENNReal.ofReal t := (ENNReal.ofReal_toReal hfin).symm
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have heq := size_entry_eq (pc := pc) (h0 := h0) (h1 := h1)
  rw [hyt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_eq_ofReal_iff ht0 (by positivity)] at heq
  nlinarith

/-- **At `pc = 1/3`**: the chain that calls itself twice returns with probability one from every
vertex and the expected size from `e` is `8`. -/
theorem third_values :
    (∀ v, q (1 / 3) (by norm_num) (by norm_num) v = 1) ∧
      size (1 / 3) (by norm_num) (by norm_num) 0 = 8 := by
  obtain ⟨h3, h2, h1', -⟩ := extinctionVector_equations (pc := 1 / 3)
    (h0 := by norm_num) (h1 := by norm_num)
  have h0' : q (1 / 3) (by norm_num) (by norm_num) 0 = 1 := by
    rw [extinctionVector_entry (by norm_num) (by norm_num)]; norm_num
  refine ⟨fun v => ?_, ?_⟩
  · match v with
    | 0 => exact h0'
    | 1 => rw [h1', h0', one_pow]
    | 2 => rw [h2, h0']
    | 3 => exact h3
  · rw [expectedSize_entry_of_lt (by norm_num)]; norm_num

/-! ### Conditioned on returning, at `pc = 2/3` -/

/-- **At `pc = 2/3`** the chain that calls itself twice returns from `e` with probability `1/2`, and
conditioned on returning it has the rows of the vertex law at `pc = 1/3`: `1/3` to `c₁` and `2/3` to
`x` at `e`, one elsewhere. -/
theorem conditioned_two_thirds :
    q (2 / 3) (by norm_num) (by norm_num) 0 = ENNReal.ofReal (1 / 2) ∧
      ∃ hq : ∀ v, 0 < q (2 / 3) (by norm_num) (by norm_num) v,
        ∀ v (p : (chain (2 / 3) (by norm_num) (by norm_num)).vertexSkeleton.Production v),
          ((chain (2 / 3) (by norm_num) (by norm_num)).vertexLaw.conditionedLaw hq).rows v p =
            if v = 0 then entryRow (1 / 3) (by norm_num) (by norm_num) p.1 else 1 := by
  obtain ⟨h3, h2, h1', -⟩ := extinctionVector_equations (pc := 2 / 3)
    (h0 := by norm_num) (h1 := by norm_num)
  have h0' : q (2 / 3) (by norm_num) (by norm_num) 0 = ENNReal.ofReal (1 / 2) := by
    rw [extinctionVector_entry (by norm_num) (by norm_num)]; norm_num
  have hq1 : q (2 / 3) (by norm_num) (by norm_num) 1 = ENNReal.ofReal (1 / 4) := by
    rw [h1', h0', ← ENNReal.ofReal_pow (by norm_num)]; norm_num
  have hq : ∀ v, 0 < q (2 / 3) (by norm_num) (by norm_num) v := fun v => by
    match v with
    | 0 => rw [h0']; norm_num
    | 1 => rw [hq1]; norm_num
    | 2 => rw [h2, h0']; norm_num
    | 3 => rw [h3]; exact one_pos
  refine ⟨h0', hq, fun v p => ?_⟩
  rw [ProperLaw.conditionedLaw_rows, extinctionDualRows_apply]
  match v with
  | 0 =>
    rw [vertexLaw_rows_ordinary rfl, vertexSkeleton_mult_ordinary rfl, prod_single_one, if_pos rfl]
    obtain ⟨w, hw⟩ := p
    rcases hw with hw | hw
    · change (entryRow (2 / 3) (by norm_num) (by norm_num) w) *
        q (2 / 3) (by norm_num) (by norm_num) w / q (2 / 3) (by norm_num) (by norm_num) 0 =
          entryRow (1 / 3) (by norm_num) (by norm_num) w
      have hw' := hw.2
      change entryRow (2 / 3) (by norm_num) (by norm_num) w ≠ 0 at hw'
      match w with
      | 0 => simp [entryRow_apply] at hw'
      | 1 =>
        rw [entryRow_apply, entryRow_apply, hq1, h0']
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      | 2 => simp [entryRow_apply] at hw'
      | 3 =>
        rw [entryRow_apply, entryRow_apply, h3, h0']
        simp only [Matrix.cons_val, mul_one]
        rw [← ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
    · exact absurd rfl hw.1
  | 1 =>
    rw [vertexLaw_rows_of_not_ordinary (by decide), vertexSkeleton_mult_call rfl,
      callReturnMult_eq_of_mem atMostOneOutlet mem_outlets, prod_single_add_single]
    change 1 * (q _ _ _ 0 * q _ _ _ 2) / q _ _ _ 1 = if (1 : Fin 4) = 0 then _ else 1
    rw [if_neg (by decide), h2, one_mul, ← sq, ← h1']
    exact ENNReal.div_self (hq 1).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top
      (extinctionVector_le_one _ 1))
  | 2 =>
    rw [vertexLaw_rows_of_not_ordinary (by decide), vertexSkeleton_mult_call rfl,
      callReturnMult_eq_of_mem atMostOneOutlet mem_outlets, prod_single_add_single]
    change 1 * (q _ _ _ 0 * q _ _ _ 3) / q _ _ _ 2 = if (2 : Fin 4) = 0 then _ else 1
    rw [if_neg (by decide), h3, h2, one_mul, mul_one]
    exact ENNReal.div_self (hq 0).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top
      (extinctionVector_le_one _ 0))
  | 3 =>
    rw [vertexLaw_rows_of_not_ordinary (by decide), vertexSkeleton_mult_outlet rfl, if_neg
      (by decide), Finsupp.prod_zero_index, mul_one]
    change 1 / q (2 / 3) (by norm_num) (by norm_num) 3 = 1
    rw [h3, div_one]

/-! ### The spectral radius of the mean matrix on `{e, c₁, c₂}` -/

/-- The mean matrix of the vertex law of the chain that calls itself twice on `{e, c₁, c₂}`, read on
`Fin 3`. -/
def interiorMatrix (pc : ℝ) (h0 : 0 ≤ pc) (h1 : pc ≤ 1) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (M pc h0 h1 (Fin.castSucc i) (Fin.castSucc j)).toReal

theorem interiorMatrix_mulVec (u : Fin 3 → ℝ) :
    Matrix.mulVec (interiorMatrix pc h0 h1) u = ![pc * u 1, u 0 + u 2, u 0] := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, interiorMatrix, Matrix.of_apply]
  match i with
  | 0 => simp [M_entry, entryRow_apply, ENNReal.toReal_ofReal h0]
  | 1 => simp [M_call (c := 1) rfl]
  | 2 => simp [M_call (c := 2) rfl]

/-- **The spectral radius** of the mean matrix of the chain that calls itself twice on `{e, c₁, c₂}`
is the positive root `ρ` of `ρ³ = pc·ρ + pc`. -/
theorem spectralRadius_eq {r : ℝ} (hr : 0 < r) (hroot : r ^ 3 = pc * r + pc) :
    spectralRadius ℂ ((interiorMatrix pc h0 h1).map Complex.ofReal) = ENNReal.ofReal r := by
  set u : Fin 3 → ℝ := ![r, (r + 1) / r, 1] with hu
  have hu0 : ∀ i, 0 < u i := fun i => by
    match i with
    | 0 => exact hr
    | 1 => exact div_pos (by linarith) hr
    | 2 => exact one_pos
  have hA : ∀ i j, 0 ≤ interiorMatrix pc h0 h1 i j := fun _ _ => ENNReal.toReal_nonneg
  have heig : ∀ i, Matrix.mulVec (interiorMatrix pc h0 h1) u i = r * u i := fun i => by
    rw [interiorMatrix_mulVec]
    match i with
    | 0 => simp [hu]; field_simp; nlinarith
    | 1 => simp [hu]; field_simp
    | 2 => simp [hu]
  exact le_antisymm (Matrix.spectralRadius_le_of_mulVec_le hA hu0 hr.le fun i => (heig i).le)
    (Matrix.le_spectralRadius_of_le_mulVec hA hu0 hr.le fun i => (heig i).ge)

/-- The root exists: for `0 < pc ≤ 1` some `ρ > 0` has `ρ³ = pc·ρ + pc`. -/
theorem exists_root (hp : 0 < pc) (hp1 : pc ≤ 1) : ∃ r : ℝ, 0 < r ∧ r ^ 3 = pc * r + pc := by
  have hcont : ContinuousOn (fun r : ℝ => r ^ 3 - pc * r - pc) (Set.Icc 0 2) := by fun_prop
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hcont
    (show (0 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ 3 - pc * 0 - pc) (2 ^ 3 - pc * 2 - pc) from
      ⟨by linarith, by nlinarith⟩)
  simp only at hr0
  refine ⟨r, lt_of_le_of_ne hr.1 fun h => ?_, by linarith⟩
  subst h
  linarith

/-- **The spectral radius is one exactly at `pc = 1/2`**: that of the mean matrix of the chain that
calls itself twice on `{e, c₁, c₂}`, for `pc > 0`. -/
theorem spectralRadius_eq_one_iff {r : ℝ} (hr : 0 < r) (hroot : r ^ 3 = pc * r + pc) :
    spectralRadius ℂ ((interiorMatrix pc h0 h1).map Complex.ofReal) = 1 ↔ pc = 1 / 2 := by
  rw [spectralRadius_eq hr hroot, ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff hr.le zero_le_one]
  constructor
  · rintro rfl; linarith
  · rintro rfl; nlinarith [sq_nonneg (r - 1), sq_nonneg (r + 1 / 2)]

/-- **At `pc = 1/2`** the chain that calls itself twice returns with probability one from every
vertex, at infinite expected size from `e`, and the spectral radius on `{e, c₁, c₂}` is one. -/
theorem half_values :
    (∀ v, q (1 / 2) (by norm_num) (by norm_num) v = 1) ∧
      size (1 / 2) (by norm_num) (by norm_num) 0 = ⊤ ∧
      spectralRadius ℂ ((interiorMatrix (1 / 2) (by norm_num) (by norm_num)).map
        Complex.ofReal) = 1 := by
  obtain ⟨h3, h2, h1', -⟩ := extinctionVector_equations (pc := 1 / 2)
    (h0 := by norm_num) (h1 := by norm_num)
  have h0' : q (1 / 2) (by norm_num) (by norm_num) 0 = 1 := by
    rw [extinctionVector_entry (by norm_num) (by norm_num)]; norm_num
  refine ⟨fun v => ?_, expectedSize_entry_of_le le_rfl, ?_⟩
  · match v with
    | 0 => exact h0'
    | 1 => rw [h1', h0', one_pow]
    | 2 => rw [h2, h0']
    | 3 => exact h3
  · exact (spectralRadius_eq_one_iff one_pos (by norm_num)).2 rfl

end SelfCallWitness

namespace PassStopChainWitness

open CountableSkeleton

/-- The step probability to the outlet at `R_n` in the pass/stop chain: `4^{-(n+1)}`. -/
def stopProb (n : ℕ) : ℝ := (1 / 4) ^ (n + 1)

theorem stopProb_pos (n : ℕ) : 0 < stopProb n := by unfold stopProb; positivity

theorem stopProb_le_one (n : ℕ) : stopProb n ≤ 1 := by
  unfold stopProb; exact pow_le_one₀ (by norm_num) (by norm_num)

/-- The row of `R_n` in the pass/stop chain: `R_{n+1}` with probability `1 − 4^{-(n+1)}`, the outlet
with probability `4^{-(n+1)}`. -/
def passRow (n : ℕ) : PMF (Option ℕ) :=
  PMF.ofFinset (fun w => if w = some (n + 1) then ENNReal.ofReal (1 - stopProb n)
    else if w = none then ENNReal.ofReal (stopProb n) else 0) {some (n + 1), none}
    (by
      rw [Finset.sum_pair (by simp), if_pos rfl, if_neg (by simp), if_pos rfl,
        ← ENNReal.ofReal_add (by linarith [stopProb_le_one n]) (stopProb_pos n).le,
        sub_add_cancel, ENNReal.ofReal_one])
    (fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2])

/-- **The pass/stop chain read as a chain with no calls**: one routine, the ordinary vertices
`R_n = some n`, and the outlet `none`; `R_n` steps to `R_{n+1}` with probability `1 − 4^{-(n+1)}`
and to the outlet otherwise. -/
def chain : RecursiveMarkovChain (Option ℕ) Unit where
  routine _ := ()
  kind v := if v = none then .outlet else .ordinary
  transition v := passRow (v.getD 0)
  inlet _ := none
  returnVertex _ _ := none
  transition_routine _ _ _ _ := rfl
  returnVertex_routine c hc := by
    by_cases h : c = none <;> simp [h] at hc

theorem kind_some (n : ℕ) : chain.kind (some n) = .ordinary := by simp [chain]

theorem kind_none : chain.kind none = .outlet := by simp [chain]

/-- The pass/stop chain read with no calls has no call vertex. -/
theorem kind_ne_call (v : Option ℕ) : chain.kind v ≠ .call := by
  by_cases h : v = none <;> simp [chain, h]

theorem passRow_apply (n : ℕ) (w : Option ℕ) :
    passRow n w = if w = some (n + 1) then ENNReal.ofReal (1 - stopProb n)
      else if w = none then ENNReal.ofReal (stopProb n) else 0 := rfl

/-- The tree system of the vertex law of the pass/stop chain at `R_n`. -/
theorem generatingMap_some (s : Option ℕ → ℝ≥0∞) (n : ℕ) :
    chain.vertexSkeleton.generatingMap chain.vertexLaw.rows s (some n) =
      ENNReal.ofReal (1 - stopProb n) * s (some (n + 1)) +
        ENNReal.ofReal (stopProb n) * s none := by
  rw [generatingMap_vertexLaw_ordinary (kind_some n),
    tsum_eq_sum (s := {some (n + 1), none}) (fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [chain, passRow_apply, hw.1, hw.2]),
    Finset.sum_pair (by simp)]
  simp [chain, passRow_apply]

/-- **The pass/stop chain returns from `R_0` with probability at most `1/3`.** -/
theorem extinctionVector_zero_le :
    chain.vertexSkeleton.extinctionVector chain.vertexLaw.rows (some 0) ≤
      ENNReal.ofReal (1 / 3) := by
  set s : Option ℕ → ℝ≥0∞ := fun v => match v with
    | none => 1
    | some n => ENNReal.ofReal (1 / 3 * (1 / 4) ^ n) with hs
  have hsup : chain.vertexSkeleton.generatingMap chain.vertexLaw.rows s ≤ s := by
    intro v
    match v with
    | none =>
      rw [generatingMap_vertexLaw_outlet kind_none]
    | some n =>
      rw [generatingMap_some]
      simp only [hs, mul_one]
      have hu := stopProb_pos n
      have hu1 := stopProb_le_one n
      have hpow : (1 / 4 : ℝ) ^ (n + 1) = stopProb n := rfl
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) hu.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : (1 / 4 : ℝ) ^ n = 4 * stopProb n := by
        rw [← hpow, pow_succ]; ring
      rw [h4, ← hpow, pow_succ]
      nlinarith [hu, pow_pos (show (0 : ℝ) < 1 / 4 by norm_num) n]
  have h := extinctionVector_le_of_generatingMap_le hsup (some 0)
  simpa [hs] using h

/-- Every vertex of the pass/stop chain can finish: the finishing probability of its vertex law is
positive there. -/
theorem extinctionVector_pos (v : Option ℕ) :
    0 < chain.vertexSkeleton.extinctionVector chain.vertexLaw.rows v := by
  have hfix := congrFun (generatingMap_extinctionVector (G := chain.vertexSkeleton)
    chain.vertexLaw.rows)
  have hnone : chain.vertexSkeleton.extinctionVector chain.vertexLaw.rows none = 1 := by
    rw [← hfix, generatingMap_vertexLaw_outlet kind_none]
  match v with
  | none => rw [hnone]; exact one_pos
  | some n =>
    rw [← hfix, generatingMap_some, hnone, mul_one]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (stopProb_pos n)) le_add_self

/-- In the vertex law of the pass/stop chain the means of every row sum to at most one: the mean
matrix has `l∞` norm at most one. -/
theorem linftyNorm_le_one :
    (chain.vertexSkeleton.meanMatrix chain.vertexLaw.rows).linftyNorm ≤ 1 := by
  refine iSup_le fun v => ?_
  match v with
  | none =>
    simp [meanMatrix_vertexLaw_of_not_ordinary (by rw [kind_none]; decide), vertexMult, kind_none]
  | some n =>
    simp_rw [meanMatrix_vertexLaw_ordinary (kind_some n)]
    exact (chain.transition (some n)).tsum_coe.le

/-- **The criterion does not carry to countably many vertices**: the pass/stop chain read with no
calls has every vertex able to finish and every rate of its vertex law at most one, yet from `R_0`
it returns with probability below one (at most `1/3`,
`RecursiveMarkovChain.PassStopChainWitness.extinctionVector_zero_le`). -/
theorem criterion_breaks :
    (∀ v, chain.kind v ≠ .call) ∧
      (∀ v, 0 < chain.vertexSkeleton.extinctionVector chain.vertexLaw.rows v) ∧
      (chain.vertexSkeleton.boundedSpectralRadius chain.vertexLaw.rows ≤ 1 ∧
        (∀ v, chain.vertexSkeleton.globalRate chain.vertexLaw.rows v ≤ 1) ∧
        (∀ v, chain.vertexSkeleton.lowerGlobalRate chain.vertexLaw.rows v ≤ 1) ∧
        (∀ v, chain.vertexSkeleton.localRate chain.vertexLaw.rows v ≤ 1) ∧
        ∀ v, chain.vertexSkeleton.boundedCollatzWielandt chain.vertexLaw.rows v ≤ 1) ∧
      chain.vertexSkeleton.extinctionVector chain.vertexLaw.rows (some 0) < 1 :=
  ⟨kind_ne_call, extinctionVector_pos, rates_le_one_of_linftyNorm_le_one linftyNorm_le_one,
    extinctionVector_zero_le.trans_lt (by rw [← ENNReal.ofReal_one]; exact
      (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num))⟩

end PassStopChainWitness

end RecursiveMarkovChain

end PricedGrammars
