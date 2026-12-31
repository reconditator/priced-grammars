/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
public import PricedGrammars.DerivationLaw.Divergence.VisitWeightedKL
public import PricedGrammars.Pricing.ComponentPassSolve
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann

/-!
# Two row assignments on one skeleton: code lengths, log-ratios, divergences, two-law powered sums

Two row assignments `P` and `Q` on one skeleton give each complete derivation `τ` the
probabilities `P(τ)` and `Q(τ)` (products of the rows over the applications of `τ`). This file
names the objects that compare them: the per-production code length `−ln P(p|R)` and signed
log-ratio `ln(P(p|R)/Q(p|R))` as production functions (so that the path total
`Derivation.pathStat` of the first is the code length `−ln P(τ)` and of the second the change of
code length `ln P(τ) − ln Q(τ)`), the two-law powered sums `Z^{(α)}(R) = Σ_τ P(τ)^α·Q(τ)^{1−α}` with
their production factors, powered operator and iteration from zero, the Rényi divergence of order
`α` and the divergence order, and the tree-law visitation of a row assignment from a start.

The Kullback–Leibler divergences are already defined in another module: the row divergence
`KL_R(P ‖ Q) = Σ_p P(p|R)·ln(P(p|R)/Q(p|R))` is `VisitKL.rowKL G P Q R` and the derivation
divergence `KL_s(P ‖ Q) = Σ_τ P(τ)·(ln P(τ) − ln Q(τ))` is `VisitKL.treeDivergence G s P Q` (the
averaged law comes FIRST in both). This file reads them through the objects above.

## Main definitions

* `Skeleton.codeStat` — the production function `p ↦ −ln P(p|R)`.
* `Skeleton.logRatioStat` — the production function `p ↦ ln(P(p|R)/Q(p|R))`.
* `Skeleton.twoLawFactor` — the production factor `P(p|R)^α·Q(p|R)^{1−α}` in `[0, ∞]`,
  zero where `P(p|R) = 0`.
* `Skeleton.twoLawPoweredSum` — `Z^{(α)}(R) = Σ_τ P(τ)^α·Q(τ)^{1−α} ∈ [0, ∞]`, the derivations
  with `P(τ) = 0` contributing nothing.
* `Skeleton.twoLawPoweredStep`, `Skeleton.twoLawPoweredIter` — the operator
  `Y ↦ (R ↦ Σ_p P(p|R)^α·Q(p|R)^{1−α}·Π_S Y(S)^{c_p(S)})` on `V → [0, ∞]` and its iterates from
  zero.
* `Skeleton.renyiDivergence` — `D_α(P ‖ Q) = ln Z^{(α)}(s)/(α − 1)` in `EReal`.
* `Skeleton.twoLawDivergenceOrder` — `α_c = sup {α ≥ 1 : Z^{(α)}(s) < ∞}` in `EReal`.
* `Skeleton.treeLawVisitation` — `Gr_Q(s, ·) = Σ_k (M_Qᵀ)^k·e_s`, the tree-law visitation of the
  rows `Q`.

## Main results

Definitional lemmas, and the readings that tie the objects above to those two divergences:

* `Skeleton.pathStat_codeStat` — on a derivation using no production of zero `P`-row, the
  total of the code-length statistic is the code length `−ln P(τ)`.
* `Skeleton.pathStat_logRatioStat` — on a derivation using no production of zero `P`- or
  `Q`-row, the total of the log-ratio statistic is `(−ln Q(τ)) − (−ln P(τ))`.
* `Skeleton.rowKL_eq_pricedAvg_logRatioStat` — the row divergence is the
  `P`-average of the log-ratio statistic.
* `Skeleton.treeDivergence_eq_tsum_prob` — the derivation divergence, read through
  `Derivation.prob`.
* `Skeleton.treeLawVisitation_eq_expectedVisits` — at a proper subcritical assignment the
  tree-law visitation is the expected number of visits under the derivation measure.
* `Skeleton.twoLawFactor_ne_top`, `Skeleton.twoLawFactor_ne_zero`,
  `Skeleton.pos_of_twoLawFactor_ne_zero`, `Skeleton.toReal_twoLawFactor`,
  `Skeleton.toReal_twoLawFactor_of_not_pos` — the production factor is finite at a positive
  `Q`-row, nonzero where both rows are positive and only where the `P`-row is, and
  `P(p|R)^α·Q(p|R)^{1−α}` there (`0` off the `P`-row).
* `Skeleton.meanMatrix_rpow_eq_twoLawFactor`, `Skeleton.meanMatrix_twoLawFactor_one` — the two-law
  mean matrix read through the factor (at strictly positive rows), and at `α = 1` the mean matrix of
  `P` (at nonnegative `P`).
* `Skeleton.twoLawDivergenceOrder_le_componentOrder` — when `Z^{(α)}(s)` is infinite wherever
  `g(α) > 1` (`α ≥ 1`), the divergence order is at most the supremum of the `α ≥ 1` with
  `g(α) ≤ 1`.
* `Skeleton.one_le_sum_toReal_twoLawFactor` — for two law rows, `Q` strictly positive,
  and `α > 1`, the row sum of the production factor is at least `1`, strictly when the rows differ.
* `Skeleton.ofReal_min_le_twoLawFactor` — at `P(p|R) ≥ 0`, `Q(p|R) > 0` and `1 ≤ α ≤ A`, the
  factor is at least `min (P(p|R), P(p|R)^A·Q(p|R)^{1−A})`.
* `Skeleton.hasSum_treeLawVisitation` — at proper subcritical rows the Neumann series
  `Σ_k (M_Qᵀ)^k·e_s` sums to the visitation.
* `Skeleton.treeLawVisitation_pos_of_mult_ne_zero`, `Skeleton.one_le_treeLawVisitation_self` —
  at proper subcritical rows, visits pass to the children of the productions used, and the start
  is visited at least once.
* `Skeleton.hasSum_treeLawVisitation_of_isDrawnRows` — on a skeleton at drawn rows the
  Neumann series `Σ_k (M_Qᵀ)^k·e_s` sums to the visitation.

## Modeling decisions

* **Row assignments, not priced grammars.** Every object takes production functions `P`, `Q`, so
  one object serves the output of a priced grammar, the drawn rows of a cut pricing and the output
  of a pricing on a mask (rows with zeros at the masked productions). Nothing here forms,
  reweights or normalises a law: every power `P(τ)^α·Q(τ)^{1−α}` is summed as a number.
* **The mask convention.** A production with `P(p|R) = 0` carries `codeStat = −ln 0 = 0` and
  `logRatioStat = ln(0/Q) = 0` (Lean's `Real.log 0 = 0`), so it contributes nothing under a
  `P`-average (it is also multiplied by `P(p|R) = 0` there). In the two-law powered sum a
  derivation with `P(τ) ≤ 0` contributes `0` at EVERY order `α` — explicitly, by an indicator, so
  `0^0` is never read as `1` and `0^α` is never read as `∞` for `α < 0`; hence `Z_0(R)` is the
  `Q`-mass of the derivations `P` reaches. The production factor and the powered operator use the
  same indicator at the production level.
* **Powers in `[0, ∞]`.** `Z^{(α)}` is an `ℝ≥0∞`-valued `tsum` of `ENNReal.rpow` powers of
  `ENNReal.ofReal` probabilities, so divergence is the value `∞` and no summability side condition
  enters. A derivation with `P(τ) > 0` and `Q(τ) = 0` (outside the strictly positive `Q` the
  comparison is stated for) has the `Q`-factor `ENNReal.rpow 0 (1 − α)`: `1` at `α = 1`, `0` for
  `α < 1`, `∞` for `α > 1`.
* **The Rényi divergence** is `ENNReal.log (Z^{(α)}(s)) / (α − 1)` in `EReal` (`ENNReal.log 0 = ⊥`,
  `ENNReal.log ∞ = ⊤`, `EReal` division by a nonzero real). VALUES: `⊤` when `Z^{(α)}(s) = ∞` and
  `α > 1` (the usual value of a divergent Rényi divergence), `⊥` when `Z^{(α)}(s) = ∞` and `α < 1`,
  and, when `Z^{(α)}(s) = 0`, `⊥` for `α > 1` and `⊤` for `α < 1`. JUNK VALUE: `0` at `α = 1`
  (`EReal` division by zero); the order-one divergence is the Kullback–Leibler divergence, a
  separate object.
* **The divergence order** is the `EReal` supremum of the real orders `α ≥ 1` with `Z^{(α)}(s)`
  finite: `⊤` when that set is unbounded, and `⊥` when it is empty (which happens only when
  `Z_1(s) = ∞`, i.e. never at nonnegative rows `P` whose derivation probabilities sum to at most
  one — a theorem, not proved here).
* **Visitation.** `treeLawVisitation Q s` is the `Matrix.neumannSolve` of the transposed
  mean matrix `meanMatrix Q` at the unit vector of `s`, the proof-free form of the expected
  visits (the same form as the tree-law visitations at a priced grammar and at drawn rows).
  JUNK VALUE: `0` at every coordinate whose series is not summable.

## Scope

Objects, definitional lemmas, and the readings listed above. Nothing here proves that the derivation
divergence is the visit-weighted sum of row divergences (`VisitKL.treeDivergence_eq` carries the
decomposition), that it is finite or nonnegative, that `Z^{(α)}` is the least fixed point of the
two-law powered operator or the supremum of its iterates, that `Z_1 = 1` or `Z^{(α)} ∈ (0, 1]` for
`α ∈ [0, 1]`, any convexity of `α ↦ ln Z^{(α)}(s)`, any monotonicity or limit of the Rényi
divergence, or any value of the divergence order (only the threshold bound above).

## Tags

code length, log-likelihood ratio, Kullback–Leibler divergence, Rényi divergence, powered sum,
divergence order, tree-law visitation
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Per-production statistics -/

/-- **The code-length statistic** of rows `P`: the production function `p ↦ −ln P(p|R)`
(`Real.log`, so VALUE `0` where `P(p|R) = 0`: a production the rows never use carries nothing). -/
noncomputable def codeStat (P : G.ProdFun) : G.ProdFun :=
  fun R p => -Real.log (P R p)

/-- Unfolding the code-length statistic. -/
@[simp]
lemma codeStat_apply (P : G.ProdFun) (R : V) (p : G.Production R) :
    G.codeStat P R p = -Real.log (P R p) := rfl

/-- **The log-ratio statistic** of rows `P` against rows `Q`: the signed production function
`p ↦ ln(P(p|R)/Q(p|R))` (`Real.log` and Lean's division, so VALUE `0` where `P(p|R) = 0` or
`Q(p|R) = 0`). -/
noncomputable def logRatioStat (P Q : G.ProdFun) : G.ProdFun :=
  fun R p => Real.log (P R p / Q R p)

/-- Unfolding the log-ratio statistic. -/
@[simp]
lemma logRatioStat_apply (P Q : G.ProdFun) (R : V) (p : G.Production R) :
    G.logRatioStat P Q R p = Real.log (P R p / Q R p) := rfl

/-- At nonzero rows the log-ratio statistic is the difference of the code-length statistics. -/
lemma logRatioStat_eq_sub {P Q : G.ProdFun} {R : V} {p : G.Production R} (hP : P R p ≠ 0)
    (hQ : Q R p ≠ 0) : G.logRatioStat P Q R p = G.codeStat Q R p - G.codeStat P R p := by
  simp only [logRatioStat_apply, codeStat_apply, Real.log_div hP hQ]
  ring

variable {G}

/-- **The code length is the total of the code-length statistic** on a derivation that applies
no production of zero `P`-row: `X^{cl}(τ) = −ln P(τ)`. -/
theorem pathStat_codeStat (P : G.ProdFun) {R : V} (τ : G.Derivation R)
    (hP : ∀ q ∈ τ.uses, P q.1 q.2 ≠ 0) :
    τ.pathStat (G.codeStat P) = τ.codeLength P := by
  rw [Derivation.pathStat_eq, Derivation.codeLength_eq, Derivation.prob_eq,
    Real.log_multiset_prod fun x hx => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
      exact hP q hq, Multiset.map_map]
  simp only [Function.comp_def, codeStat_apply]
  rw [Multiset.sum_map_neg]

/-- **The change of code length is the total of the log-ratio statistic** on a derivation that
applies no production of zero `P`- or `Q`-row: `X^{lr}(τ) = (−ln Q(τ)) − (−ln P(τ))`. -/
theorem pathStat_logRatioStat (P Q : G.ProdFun) {R : V} (τ : G.Derivation R)
    (hP : ∀ q ∈ τ.uses, P q.1 q.2 ≠ 0) (hQ : ∀ q ∈ τ.uses, Q q.1 q.2 ≠ 0) :
    τ.pathStat (G.logRatioStat P Q) = τ.codeLength Q - τ.codeLength P := by
  have h : τ.pathStat (G.logRatioStat P Q)
      = τ.pathStat (fun T p => G.codeStat Q T p - G.codeStat P T p) := by
    rw [Derivation.pathStat_eq, Derivation.pathStat_eq]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun q hq =>
      G.logRatioStat_eq_sub (hP q hq) (hQ q hq))
  rw [h, pathStat_sub, pathStat_codeStat Q τ hQ, pathStat_codeStat P τ hP]

/-! ### The Kullback–Leibler divergences, read through these objects -/

/-- **The row divergence is the `P`-average of the log-ratio statistic**:
`KL_R(P ‖ Q) = ⟨lr⟩_R`, with `VisitKL.rowKL G P Q R` the row divergence (averaged law
first). -/
lemma rowKL_eq_pricedAvg_logRatioStat (P Q : G.ProdFun) (R : V) :
    VisitKL.rowKL G P Q R = G.pricedAvg P R (G.logRatioStat P Q R) := rfl

/-- **The derivation divergence through `Derivation.prob`**:
`KL_s(P ‖ Q) = Σ_τ P(τ)·(ln P(τ) − ln Q(τ))`, with `VisitKL.treeDivergence G s P Q` the
derivation divergence (averaged law first; a real `tsum`, JUNK VALUE `0` off summability). -/
lemma treeDivergence_eq_tsum_prob (s : V) (P Q : G.ProdFun) :
    VisitKL.treeDivergence G s P Q
      = ∑' τ : G.Derivation s,
          τ.prob P * (Real.log (τ.prob P) - Real.log (τ.prob Q)) := by
  simp only [VisitKL.treeDivergence, EntropyLedger.prob_eq_treeProb]

variable (G)

/-! ### The two-law powered sums -/

/-- **The two-law production factor** at order `α`: `P(p|R)^α·Q(p|R)^{1−α}` in `[0, ∞]`
(`ENNReal.rpow` of `ENNReal.ofReal` rows), and `0` where `P(p|R) ≤ 0`, at every order. -/
noncomputable def twoLawFactor (P Q : G.ProdFun) (α : ℝ) (R : V) (p : G.Production R) : ℝ≥0∞ :=
  if 0 < P R p then ENNReal.ofReal (P R p) ^ α * ENNReal.ofReal (Q R p) ^ (1 - α) else 0

/-- Unfolding the two-law production factor. -/
lemma twoLawFactor_eq (P Q : G.ProdFun) (α : ℝ) (R : V) (p : G.Production R) :
    G.twoLawFactor P Q α R p
      = if 0 < P R p then ENNReal.ofReal (P R p) ^ α * ENNReal.ofReal (Q R p) ^ (1 - α)
        else 0 := rfl

/-- **The two-law powered sum** `Z^{(α)}(R) = Σ_τ P(τ)^α·Q(τ)^{1−α}` over all derivations from `R`,
at a real order `α`, in `[0, ∞]`. A derivation with `P(τ) ≤ 0` contributes `0` at every order
(so `Z_0(R)` is the `Q`-mass of the derivations `P` reaches). -/
noncomputable def twoLawPoweredSum (P Q : G.ProdFun) (α : ℝ) (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R,
    if 0 < τ.prob P then ENNReal.ofReal (τ.prob P) ^ α * ENNReal.ofReal (τ.prob Q) ^ (1 - α)
    else 0

/-- Unfolding the two-law powered sum. -/
lemma twoLawPoweredSum_eq (P Q : G.ProdFun) (α : ℝ) (R : V) :
    G.twoLawPoweredSum P Q α R
      = ∑' τ : G.Derivation R,
          if 0 < τ.prob P then ENNReal.ofReal (τ.prob P) ^ α * ENNReal.ofReal (τ.prob Q) ^ (1 - α)
          else 0 := rfl

/-- **The two-law powered operator** at order `α`:
`Y ↦ (R ↦ Σ_p P(p|R)^α·Q(p|R)^{1−α}·Π_S Y(S)^{c_p(S)})` on `V → [0, ∞]`, with the production
factor `twoLawFactor` (zero where `P(p|R) ≤ 0`) and natural powers for the multiplicities. -/
noncomputable def twoLawPoweredStep (P Q : G.ProdFun) (α : ℝ) (Y : V → ℝ≥0∞) : V → ℝ≥0∞ :=
  fun R =>
    ∑ p : G.Production R, G.twoLawFactor P Q α R p * ∏ S, Y S ^ G.mult R p S

/-- The two-law powered operator at a rule. -/
lemma twoLawPoweredStep_apply (P Q : G.ProdFun) (α : ℝ) (Y : V → ℝ≥0∞) {R : V}
    :
    G.twoLawPoweredStep P Q α Y R
      = ∑ p : G.Production R, G.twoLawFactor P Q α R p * ∏ S, Y S ^ G.mult R p S := by
  classical
  simp [twoLawPoweredStep]

/-- **The iteration of the two-law powered operator from zero**: its `t`-th iterate at the zero
vector. -/
noncomputable def twoLawPoweredIter (P Q : G.ProdFun) (α : ℝ) (t : ℕ) : V → ℝ≥0∞ :=
  (G.twoLawPoweredStep P Q α)^[t] 0

/-- The iteration starts at zero. -/
@[simp]
lemma twoLawPoweredIter_zero (P Q : G.ProdFun) (α : ℝ) : G.twoLawPoweredIter P Q α 0 = 0 := rfl

/-- One more step of the iteration applies the two-law powered operator. -/
lemma twoLawPoweredIter_succ (P Q : G.ProdFun) (α : ℝ) (t : ℕ) :
    G.twoLawPoweredIter P Q α (t + 1)
      = G.twoLawPoweredStep P Q α (G.twoLawPoweredIter P Q α t) :=
  Function.iterate_succ_apply' _ _ _

/-! ### The Rényi divergence and the divergence order -/

/-- **The Rényi divergence of order `α`** of `P` from `Q`, from `s`:
`D_α(P ‖ Q) = ln Z^{(α)}(s)/(α − 1)` in `EReal` (`ENNReal.log`, so `ln ∞ = ⊤` and `ln 0 = ⊥`).
VALUE `⊤` when `Z^{(α)}(s) = ∞` and `α > 1`. JUNK VALUE `0` at `α = 1` (division by zero). -/
noncomputable def renyiDivergence (P Q : G.ProdFun) (α : ℝ) (s : V) : EReal :=
  ENNReal.log (G.twoLawPoweredSum P Q α s) / ((α - 1 : ℝ) : EReal)

/-- Unfolding the Rényi divergence. -/
lemma renyiDivergence_eq (P Q : G.ProdFun) (α : ℝ) (s : V) :
    G.renyiDivergence P Q α s
      = ENNReal.log (G.twoLawPoweredSum P Q α s) / ((α - 1 : ℝ) : EReal) := rfl

/-- **The divergence order** of `P` against `Q` from `s`:
`α_c = sup {α ≥ 1 : Z^{(α)}(s) < ∞}` in `EReal`. VALUE `⊤` when the set of such orders is unbounded,
`⊥` when it is empty. -/
noncomputable def twoLawDivergenceOrder (P Q : G.ProdFun) (s : V) : EReal :=
  sSup ((fun α : ℝ => (α : EReal)) '' {α : ℝ | 1 ≤ α ∧ G.twoLawPoweredSum P Q α s ≠ ⊤})

/-- Unfolding the divergence order. -/
lemma twoLawDivergenceOrder_eq (P Q : G.ProdFun) (s : V) :
    G.twoLawDivergenceOrder P Q s
      = sSup ((fun α : ℝ => (α : EReal)) ''
          {α : ℝ | 1 ≤ α ∧ G.twoLawPoweredSum P Q α s ≠ ⊤}) := rfl

variable {G} in
/-- Every order `α ≥ 1` with a finite two-law powered sum is at most the divergence order. -/
lemma le_twoLawDivergenceOrder {P Q : G.ProdFun} {s : V} {α : ℝ} (h1 : 1 ≤ α)
    (hfin : G.twoLawPoweredSum P Q α s ≠ ⊤) : (α : EReal) ≤ G.twoLawDivergenceOrder P Q s :=
  le_sSup ⟨α, ⟨h1, hfin⟩, rfl⟩

/-! ### The tree-law visitation of a row assignment -/

section Visitation

variable [DecidableEq V]

/-- **The tree-law visitation of the rows `Q` from `s`**: `Gr_Q(s, ·) = Σ_k (M_Qᵀ)^k·e_s`, the
`Matrix.neumannSolve` of the transposed mean matrix `meanMatrix Q` at the unit vector of `s`.
JUNK VALUE: `0` at every coordinate whose series is not summable. -/
noncomputable def treeLawVisitation (Q : G.ProdFun) (s : V) : V → ℝ :=
  (G.meanMatrix Q)ᵀ.neumannSolve (Pi.single s 1)

/-- Unfolding the tree-law visitation of a row assignment. -/
lemma treeLawVisitation_eq (Q : G.ProdFun) (s : V) :
    G.treeLawVisitation Q s = (G.meanMatrix Q)ᵀ.neumannSolve (Pi.single s 1) := rfl

/-- At a proper subcritical assignment the tree-law visitation is the expected number of visits
under the derivation measure. -/
theorem treeLawVisitation_eq_expectedVisits {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s R : V) :
    G.treeLawVisitation Q s R = G.expectedVisits Q hQ s R := by
  rw [treeLawVisitation_eq, ← VisitationNeumann.expectedVisits_eq_neumannSolve G hQ hsub s]

/-- **The tree-law visitation is nonnegative** at nonnegative rows. -/
theorem treeLawVisitation_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ Q R p) (s R : V) : (0 : ℝ) ≤ G.treeLawVisitation
        Q s
        R :=
  Matrix.neumannSolve_transpose_single_nonneg (G.meanMatrix_nonneg hQ) s R

/-- **The Neumann series converges to the tree-law visitation** at proper subcritical rows:
`Σ_k (M_Qᵀ)^k·e_s = Gr_Q(s, ·)`. -/
theorem hasSum_treeLawVisitation {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) : HasSum (fun k ↦ ((G.meanMatrix Q).transpose ^
    k).mulVec (Pi.single s (1 : ℝ))) (G.treeLawVisitation Q s) := by
  have h := VisitationNeumann.hasSum_transpose_pow_single G hQ hsub s
  rwa [VisitationNeumann.expectedVisits_eq_neumannSolve G hQ hsub s] at h

/-- **Visits pass to the children of the productions used**: under proper subcritical rows, a rule
visited from `s` with positive probability makes every child of a production of positive mass
visited too. -/
theorem treeLawVisitation_pos_of_mult_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {s : V} {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) {R S : V} (hR : 0 < G.treeLawVisitation P s R)
    {p : G.Production R} (hp : 0 < P R p) (hm : G.mult R p S ≠ 0) :
    0 < G.treeLawVisitation P s S := by
  have hsum := hasSum_treeLawVisitation hP hsub s
  set M := (G.meanMatrix P).transpose with hMdef
  have hM : ∀ i j, 0 ≤ M i j := fun i j => G.meanMatrix_nonneg hP.1 j i
  have hterm : ∀ k (T : V), 0 ≤ ((M ^ k).mulVec (Pi.single s 1)) T := fun k T =>
    Matrix.mulVec_nonneg (fun i j => Matrix.pow_apply_nonneg hM k i j)
      (fun j => by rw [Pi.single_apply]; split_ifs <;> norm_num) T
  obtain ⟨k, hk⟩ : ∃ k, 0 < ((M ^ k).mulVec (Pi.single s 1)) R := by
    by_contra h
    push Not at h
    have h0 : G.treeLawVisitation P s R = 0 := by
      have hR' := (Pi.hasSum.1 hsum) R
      exact hR'.unique (hasSum_zero.congr_fun fun k => le_antisymm (h k) (hterm k R))
    exact hR.ne' h0
  have hMRS : 0 < M S R := by
    rw [hMdef, Matrix.transpose_apply]
    exact meanMatrix_pos_of_pos_of_mult_ne_zero (hP.1 R) hp hm
  have hstep : 0 < ((M ^ (k + 1)).mulVec (Pi.single s 1)) S := by
    rw [Matrix.pow_succ_mulVec_apply_eq_sum]
    exact lt_of_lt_of_le (mul_pos hMRS hk) (Finset.single_le_sum
      (f := fun T => M S T * ((M ^ k).mulVec (Pi.single s 1)) T)
      (fun T _ => mul_nonneg (hM S T) (hterm k T)) (Finset.mem_univ R))
  exact lt_of_lt_of_le hstep (le_hasSum ((Pi.hasSum.1 hsum) S) (k + 1) fun j _ => hterm j S)

/-- Under proper subcritical rows the start is visited at least once. -/
theorem one_le_treeLawVisitation_self {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {s : V} {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) : 1 ≤ G.treeLawVisitation P s s := by
  have hsum := (Pi.hasSum.1 (hasSum_treeLawVisitation hP hsub s)) s
  have hM : ∀ i j, 0 ≤ (G.meanMatrix P).transpose i j := fun i j => G.meanMatrix_nonneg hP.1 j i
  have hterm : ∀ k, 0 ≤ (((G.meanMatrix P).transpose ^ k).mulVec (Pi.single s 1)) s := fun k =>
    Matrix.mulVec_nonneg (fun i j => Matrix.pow_apply_nonneg hM k i j)
      (fun j => by rw [Pi.single_apply]; split_ifs <;> norm_num) s
  have h0 := le_hasSum hsum 0 fun j _ => hterm j
  simpa using h0

/-- **A row divergence from the pointwise form of its log-ratio.** If `Σ_p P(p|R) = 1` and
`ln(P(p|R)/Q(p|R)) = c + a(p)` at every production `P` charges, then `KL_R(P ‖ Q) = c + ⟨a⟩_R`. -/
theorem rowKL_eq_of_log_div {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {P Q : G.ProdFun} {R : V} (hsum : ∑ p, P R p = (1 : ℝ)) (c : ℝ) (a : G.Production R → ℝ)
    (h : ∀ (p : G.Production R), P R p ≠ (0 : ℝ) → Real.log (P R p / Q R p) = c + a p) :
    PricedGrammars.VisitKL.rowKL G P Q R = c + G.pricedAvg P R a := by
  have hterm : ∀ p : G.Production R, P R p * Real.log (P R p / Q R p) = P R p * c + P R p * a p
      := by
    intro p
    by_cases hp : P R p = 0
    · rw [hp, zero_mul, zero_mul, zero_mul, zero_add]
    · rw [h p hp, mul_add]
  unfold VisitKL.rowKL pricedAvg
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_add_distrib, ← Finset.sum_mul, hsum,
    one_mul]

/-- **A row divergence from a three-part pointwise form**: if `Σ_p P(p|R) = 1` and
`ln(P(p|R)/Q(p|R)) = c + a(p) + b(p)` at every production `P` charges, then
`KL_R(P ‖ Q) = c + ⟨a⟩_R + ⟨b⟩_R`. -/
theorem rowKL_eq_of_log_div₃ {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {P Q : G.ProdFun} {R : V} (hsum : ∑ p, P R p = (1 : ℝ)) (c : ℝ) (a b : G.Production R → ℝ)
    (h : ∀ (p : G.Production R), P R p ≠ (0 : ℝ) → Real.log (P R p / Q R p) = c + a p + b p) :
    PricedGrammars.VisitKL.rowKL G P Q R = c + G.pricedAvg P R a + G.pricedAvg P R b :=
    by
  rw [rowKL_eq_of_log_div hsum c (fun p => a p + b p) fun p hp => by rw [h p hp, add_assoc],
    pricedAvg_add, add_assoc]

open Filter Set MeasureTheory in
open scoped Topology in
/-- **The two-law powered operator is monotone.** -/
theorem twoLawPoweredStep_mono {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (P Q : G.ProdFun) (α : ℝ) : Monotone
    (G.twoLawPoweredStep P Q α) := by
  intro Y Y' h R
  rw [G.twoLawPoweredStep_apply P Q α Y,
    G.twoLawPoweredStep_apply P Q α Y']
  exact Finset.sum_le_sum fun p _ => mul_le_mul' le_rfl
    (Finset.prod_le_prod' fun S _ => pow_le_pow_left' (h S) _)

open Filter Set MeasureTheory in
open scoped Topology in
/-- **The Rényi divergence at a finite positive sum** is the real number `ln Z^{(α)}(s)/(α − 1)`. -/
theorem renyiDivergence_eq_coe {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun} {α : ℝ} {s : V}
    (htop : G.twoLawPoweredSum P Q α s ≠ ⊤) (hpos : (0 : ENNReal) < G.twoLawPoweredSum P Q α s) :
    G.renyiDivergence P Q α s = (↑(Real.log (G.twoLawPoweredSum P Q α s).toReal / (α - (1 : ℝ))) :
    EReal) := by
  have hlog : ENNReal.log (G.twoLawPoweredSum P Q α s)
      = ((Real.log (G.twoLawPoweredSum P Q α s).toReal : ℝ) : EReal) := by
    have h := ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos hpos.ne' htop)
    rwa [ENNReal.ofReal_toReal htop] at h
  rw [renyiDivergence_eq, hlog, EReal.coe_div]

open Filter Set in
open scoped Topology in
/-- **`Z_0` is the `Q`-mass of the derivations `P` reaches.** -/
theorem twoLawPoweredSum_zero {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    (P Q : G.ProdFun) (R : V) : G.twoLawPoweredSum P Q (0 : ℝ) R = ∑' (τ : G.Derivation R), if (0
    : ℝ) < PricedGrammars.Skeleton.Derivation.prob P τ then ENNReal.ofReal
    (PricedGrammars.Skeleton.Derivation.prob Q τ) else (0 : ENNReal) := by
  rw [twoLawPoweredSum_eq]
  refine tsum_congr fun τ => ?_
  split_ifs
  · rw [ENNReal.rpow_zero, one_mul, sub_zero, ENNReal.rpow_one]
  · rfl

open Filter Set in
open scoped Topology in
/-- The two-law production factor is finite at strictly positive `Q`. -/
theorem twoLawFactor_ne_top {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {P Q : G.ProdFun} (α : ℝ) {R : V} {p : G.Production R} (hQ : (0 : ℝ) < Q R p) : G.twoLawFactor P
        Q α R
    p ≠ ⊤ := by
  rw [twoLawFactor_eq]
  split_ifs with hP
  · exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 hP).ne' ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 hQ).ne' ENNReal.ofReal_ne_top)
  · exact ENNReal.zero_ne_top

section

open Filter Set
open scoped Topology
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **The divergence order is at most a component order** once the criterion holds for its radius:
if `g(α) > 1` at an order `α ≥ 1` forces `Z^{(α)}(s) = ∞`, then
`α_c ≤ sup {α ≥ 1 : g(α) ≤ 1}`. -/
theorem twoLawDivergenceOrder_le_componentOrder {P Q : G.ProdFun} {s : V} {g : ℝ → ℝ}
    (hcrit : ∀ α : ℝ, 1 ≤ α → 1 < g α → G.twoLawPoweredSum P Q α s = ⊤) :
    G.twoLawDivergenceOrder P Q s
      ≤ sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧ g a ≤ 1}) := by
  rw [twoLawDivergenceOrder_eq]
  refine sSup_le ?_
  rintro _ ⟨a, ⟨ha1, hfin⟩, rfl⟩
  by_cases hle : g a ≤ 1
  · exact le_sSup ⟨a, ⟨ha1, hle⟩, rfl⟩
  · exact absurd (hcrit a ha1 (not_le.1 hle)) hfin

/-- **The real value of the production factor** where both rows are positive:
`P(p|R)^α·Q(p|R)^{1−α}`. -/
theorem toReal_twoLawFactor {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {P Q : G.ProdFun} (α : ℝ) {R : V} {p : G.Production R} (hP : (0 : ℝ) < P R p) (hQ : (0 : ℝ) < Q
        R p) :
    (G.twoLawFactor P Q α R p).toReal = P R p ^ α * Q R p ^ ((1 : ℝ) - α) := by
  rw [twoLawFactor_eq, if_pos hP, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hP.le, ENNReal.toReal_ofReal hQ.le]

/-- **At two strictly positive assignments the two-law mean matrix is the factor matrix.** -/
theorem meanMatrix_rpow_eq_twoLawFactor {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : ∀ (T : V) (q : G.Production T), (0 : ℝ) < P T q)
    (hQ : ∀ (T : V) (q : G.Production T), (0 : ℝ) < Q T q) (α : ℝ) : (G.meanMatrix fun R p ↦ P R p ^
        α *
    Q R p ^ ((1 : ℝ) - α)) = G.meanMatrix fun R p ↦ (G.twoLawFactor P Q α R p).toReal := by
  ext R S
  simp only [meanMatrix_apply, toReal_twoLawFactor α (hP R _) (hQ R _)]

/-- A nonzero two-law production factor sits on a production of positive `P`-row. -/
theorem pos_of_twoLawFactor_ne_zero {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun} {α : ℝ} {R : V} {p :
        G.Production R}
    (h : G.twoLawFactor P Q α R p ≠ (0 : ENNReal)) : (0 : ℝ) < P R p := by
  by_contra hP
  exact h (by rw [twoLawFactor_eq, if_neg hP])

/-- The real value of the production factor where `P` vanishes is `0`. -/
theorem toReal_twoLawFactor_of_not_pos {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun} (α : ℝ) {R : V} {p :
        G.Production R}
    (hP : ¬(0 : ℝ) < P R p) : (G.twoLawFactor P Q α R p).toReal = (0 : ℝ) := by
  rw [twoLawFactor_eq, if_neg hP, ENNReal.toReal_zero]

/-- The two-law production factor is nonzero where both rows are positive. -/
theorem twoLawFactor_ne_zero {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {P Q : G.ProdFun} (α : ℝ) {R : V} {p : G.Production R} (hP : (0 : ℝ) < P R p) (hQ : (0 : ℝ) < Q
        R p) :
    G.twoLawFactor P Q α R p ≠ (0 : ENNReal) := by
  rw [twoLawFactor_eq, if_pos hP]
  exact mul_ne_zero (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hP) ENNReal.ofReal_ne_top).ne'
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hQ) ENNReal.ofReal_ne_top).ne'

/-- At order one the factor matrix is the mean matrix of `P`, at nonnegative `P`. -/
theorem meanMatrix_twoLawFactor_one {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {P : G.ProdFun}
    (hP : ∀ (T : V) (q : G.Production T), (0 : ℝ) ≤ P T q) (Q : G.ProdFun) : (G.meanMatrix fun R p ↦
    (G.twoLawFactor
    P Q (1 : ℝ) R p).toReal) = G.meanMatrix P := by
  congr 1
  funext R p
  rw [twoLawFactor_eq]
  split_ifs with h
  · rw [ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, mul_one, ENNReal.toReal_ofReal h.le]
  · rw [ENNReal.toReal_zero, le_antisymm (not_lt.1 h) (hP R p)]

/-- **The row slack of two laws.** At a row `P` that is a law and a strictly positive row `Q` that
is a law, for `α > 1`: `Σ_p P(p)^α·Q(p)^{1−α} ≥ 1` (Jensen's inequality for `x ↦ x^α` under `Q`),
strictly when the two rows differ. -/
theorem one_le_sum_toReal_twoLawFactor {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun} {R : V}
    (hP : ∀ (p : G.Production R), (0 : ℝ) ≤ P R p) (hPs : ∑ p, P R p = (1 : ℝ))
    (hQ : ∀ (p : G.Production R), (0 : ℝ) < Q R p) (hQs : ∑ p, Q R p = (1 : ℝ)) {α : ℝ}
    (hα : (1 : ℝ) < α) :
    (1 : ℝ) ≤ ∑ p, (G.twoLawFactor P Q α R p).toReal ∧ ((∃ p, P R p ≠ Q R p) → (1 : ℝ) < ∑ p,
    (G.twoLawFactor P Q α R p).toReal) := by
  have hterm : ∀ p, (G.twoLawFactor P Q α R p).toReal = Q R p • (P R p / Q R p) ^ α := by
    intro p
    by_cases h : 0 < P R p
    · rw [toReal_twoLawFactor α h (hQ p), smul_eq_mul, Real.div_rpow (hP p) (hQ p).le,
        Real.rpow_sub (hQ p), Real.rpow_one]
      field_simp
    · have h0 : P R p = 0 := le_antisymm (not_lt.1 h) (hP p)
      rw [toReal_twoLawFactor_of_not_pos α h, h0, zero_div, Real.zero_rpow (by linarith),
        smul_eq_mul, mul_zero]
  have hsum : ∑ p : G.Production R, (G.twoLawFactor P Q α R p).toReal
      = ∑ p : G.Production R, Q R p • (P R p / Q R p) ^ α := Finset.sum_congr rfl fun p _ => hterm p
  have hmean : ∑ p : G.Production R, Q R p • (P R p / Q R p) = 1 := by
    rw [← hPs]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_eq_mul]
    field_simp [(hQ p).ne']
  have hmem : ∀ p ∈ (Finset.univ : Finset (G.Production R)), P R p / Q R p ∈ Set.Ici (0 : ℝ) :=
    fun p _ => div_nonneg (hP p) (hQ p).le
  have hjen := (convexOn_rpow hα.le).map_sum_le (fun p _ => (hQ p).le) hQs hmem
  simp only [hmean, Real.one_rpow] at hjen
  refine ⟨hsum ▸ hjen, fun ⟨p, hp⟩ => ?_⟩
  have hlt := ((strictConvexOn_rpow hα).map_sum_lt_iff_of_pos' (fun p _ => hQ p) hQs hmem).2
    ⟨p, Finset.mem_univ p, by
      rw [hmean]
      intro h
      exact hp ((div_eq_one_iff_eq (hQ p).ne').1 h)⟩
  simp only [hmean, Real.one_rpow] at hlt
  exact hsum ▸ hlt

/-- **A lower bound on the production factor uniform over `[1, A]`.** At `P(p|R) ≥ 0` and
`Q(p|R) > 0`, for every order `α ∈ [1, A]`:
`min (P(p|R), P(p|R)^A·Q(p|R)^{1−A}) ≤ P(p|R)^α·Q(p|R)^{1−α}` (the logarithm of the right side is
affine in the order). -/
theorem ofReal_min_le_twoLawFactor {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun} {R : V} {p : G.Production R}
    (hP : (0 : ℝ) ≤ P R p) (hQ : (0 : ℝ) < Q R p) {α A : ℝ} (hα : (1 : ℝ) ≤ α) (hαA : α ≤ A) :
    ENNReal.ofReal (Min.min (P R p) (P R p ^ A * Q R p ^ ((1 : ℝ) - A))) ≤
      G.twoLawFactor P Q α R p := by
  by_cases h : 0 < P R p
  · rw [← ENNReal.ofReal_toReal (twoLawFactor_ne_top α hQ), toReal_twoLawFactor α h hQ]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∀ a : ℝ, P R p ^ a * Q R p ^ (1 - a)
        = Real.exp (Real.log (P R p) * a + Real.log (Q R p) * (1 - a)) := fun a => by
      rw [Real.rpow_def_of_pos h, Real.rpow_def_of_pos hQ, ← Real.exp_add]
    rw [e A, e α, min_le_iff]
    rcases le_or_gt (Real.log (Q R p)) (Real.log (P R p)) with hd | hd
    · left
      calc P R p = Real.exp (Real.log (P R p)) := (Real.exp_log h).symm
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hα) (sub_nonneg.2 hd)])
    · right
      exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hαA) (sub_pos.2 hd).le])
  · have h0 : P R p = 0 := le_antisymm (not_lt.1 h) hP
    rw [h0, Real.zero_rpow (by linarith), zero_mul, min_self, ENNReal.ofReal_zero]
    exact bot_le

open Topology in
/-- **The Neumann series at drawn rows**: at drawn rows `P` on a skeleton, `Σ_k (M_Pᵀ)^k·e_s` sums
to the tree-law visitation of `P` from `s`. -/
theorem hasSum_treeLawVisitation_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P) (s : V) : HasSum (fun k
        ↦ ((G.meanMatrix
    P).transpose ^ k).mulVec (Pi.single s (1 : ℝ))) (G.treeLawVisitation P s) :=
  hasSum_treeLawVisitation (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows
      hP)
    s

end

end Visitation

end Skeleton

end PricedGrammars
