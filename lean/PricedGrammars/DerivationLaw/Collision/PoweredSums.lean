/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.Occupancy
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Pricing.ComponentPassSolve

/-!
# Powered sums of a derivation law, its diversity ladder, and collisions in a batch

Rows `Q(p|R)` give each complete derivation `τ` the probability `P(τ) = Π_{u ∈ τ} Q(p_u|R_u)`. This
file names the sums of the powers of those probabilities and the quantities read from them: the
powered sum `Y_k(s) = Σ_τ P(τ)^k` (the Rényi sum of order `k` of the derivation law, the standard
name), the powered operator and the iteration of that operator from zero, the diversity of order
`k`, the diversity at the far end of the ladder, the critical order, the collision probability, the
code length of a derivation and its variance, the powered transfer matrix, and — for a batch of
draws — the number of coinciding pairs and the number of repeats. At a priced grammar every object
is read at the pricing output `P(p|R) = m_p·Γ̄(R)/(n_R·Γ̄(p))`, so each is a function of the charge,
the shares and the solved charges.

## Main definitions

* `Skeleton.Derivation.codeLength` — the code length `−ln P(τ)` of a derivation.
* `Skeleton.poweredSum` — `Y_k(s) = Σ_τ P(τ)^k ∈ [0, ∞]`, for every real `k`.
* `Skeleton.collisionProbability` — the collision probability `Y_2(s)`: two independent derivations
  from `s` coincide with this probability when the derivations from `s` carry total mass one.
* `Skeleton.poweredStep`, `Skeleton.poweredIter` — the powered operator
  `Y ↦ (R ↦ Σ_p Q(p|R)^k·Π_S Y(S)^{c_p(S)})` on `V → [0, ∞]` and its iterates from zero.
* `Skeleton.renyiDiversity` — `eff_k(s) = Y_k(s)^{1/(1−k)}` for `k ≠ 1`, and the
  exponential of the derivation entropy at `k = 1`.
* `Skeleton.maxDiversity` — `eff_∞(s) = 1 / sup_τ P(τ)`.
* `Skeleton.criticalOrder` — `k_c(s) = inf {k : Y_k(s) < ∞}` in `EReal`.
* `Skeleton.varentropy` — the variance of the code length under the derivation measure.
* `Skeleton.poweredMatrix` — `M_β(R,S) = Σ_p Q(p|R)^β·c_p(S)`.
* `Draws.collisionCount`, `Draws.repeats` — the number of unordered coinciding pairs in a batch,
  and the batch size minus the distinct count `ProbabilityTheory.Occupancy.distinctCount`.
* The `PricedGrammar` readings of every law-level object.

## Main results

Definitional lemmas: unfolding equations, the iterates of the powered operator from zero,
the powered matrix at order one is the mean matrix `Skeleton.meanMatrix` (of `Moments`) of
the rows, and the powered matrix of a priced grammar at order one is its mean matrix. Beyond
those:

* `BatchCollision.renyiDiversity_two` — the diversity of order two is the inverse of the powered
  sum at order two.
* `Skeleton.hasSum_prob_rpow` — at nonnegative rows and an order `β ≥ 0` with `Y_β(T)`
  finite, the real powers `P(τ)^β` of the derivations from `T` sum to `Y_β(T)` read in `ℝ`.
* `BatchCollision.poweredStep_mono`, `BatchCollision.poweredIter_monotone`,
  `BatchCollision.poweredIter_le_of_poweredStep_le` — the powered operator is monotone, its
  iteration from zero increases, and every supersolution dominates every iterate.
* `PoweredComponent.poweredMatrix_le_of_le`, `PoweredComponent.poweredMatrix_le_meanMatrix` — at a
  proper, strictly positive law, raising the order lowers every entry of the powered matrix, and
  at an order at least one it is dominated by the mean matrix.
* `PoweredComponent.poweredMatrix_zero_apply`, `PoweredComponent.continuous_poweredMatrix` — at
  order
  zero the powered matrix counts the references; at strictly positive rows it is continuous in
  the order.
* `Skeleton.poweredMatrix_le_poweredMatrix_of_le` — at a nonnegative order the powered
  matrix is monotone in nonnegative rows.
* `Skeleton.poweredSum_antitone_of_isProperLaw` — for proper rows `Q` the powered sum
  `Y_k(s) = Σ_τ P(τ)^k` is antitone in the order `k ∈ ℝ`.
* `PoweredDivergence.one_le_sum_rpow`, `PoweredDivergence.one_lt_sum_rpow` — on a
  skeleton at a proper, strictly positive law, every row has `Σ_p Q(p|R)^β ≥ 1` at `β ≤ 1`,
  strictly at `β < 1` when some production of the row has probability below one.
* `PoweredComponent.poweredMatrix_le_meanMatrix_of_isDrawnRows` — on a skeleton at
  drawn rows and an order at least one, the powered matrix is bounded entrywise by the mean matrix.

## Modeling decisions

* **The law is measured, not changed.** `P(τ)` is the sibling `Derivation.prob` of the rows `Q`;
  at a priced grammar `Q` is the pricing output of `(γ, m, Γ̄)`. A power `P(τ)^k` is summed as a
  number; no new law is defined from it.
* **Powered sums live in `[0, ∞]`.** `poweredSum Q k s` is the `ℝ≥0∞`-valued `tsum` of
  `ofReal(P(τ))^k` (`ENNReal.rpow`), so divergence is the value `∞` and no summability side
  condition enters. Conventions of `ENNReal.rpow`: `0^0 = 1`, `0^k = 0` for `k > 0`, `0^k = ∞` for
  `k < 0`; a negative `P(τ)` is read as `0` (`ENNReal.ofReal`). At a priced grammar every
  derivation has positive probability (a theorem), so these conventions do not fire there.
* **The iteration from zero** of the powered operator is the `t`-fold iterate
  `poweredIter Q k t`.
* **The diversity ladder.** `renyiDiversity Q k s` is `ℝ≥0∞`-valued. For `k ≠ 1` it is
  `Y_k(s)^{1/(1−k)}` with `ENNReal.rpow`: VALUE `∞` when `Y_k(s) = ∞` and `k < 1`; VALUE `∞` when
  `Y_k(s) = 0` and `k > 1` (no derivation of positive probability). At `k = 1` it is
  `ofReal(eff(s))` with the sibling `derivationDiversity`, which is `exp` of the sibling
  derivation entropy; JUNK VALUE `1` when the entropy family is not summable (inherited).
  `maxDiversity Q s` is the inverse of the supremum of `ofReal(P(τ))` over derivations from `s`;
  VALUE `∞` when that supremum is `0`.
* **The critical order** is the `EReal` infimum of the real orders at which `Y_k(s)` is finite:
  `⊥` when every real order is finite, `⊤` when none is. At proper rows, where `k ↦ Y_k(s)` is
  antitone (`Skeleton.poweredSum_antitone_of_isProperLaw`), the orders of a finite powered sum
  form an upper ray, and the critical order is the abscissa of convergence of the series
  `Σ_τ e^{−k·(−ln P(τ))}` in the order `k`.
* **The code length** `−ln P(τ)` uses `Real.log` (`log 0 = 0`). `varentropy Q hQ s` is Mathlib's
  `ProbabilityTheory.variance` of the code length under the sibling `derivationMeasure`. JUNK
  VALUE: `0` when the code length is not square integrable (`evariance = ∞`), and `0` off
  subcriticality, where the derivation measure is the zero measure.
* **The powered matrix** uses the real power `Q(p|R)^β` (`Real.rpow`: `0^0 = 1`, `0^β = 0` for
  `β ≠ 0`, not the analytic power at a negative base). Its restriction to a set of rules is the
  `Matrix.blockOn`, and its radius on a component is read by the sibling component module;
  neither is re-defined here. The path class is the sibling `Condensation.IsPathClassFrom`.
* **A batch of draws** is `ω : Fin N → T` for any type `T` (derivations from a start, in use).
  `collisionCount ω` counts the index pairs `i < j` with `ω i = ω j`, equality decided
  classically (derivations carry no decidable equality). `repeats ω = N − distinctCount ω` in
  `ℕ`; the truncated subtraction never truncates because the distinct count is at most `N`
  (a theorem, not proved here). The law of a batch is a product of derivation measures, formed
  where it is used.

## Scope

Objects, definitional lemmas, the reading of the diversity at order two, the real reading of a
finite powered sum as a sum, and the elementary facts listed above on the powered operator, the
powered matrix and the row sums. Nothing here proves that `poweredSum` is the least fixed point of
`poweredStep` or the supremum of its iterates, that `Y_1 = 1` or `Y_k ≤ 1` for `k ≥ 1`, any
monotonicity of the ladder (the antitonicity of `k ↦ Y_k(s)` at proper rows is listed above), any
value or bound of the critical order, that the
code length has finite variance or that `ln Y_k` is its cumulant generating function, any identity
for the expected number of collisions or repeats, the weight-form factorisation of the powered
matrix, or any property of its spectral radius.

## Tags

powered sum, Rényi sum, collision probability, diversity of order k, critical order,
abscissa of convergence, varentropy, powered matrix, collisions
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-! ### The code length of a derivation -/

namespace Derivation

variable {G : Skeleton V}

/-- **The code length** of a derivation under rows `Q`: `−ln P(τ)`, with `P(τ)` the sibling
`Derivation.prob` (`Real.log`, so VALUE `0` at a null derivation). -/
noncomputable def codeLength (Q : G.ProdFun) {R : V} (τ : G.Derivation R) : ℝ :=
  -Real.log (τ.prob Q)

/-- Unfolding the code length. -/
lemma codeLength_eq (Q : G.ProdFun) {R : V} (τ : G.Derivation R) :
    τ.codeLength Q = -Real.log (τ.prob Q) := rfl

end Derivation

/-! ### Powered sums and the powered operator -/

section Powered

variable (G : Skeleton V)

/-- **The powered sum** `Y_k(s) = Σ_τ P(τ)^k` over all derivations from `s` under rows `Q`, at a
real order `k`, in `[0, ∞]`. `ENNReal.rpow` conventions: `0^0 = 1`, `0^k = ∞` for `k < 0`; a
negative `P(τ)` counts as `0`. -/
noncomputable def poweredSum (Q : G.ProdFun) (k : ℝ) (s : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) ^ k

/-- Unfolding the powered sum. -/
lemma poweredSum_eq (Q : G.ProdFun) (k : ℝ) (s : V) :
    G.poweredSum Q k s = ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) ^ k := rfl

/-- **The collision probability** `Y_2(s)`: the powered sum at order two, the probability that
two independent derivations from `s` coincide when the derivations from `s` carry total mass one. -/
noncomputable def collisionProbability (Q : G.ProdFun) (s : V) : ℝ≥0∞ :=
  G.poweredSum Q 2 s

/-- Unfolding the collision probability. -/
lemma collisionProbability_eq (Q : G.ProdFun) (s : V) : G.collisionProbability Q s = G.poweredSum Q
    2 s :=
  rfl

open scoped Classical in
/-- **The powered operator** at order `k` under rows `Q`:
`Y ↦ (R ↦ Σ_p Q(p|R)^k·Π_S Y(S)^{c_p(S)})` on `V → [0, ∞]` (`ENNReal.rpow` for the row power,
natural powers for the multiplicities). -/
noncomputable def poweredStep (Q : G.ProdFun) (k : ℝ) (Y : V → ℝ≥0∞) : V → ℝ≥0∞ :=
  fun R =>
    ∑ p : G.Production R, ENNReal.ofReal (Q R p) ^ k * ∏ S, Y S ^ G.mult R p S

/-- The powered operator at a rule. -/
lemma poweredStep_apply (Q : G.ProdFun) (k : ℝ) (Y : V → ℝ≥0∞) {R : V}
    :
    G.poweredStep Q k Y R =
      ∑ p : G.Production R, ENNReal.ofReal (Q R p) ^ k * ∏ S, Y S ^ G.mult R p S := by
  classical
  simp [poweredStep]

/-- **The iteration of the powered operator from zero**: its `t`-th iterate at the zero vector. -/
noncomputable def poweredIter (Q : G.ProdFun) (k : ℝ) (t : ℕ) : V → ℝ≥0∞ :=
  (G.poweredStep Q k)^[t] 0

/-- The iteration starts at zero. -/
@[simp]
lemma poweredIter_zero (Q : G.ProdFun) (k : ℝ) : G.poweredIter Q k 0 = 0 := rfl

/-- One more step of the iteration applies the powered operator. -/
lemma poweredIter_succ (Q : G.ProdFun) (k : ℝ) (t : ℕ) :
    G.poweredIter Q k (t + 1) = G.poweredStep Q k (G.poweredIter Q k t) :=
  Function.iterate_succ_apply' _ _ _

end Powered

/-! ### The diversity ladder and the critical order -/

section Ladder

variable (G : Skeleton V)

open scoped Classical in
/-- **The diversity of order `k`** from `s` under rows `Q`: `Y_k(s)^{1/(1−k)}` for `k ≠ 1`
(`ENNReal.rpow`; VALUE `∞` when `Y_k(s) = ∞` and `k < 1`, and when `Y_k(s) = 0` and `k > 1`), and
`ofReal(eff(s))` at `k = 1`, with `eff` the sibling `derivationDiversity` (JUNK VALUE `1` when
the entropy family is not summable). -/
noncomputable def renyiDiversity (Q : G.ProdFun) (k : ℝ) (s : V) : ℝ≥0∞ :=
  if k = 1 then ENNReal.ofReal (G.derivationDiversity Q s)
  else G.poweredSum Q k s ^ (1 / (1 - k))

/-- The diversity of order one is the diversity of the derivation law. -/
lemma renyiDiversity_one (Q : G.ProdFun) (s : V) :
    G.renyiDiversity Q 1 s = ENNReal.ofReal (G.derivationDiversity Q s) := by
  simp [renyiDiversity]

/-- The diversity of an order other than one is a root of the powered sum. -/
lemma renyiDiversity_of_ne_one (Q : G.ProdFun) {k : ℝ} (hk : k ≠ 1) (s : V) :
    G.renyiDiversity Q k s = G.poweredSum Q k s ^ (1 / (1 - k)) := by
  simp [renyiDiversity, hk]

/-- **The diversity at the far end of the ladder** from `s` under rows `Q`:
`eff_∞(s) = 1 / sup_τ P(τ)` in `[0, ∞]`. VALUE `∞` when the supremum is `0`. -/
noncomputable def maxDiversity (Q : G.ProdFun) (s : V) : ℝ≥0∞ :=
  (⨆ τ : G.Derivation s, ENNReal.ofReal (τ.prob Q))⁻¹

/-- Unfolding the far-end diversity. -/
lemma maxDiversity_eq (Q : G.ProdFun) (s : V) :
    G.maxDiversity Q s = (⨆ τ : G.Derivation s, ENNReal.ofReal (τ.prob Q))⁻¹ := rfl

/-- **The critical order** from `s` under rows `Q`: `k_c(s) = inf {k ∈ ℝ : Y_k(s) < ∞}` in
`EReal`. VALUE `⊥` when every real order gives a finite powered sum, `⊤` when none does. -/
noncomputable def criticalOrder (Q : G.ProdFun) (s : V) : EReal :=
  sInf ((fun k : ℝ => (k : EReal)) '' {k : ℝ | G.poweredSum Q k s ≠ ⊤})

/-- Unfolding the critical order. -/
lemma criticalOrder_eq (Q : G.ProdFun) (s : V) :
    G.criticalOrder Q s = sInf ((fun k : ℝ => (k : EReal)) '' {k : ℝ | G.poweredSum Q k s ≠ ⊤}) :=
  rfl

variable [DecidableEq V]

/-- **The varentropy** from `s` under proper rows `Q`: the variance of the code length
`−ln P(τ)` under the sibling `derivationMeasure`. JUNK VALUE: `0` when the code length is not
square integrable, and `0` off subcriticality (zero measure). -/
noncomputable def varentropy (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V) : ℝ :=
  ProbabilityTheory.variance (fun τ : G.Derivation s => τ.codeLength Q)
    (G.derivationMeasure Q hQ s)

/-- Unfolding the varentropy of proper rows. -/
lemma varentropy_eq (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V) :
    G.varentropy Q hQ s =
      ProbabilityTheory.variance (fun τ : G.Derivation s => τ.codeLength Q)
        (G.derivationMeasure Q hQ s) := rfl

end Ladder

/-! ### The powered transfer matrix -/

section Matrix

variable (G : Skeleton V)

/-- **The powered transfer matrix** `M_β(R,S) = Σ_p Q(p|R)^β·c_p(S)` of rows `Q` at a real order
`β` (`Real.rpow`: `0^0 = 1`, `0^β = 0` for `β ≠ 0`). -/
noncomputable def poweredMatrix (Q : G.ProdFun) (β : ℝ) : Matrix V V ℝ :=
  Matrix.of fun R S => ∑ p : G.Production R, Q R p ^ β * (G.mult R p S : ℝ)

/-- The entries of the powered transfer matrix. -/
@[simp]
lemma poweredMatrix_apply (Q : G.ProdFun) (β : ℝ) (R S : V) :
    G.poweredMatrix Q β R S = ∑ p : G.Production R, Q R p ^ β * (G.mult R p S : ℝ) := rfl

/-- At order one the powered transfer matrix is the mean matrix `meanMatrix` of the
rows. -/
lemma poweredMatrix_one (Q : G.ProdFun) : G.poweredMatrix Q 1 = G.meanMatrix Q := by
  ext R S
  simp [meanMatrix_apply]

end Matrix

/-! ### Readings at a priced grammar -/

namespace PricedGrammar

variable {G : Skeleton V}

/-- **The powered sum** `Y_k(s)` of a priced grammar, at its output rows. -/
noncomputable def poweredSum (P : G.PricedGrammar) (k : ℝ) (s : V) : ℝ≥0∞ :=
  G.poweredSum P.output k s

/-- The powered sum of a priced grammar unfolds. -/
@[simp]
lemma poweredSum_eq (P : G.PricedGrammar) (k : ℝ) (s : V) :
    P.poweredSum k s = G.poweredSum P.output k s := rfl

/-- **The powered operator** of a priced grammar, at its output rows. -/
noncomputable def poweredStep (P : G.PricedGrammar) (k : ℝ) (Y : V → ℝ≥0∞) : V → ℝ≥0∞ :=
  G.poweredStep P.output k Y

/-- The powered operator of a priced grammar unfolds. -/
@[simp]
lemma poweredStep_eq (P : G.PricedGrammar) (k : ℝ) (Y : V → ℝ≥0∞) :
    P.poweredStep k Y = G.poweredStep P.output k Y := rfl

/-- **The diversity of order `k`** of a priced grammar. -/
noncomputable def renyiDiversity (P : G.PricedGrammar) (k : ℝ) (s : V) : ℝ≥0∞ :=
  G.renyiDiversity P.output k s

/-- The diversity of order `k` of a priced grammar unfolds. -/
@[simp]
lemma renyiDiversity_eq (P : G.PricedGrammar) (k : ℝ) (s : V) :
    P.renyiDiversity k s = G.renyiDiversity P.output k s := rfl

/-- **The far-end diversity** of a priced grammar. -/
noncomputable def maxDiversity (P : G.PricedGrammar) (s : V) : ℝ≥0∞ :=
  G.maxDiversity P.output s

/-- The far-end diversity of a priced grammar unfolds. -/
@[simp]
lemma maxDiversity_eq (P : G.PricedGrammar) (s : V) :
    P.maxDiversity s = G.maxDiversity P.output s := rfl

/-- **The critical order** of a priced grammar. -/
noncomputable def criticalOrder (P : G.PricedGrammar) (s : V) : EReal :=
  G.criticalOrder P.output s

/-- The critical order of a priced grammar unfolds. -/
@[simp]
lemma criticalOrder_eq (P : G.PricedGrammar) (s : V) :
    P.criticalOrder s = G.criticalOrder P.output s := rfl

/-- **The powered transfer matrix** of a priced grammar, entries
`Σ_p (m_p·Γ̄(R)/(n_R·Γ̄(p)))^β·c_p(S)`. -/
noncomputable def poweredMatrix (P : G.PricedGrammar) (β : ℝ) : Matrix V V ℝ :=
  G.poweredMatrix P.output β

/-- The powered transfer matrix of a priced grammar unfolds. -/
@[simp]
lemma poweredMatrix_eq (P : G.PricedGrammar) (β : ℝ) :
    P.poweredMatrix β = G.poweredMatrix P.output β := rfl

variable [DecidableEq V]

/-- **The varentropy** of a priced grammar from `s`. -/
noncomputable def varentropy (P : G.PricedGrammar) (s : V) : ℝ :=
  G.varentropy P.output P.output_isProperLaw s

/-- The varentropy of a priced grammar unfolds. -/
@[simp]
lemma varentropy_eq (P : G.PricedGrammar) (s : V) :
    P.varentropy s = G.varentropy P.output P.output_isProperLaw s := rfl

end PricedGrammar

end Skeleton

/-! ### Collisions and repeats in a batch of draws -/

namespace Draws

variable {T : Type*} {N : ℕ}

open scoped Classical in
/-- **The collision count** of a batch `ω : Fin N → T`: the number of unordered pairs of
positions `i < j` carrying the same value (equality decided classically). -/
noncomputable def collisionCount (ω : Fin N → T) : ℕ :=
  (Finset.univ.filter fun q : Fin N × Fin N => q.1 < q.2 ∧ ω q.1 = ω q.2).card

open scoped Classical in
/-- Unfolding the collision count. -/
lemma collisionCount_eq (ω : Fin N → T) :
    collisionCount ω =
      (Finset.univ.filter fun q : Fin N × Fin N => q.1 < q.2 ∧ ω q.1 = ω q.2).card := rfl

/-- **The repeats** of a batch `ω : Fin N → T`: the batch size minus the distinct count
`ProbabilityTheory.Occupancy.distinctCount` (truncated subtraction in `ℕ`, which does not truncate
since the
distinct count is at most `N`). -/
noncomputable def repeats (ω : Fin N → T) : ℕ :=
  N - ProbabilityTheory.Occupancy.distinctCount ω

/-- Unfolding the repeats. -/
lemma repeats_eq (ω : Fin N → T) : repeats ω = N - ProbabilityTheory.Occupancy.distinctCount ω
    := rfl

end Draws

/-! ### The diversity of order two -/

namespace BatchCollision

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The diversity of order two is the inverse of the powered sum at order two.** -/
theorem renyiDiversity_two (Q : G.ProdFun) (s : V) :
    G.renyiDiversity Q 2 s = (G.collisionProbability Q s)⁻¹ := by
  rw [G.renyiDiversity_of_ne_one Q (by norm_num) s, Skeleton.collisionProbability_eq,
    show ((1 : ℝ) / (1 - 2)) = (-1 : ℝ) by norm_num, ENNReal.rpow_neg_one]

end BatchCollision

namespace SingleReferenceStrata

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The powered transfer matrix is nonnegative at a nonnegative assignment. -/
lemma poweredMatrix_nonneg {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) (β : ℝ) (R S :
    V) :
    0 ≤ G.poweredMatrix Q β R S :=
  Finset.sum_nonneg fun p _ => mul_nonneg (Real.rpow_nonneg (hQ R p) β) (Nat.cast_nonneg _)

/-- The powered transfer matrix read in `[0, ∞]`. Here `Q` is nonnegative and `0 ≤ β`. -/
lemma ofReal_poweredMatrix {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {β : ℝ}
    (hβ : 0 ≤ β) (R S : V) :
    ENNReal.ofReal (G.poweredMatrix Q β R S)
      = ∑ p : G.Production R, ENNReal.ofReal (Q R p) ^ β * (G.mult R p S : ℝ≥0∞) := by
  rw [poweredMatrix_apply, ENNReal.ofReal_sum_of_nonneg
    (fun p _ => mul_nonneg (Real.rpow_nonneg (hQ R p) β) (Nat.cast_nonneg _))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hQ R p) β),
    ENNReal.ofReal_rpow_of_nonneg (hQ R p) hβ, ENNReal.ofReal_natCast]

end SingleReferenceStrata

open PricedGrammars.BatchCollision ProbabilityTheory.Occupancy in
open PricedGrammars.DerivationLaw in
open Skeleton in
/-- **The powered operator is monotone**: raising the vector it is applied to raises every entry
of the result. -/
lemma BatchCollision.poweredStep_mono {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) (k : ℝ) : Monotone (G.poweredStep
    Q k) := by
  classical
  intro Y Y' hY R
  rw [G.poweredStep_apply Q k Y, G.poweredStep_apply Q k Y']
  exact Finset.sum_le_sum fun p _ =>
    mul_le_mul_right (Finset.prod_le_prod' fun S _ => pow_le_pow_left' (hY S) _) _

open PricedGrammars.BatchCollision ProbabilityTheory.Occupancy in
open PricedGrammars.DerivationLaw in
open Skeleton in
/-- **The iteration from zero increases**: the powered operator is monotone and starts below
everything. -/
lemma BatchCollision.poweredIter_monotone {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) (k : ℝ) : Monotone (G.poweredIter
    Q k) := by
  refine monotone_nat_of_le_succ fun t => ?_
  induction t with
  | zero =>
      rw [G.poweredIter_zero Q k]
      exact fun _ => _root_.zero_le
  | succ t ih =>
      have hstep := poweredStep_mono Q k ih
      rwa [← G.poweredIter_succ Q k t, ← G.poweredIter_succ Q k (t + 1)] at hstep

open PricedGrammars.BatchCollision ProbabilityTheory.Occupancy in
open PricedGrammars.DerivationLaw in
open Skeleton in
/-- **Every supersolution dominates every iterate** of the powered operator from zero. -/
lemma BatchCollision.poweredIter_le_of_poweredStep_le {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) (k : ℝ) {Y : V → ENNReal}
    (hY : G.poweredStep Q k Y ≤ Y) (t : ℕ) : G.poweredIter Q k t ≤ Y := by
  induction t with
  | zero =>
      rw [G.poweredIter_zero Q k]
      exact fun _ => _root_.zero_le
  | succ t ih =>
      rw [G.poweredIter_succ Q k t]
      exact (poweredStep_mono Q k ih).trans hY

open Matrix in
open Skeleton in
/-- **Raising the order lowers every entry of the powered transfer matrix**, at a probability law.
Here the law `Q` is strictly positive. -/
theorem PoweredComponent.poweredMatrix_le_of_le {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) (R S : V) : G.poweredMatrix Q β₂ R S ≤
    G.poweredMatrix Q β₁ R S := by
  simp only [poweredMatrix_apply]
  refine Finset.sum_le_sum fun p _ => ?_
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge (hQpos R p) (apply_le_one hQp p) h) (Nat.cast_nonneg _)

open Matrix in
open Skeleton in
/-- **At an order at least one the powered transfer matrix is dominated by the mean matrix.** Here
`Q` is proper and strictly positive. -/
theorem PoweredComponent.poweredMatrix_le_meanMatrix {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) {β : ℝ} (hβ : (1 : ℝ) ≤ β) (R S : V) : G.poweredMatrix Q β R S ≤
    G.meanMatrix Q R S := by
  have h := poweredMatrix_le_of_le hQp hQpos hβ R S
  rwa [G.poweredMatrix_one Q] at h

open Matrix in
open Skeleton in
/-- **At order zero the powered transfer matrix counts the references.** -/
theorem PoweredComponent.poweredMatrix_zero_apply {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) (R S : V) : G.poweredMatrix Q (0
    : ℝ) R S = ∑ p, (↑(G.mult R p S) : ℝ) := by
  simp only [poweredMatrix_apply, Real.rpow_zero, one_mul]

open Matrix in
open Skeleton in
/-- **The powered transfer matrix moves continuously with the order.** Here `Q` is strictly
positive. -/
theorem PoweredComponent.continuous_poweredMatrix {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQpos : G.IsPositiveLaw Q) :
    Continuous fun β ↦ G.poweredMatrix Q β := by
  refine continuous_matrix fun R S => ?_
  simp only [poweredMatrix_apply]
  exact continuous_finsetSum _ fun q _ =>
    (Real.continuous_const_rpow (hQpos R q).ne').mul continuous_const

open Matrix in
open Skeleton in
/-- **The powered entries of a row of a probability law total at least one at every order up to
one.** Here the law `Q` is strictly positive. -/
theorem PoweredDivergence.one_le_sum_rpow {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) {β : ℝ} (hβ : β ≤ (1 : ℝ)) (T : V) : (1 : ℝ)
    ≤ ∑ p, Q T p ^ β := by
  rw [← hQp.2 T]
  refine Finset.sum_le_sum fun p _ => ?_
  have h := Real.rpow_le_rpow_of_exponent_ge (hQpos T p) (PoweredComponent.apply_le_one hQp p) hβ
  rwa [Real.rpow_one] at h

open Matrix in
open Skeleton in
/-- **A row with a production of probability strictly below one totals strictly more than one
strictly below order one.** Here `Q` is proper and strictly positive. -/
theorem PoweredDivergence.one_lt_sum_rpow {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) {β : ℝ} (hβ : β < (1 : ℝ)) {T : V}
    {p₀ : G.Production T} (hp₀ : Q T p₀ < (1 : ℝ)) : (1 : ℝ) < ∑ p, Q T p ^ β := by
  rw [← hQp.2 T]
  refine Finset.sum_lt_sum (fun p _ => ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
  · have h := Real.rpow_le_rpow_of_exponent_ge (hQpos T p) (PoweredComponent.apply_le_one hQp p)
        hβ.le
    rwa [Real.rpow_one] at h
  · have h := Real.rpow_lt_rpow_of_exponent_gt (hQpos T p₀) hp₀ hβ
    rwa [Real.rpow_one] at h

section

open PricedGrammars.Skeleton PricedGrammars.BatchCollision
    ProbabilityTheory.Occupancy
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **The powered likelihoods sum to the powered sum**, read in `ℝ`, wherever it is finite. Here `Q`
is nonnegative and `0 ≤ β`. -/
theorem Skeleton.hasSum_prob_rpow {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p)
    {β : ℝ}
    (hβ : 0 ≤ β) {T : V} (hY : G.poweredSum Q β T ≠ ⊤) :
    HasSum (fun τ : G.Derivation T => τ.prob Q ^ β) (G.poweredSum Q β T).toReal := by
  have hterm : ∀ τ : G.Derivation T,
      ENNReal.ofReal (τ.prob Q) ^ β = ENNReal.ofReal (τ.prob Q ^ β) := fun τ =>
    ENNReal.ofReal_rpow_of_nonneg (Derivation.prob_nonneg hQ τ) hβ
  have hY' : ∑' τ : G.Derivation T, ENNReal.ofReal (τ.prob Q ^ β) ≠ ⊤ := by
    rw [← tsum_congr hterm, ← poweredSum_eq]; exact hY
  have h := (ENNReal.summable_toReal hY').hasSum
  rw [← ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top, ← tsum_congr hterm,
    ← poweredSum_eq] at h
  simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg (Derivation.prob_nonneg hQ _) β)]
    using h

open Filter Topology in
/-- **The powered transfer matrix is monotone in nonnegative rows** at a nonnegative order. -/
theorem Skeleton.poweredMatrix_le_poweredMatrix_of_le {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ P R p) (hPQ : ∀ (R : V) (p : G.Production R), P
        R p ≤ Q R p)
    {β : ℝ} (hβ : (0 : ℝ) ≤ β) (R S : V) : G.poweredMatrix P β R S ≤ G.poweredMatrix Q β R S := by
  rw [poweredMatrix_apply, poweredMatrix_apply]
  exact Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hP R p) (hPQ R p) hβ) (Nat.cast_nonneg _)

/-- **The powered sum of a proper law is antitone in its order**: every likelihood is at most
one, so raising the order lowers every term. -/
theorem Skeleton.poweredSum_antitone_of_isProperLaw {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (s : V) :
    Antitone fun k ↦ G.poweredSum Q k s := by
  intro k k' hkk'
  simp only [poweredSum_eq]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  exact ENNReal.rpow_le_rpow_of_exponent_ge
    (ENNReal.ofReal_le_one.2 (EntropyLedger.prob_le_one hQ τ)) hkk'

open Matrix (componentRadius) in
/-- **At drawn rows and an order at least one the powered transfer matrix is bounded entrywise by
the mean matrix.** -/
theorem PoweredComponent.poweredMatrix_le_meanMatrix_of_isDrawnRows {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {β : ℝ}
    (hβ : (1 : ℝ) ≤ β) (R S : V) : G.poweredMatrix Q β R S ≤ G.meanMatrix Q R S :=
  poweredMatrix_le_meanMatrix (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) hβ R S

end

end PricedGrammars
