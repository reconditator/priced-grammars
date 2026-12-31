/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import PricedGrammars.Classical.Analysis.ENNRealPowerSeries
public import PricedGrammars.Classical.NonnegKernel.DoobTransform
public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Classical.NonnegKernel.TabooSeries

/-!
# Bounded Perron vectors, Doeblin conditions, Kesten's kernel and the taboo gap

Regularity conditions on a nonnegative kernel `K` on an arbitrary index type `ι`, in the forms used
for branching processes with countably many types:
* a *bounded Perron vector*: `K v = ρ v` with `v` bounded above and below by positive constants;
* a *Doeblin condition* `(Dn)`: `K^n(i, j) ≥ c 𝔡(j)` for all `i, j`, with `𝔡` a probability on `ι`;
* the Doeblin condition at a point mass `δ_o`, which reads `K^n(i, o) ≥ c` at every `i`;
* *Kesten's kernel* `diag(v)⁻¹ K diag(v)/ρ`, the Doob transform by `v` scaled by `ρ⁻¹`;
* the *taboo gap* at `o`: the growth rate of the taboo row sums at `o` (the paths from `o` that
  do not return to `o`) lies strictly below the convergence norm at `o`, and the column of `o` is
  bounded.

## Main definitions

* `NonnegKernel.BoundedPerronVector` — an eigenvalue with an eigenfunction bounded above and below.
* `NonnegKernel.IsDoeblin` — the Doeblin minorisation `K^n ≥ c · 𝟙 ⊗ 𝔡`.
* `NonnegKernel.kestenKernel` — `ρ⁻¹ • doobTransform K v`.
* `NonnegKernel.HasTabooGap` — the taboo gap at an index.

## Main results

* `NonnegKernel.kestenKernel_apply` — the entries `K i j · v j / v i / ρ`; no hypothesis.
* `NonnegKernel.BoundedPerronVector.vec_pos`, `NonnegKernel.BoundedPerronVector.vec_ne_top` — a
  bounded Perron vector is positive and finite at every index.
* `NonnegKernel.tsum_kestenKernel` — for a bounded Perron vector with eigenvalue in `(0, ∞)`,
  Kesten's kernel is stochastic.
* `NonnegKernel.isDoeblin_pure_iff` — the Doeblin condition at the point mass `δ_o` is
  `K^n(i, o) ≥ c` at every index `i`.

## Modeling decisions

* **Values in `[0, ∞]`.** Entries, eigenvalues and eigenfunctions are in `ℝ≥0∞`; the bounds of a
  bounded Perron vector are positive real constants, so the vector is finite and positive.
* **The eigenvalue is not constrained** in `NonnegKernel.BoundedPerronVector`: it may be `0` or
  `⊤`; the statements that divide by it (Kesten's kernel being stochastic) carry `0 < ρ < ⊤`.
* **Kesten's kernel is total**, with `[0, ∞]` division; it is a Markov kernel under the hypotheses
  of `NonnegKernel.tsum_kestenKernel`.
* **The taboo gap** compares `PowerSeries.coeffGrowthRate` of
  `NonnegKernel.tabooRowSumSeries K o` with `NonnegKernel.convergenceNorm K o`, both in `[0, ∞]`.

## Scope

Nothing here proves uniform ergodicity under a Doeblin condition, the uniqueness of a bounded
Perron vector, or any consequence of the taboo gap.

## References

W. Doeblin, *Sur les propriétés asymptotiques de mouvements régis par certains types de chaînes
simples*, 1937; H. Kesten, *Supercritical branching processes with countably many types and the
size of random Cantor sets*, 1989; E. Nummelin, *General Irreducible Markov Chains and Non-negative
Operators*, Cambridge 1984.

## Tags

nonnegative kernel, Perron vector, Doeblin condition, Kesten's kernel, size-biased spine, taboo
kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace NonnegKernel

variable {ι : Type*}

/-- A **bounded Perron vector** of a kernel `K`: an eigenvalue `radius` and an eigenfunction `vec`,
`K • vec = radius • vec`, bounded below by a positive constant and above by a finite one. -/
structure BoundedPerronVector (K : NonnegKernel ι) where
  /-- The eigenvalue `ρ_pf`. -/
  radius : ℝ≥0∞
  /-- The eigenfunction `v^pf`. -/
  vec : ι → ℝ≥0∞
  /-- The eigen-equation `K v = ρ v`. -/
  eq : K • vec = radius • vec
  /-- A positive lower bound. -/
  lower : ∃ a : ℝ≥0, 0 < a ∧ ∀ i, (a : ℝ≥0∞) ≤ vec i
  /-- A finite upper bound. -/
  upper : ∃ b : ℝ≥0, ∀ i, vec i ≤ b

/-- The **Doeblin condition** `(Dn)`: `n ≥ 1`, `c > 0` and a probability `𝔡` on the indices with
`K^n(i, j) ≥ c · 𝔡(j)` for all `i, j`. -/
def IsDoeblin (K : NonnegKernel ι) (n : ℕ) (c : ℝ≥0∞) (𝔡 : PMF ι) : Prop :=
  1 ≤ n ∧ 0 < c ∧ ∀ i j, c * 𝔡 j ≤ (K ^ n) i j

/-- **Kesten's kernel** `diag(v)⁻¹ K diag(v)/ρ`: the Doob transform of `K` by `v`, scaled by
`ρ⁻¹`. -/
def kestenKernel (K : NonnegKernel ι) (ρ : ℝ≥0∞) (v : ι → ℝ≥0∞) : NonnegKernel ι :=
  ρ⁻¹ • doobTransform K v

/-- The **taboo gap** at `o`: the growth rate of the taboo row sums at `o` lies strictly below the
convergence norm at `o`, and the column of `o` is bounded, `sup_i K(i, o) < ∞`. -/
def HasTabooGap (K : NonnegKernel ι) (o : ι) : Prop :=
  PowerSeries.coeffGrowthRate (tabooRowSumSeries K o) < convergenceNorm K o ∧
    ⨆ i, K i o < ⊤

/-- **The entries of Kesten's kernel**: `kestenKernel K ρ v i j = ρ⁻¹ * (K i j * v j / v i)`, with
division in `[0, ∞]`. -/
theorem kestenKernel_apply (K : NonnegKernel ι) (ρ : ℝ≥0∞) (v : ι → ℝ≥0∞) (i j : ι) :
    kestenKernel K ρ v i j = ρ⁻¹ * (K i j * v j / v i) := rfl

namespace BoundedPerronVector

variable {K : NonnegKernel ι}

/-- A bounded Perron vector is positive at every index. -/
theorem vec_pos (P : K.BoundedPerronVector) (i : ι) : 0 < P.vec i := by
  obtain ⟨a, ha, hle⟩ := P.lower
  exact (ENNReal.coe_pos.mpr ha).trans_le (hle i)

/-- A bounded Perron vector is finite at every index. -/
theorem vec_ne_top (P : K.BoundedPerronVector) (i : ι) : P.vec i ≠ ⊤ := by
  obtain ⟨b, hle⟩ := P.upper
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hle i)

end BoundedPerronVector

/-- **Kesten's kernel is stochastic** at a bounded Perron vector whose eigenvalue lies in
`(0, ∞)`. -/
theorem tsum_kestenKernel {K : NonnegKernel ι} (P : K.BoundedPerronVector) (h0 : P.radius ≠ 0)
    (htop : P.radius ≠ ⊤) (i : ι) : ∑' j, kestenKernel K P.radius P.vec i j = 1 := by
  have h : ∑' j, kestenKernel K P.radius P.vec i j =
      P.radius⁻¹ * ∑' j, doobTransform K P.vec i j := ENNReal.tsum_mul_left
  rw [h, tsum_doobTransform, P.eq, Pi.smul_apply, smul_eq_mul,
    mul_div_assoc, ENNReal.div_self (P.vec_pos i).ne' (P.vec_ne_top i), mul_one,
    ENNReal.inv_mul_cancel h0 htop]

/-- **The Doeblin condition at a point mass**: `K^n ≥ c · 𝟙 ⊗ δ_o` exactly when `K^n(i, o) ≥ c` at
every index `i`. -/
theorem isDoeblin_pure_iff (K : NonnegKernel ι) (n : ℕ) (c : ℝ≥0∞) (o : ι) :
    K.IsDoeblin n c (PMF.pure o) ↔ 1 ≤ n ∧ 0 < c ∧ ∀ i, c ≤ (K ^ n) i o := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h i => ?_, fun h i j => ?_⟩
  · simpa using h i o
  · by_cases hj : j = o
    · subst hj
      simpa using h i
    · simp [PMF.pure_apply, hj]

end NonnegKernel

end
