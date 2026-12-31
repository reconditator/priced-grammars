/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Estimation.CornerTransfer
import PricedGrammars.Classical.NonnegMatrix.AffineSolutionGap
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# The certified margin and the certified flag

With the corner matrices of `PricedGrammars.Estimation.CornerTransfer` in place, the
decision layer is arithmetic on two spectral facts: entrywise
monotonicity of `ρ` (`Matrix.spectralRadius_le_of_entrywise_le`) and
the two Collatz–Wielandt directions, the lower one at a nonnegative nonzero test vector.

## Main results

The first two results take `Nonempty V`. Those about the environment `P*` take the box
event (every row of `P*` lies in its box). The margin also takes `P* ≥ 0`; the two flag
results also take every empirical row to be a probability row
(`ProbabilityTheory.ConfidenceBox.IsRow`) and `h ≥ 0`.

* `spectralRadius_le_of_cornerUp_le` — **the certified margin**: `ρ(M_up) ≤ ρfence` certifies
  `ρ(M(P*)) ≤ ρfence`.
* `one_lt_spectralRadius_of_one_lt_cornerDn` — **the certified flag**: `ρ(M_dn) > 1` certifies
  `ρ(M(P*)) > 1`.
* `one_lt_spectralRadius_of_mul_le_mulVec` — **certifying the flag, not merely computing it**:
  the flag is discharged from a *verified* Collatz–Wielandt witness `u ≥ 0`, `u ≠ 0`, `γ > 1`,
  `M_dn·u ≥ γ·u`.

## Modeling decisions

* **An unknown environment, bracketed by boxes.** The environment is a production family `P`
  on a `Skeleton` (nonnegative where a result says so); its mean matrix is
  `meanMatrix`. The data are an empirical row `Phat R` (a probability row, `IsRow`) and a
  radius `h R ≥ 0` at every rule, and the standing event is that each row of
  `P` lies in its `box`.
* **Corners are bounds, not laws.** `cornerUp` and `cornerDn` are the largest and least mean
  entries over the box; they bracket the mean matrix entrywise and are never used as a
  production law.
* **The witness may vanish at some rules.** A rule none of whose productions references a rule has
  a zero row in `M_dn`, so at such a rule `M_dn·u ≥ γ·u` with `γ > 1` and `u ≥ 0` forces `u = 0`;
  the witness is asked to be nonnegative and nonzero, not positive at every rule.
* **Spectral radii in `ℝ≥0∞`.** Radii are those of the complexified matrices, and the fence
  `ρfence` enters through `ENNReal.ofReal`.

## Scope

Every conclusion about the environment is conditional on the box event; how likely that event
is, and how the radii `h` are chosen, is not treated here. The flag and margin are sufficient
tests only: when neither fires the module decides nothing, and nothing bounds how often that
happens. No convergence of spectral radii is stated in this module; the entrywise limit of radii,
with no rate, is `Matrix.tendsto_realRadius_sub_of_entries`. The environment's rows are taken as
given, not as the output of a pricing.

## Tags

skeleton, spectral radius, Collatz–Wielandt, interval arithmetic, decision procedure
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix.Norms.Operator

open Filter Matrix PricedGrammars PricedGrammars.Skeleton

namespace PricedGrammars

namespace CertifiedFlag

open ProbabilityTheory.ConfidenceBox CornerTransfer Dinkelbach

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The certified decisions -/

variable {G : Skeleton V}

/-- **The certified margin**: on the box event, `ρ(M_up) ≤ ρfence` certifies `ρ(M(P)) ≤ ρfence` for
the environment `P`, with `M_up` the upper corner matrix and `M(P)` the mean matrix. -/
theorem spectralRadius_le_of_cornerUp_le [Nonempty V] {P Phat : ∀ R, G.Production R → ℝ} {h : V → ℝ}
    {ρfence : ℝ} (hmem : ∀ R, P R ∈ box (Phat R) (h R))
    (hup : spectralRadius ℂ ((cornerUp G Phat h).map Complex.ofReal)
      ≤ ENNReal.ofReal ρfence) :
    spectralRadius ℂ ((G.meanMatrix P).map Complex.ofReal) ≤ ENNReal.ofReal ρfence := by
  have hMnn : ∀ i j, 0 ≤ G.meanMatrix P i j := fun i j => by
    rw [Skeleton.meanMatrix_apply]
    exact Finset.sum_nonneg fun p _ => mul_nonneg ((hmem i).1.1 p) (by positivity)
  exact le_trans (Matrix.spectralRadius_le_of_entrywise_le hMnn
    (meanMatrix_le_cornerUp hmem)) hup

/-- **The certified supercriticality flag**: on the box event, `ρ(M_dn) > 1` certifies `ρ(M(P)) > 1`
for the environment `P`, with `M_dn` the lower corner matrix and `M(P)` the mean matrix. Here every
empirical row is a probability row and every radius `h R` is nonnegative. -/
theorem one_lt_spectralRadius_of_one_lt_cornerDn [Nonempty V]
    {P Phat : ∀ R, G.Production R → ℝ} {h : V → ℝ}
    (hrow : ∀ R, IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R)
    (hmem : ∀ R, P R ∈ box (Phat R) (h R))
    (hdn : 1 < spectralRadius ℂ ((cornerDn G Phat h).map Complex.ofReal)) :
    1 < spectralRadius ℂ ((G.meanMatrix P).map Complex.ofReal) :=
  lt_of_lt_of_le hdn (Matrix.spectralRadius_le_of_entrywise_le
    (cornerDn_nonneg hrow hh) (cornerDn_le_meanMatrix hmem))

/-! #### Certifying the flag, not merely computing it -/

/-- **The witness duty, flag arm.** On the box event, `ρ(M(P)) > 1` is certified for the mean matrix
`M(P)` of the environment `P` by exhibiting a nonnegative `u ≠ 0` and a `γ > 1` with
`M_dn·u ≥ γ·u` verified in exact arithmetic, `M_dn` the lower corner matrix — Collatz–Wielandt for
nonnegative matrices. How `u` was found is immaterial. Here every empirical row is a probability row
and every radius `h R` is nonnegative. -/
theorem one_lt_spectralRadius_of_mul_le_mulVec {P Phat : ∀ R, G.Production R → ℝ} {h : V → ℝ}
    {u : V → ℝ} {γ : ℝ} (hrow : ∀ R, IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R)
    (hmem : ∀ R, P R ∈ box (Phat R) (h R))
    (hu : ∀ i, 0 ≤ u i) (hu0 : u ≠ 0) (hγ : 1 < γ)
    (hwit : ∀ i, γ * u i ≤ ((cornerDn G Phat h) *ᵥ u) i) :
    1 < spectralRadius ℂ ((G.meanMatrix P).map Complex.ofReal) := by
  obtain ⟨i, -⟩ := Function.ne_iff.1 hu0
  have : Nonempty V := ⟨i⟩
  have hdn : γ ≤ (cornerDn G Phat h).realRadius :=
    Matrix.le_realRadius_of_smul_le_mulVec_of_nonneg (cornerDn_nonneg hrow hh) hu hu0
      (by linarith) hwit
  refine one_lt_spectralRadius_of_one_lt_cornerDn hrow hh hmem (not_le.1 fun hle => ?_)
  exact absurd ((Matrix.realRadius_le_one_iff _).2 hle) (not_le.2 (hγ.trans_le hdn))

end CertifiedFlag

end PricedGrammars
