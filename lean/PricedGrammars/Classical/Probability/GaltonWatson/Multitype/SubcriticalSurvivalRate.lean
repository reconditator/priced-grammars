/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.CountableTypeSurvival
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Analysis.ENNRealUnionBound
import PricedGrammars.Classical.NonnegKernel.LeftEigenvectorPotential
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.ScaledKernel
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.ConditionedJacobian

/-!
# Subcritical survival at countably many types

A multitype branching mechanism on an arbitrary type set `V` is given, as in
`MultitypeGaltonWatson.markGenFun`, by rows `w R` of masses on mark spaces `P R` with count vectors
`c R p : V →₀ ℕ`; `f` is its generating map on `[0, ∞]^V` and `M` its mean kernel. For probability
rows, `yₙ = 1 − f^n(0)` is the survival probability to generation `n` (the probability that
generation `n` is nonempty). This module proves the subcritical survival law of
Heathcote–Seneta–Vere-Jones and Joffe–Spitzer at countably (indeed arbitrarily) many types, with
the finite primitive matrix replaced by a bounded Perron vector `v` of `M` (eigenvalue `ρ`,
`0 < inf v ≤ sup v < ∞`, `NonnegKernel.BoundedPerronVector`), the degrees of the count vectors
bounded by `bd`, and, for the vector form, a Doeblin condition on `M`
(`NonnegKernel.IsDoeblin`). The `L log L` condition of the finite theory holds automatically at
bounded degrees.

## Main results

* `MultitypeGaltonWatson.one_sub_markGenFun_one_sub_le`,
  `MultitypeGaltonWatson.markMeanKernel_smul_le_mul_one_sub_markGenFun_one_sub`,
  `MultitypeGaltonWatson.markMeanKernel_smul_le_one_sub_markGenFun_one_sub_add` — one generation,
  for `y ≤ 1`: `1 − f(1 − y) ≤ M y` (probability rows); `M y ≤ bd (1 − f(1 − y))` (probability
  rows, degrees at most `bd`); `M y ≤ (1 − f(1 − y)) + bd η M y` for `y ≤ η` (rows of mass at
  most one, degrees at most `bd`).
* `MultitypeGaltonWatson.one_sub_iterate_add_markGenFun_zero_le`,
  `MultitypeGaltonWatson.pow_smul_one_sub_iterate_markGenFun_zero_le_add` — across generations, for
  probability rows: `y_{n+m} ≤ M^m yₙ`, and `M^m yₙ ≤ y_{n+m} + (Σ_{j<m} bd η(n+j)) M^m yₙ` when
  `y_k ≤ η k` and the degrees are at most `bd`.
* `MultitypeGaltonWatson.one_sub_iterate_markGenFun_zero_le_mul_pow` (any `ρ`) and
  `MultitypeGaltonWatson.exists_mul_pow_le_one_sub_iterate_markGenFun_zero` (`ρ < 1`, bounded
  degrees) — **the uniform two-sided bound** `c₁ ρ^n ≤ yₙ(R) ≤ (inf v)⁻¹ (sup v) ρ^n` with
  `c₁ > 0`, at every type; no irreducibility and no Doeblin condition.
* `MultitypeGaltonWatson.antitone_tsum_mul_one_sub_iterate_markGenFun_zero_div_pow`,
  `MultitypeGaltonWatson.tendsto_tsum_mul_one_sub_iterate_markGenFun_zero_div_pow`,
  `MultitypeGaltonWatson.isEquivalent_tsum_mul_one_sub_iterate_markGenFun_zero` — **the projected
  law**: for a left eigenvector `uM = ρu` with `⟨u, v⟩ = 1`, `⟨u, yₙ⟩ / ρ^n` decreases (any
  `0 < ρ < ∞`) to `κ = ⨅ n, ⟨u, yₙ⟩ / ρ^n`, and at `0 < ρ < 1` with bounded degrees
  `0 < κ < ∞` and `⟨u, yₙ⟩ ~ κ ρ^n` in `ℝ`.
* `MultitypeGaltonWatson.eventually_forall_one_sub_iterate_markGenFun_zero_band`,
  `MultitypeGaltonWatson.tendstoUniformly_one_sub_iterate_markGenFun_zero_div_pow` — **the vector
  form**: at `ρ < 1`, bounded degrees and a Doeblin condition on `M`, `yₙ / ρ^n → κ v` uniformly
  over the types (in `[0, ∞]` as a band `yₙ ≤ (κ v + ε) ρ^n`, `κ v ρ^n ≤ yₙ + ε ρ^n`, and in `ℝ`).
* `MultitypeGaltonWatson.subcritical_survival_of_isDoeblin` — the three statements together, with
  one `κ ∈ (0, ∞)`.
* `NonnegKernel.BoundedPerronVector.inv_iInf_mul_iSup_ne_top`,
  `ENNReal.sum_range_mul_mul_pow_le` — `(inf v)⁻¹ (sup v) < ∞`; a geometric tail bound.
* `abs_sub_div_le_of_le_mul_of_mul_le` — a real band: `Y ≤ (A + e) Q` and `A Q ≤ Y + e Q` give
  `|A − Y / Q| ≤ e` for `Q > 0`.

## Modeling decisions

* Everything is analytic: `yₙ` is the iterate `1 − f^n(0)` in `[0, ∞]^V`; no probability space is
  built. Sums are `tsum`s in `[0, ∞]`; nothing is assumed of `V` or the mark spaces.
* `u` is a hypothesis (`transpose M • u = ρ • u`, `Σ u v = 1`); under the Doeblin condition it
  exists and is unique (`NonnegKernel.BoundedPerronVector.exists_transpose_smul_eq`,
  `NonnegKernel.BoundedPerronVector.eq_of_transpose_smul_eq`). The normalisation makes `u`
  summable, `Σ u ≤ (inf v)⁻¹`
  (`NonnegKernel.BoundedPerronVector.tsum_le_inv_iInf_of_tsum_mul_eq_one`).
* The limit `κ` is written as the infimum, the limit by monotonicity; it is not computed. The
  real forms read the `[0, ∞]` quantities through `ENNReal.toReal`, all of them finite.
* The vector form uses the uniform geometric convergence of `M^m / ρ^m` under the Doeblin
  condition (`NonnegKernel.BoundedPerronVector.exists_pow_smul_le_add`) in place of
  Perron–Frobenius on a primitive matrix.

## Scope

* Bounded degrees are used for the lower bound and the vector form; a moment condition in their
  place (second moment, `L log L`) is not treated.
* Only `ρ < 1` is treated for the lower bound, the positivity of `κ` and the vector form; the
  vector form uses the Doeblin condition, which is not shown to be necessary.
* The constants `c₁` and the starting generation hidden in the uniform convergence are not
  explicit.

## References

* C. R. Heathcote, E. Seneta, D. Vere-Jones, *A refinement of two theorems in the theory of
  branching processes*, Teor. Veroyatn. Primen. 12 (1967).
* A. Joffe, F. Spitzer, *On multitype branching processes with `ρ ≤ 1`*, J. Math. Anal. Appl. 19
  (1967).

## Tags

multitype branching process, countably many types, subcritical, survival probability, Perron
vector, Doeblin condition
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace MultitypeGaltonWatson

variable {V : Type*} {P : V → Type*} {w : ∀ R, P R → ℝ≥0∞} {c : ∀ R, P R → V →₀ ℕ}

/-! ### One generation: the tangent bounds -/

/-- **The tangent bound**: for probability rows and `y ≤ 1`, `1 − f(1 − y) ≤ M y`. Here `f` is the
generating map and `M` the mean kernel. -/
theorem one_sub_markGenFun_one_sub_le (hw : ∀ R, ∑' p, w R p = 1) {y : V → ℝ≥0∞} (hy : y ≤ 1)
    (R : V) : 1 - markGenFun w c (1 - y) R ≤ (markMeanKernel w c • y) R := by
  have h1 : 1 - y ≤ 1 := fun S => tsub_le_self
  have key : 1 ≤ markGenFun w c (1 - y) R + (markMeanKernel w c • y) R := by
    rw [markMeanKernel_smul_apply, markGenFun_apply, ← ENNReal.tsum_add, ← hw R]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rw [← mul_add]
    refine le_of_eq_of_le (mul_one _).symm (mul_le_mul' le_rfl ?_)
    have h := Finsupp.one_le_prod_pow_add_tsum (c R p) h1
    have hyy : ∀ S, 1 - (1 - y) S = y S := fun S =>
      ENNReal.sub_sub_cancel ENNReal.one_ne_top (hy S)
    simpa only [hyy] using h
  exact tsub_le_iff_left.mpr key

/-- **The first-order lower bound**: for probability rows, count vectors of degree at most `bd` and
`y ≤ 1`, `M y ≤ bd · (1 − f(1 − y))`. Here `f` is the generating map and `M` the mean kernel. -/
theorem markMeanKernel_smul_le_mul_one_sub_markGenFun_one_sub (hw : ∀ R, ∑' p, w R p = 1)
    {bd : ℕ} (hbd : ∀ R p, (c R p).degree ≤ bd) {y : V → ℝ≥0∞} (hy : y ≤ 1) (R : V) :
    (markMeanKernel w c • y) R ≤ bd * (1 - markGenFun w c (1 - y) R) := by
  have hpt : ∀ p, ∑' S, (c R p S : ℝ≥0∞) * y S ≤
      bd * (1 - (c R p).prod fun S k => (1 - y) S ^ k) := by
    intro p
    have hS : ∀ S, (c R p S : ℝ≥0∞) * y S ≤
        (c R p S : ℝ≥0∞) * (1 - (c R p).prod fun S k => (1 - y) S ^ k) := by
      intro S
      classical
      by_cases hS : c R p S = 0
      · simp [hS]
      refine mul_le_mul' le_rfl ?_
      have hle : ((c R p).prod fun S k => (1 - y) S ^ k) ≤ 1 - y S := by
        rw [Finsupp.prod]
        have hmem : S ∈ (c R p).support := Finsupp.mem_support_iff.mpr hS
        rw [← Finset.mul_prod_erase _ _ hmem]
        calc (1 - y) S ^ c R p S * ∏ x ∈ (c R p).support.erase S, (1 - y) x ^ c R p x
            ≤ (1 - y) S ^ c R p S * 1 := by
              gcongr
              exact Finset.prod_le_one' fun x _ => pow_le_one₀ bot_le tsub_le_self
          _ ≤ (1 - y) S ^ 1 := by
              rw [mul_one]
              exact pow_le_pow_of_le_one bot_le tsub_le_self (Nat.one_le_iff_ne_zero.mpr hS)
          _ = 1 - y S := pow_one _
      calc y S = 1 - (1 - y S) := (ENNReal.sub_sub_cancel ENNReal.one_ne_top (hy S)).symm
        _ ≤ _ := tsub_le_tsub_left hle 1
    calc ∑' S, (c R p S : ℝ≥0∞) * y S
        ≤ ∑' S, (c R p S : ℝ≥0∞) * (1 - (c R p).prod fun S k => (1 - y) S ^ k) :=
          ENNReal.tsum_le_tsum hS
      _ = (c R p).degree * (1 - (c R p).prod fun S k => (1 - y) S ^ k) := by
          rw [ENNReal.tsum_mul_right, Finsupp.tsum_natCast_eq_degree]
      _ ≤ bd * (1 - (c R p).prod fun S k => (1 - y) S ^ k) := by
          gcongr
          exact_mod_cast hbd R p
  have hwt : ∀ p, w R p ≠ ⊤ := fun p =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum p).trans (hw R).le)
  have hprod : ∀ p, ((c R p).prod fun S k => (1 - y) S ^ k) ≤ 1 := fun p =>
    Finset.prod_le_one' fun x _ => pow_le_one₀ bot_le tsub_le_self
  calc (markMeanKernel w c • y) R = ∑' p, w R p * ∑' S, (c R p S : ℝ≥0∞) * y S :=
        markMeanKernel_smul_apply w c y R
    _ ≤ ∑' p, w R p * (bd * (1 - (c R p).prod fun S k => (1 - y) S ^ k)) :=
        ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl (hpt p)
    _ = bd * ∑' p, (w R p - w R p * (c R p).prod fun S k => (1 - y) S ^ k) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun p => ?_
        rw [mul_left_comm, ENNReal.mul_sub fun _ _ => hwt p, mul_one]
    _ = bd * (1 - markGenFun w c (1 - y) R) := by
        rw [markGenFun_apply, ENNReal.tsum_sub_of_le, hw R]
        · exact ne_top_of_le_ne_top ENNReal.one_ne_top
            ((ENNReal.tsum_le_tsum fun p => mul_le_of_le_one_right' (hprod p)).trans (hw R).le)
        · exact fun p => mul_le_of_le_one_right' (hprod p)

/-- **The second-order bound**: for rows of mass at most one, count vectors of degree at most `bd`
and `y ≤ η`, `y ≤ 1`, `M y ≤ (1 − f(1 − y)) + bd η · M y`. Here `f` is the generating map and `M`
the mean kernel. -/
theorem markMeanKernel_smul_le_one_sub_markGenFun_one_sub_add (hw : ∀ R, ∑' p, w R p ≤ 1)
    {bd : ℕ} (hbd : ∀ R p, (c R p).degree ≤ bd) {y : V → ℝ≥0∞} (hy : y ≤ 1) {η : ℝ≥0∞}
    (hyη : ∀ S, y S ≤ η) (R : V) :
    (markMeanKernel w c • y) R ≤
      (1 - markGenFun w c (1 - y) R) + bd * η * (markMeanKernel w c • y) R := by
  have h := markGenFun_one_sub_add_le (c := c) (hw R) hy
  have hsq : ∑' p, w R p * (∑' S, (c R p S : ℝ≥0∞) * y S) ^ 2 ≤
      bd * η * (markMeanKernel w c • y) R := by
    rw [markMeanKernel_smul_apply, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    calc w R p * (∑' S, (c R p S : ℝ≥0∞) * y S) ^ 2
        = w R p * ((∑' S, (c R p S : ℝ≥0∞) * y S) * ∑' S, (c R p S : ℝ≥0∞) * y S) := by
          rw [sq]
      _ ≤ w R p * ((bd * η) * ∑' S, (c R p S : ℝ≥0∞) * y S) :=
          mul_le_mul' le_rfl (mul_le_mul' (tsum_mul_le_of_degree_le (hbd R p) hyη) le_rfl)
      _ = bd * η * (w R p * ∑' S, (c R p S : ℝ≥0∞) * y S) := by ring
  have hf1 : markGenFun w c (1 - y) R ≤ 1 :=
    ((markGenFun w c).monotone (fun S => tsub_le_self) R).trans (markGenFun_one_le hw R)
  calc (markMeanKernel w c • y) R
      = (markGenFun w c (1 - y) R + (markMeanKernel w c • y) R) - markGenFun w c (1 - y) R :=
        (ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.one_ne_top hf1)).symm
    _ ≤ (1 + bd * η * (markMeanKernel w c • y) R) - markGenFun w c (1 - y) R :=
        tsub_le_tsub_right (h.trans (add_le_add le_rfl hsq)) _
    _ = (1 - markGenFun w c (1 - y) R) + bd * η * (markMeanKernel w c • y) R :=
        (ENNReal.sub_add_eq_add_sub hf1 (ne_top_of_le_ne_top ENNReal.one_ne_top hf1)).symm

/-! ### The survival probabilities across generations -/

/-- For rows of mass at most one the iterates of the generating map from `0` stay at most one. -/
theorem iterate_markGenFun_zero_le_one (hw : ∀ R, ∑' p, w R p ≤ 1) (n : ℕ) :
    (markGenFun w c)^[n] 0 ≤ 1 := by
  induction n with
  | zero => exact fun _ => zero_le_one
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ((markGenFun w c).monotone ih).trans (markGenFun_one_le hw)

/-- **One generation through the iterates**: for rows of mass at most one, `f^{n+1}(0) = f(1 − yₙ)`,
where `f` is the generating map and `yₙ = 1 − f^n(0)`, for probability rows the survival probability
to generation `n`. -/
theorem iterate_succ_markGenFun_zero (hw : ∀ R, ∑' p, w R p ≤ 1) (n : ℕ) :
    (markGenFun w c)^[n + 1] 0 = markGenFun w c (1 - (1 - (markGenFun w c)^[n] 0)) := by
  rw [Function.iterate_succ_apply']
  congr 1
  funext S
  exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top (iterate_markGenFun_zero_le_one hw n S)).symm

/-- **One generation of the survival probabilities is at most one step of the mean kernel**: for
probability rows, `1 − f^{n+1}(0) ≤ M (1 − f^n(0))`. Here `f` is the generating map and `M` the mean
kernel. -/
theorem one_sub_iterate_succ_markGenFun_zero_le (hw : ∀ R, ∑' p, w R p = 1) (n : ℕ) :
    1 - (markGenFun w c)^[n + 1] 0 ≤ markMeanKernel w c • (1 - (markGenFun w c)^[n] 0) :=
  fun R => by
    rw [iterate_succ_markGenFun_zero (fun R => (hw R).le), Pi.sub_apply, Pi.one_apply]
    exact one_sub_markGenFun_one_sub_le hw (fun S => tsub_le_self) R

/-- **The survival probabilities are dominated by the mean kernel's powers**: for probability rows,
`1 − f^{n+m}(0) ≤ M^m (1 − f^n(0))`. Here `f` is the generating map and `M` the mean kernel. -/
theorem one_sub_iterate_add_markGenFun_zero_le (hw : ∀ R, ∑' p, w R p = 1) (n m : ℕ) :
    1 - (markGenFun w c)^[n + m] 0 ≤ markMeanKernel w c ^ m • (1 - (markGenFun w c)^[n] 0) := by
  induction m with
  | zero => rw [add_zero, pow_zero, one_smul]
  | succ m ih =>
      rw [← add_assoc, (NonnegKernel.pow_succ_smul _ _ _).2]
      exact (one_sub_iterate_succ_markGenFun_zero_le hw (n + m)).trans
        ((markMeanKernel w c).smul_mono_right ih)

/-- **The first-order lower bound across generations**: for probability rows and count vectors of
degree at most `bd`, `M^n 𝟙 ≤ bd^n (1 − f^n(0))`. Here `f` is the generating map and `M` the mean
kernel. -/
theorem pow_smul_one_le_mul_one_sub_iterate_markGenFun_zero (hw : ∀ R, ∑' p, w R p = 1)
    {bd : ℕ} (hbd : ∀ R p, (c R p).degree ≤ bd) (n : ℕ) (R : V) :
    (markMeanKernel w c ^ n • fun _ => 1) R ≤
      (bd : ℝ≥0∞) ^ n * (1 - (markGenFun w c)^[n] 0 R) := by
  induction n generalizing R with
  | zero =>
      simp only [pow_zero, one_smul, Function.iterate_zero, id_eq, Pi.zero_apply, tsub_zero,
        mul_one, le_refl]
  | succ n ih =>
      have hle : (markMeanKernel w c ^ n • fun _ => 1) ≤
          (bd : ℝ≥0∞) ^ n • (1 - (markGenFun w c)^[n] 0) := fun S => by
        simpa only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul] using ih S
      rw [(NonnegKernel.pow_succ_smul _ _ _).2]
      calc (markMeanKernel w c • markMeanKernel w c ^ n • fun _ => 1) R
          ≤ (markMeanKernel w c • ((bd : ℝ≥0∞) ^ n • (1 - (markGenFun w c)^[n] 0))) R :=
            (markMeanKernel w c).smul_mono_right hle R
        _ = (bd : ℝ≥0∞) ^ n * (markMeanKernel w c • (1 - (markGenFun w c)^[n] 0)) R := by
            rw [smul_comm, Pi.smul_apply, smul_eq_mul]
        _ ≤ (bd : ℝ≥0∞) ^ n * (bd * (1 - (markGenFun w c)^[n + 1] 0 R)) := by
            gcongr
            rw [iterate_succ_markGenFun_zero (fun R => (hw R).le)]
            exact markMeanKernel_smul_le_mul_one_sub_markGenFun_one_sub hw hbd
              (fun S => tsub_le_self) R
        _ = (bd : ℝ≥0∞) ^ (n + 1) * (1 - (markGenFun w c)^[n + 1] 0 R) := by ring

/-- **The second-order lower bound across generations**: for probability rows, count vectors of
degree at most `bd` and bounds `1 − f^k(0) ≤ η k`, the powers of the mean kernel lose at most the
fraction `Σ_{j < m} bd η(n + j)` against the survival probabilities:
`M^m (1 − f^n(0)) ≤ (1 − f^{n+m}(0)) + (Σ_{j<m} bd η(n+j)) · M^m (1 − f^n(0))`. Here `f` is the
generating map and `M` the mean kernel. -/
theorem pow_smul_one_sub_iterate_markGenFun_zero_le_add (hw : ∀ R, ∑' p, w R p = 1) {bd : ℕ}
    (hbd : ∀ R p, (c R p).degree ≤ bd) {η : ℕ → ℝ≥0∞}
    (hη : ∀ k S, 1 - (markGenFun w c)^[k] 0 S ≤ η k) (n m : ℕ) (R : V) :
    (markMeanKernel w c ^ m • (1 - (markGenFun w c)^[n] 0)) R ≤
      (1 - (markGenFun w c)^[n + m] 0 R) + (∑ j ∈ Finset.range m, (bd : ℝ≥0∞) * η (n + j)) *
        (markMeanKernel w c ^ m • (1 - (markGenFun w c)^[n] 0)) R := by
  set M := markMeanKernel w c
  set y : ℕ → V → ℝ≥0∞ := fun k => 1 - (markGenFun w c)^[k] 0 with hy
  have hy1 : ∀ k, y k ≤ 1 := fun k S => tsub_le_self
  induction m generalizing R with
  | zero => simp
  | succ m ih =>
      set S := ∑ j ∈ Finset.range m, (bd : ℝ≥0∞) * η (n + j)
      have hle : M ^ m • y n ≤ y (n + m) + S • (M ^ m • y n) := fun R => by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy, Pi.sub_apply, Pi.one_apply]
          using ih R
      have h2 := markMeanKernel_smul_le_one_sub_markGenFun_one_sub_add (fun R => (hw R).le) hbd
        (hy1 (n + m)) (hη (n + m)) R
      rw [← iterate_succ_markGenFun_zero (fun R => (hw R).le)] at h2
      have h3 : (M • y (n + m)) R ≤ (M ^ (m + 1) • y n) R := by
        rw [(NonnegKernel.pow_succ_smul _ _ _).2]
        exact M.smul_mono_right (one_sub_iterate_add_markGenFun_zero_le hw n m) R
      rw [Finset.sum_range_succ, ← add_assoc n m 1]
      calc (M ^ (m + 1) • y n) R = (M • M ^ m • y n) R := by
            rw [(NonnegKernel.pow_succ_smul _ _ _).2]
        _ ≤ (M • (y (n + m) + S • (M ^ m • y n))) R := M.smul_mono_right hle R
        _ = (M • y (n + m)) R + S * (M ^ (m + 1) • y n) R := by
            rw [smul_add, smul_comm, (NonnegKernel.pow_succ_smul _ _ _).2]
            rfl
        _ ≤ (1 - (markGenFun w c)^[n + m + 1] 0 R + bd * η (n + m) * (M • y (n + m)) R) +
              S * (M ^ (m + 1) • y n) R := add_le_add h2 le_rfl
        _ ≤ (1 - (markGenFun w c)^[n + m + 1] 0 R + bd * η (n + m) * (M ^ (m + 1) • y n) R) +
              S * (M ^ (m + 1) • y n) R := by gcongr
        _ = (1 - (markGenFun w c)^[n + m + 1] 0 R) +
              (S + bd * η (n + m)) * (M ^ (m + 1) • y n) R := by ring

/-! ### The two-sided geometric bound under a bounded Perron vector -/

/-- **The upper geometric bound**: for probability rows and a bounded Perron vector `v` of the mean
kernel with eigenvalue `ρ`, `1 − f^n(0) ≤ (inf v)⁻¹ (sup v) ρ^n` at every type. Here `f` is the
generating map. -/
theorem one_sub_iterate_markGenFun_zero_le_mul_pow (hw : ∀ R, ∑' p, w R p = 1)
    (v : (markMeanKernel w c).BoundedPerronVector) (n : ℕ) (R : V) :
    1 - (markGenFun w c)^[n] 0 R ≤ (⨅ i, v.vec i)⁻¹ * (⨆ i, v.vec i) * v.radius ^ n := by
  have h := one_sub_iterate_add_markGenFun_zero_le hw (c := c) 0 n R
  have h0 : (1 : V → ℝ≥0∞) - (markGenFun w c)^[0] 0 = fun _ => 1 := by funext; simp
  rw [zero_add, h0] at h
  calc 1 - (markGenFun w c)^[n] 0 R ≤ (markMeanKernel w c ^ n • fun _ => 1) R := h
    _ ≤ (⨅ i, v.vec i)⁻¹ * (v.radius ^ n * v.vec R) := v.pow_smul_one_le n R
    _ ≤ (⨅ i, v.vec i)⁻¹ * (v.radius ^ n * ⨆ i, v.vec i) := by
        gcongr
        exact le_iSup v.vec R
    _ = (⨅ i, v.vec i)⁻¹ * (⨆ i, v.vec i) * v.radius ^ n := by ring

/-- The constant `(inf v)⁻¹ (sup v)` of the upper geometric bound is finite. Here `v` is a bounded
Perron vector of a nonnegative kernel. -/
theorem _root_.NonnegKernel.BoundedPerronVector.inv_iInf_mul_iSup_ne_top {K : NonnegKernel V}
    (v : K.BoundedPerronVector) :
    (⨅ i, v.vec i)⁻¹ * (⨆ i, v.vec i) ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr v.iInf_vec_ne_zero) v.iSup_vec_ne_top

/-- **The first-order geometric lower bound**: for probability rows, count vectors of degree at most
`bd` and a bounded Perron vector `v` of the mean kernel with eigenvalue `ρ`, `f` the generating map,
`(bd^n)⁻¹ (sup v)⁻¹ (inf v) ρ^n ≤ 1 − f^n(0)` at every type. -/
theorem inv_pow_mul_pow_le_one_sub_iterate_markGenFun_zero (hw : ∀ R, ∑' p, w R p = 1)
    {bd : ℕ} (hbd : ∀ R p, (c R p).degree ≤ bd) (v : (markMeanKernel w c).BoundedPerronVector)
    (n : ℕ) (R : V) :
    ((bd : ℝ≥0∞) ^ n)⁻¹ * ((⨆ i, v.vec i)⁻¹ * (⨅ i, v.vec i) * v.radius ^ n) ≤
      1 - (markGenFun w c)^[n] 0 R := by
  have h1 := pow_smul_one_le_mul_one_sub_iterate_markGenFun_zero hw hbd n R
  have h2 := v.le_pow_smul_one n R
  have h3 : (⨆ i, v.vec i)⁻¹ * (⨅ i, v.vec i) * v.radius ^ n ≤
      (bd : ℝ≥0∞) ^ n * (1 - (markGenFun w c)^[n] 0 R) := by
    refine le_trans ?_ (h2.trans h1)
    rw [mul_assoc, mul_comm (⨅ i, v.vec i)]
    gcongr
    exact iInf_le v.vec R
  rcases eq_or_ne ((bd : ℝ≥0∞) ^ n) 0 with h0 | h0
  · rw [h0, zero_mul] at h3
    rw [le_zero_iff.mp h3, mul_zero]
    exact bot_le
  · calc ((bd : ℝ≥0∞) ^ n)⁻¹ * ((⨆ i, v.vec i)⁻¹ * (⨅ i, v.vec i) * v.radius ^ n)
        ≤ ((bd : ℝ≥0∞) ^ n)⁻¹ * ((bd : ℝ≥0∞) ^ n * (1 - (markGenFun w c)^[n] 0 R)) := by
          gcongr
      _ = 1 - (markGenFun w c)^[n] 0 R := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h0 (by finiteness), one_mul]

/-- The loss fraction of the second-order bound is geometric: with `η k = K ρ^k`, in `[0, ∞]`,
`Σ_{j<m} bd η(n + j) ≤ bd K (1 − ρ)⁻¹ ρ^n`; the bound is of use at `ρ < 1`, the factor `(1 − ρ)⁻¹`
being `∞` at `ρ ≥ 1`. -/
theorem _root_.ENNReal.sum_range_mul_mul_pow_le {ρ K b : ℝ≥0∞} (n m : ℕ) :
    ∑ j ∈ Finset.range m, b * (K * ρ ^ (n + j)) ≤ b * K * (1 - ρ)⁻¹ * ρ ^ n := by
  calc ∑ j ∈ Finset.range m, b * (K * ρ ^ (n + j))
      = b * K * ρ ^ n * ∑ j ∈ Finset.range m, ρ ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]
        ring
    _ ≤ b * K * ρ ^ n * ∑' j, ρ ^ j := by
        gcongr
        exact ENNReal.sum_le_tsum _
    _ = b * K * (1 - ρ)⁻¹ * ρ ^ n := by
        rw [ENNReal.tsum_geometric]
        ring

/-- **The uniform lower geometric bound** (subcritical case): for probability rows, count vectors of
bounded degree and a bounded Perron vector of the mean kernel with eigenvalue `ρ < 1`, there is
`c₁ > 0` with `c₁ ρ^n ≤ 1 − f^n(0)` at every type and every `n`. Here `f` is the generating map. -/
theorem exists_mul_pow_le_one_sub_iterate_markGenFun_zero (hw : ∀ R, ∑' p, w R p = 1)
    {bd : ℕ} (hbd : ∀ R p, (c R p).degree ≤ bd) (v : (markMeanKernel w c).BoundedPerronVector)
    (hρ1 : v.radius < 1) :
    ∃ c₁ : ℝ≥0∞, 0 < c₁ ∧ ∀ n R, c₁ * v.radius ^ n ≤ 1 - (markGenFun w c)^[n] 0 R := by
  set y : ℕ → V → ℝ≥0∞ := fun k => 1 - (markGenFun w c)^[k] 0 with hy
  set b : ℕ := bd + 1
  have hb : ∀ R p, (c R p).degree ≤ b := fun R p => (hbd R p).trans (Nat.le_succ bd)
  have hb1 : (1 : ℝ≥0∞) ≤ b := Nat.one_le_cast.mpr (Nat.succ_pos bd)
  have hb0 : ∀ k, (b : ℝ≥0∞) ^ k ≠ 0 := fun k =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero bd))
  set K := (⨅ i, v.vec i)⁻¹ * (⨆ i, v.vec i) with hKdef
  have hK : K ≠ ⊤ := v.inv_iInf_mul_iSup_ne_top
  set L := (⨆ i, v.vec i)⁻¹ * (⨅ i, v.vec i) with hLdef
  have hL : L ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr v.iSup_vec_ne_top) v.iInf_vec_ne_zero
  set D := (b : ℝ≥0∞) * K * (1 - v.radius)⁻¹
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hK)
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ1).ne')
  have hlim : Filter.Tendsto (fun J => D * v.radius ^ J) Filter.atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ1) (Or.inr hD)
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
    ((hlim.eventually (ge_mem_nhds (show (0 : ℝ≥0∞) < 2⁻¹ by simp))))
  have hJ' : D * v.radius ^ J ≤ 2⁻¹ := hJ J le_rfl
  have hbJ : ((b : ℝ≥0∞) ^ J)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by finiteness)
  refine ⟨((b : ℝ≥0∞) ^ J)⁻¹ * L / 2, ?_, fun n R => ?_⟩
  · exact ENNReal.div_pos (mul_ne_zero hbJ hL) ENNReal.ofNat_ne_top
  have hlow := inv_pow_mul_pow_le_one_sub_iterate_markGenFun_zero hw hb v
  rcases lt_or_ge n J with hnJ | hnJ
  · calc ((b : ℝ≥0∞) ^ J)⁻¹ * L / 2 * v.radius ^ n
        ≤ ((b : ℝ≥0∞) ^ J)⁻¹ * L * v.radius ^ n := by
          gcongr
          exact ENNReal.half_le_self
      _ ≤ ((b : ℝ≥0∞) ^ n)⁻¹ * (L * v.radius ^ n) := by
          rw [mul_assoc]
          gcongr
      _ ≤ y n R := hlow n R
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnJ
    set X := (markMeanKernel w c ^ m • y J) R with hXdef
    have hX1 : X ≤ (markMeanKernel w c ^ m • fun _ => (1 : ℝ≥0∞)) R :=
      (markMeanKernel w c ^ m).smul_mono_right (fun S => (tsub_le_self : y J S ≤ 1)) R
    have hX : X ≠ ⊤ :=
      ne_top_of_le_ne_top (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
        v.iInf_vec_ne_zero) (ENNReal.mul_ne_top (by finiteness) (v.vec_ne_top R)))
        (v.pow_smul_one_le m R)) hX1
    have hsec := pow_smul_one_sub_iterate_markGenFun_zero_le_add hw hb
      (η := fun k => K * v.radius ^ k)
      (fun k S => one_sub_iterate_markGenFun_zero_le_mul_pow hw v k S) J m R
    have hS : (∑ j ∈ Finset.range m, (b : ℝ≥0∞) * (K * v.radius ^ (J + j))) ≤ 2⁻¹ :=
      (ENNReal.sum_range_mul_mul_pow_le J m).trans hJ'
    have hhalf : X / 2 ≤ y (J + m) R := by
      have h1 : X - 2⁻¹ * X ≤ y (J + m) R :=
        tsub_le_iff_right.mpr (hsec.trans (add_le_add le_rfl (mul_le_mul' hS le_rfl)))
      calc X / 2 = X - X / 2 := (ENNReal.sub_half hX).symm
        _ = X - 2⁻¹ * X := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ y (J + m) R := h1
    have hXlow : ((b : ℝ≥0∞) ^ J)⁻¹ * L * v.radius ^ (J + m) ≤ X := by
      have hyJ : ((b : ℝ≥0∞) ^ J)⁻¹ • (markMeanKernel w c ^ J • fun _ => (1 : ℝ≥0∞)) ≤ y J :=
        fun S => by
          have h := pow_smul_one_le_mul_one_sub_iterate_markGenFun_zero hw hb J S
          rw [Pi.smul_apply, smul_eq_mul]
          calc ((b : ℝ≥0∞) ^ J)⁻¹ * (markMeanKernel w c ^ J • fun _ => (1 : ℝ≥0∞)) S
              ≤ ((b : ℝ≥0∞) ^ J)⁻¹ * ((b : ℝ≥0∞) ^ J * y J S) := mul_le_mul' le_rfl h
            _ = y J S := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel (hb0 J) (by finiteness), one_mul]
      have hmono := (markMeanKernel w c ^ m).smul_mono_right hyJ R
      rw [smul_comm, ← mul_smul, ← pow_add, Pi.smul_apply, smul_eq_mul] at hmono
      refine le_trans ?_ hmono
      rw [mul_assoc, add_comm J m]
      gcongr
      calc L * v.radius ^ (m + J)
          = (⨆ i, v.vec i)⁻¹ * (v.radius ^ (m + J) * ⨅ i, v.vec i) := by rw [hLdef]; ring
        _ ≤ (⨆ i, v.vec i)⁻¹ * (v.radius ^ (m + J) * v.vec R) := by
            gcongr
            exact iInf_le v.vec R
        _ ≤ (markMeanKernel w c ^ (m + J) • fun _ => 1) R := v.le_pow_smul_one (m + J) R
    calc ((b : ℝ≥0∞) ^ J)⁻¹ * L / 2 * v.radius ^ (J + m)
        = ((b : ℝ≥0∞) ^ J)⁻¹ * L * v.radius ^ (J + m) / 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ring
      _ ≤ X / 2 := by gcongr
      _ ≤ y (J + m) R := hhalf

/-! ### The projection on a left eigenvector -/

/-- **The projection decreases at the rate `ρ`**: for probability rows and `u` with `uM = ρu`, `M`
the mean kernel and `f` the generating map, `0 < ρ < ∞`, the sequence `⟨u, 1 − f^n(0)⟩ / ρ^n` is
non-increasing. -/
theorem antitone_tsum_mul_one_sub_iterate_markGenFun_zero_div_pow (hw : ∀ R, ∑' p, w R p = 1)
    {u : V → ℝ≥0∞} {ρ : ℝ≥0∞} (hu : (markMeanKernel w c).transpose • u = ρ • u) (hρ0 : ρ ≠ 0)
    (hρ : ρ ≠ ⊤) :
    Antitone fun n => (∑' R, u R * (1 - (markGenFun w c)^[n] 0 R)) / ρ ^ n := by
  refine antitone_nat_of_succ_le fun n => ?_
  have h : ∑' R, u R * (1 - (markGenFun w c)^[n + 1] 0 R) ≤
      ρ * ∑' R, u R * (1 - (markGenFun w c)^[n] 0 R) := by
    rw [← NonnegKernel.tsum_mul_smul_eq_of_transpose_smul_eq hu]
    exact ENNReal.tsum_le_tsum fun R =>
      mul_le_mul' le_rfl (one_sub_iterate_succ_markGenFun_zero_le hw n R)
  calc (∑' R, u R * (1 - (markGenFun w c)^[n + 1] 0 R)) / ρ ^ (n + 1)
      ≤ (ρ * ∑' R, u R * (1 - (markGenFun w c)^[n] 0 R)) / (ρ * ρ ^ n) := by
        rw [pow_succ']
        gcongr
    _ = (∑' R, u R * (1 - (markGenFun w c)^[n] 0 R)) / ρ ^ n :=
        ENNReal.mul_div_mul_left _ _ hρ0 hρ

/-- A nonnegative `u` normalised against a bounded Perron vector `v` of a kernel, `Σ u v = 1`, has
finite, nonzero mass: `Σ u ≤ (inf v)⁻¹`. -/
theorem _root_.NonnegKernel.BoundedPerronVector.tsum_le_inv_iInf_of_tsum_mul_eq_one
    {K : NonnegKernel V} (v : K.BoundedPerronVector) {u : V → ℝ≥0∞}
    (hu1 : ∑' R, u R * v.vec R = 1) :
    ∑' R, u R ≤ (⨅ i, v.vec i)⁻¹ ∧ ∑' R, u R ≠ 0 := by
  constructor
  · calc ∑' R, u R ≤ ∑' R, (⨅ i, v.vec i)⁻¹ * (u R * v.vec R) := by
          refine ENNReal.tsum_le_tsum fun R => ?_
          calc u R = (⨅ i, v.vec i)⁻¹ * ((⨅ i, v.vec i) * u R) := by
                have : Nonempty V := ⟨R⟩
                rw [← mul_assoc, ENNReal.inv_mul_cancel v.iInf_vec_ne_zero v.iInf_vec_ne_top,
                  one_mul]
            _ ≤ (⨅ i, v.vec i)⁻¹ * (u R * v.vec R) := by
                rw [mul_comm (⨅ i, v.vec i)]
                gcongr
                exact iInf_le v.vec R
      _ = (⨅ i, v.vec i)⁻¹ := by rw [ENNReal.tsum_mul_left, hu1, mul_one]
  · intro h0
    rw [ENNReal.tsum_eq_zero] at h0
    simp [h0] at hu1

/-- **The subcritical survival law, projected** (Heathcote–Seneta–Vere-Jones, Joffe–Spitzer, at
countably many types): for probability rows, count vectors of bounded degree, a bounded Perron
vector `v` of the mean kernel with eigenvalue `0 < ρ < 1` and a left eigenvector `uM = ρu` with
`⟨u, v⟩ = 1`, the sequence `⟨u, 1 − f^n(0)⟩ / ρ^n` converges to its infimum `κ`, with `0 < κ < ∞`.
Here `f` is the generating map and `M` the mean kernel. -/
theorem tendsto_tsum_mul_one_sub_iterate_markGenFun_zero_div_pow (hw : ∀ R, ∑' p, w R p = 1)
    {bd : ℕ} (hbd : ∀ R p, (c R p).degree ≤ bd) (v : (markMeanKernel w c).BoundedPerronVector)
    (hρ0 : v.radius ≠ 0) (hρ1 : v.radius < 1) {u : V → ℝ≥0∞}
    (hu : (markMeanKernel w c).transpose • u = v.radius • u) (hu1 : ∑' R, u R * v.vec R = 1) :
    0 < ⨅ n, (∑' R, u R * (1 - (markGenFun w c)^[n] 0 R)) / v.radius ^ n ∧
      (⨅ n, (∑' R, u R * (1 - (markGenFun w c)^[n] 0 R)) / v.radius ^ n) ≠ ⊤ ∧
      Filter.Tendsto (fun n => (∑' R, u R * (1 - (markGenFun w c)^[n] 0 R)) / v.radius ^ n)
        Filter.atTop
        (nhds (⨅ n, (∑' R, u R * (1 - (markGenFun w c)^[n] 0 R)) / v.radius ^ n)) := by
  have hρ : v.radius ≠ ⊤ := ne_top_of_lt (hρ1.trans ENNReal.one_lt_top)
  obtain ⟨c₁, hc₁, hlow⟩ := exists_mul_pow_le_one_sub_iterate_markGenFun_zero hw hbd v hρ1
  obtain ⟨hmass, hmass0⟩ := v.tsum_le_inv_iInf_of_tsum_mul_eq_one hu1
  refine ⟨?_, ?_, tendsto_atTop_iInf
    (antitone_tsum_mul_one_sub_iterate_markGenFun_zero_div_pow hw hu hρ0 hρ)⟩
  · refine lt_of_lt_of_le (ENNReal.mul_pos hc₁.ne' hmass0) (le_iInf fun n => ?_)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ hρ0)) (Or.inl (ENNReal.pow_ne_top hρ)),
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun R => by
      rw [mul_comm c₁, mul_assoc, mul_comm (u R)]
      exact mul_le_mul' (hlow n R) le_rfl |>.trans_eq (mul_comm _ _)
  · refine ne_top_of_le_ne_top ?_ (iInf_le _ 0)
    simp only [Function.iterate_zero, id_eq, Pi.zero_apply, tsub_zero, mul_one, pow_zero,
      div_one]
    exact ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr v.iInf_vec_ne_zero) hmass

/-- **The subcritical survival law, projected, as an asymptotic equivalence**: for probability rows,
count vectors of bounded degree, a bounded Perron vector `v` of the mean kernel `M` with eigenvalue
`0 < ρ < 1` and `uM = ρu` with `⟨u, v⟩ = 1`, `f` the generating map, `⟨u, 1 − f^n(0)⟩ ~ κ ρ^n` in
`ℝ`, with `κ` the infimum of the projections over `ρ^n`. -/
theorem isEquivalent_tsum_mul_one_sub_iterate_markGenFun_zero (hw : ∀ R, ∑' p, w R p = 1)
    {bd : ℕ} (hbd : ∀ R p, (c R p).degree ≤ bd) (v : (markMeanKernel w c).BoundedPerronVector)
    (hρ0 : v.radius ≠ 0) (hρ1 : v.radius < 1) {u : V → ℝ≥0∞}
    (hu : (markMeanKernel w c).transpose • u = v.radius • u) (hu1 : ∑' R, u R * v.vec R = 1) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n => (∑' R, u R * (1 - (markGenFun w c)^[n] 0 R)).toReal)
      (fun n => (⨅ k, (∑' R, u R * (1 - (markGenFun w c)^[k] 0 R)) / v.radius ^ k).toReal *
        v.radius.toReal ^ n) := by
  have hρ : v.radius ≠ ⊤ := ne_top_of_lt (hρ1.trans ENNReal.one_lt_top)
  obtain ⟨hpos, htop, hlim⟩ :=
    tendsto_tsum_mul_one_sub_iterate_markGenFun_zero_div_pow hw hbd v hρ0 hρ1 hu hu1
  set a : ℕ → ℝ≥0∞ := fun n => ∑' R, u R * (1 - (markGenFun w c)^[n] 0 R)
  set κ := ⨅ k, a k / v.radius ^ k
  have hreal : Filter.Tendsto (fun n => (a n / v.radius ^ n).toReal) Filter.atTop
      (nhds κ.toReal) := (ENNReal.tendsto_toReal htop).comp hlim
  have hequiv : Asymptotics.IsEquivalent Filter.atTop (fun n => (a n / v.radius ^ n).toReal)
      (fun _ => κ.toReal) :=
    (Asymptotics.isEquivalent_const_iff_tendsto (ENNReal.toReal_pos hpos.ne' htop).ne').mpr
      hreal
  have heq : (fun n => (a n).toReal) =
      fun n => (a n / v.radius ^ n).toReal * v.radius.toReal ^ n := by
    funext n
    rw [← ENNReal.toReal_pow, ← ENNReal.toReal_mul,
      ENNReal.div_mul_cancel (pow_ne_zero _ hρ0) (ENNReal.pow_ne_top hρ)]
  rw [heq]
  exact hequiv.mul (Asymptotics.IsEquivalent.refl)

/-- A real two-sided band: for `Q > 0`, `Y ≤ (A + e) Q` and `A Q ≤ Y + e Q` give
`|A − Y / Q| ≤ e`. -/
theorem _root_.abs_sub_div_le_of_le_mul_of_mul_le {A Y Q e : ℝ} (hQ : 0 < Q)
    (h1 : Y ≤ (A + e) * Q) (h2 : A * Q ≤ Y + e * Q) : |A - Y / Q| ≤ e := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hQ]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hQ]
    linarith

/-! ### The vector form under a Doeblin condition -/

/-- **The vector form in a band** (subcritical case, `[0, ∞]` form): for probability rows, count
vectors of bounded degree, a bounded Perron vector `v` of the mean kernel with eigenvalue `ρ < 1`, a
Doeblin condition on the mean kernel and a left eigenvector `uM = ρu` with `⟨u, v⟩ = 1`, for every
`ε > 0` eventually in `N`, at every type, `1 − f^N(0) ≤ (κ v + ε) ρ^N` and
`κ v ρ^N ≤ (1 − f^N(0)) + ε ρ^N`, where `κ` is the infimum of `⟨u, 1 − f^n(0)⟩ / ρ^n`. Here `f` is
the generating map and `M` the mean kernel. -/
theorem eventually_forall_one_sub_iterate_markGenFun_zero_band (hw : ∀ R, ∑' p, w R p = 1)
    {bd : ℕ} (hbd : ∀ R p, (c R p).degree ≤ bd) (v : (markMeanKernel w c).BoundedPerronVector)
    (hρ1 : v.radius < 1) {nD : ℕ} {cD : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (markMeanKernel w c).IsDoeblin nD cD 𝔡) {u : V → ℝ≥0∞}
    (hu : (markMeanKernel w c).transpose • u = v.radius • u) (hu1 : ∑' R, u R * v.vec R = 1)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∀ᶠ N in Filter.atTop, ∀ R,
      1 - (markGenFun w c)^[N] 0 R ≤
        ((⨅ n, (∑' S, u S * (1 - (markGenFun w c)^[n] 0 S)) / v.radius ^ n) * v.vec R + ε) *
          v.radius ^ N ∧
      (⨅ n, (∑' S, u S * (1 - (markGenFun w c)^[n] 0 S)) / v.radius ^ n) * v.vec R *
          v.radius ^ N ≤ 1 - (markGenFun w c)^[N] 0 R + ε * v.radius ^ N := by
  have hρ : v.radius ≠ ⊤ := ne_top_of_lt (hρ1.trans ENNReal.one_lt_top)
  have hρ0 : v.radius ≠ 0 := v.radius_ne_zero hD
  obtain ⟨C, g, hC, hg, hgap⟩ := v.exists_pow_smul_le_add hρ hD
  set ρ := v.radius with hρdef
  set y : ℕ → V → ℝ≥0∞ := fun k => 1 - (markGenFun w c)^[k] 0 with hy
  set a : ℕ → ℝ≥0∞ := fun k => ∑' S, u S * y k S with ha
  set r : ℕ → ℝ≥0∞ := fun k => a k / ρ ^ k with hr
  set κ := ⨅ k, r k with hκ
  obtain ⟨_, hκtop, hlim⟩ :=
    tendsto_tsum_mul_one_sub_iterate_markGenFun_zero_div_pow hw hbd v hρ0 hρ1 hu hu1
  have hlim' : Filter.Tendsto r Filter.atTop (nhds κ) := hlim
  have hκtop' : κ ≠ ⊤ := hκtop
  obtain ⟨hmass, -⟩ := v.tsum_le_inv_iInf_of_tsum_mul_eq_one hu1
  set T := (⨅ i, v.vec i)⁻¹ with hT
  have hTtop : T ≠ ⊤ := ENNReal.inv_ne_top.mpr v.iInf_vec_ne_zero
  have hrT : ∀ k, r k ≤ T := fun k => by
    refine ((antitone_tsum_mul_one_sub_iterate_markGenFun_zero_div_pow hw hu hρ0 hρ)
      (Nat.zero_le k)).trans ?_
    simpa only [Function.iterate_zero, id_eq, Pi.zero_apply, tsub_zero, mul_one, pow_zero,
      div_one] using hmass
  have hκr : ∀ k, κ ≤ r k := fun k => iInf_le r k
  set K := (⨅ i, v.vec i)⁻¹ * (⨆ i, v.vec i) with hK
  have hKtop : K ≠ ⊤ := v.inv_iInf_mul_iSup_ne_top
  have hyK : ∀ k S, y k S ≤ K * ρ ^ k := fun k S =>
    one_sub_iterate_markGenFun_zero_le_mul_pow hw v k S
  set Vs := ⨆ i, v.vec i with hVs
  have hVs : Vs ≠ ⊤ := v.iSup_vec_ne_top
  set D := (bd : ℝ≥0∞) * K * (1 - ρ)⁻¹ with hDdef
  have hDtop : D ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hKtop)
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ1).ne')
  set E := Vs * T + C * K with hE
  have hEtop : E ≠ ⊤ := by finiteness
  have hg1 : ∀ m, g ^ m ≤ 1 := fun m => pow_le_one₀ bot_le hg.le
  -- the two bounds at `(n, m)`
  have hU : ∀ n m R, y (n + m) R ≤ (v.vec R * r n + C * K * g ^ m) * ρ ^ (n + m) ∧
      (markMeanKernel w c ^ m • y n) R ≤ (v.vec R * r n + C * K * g ^ m) * ρ ^ (n + m) := by
    intro n m R
    have h1 := (hgap u hu hu1 (y n) (K * ρ ^ n) (hyK n) m R).1
    have han : a n = r n * ρ ^ n :=
      (ENNReal.div_mul_cancel (pow_ne_zero _ hρ0) (ENNReal.pow_ne_top hρ)).symm
    have hX : (markMeanKernel w c ^ m • y n) R ≤
        (v.vec R * r n + C * K * g ^ m) * ρ ^ (n + m) := by
      refine h1.trans_eq ?_
      rw [show ∑' j, u j * y n j = a n from rfl, han, pow_add]
      ring
    exact ⟨(one_sub_iterate_add_markGenFun_zero_le hw n m R).trans hX, hX⟩
  have hL : ∀ n m R, v.vec R * r n * ρ ^ (n + m) ≤
      y (n + m) R + (D * ρ ^ n * E + C * K * g ^ m) * ρ ^ (n + m) := by
    intro n m R
    have h2 := (hgap u hu hu1 (y n) (K * ρ ^ n) (hyK n) m R).2
    have han : a n = r n * ρ ^ n :=
      (ENNReal.div_mul_cancel (pow_ne_zero _ hρ0) (ENNReal.pow_ne_top hρ)).symm
    set X := (markMeanKernel w c ^ m • y n) R with hXdef
    have hsec := pow_smul_one_sub_iterate_markGenFun_zero_le_add hw hbd
      (η := fun k => K * ρ ^ k) (fun k S => hyK k S) n m R
    have hS := ENNReal.sum_range_mul_mul_pow_le (b := (bd : ℝ≥0∞)) (K := K) (ρ := ρ) n m
    have hXE : X ≤ E * ρ ^ (n + m) := by
      refine (hU n m R).2.trans (mul_le_mul' ?_ le_rfl)
      calc v.vec R * r n + C * K * g ^ m ≤ Vs * T + C * K * 1 := by
            gcongr
            · exact le_iSup v.vec R
            · exact hrT n
            · exact hg1 m
        _ = E := by rw [mul_one]
    calc v.vec R * r n * ρ ^ (n + m) = ρ ^ m * (v.vec R * a n) := by
          rw [han, pow_add]
          ring
      _ ≤ X + ρ ^ m * (C * g ^ m * (K * ρ ^ n)) := h2
      _ ≤ (y (n + m) R + D * ρ ^ n * X) + ρ ^ m * (C * g ^ m * (K * ρ ^ n)) := by
          gcongr
          exact hsec.trans (add_le_add le_rfl (mul_le_mul' hS le_rfl))
      _ ≤ (y (n + m) R + D * ρ ^ n * (E * ρ ^ (n + m))) +
            ρ ^ m * (C * g ^ m * (K * ρ ^ n)) := by gcongr
      _ = y (n + m) R + (D * ρ ^ n * E + C * K * g ^ m) * ρ ^ (n + m) := by
          rw [pow_add]
          ring
  -- the eventual choices
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε
  have hlim1 : Filter.Tendsto (fun n => Vs * (r n - κ)) Filter.atTop (nhds 0) := by
    have h := ENNReal.Tendsto.sub hlim' (tendsto_const_nhds (x := κ)) (Or.inr hκtop')
    rw [tsub_self] at h
    simpa using ENNReal.Tendsto.const_mul h (Or.inr hVs)
  have hlim2 : Filter.Tendsto (fun n => D * ρ ^ n * E) Filter.atTop (nhds 0) := by
    have h := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ1) (Or.inr hDtop)
    rw [mul_zero] at h
    simpa using ENNReal.Tendsto.mul_const h (Or.inr hEtop)
  have hlim3 : Filter.Tendsto (fun m => C * K * g ^ m) Filter.atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hg) (Or.inr (by finiteness))
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp
    ((hlim1.eventually (ge_mem_nhds hε2)).and (hlim2.eventually (ge_mem_nhds hε2)))
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (hlim3.eventually (ge_mem_nhds hε2))
  refine Filter.eventually_atTop.mpr ⟨n₁ + m₁, fun N hN R => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right n₁ m₁) hN)
  have hm : m₁ ≤ m := by omega
  obtain ⟨h1, h2⟩ := hn₁ n₁ le_rfl
  have h3 := hm₁ m hm
  constructor
  · have hvr : v.vec R * r n₁ ≤ κ * v.vec R + ε / 2 := by
      calc v.vec R * r n₁ = v.vec R * (κ + (r n₁ - κ)) := by
            rw [add_tsub_cancel_of_le (hκr n₁)]
        _ = κ * v.vec R + v.vec R * (r n₁ - κ) := by ring
        _ ≤ κ * v.vec R + Vs * (r n₁ - κ) := by
            gcongr
            exact le_iSup v.vec R
        _ ≤ κ * v.vec R + ε / 2 := by gcongr
    calc y (n₁ + m) R ≤ (v.vec R * r n₁ + C * K * g ^ m) * ρ ^ (n₁ + m) := (hU n₁ m R).1
      _ ≤ (κ * v.vec R + ε / 2 + ε / 2) * ρ ^ (n₁ + m) := by gcongr
      _ = (κ * v.vec R + ε) * ρ ^ (n₁ + m) := by rw [add_assoc, ENNReal.add_halves]
  · calc κ * v.vec R * ρ ^ (n₁ + m) ≤ v.vec R * r n₁ * ρ ^ (n₁ + m) := by
          rw [mul_comm κ]
          gcongr
          exact hκr n₁
      _ ≤ y (n₁ + m) R + (D * ρ ^ n₁ * E + C * K * g ^ m) * ρ ^ (n₁ + m) := hL n₁ m R
      _ ≤ y (n₁ + m) R + (ε / 2 + ε / 2) * ρ ^ (n₁ + m) := by gcongr
      _ = y (n₁ + m) R + ε * ρ ^ (n₁ + m) := by rw [ENNReal.add_halves]

/-- **The vector form** (subcritical survival at countably many types, uniform form): for
probability rows, count vectors of bounded degree, a bounded Perron vector `v` of the mean kernel
with eigenvalue `ρ < 1`, a Doeblin condition on the mean kernel and a left eigenvector `uM = ρu`
with `⟨u, v⟩ = 1`, `(1 − f^n(0)) / ρ^n → κ v` uniformly over the types, in `ℝ`, where `κ` is the
infimum of `⟨u, 1 − f^n(0)⟩ / ρ^n`. Here `f` is the generating map and `M` the mean kernel. -/
theorem tendstoUniformly_one_sub_iterate_markGenFun_zero_div_pow (hw : ∀ R, ∑' p, w R p = 1)
    {bd : ℕ} (hbd : ∀ R p, (c R p).degree ≤ bd) (v : (markMeanKernel w c).BoundedPerronVector)
    (hρ1 : v.radius < 1) {nD : ℕ} {cD : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (markMeanKernel w c).IsDoeblin nD cD 𝔡) {u : V → ℝ≥0∞}
    (hu : (markMeanKernel w c).transpose • u = v.radius • u) (hu1 : ∑' R, u R * v.vec R = 1) :
    TendstoUniformly
      (fun N R => (1 - (markGenFun w c)^[N] 0 R).toReal / v.radius.toReal ^ N)
      (fun R => (⨅ n, (∑' S, u S * (1 - (markGenFun w c)^[n] 0 S)) / v.radius ^ n).toReal *
        (v.vec R).toReal) Filter.atTop := by
  have hρ : v.radius ≠ ⊤ := ne_top_of_lt (hρ1.trans ENNReal.one_lt_top)
  have hρ0 : v.radius ≠ 0 := v.radius_ne_zero hD
  obtain ⟨-, hκtop, -⟩ :=
    tendsto_tsum_mul_one_sub_iterate_markGenFun_zero_div_pow hw hbd v hρ0 hρ1 hu hu1
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [eventually_forall_one_sub_iterate_markGenFun_zero_band hw hbd v hρ1 hD hu hu1
    (ε := ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr hε2).ne'] with N hN R
  obtain ⟨h1, h2⟩ := hN R
  have hQ : 0 < v.radius.toReal ^ N :=
    pow_pos (ENNReal.toReal_pos hρ0 hρ) N
  have hY : 1 - (markGenFun w c)^[N] 0 R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hA := ENNReal.mul_ne_top hκtop (v.vec_ne_top R)
  have hE : ENNReal.ofReal (ε / 2) * v.radius ^ N ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hρ)
  have h1' := ENNReal.toReal_mono (by finiteness) h1
  have h2' := ENNReal.toReal_mono (by finiteness) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hA ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hε2.le, ENNReal.toReal_pow] at h1'
  rw [ENNReal.toReal_add hY hE, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hε2.le, ENNReal.toReal_pow] at h2'
  rw [Real.dist_eq]
  exact (abs_sub_div_le_of_le_mul_of_mul_le hQ h1' h2').trans_lt (half_lt_self hε)

/-- **Subcritical survival at countably many types** (Heathcote–Seneta–Vere-Jones and Joffe–Spitzer,
in countable-type form): for probability rows, count vectors of degree at most `bd`, a bounded
Perron vector `v` of the mean kernel with eigenvalue `ρ < 1`, a Doeblin condition on the mean kernel
`M` and a left eigenvector `uM = ρu` with `⟨u, v⟩ = 1`, writing `f` for the generating map and
`yₙ = 1 − f^n(0)` for the survival probabilities to generation `n`, there is `κ ∈ (0, ∞)` with
* `⟨u, yₙ⟩ / ρ^n → κ`, and `⟨u, yₙ⟩ ~ κ ρ^n` in `ℝ`;
* constants `0 < c₁` and `c₂ < ∞` with `c₁ ρ^n ≤ yₙ ≤ c₂ ρ^n` at every type and every `n`;
* `yₙ / ρ^n → κ v` uniformly over the types, in `ℝ`. -/
theorem subcritical_survival_of_isDoeblin (hw : ∀ R, ∑' p, w R p = 1) {bd : ℕ}
    (hbd : ∀ R p, (c R p).degree ≤ bd) (v : (markMeanKernel w c).BoundedPerronVector)
    (hρ1 : v.radius < 1) {nD : ℕ} {cD : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (markMeanKernel w c).IsDoeblin nD cD 𝔡) {u : V → ℝ≥0∞}
    (hu : (markMeanKernel w c).transpose • u = v.radius • u) (hu1 : ∑' R, u R * v.vec R = 1) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ ≠ ⊤ ∧
      Filter.Tendsto (fun n => (∑' R, u R * (1 - (markGenFun w c)^[n] 0 R)) / v.radius ^ n)
        Filter.atTop (nhds κ) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n => (∑' R, u R * (1 - (markGenFun w c)^[n] 0 R)).toReal)
        (fun n => κ.toReal * v.radius.toReal ^ n) ∧
      (∃ c₁ c₂ : ℝ≥0∞, 0 < c₁ ∧ c₂ ≠ ⊤ ∧ ∀ n R,
        c₁ * v.radius ^ n ≤ 1 - (markGenFun w c)^[n] 0 R ∧
          1 - (markGenFun w c)^[n] 0 R ≤ c₂ * v.radius ^ n) ∧
      TendstoUniformly
        (fun N R => (1 - (markGenFun w c)^[N] 0 R).toReal / v.radius.toReal ^ N)
        (fun R => κ.toReal * (v.vec R).toReal) Filter.atTop := by
  have hρ0 : v.radius ≠ 0 := v.radius_ne_zero hD
  obtain ⟨hpos, htop, hlim⟩ :=
    tendsto_tsum_mul_one_sub_iterate_markGenFun_zero_div_pow hw hbd v hρ0 hρ1 hu hu1
  obtain ⟨c₁, hc₁, hlow⟩ := exists_mul_pow_le_one_sub_iterate_markGenFun_zero hw hbd v hρ1
  exact ⟨_, hpos, htop, hlim,
    isEquivalent_tsum_mul_one_sub_iterate_markGenFun_zero hw hbd v hρ0 hρ1 hu hu1,
    ⟨c₁, _, hc₁, v.inv_iInf_mul_iSup_ne_top, fun n R =>
      ⟨hlow n R, one_sub_iterate_markGenFun_zero_le_mul_pow hw v n R⟩⟩,
    tendstoUniformly_one_sub_iterate_markGenFun_zero_div_pow hw hbd v hρ1 hD hu hu1⟩

end MultitypeGaltonWatson
