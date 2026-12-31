/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.OneCounterLevelRows
public import PricedGrammars.Countable.OneCounterLimitingMeanSurvival
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.CriticalStripInvariant
import PricedGrammars.Classical.NonnegKernel.FiniteSupportSubharmonic
import PricedGrammars.Countable.CoreRuleSetLocalRates
import PricedGrammars.Countable.OneCounterDriftSurvival

/-!
# Several rules per level at a critical limiting row with corrections of order one over the level

On a one-counter pattern with finitely many rules per level let the interior row at the level `n` be
`q + d/n + o(1/n)`. For `𝔷 > 0` the limiting row gives a matrix over the indices, whose entry from
`φ` to `ψ` is `Σ_p q(p) Σ_j c_p(j, ψ) 𝔷^j`. Over the class `C` of an index with an up-cycle let this
matrix have the eigenvalue one, with positive right and left eigenvectors `v` and `π`, and let `𝔷`
be critical: the derivative of the matrix in `log 𝔷` has `π B' v = 0`. The sign of the first-order
term `π D v`, `D` the same matrix at `d`, decides: if it is positive some local rate exceeds one and
the law does not finish; if it is negative, `𝔷 > 1` and `C` is all the indices, the law finishes iff
`ρ_loc ≤ 1`. The two statements on finishing are for a productive pattern and a strictly positive
law.

## Main definitions

* `OneCounterPattern.expMatrix`, `OneCounterPattern.shiftExpMatrix` — the matrix of a family of
  interior weights at `𝔷`, and its derivative in `log 𝔷`.

## Main results

* `OneCounterPattern.exists_one_lt_localRate_of_expMatrix` — a local rate above one from a positive
  first-order term, one class at a time.
* `OneCounterPattern.not_isFinishing_of_expMatrix` — the law does not finish.
* `OneCounterPattern.isFinishing_iff_localRate_of_expMatrix` — the criterion where the indices form
  one class, `𝔷 > 1` and the first-order term is not zero.

## Modeling decisions

* The class is that of the productions of positive limiting probability.
* The eigenvectors are hypotheses; they are fixed up to a factor by the matrix over the class.

## Scope

* A first-order term equal to zero is not treated.
* A negative term is treated only where all the indices form one class.

## Tags

one-counter pattern, finishing, several rules per level, critical, first-order correction
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter Topology KilledStripWalk

namespace PricedGrammars

universe u v

namespace OneCounterPattern

open CountableSkeleton

variable {Φ : Type v} {O : OneCounterPattern.{u} Φ}

/-- **The matrix of a family of interior weights at `𝔷`**: from `φ` to `ψ` the sum
`Σ_p r(p) Σ_j c_p(j, ψ) 𝔷^j`. -/
def expMatrix [DecidableEq Φ] (O : OneCounterPattern.{u} Φ)
    (r : ∀ φ, O.InteriorProduction φ → ℝ) (z : ℝ) (φ ψ : Φ) : ℝ :=
  ∑ y ∈ O.interiorRefs φ with y.2 = ψ, O.refMean r φ y * z ^ y.1

/-- **The derivative of the matrix in `log 𝔷`**: `Σ_p r(p) Σ_j c_p(j, ψ) j 𝔷^j`. -/
def shiftExpMatrix [DecidableEq Φ] (O : OneCounterPattern.{u} Φ)
    (r : ∀ φ, O.InteriorProduction φ → ℝ) (z : ℝ) (φ ψ : Φ) : ℝ :=
  ∑ y ∈ O.interiorRefs φ with y.2 = ψ, O.refMean r φ y * (y.1 * z ^ y.1)

/-- A sum over the indices of a set, by relative positions. -/
theorem sum_fiberwise_mul [DecidableEq Φ] (φ : Φ) (C : Finset Φ) (F : ℤ × Φ → ℝ) (v : Φ → ℝ) :
    ∑ ψ ∈ C, (∑ y ∈ O.interiorRefs φ with y.2 = ψ, F y) * v ψ =
      ∑ y ∈ O.interiorRefs φ with y.2 ∈ C, F y * v y.2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := (O.interiorRefs φ).filter fun y => y.2 ∈ C)
    (t := C) (g := Prod.snd) fun y hy => (Finset.mem_filter.1 hy).2]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  rw [Finset.sum_mul, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun y hy => by rw [(Finset.mem_filter.1 hy).2.2]
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, rfl⟩
    exact ⟨h1, hψ, rfl⟩
  · rintro ⟨h1, -, h2⟩
    exact ⟨h1, h2⟩

/-- A step of the productions of positive limiting probability has a positive limiting mean, the
limiting weights being nonnegative. -/
theorem refMean_pos_of_step {q : ∀ φ, O.InteriorProduction φ → ℝ} (hq0 : ∀ φ p, 0 ≤ q φ p)
    {a b : ℤ × Φ} (h : Step (O.supportMult q) a b) :
    (b.1 - a.1, b.2) ∈ O.interiorRefs a.2 ∧ 0 < O.refMean q a.2 (b.1 - a.1, b.2) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨mem_interiorRefs.2 ⟨p, hp⟩, Finset.sum_pos' (fun p _ => mul_nonneg (hq0 _ p)
    (Nat.cast_nonneg _)) ⟨p, Finset.mem_univ _, mul_pos p.2 (Nat.cast_pos.2
      (Nat.pos_of_ne_zero hp))⟩⟩

/-- A path that starts and ends in a class stays in it, each step a reference inside the class, the
limiting weights being nonnegative. -/
theorem reflTransGen_indexClass {q : ∀ φ, O.InteriorProduction φ → ℝ} (hq0 : ∀ φ p, 0 ≤ q φ p)
    {φ₀ : Φ} {a b : ℤ × Φ} (h : Relation.ReflTransGen (Step (O.supportMult q)) a b)
    (ha : a.2 ∈ indexClass (O.supportMult q) φ₀) (hb : b.2 ∈ indexClass (O.supportMult q) φ₀) :
    Relation.ReflTransGen (fun a b : ℤ × Φ => a.2 ∈ indexClass (O.supportMult q) φ₀ ∧
      b.2 ∈ indexClass (O.supportMult q) φ₀ ∧ (b.1 - a.1, b.2) ∈ O.interiorRefs a.2 ∧
        0 < O.refMean q a.2 (b.1 - a.1, b.2)) a b := by
  have hreach : ∀ {a b : ℤ × Φ}, Relation.ReflTransGen (Step (O.supportMult q)) a b →
      IndexReach (O.supportMult q) a.2 b.2 := fun {a b} h => by
    refine ⟨b.1 - a.1, ?_⟩
    have := reflTransGen_step_add h (-a.1)
    simpa [← sub_eq_add_neg] using this
  induction h with
  | refl => exact .refl
  | @tail b c hab hbc ih =>
    have hbC : b.2 ∈ indexClass (O.supportMult q) φ₀ :=
      ⟨ha.1.trans (hreach hab), (hreach (.single hbc)).trans hb.2⟩
    exact .tail (ih hbC) ⟨hbC, hb, refMean_pos_of_step hq0 hbc⟩

/-- Let `v` have no zero on `C` and let `(π B)(ψ) = π(ψ)`, the sum over `C`, for the matrix `B` of
`q` at `z` and an index `ψ`. If `g φ (j, ψ) = z^j v(ψ) / v(φ)` at every `φ` in `C` and every
reference `(j, ψ)` to `ψ`, then `π v` is invariant at `ψ` under the weights `refMean q φ y * g φ y`:
their sum over `φ` in `C` against `π(φ) v(φ)` is `π(ψ) v(ψ)`. -/
private theorem sum_mul_refMean_tilted_eq [DecidableEq Φ]
    {q : ∀ φ, O.InteriorProduction φ → ℝ} {C : Finset Φ} {z : ℝ} {v π : Φ → ℝ}
    (hv0 : ∀ φ ∈ C, v φ ≠ 0) {ψ : Φ}
    (hπ : ∑ φ ∈ C, π φ * O.expMatrix q z φ ψ = π ψ) {g : Φ → ℤ × Φ → ℝ}
    (hg : ∀ φ ∈ C, ∀ y ∈ O.interiorRefs φ, y.2 = ψ → g φ y = z ^ y.1 * v y.2 / v φ) :
    ∑ φ ∈ C, π φ * v φ * ∑ y ∈ O.interiorRefs φ with y.2 = ψ, O.refMean q φ y * g φ y =
      π ψ * v ψ := by
  rw [← hπ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun φ hφ => ?_
  rw [expMatrix, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
  have := hv0 φ hφ
  rw [hg φ hφ y hy1 hy2, hy2]
  field_simp

/-- At the class of an index with an up-cycle, no function `s` on the indices has
`j + s(ψ) = s(φ)` at every reference `(j, ψ)` of positive mean under `q ≥ 0` from an index `φ`
of the class to an index `ψ` of the class. -/
private theorem exists_refMean_pos_add_sub_ne_zero_of_hasUpCycle
    {q : ∀ φ, O.InteriorProduction φ → ℝ} (hq0 : ∀ φ p, 0 ≤ q φ p) {φ₀ : Φ}
    (hup : HasUpCycle (O.supportMult q) φ₀) (s : Φ → ℝ) :
    ∃ φ ∈ indexClass (O.supportMult q) φ₀, ∃ y ∈ O.interiorRefs φ,
      y.2 ∈ indexClass (O.supportMult q) φ₀ ∧ 0 < O.refMean q φ y ∧
        (y.1 : ℝ) + s y.2 - s φ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j, hj, hpath⟩ := hup
  have h2 := reflTransGen_indexClass hq0 (φ₀ := φ₀) hpath (mem_indexClass_self _)
    (mem_indexClass_self _)
  have h3 : ∀ b : ℤ × Φ, Relation.ReflTransGen (fun a b : ℤ × Φ =>
      a.2 ∈ indexClass (O.supportMult q) φ₀ ∧ b.2 ∈ indexClass (O.supportMult q) φ₀ ∧
      (b.1 - a.1, b.2) ∈ O.interiorRefs a.2 ∧ 0 < O.refMean q a.2 (b.1 - a.1, b.2))
      (0, φ₀) b → (b.1 : ℝ) + s b.2 = s φ₀ := fun b hb => by
    induction hb with
    | refl => simp
    | @tail x y _ hxy ih =>
      have h4 := hcon x.2 hxy.1 (y.1 - x.1, y.2) hxy.2.2.1 hxy.2.1 hxy.2.2.2
      push_cast at h4
      linarith
  have h5 := h3 _ h2
  simp only [add_eq_right, Int.cast_eq_zero] at h5
  exact hj.ne' h5

section Limit

variable {Q : (oneCounter O).ProperLaw} {q d : ∀ φ, O.InteriorProduction φ → ℝ}

/-- **A local rate above one from a subsolution under the tilted weights.** Let `h ≥ 0` on `ℤ × Φ`
be positive on a nonempty finite set `F` of rules at levels at least `n_∂` with indices in `C`, and
zero at the other rules. If at each rule of `F`, at the level `n` and the index `φ`, `h` is strictly
below its mean step over the references `(j, ψ)` with `ψ` in `C`, with the weights of the row at `n`
times `z^j v(ψ) / v(φ)`, where `z > 0` and `v > 0` on `C`, then `ρ_loc > 1` at some rule. -/
private theorem exists_one_lt_localRate_of_lt_sum_tilted [DecidableEq Φ]
    {C : Finset Φ} {z : ℝ} (hz : 0 < z) {v : Φ → ℝ} (hv0 : ∀ φ ∈ C, 0 < v φ)
    {F : Finset (ℕ × Φ)} {h : ℤ × Φ → ℝ} (hF : F.Nonempty) (hh0 : ∀ x, 0 ≤ h x)
    (hF1 : ∀ R ∈ F, O.nBd ≤ R.1 ∧ R.2 ∈ C ∧ 0 < h (R.1, R.2))
    (hF0 : ∀ R : ℕ × Φ, R ∉ F → h (R.1, R.2) = 0)
    (hlt : ∀ R ∈ F, h (R.1, R.2) < ∑ y ∈ O.interiorRefs R.2 with y.2 ∈ C,
      O.refMean (O.levelProb Q R.1) R.2 y * (z ^ y.1 * v y.2 / v R.2) * h (R.1 + y.1, y.2)) :
    ∃ R, 1 < (oneCounter O).localRate Q.rows R := by
  -- the function on the rules
  let f : ℤ × Φ → ℝ := fun x => if x.2 ∈ C then z ^ x.1 * v x.2 * h x else 0
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    simp only [f]
    split_ifs with hx
    · exact mul_nonneg (mul_nonneg (zpow_pos hz _).le (hv0 _ hx).le) (hh0 x)
    · exact le_rfl
  have hfF : ∀ R ∈ F, 0 < f (R.1, R.2) := fun R hR => by
    obtain ⟨-, h2, h3⟩ := hF1 R hR
    simp only [f, if_pos h2]
    exact mul_pos (mul_pos (zpow_pos hz _) (hv0 _ h2)) h3
  have hflt : ∀ R ∈ F, f (R.1, R.2) <
      ∑ y ∈ O.interiorRefs R.2, O.refMean (O.levelProb Q R.1) R.2 y * f (R.1 + y.1, y.2) :=
    fun R hR => by
      obtain ⟨-, h2, -⟩ := hF1 R hR
      have hvR := hv0 _ h2
      calc f (R.1, R.2) = z ^ (R.1 : ℤ) * v R.2 * h (R.1, R.2) := if_pos h2
        _ < z ^ (R.1 : ℤ) * v R.2 * ∑ y ∈ O.interiorRefs R.2 with y.2 ∈ C,
              O.refMean (O.levelProb Q R.1) R.2 y * (z ^ y.1 * v y.2 / v R.2) *
                h (R.1 + y.1, y.2) :=
            mul_lt_mul_of_pos_left (hlt R hR) (mul_pos (zpow_pos hz _) hvR)
        _ = ∑ y ∈ O.interiorRefs R.2 with y.2 ∈ C,
              O.refMean (O.levelProb Q R.1) R.2 y * f (R.1 + y.1, y.2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y hy => ?_
            simp only [f]
            rw [if_pos (Finset.mem_filter.1 hy).2, zpow_add₀ hz.ne']
            have := hvR.ne'
            field_simp
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun y _ _ => mul_nonneg (refMean_nonneg (levelProb_nonneg (Q := Q) _) _ y) (hf0 _)
  obtain ⟨R, -, hR⟩ := NonnegKernel.exists_one_lt_convergenceNorm_of_lt_smul
    (K := (oneCounter O).meanMatrix Q.rows) (F := F)
    (v := fun R : ℕ × Φ => ENNReal.ofReal (f (R.1, R.2))) hF
    (fun R hR => (ENNReal.ofReal_pos.2 (hfF R hR)).ne') (fun _ _ => ENNReal.ofReal_ne_top)
    (fun R hR => by
      have : f (R.1, R.2) = 0 := by
        simp only [f, hF0 R hR, mul_zero, ite_self]
      rw [this, ENNReal.ofReal_zero])
    fun R hR => by
      have h2 := meanMatrix_smul_ofReal (Q := Q) hf0 (hF1 R hR).1 R.2
      rw [sum_mul_sum_support_eq_refMean (O.levelProb Q R.1) R.2 fun y => f (R.1 + y.1, y.2)] at h2
      refine lt_of_lt_of_eq ?_ h2.symm
      exact (ENNReal.ofReal_lt_ofReal_iff ((hfF R hR).trans (hflt R hR))).2 (hflt R hR)
  exact ⟨R, hR⟩

/-- **The corrected exponential is eventually a supersolution.** At an index `φ` let the interior
row at the level `n` be `q + d/n + o(1/n)` and the weights `refMean q φ y * g y` sum to one. If `w`
satisfies `Σ_y refMean q φ y * g y * (w(y.2) − w(φ)) = c − Σ_y refMean d φ y * g y` with `c < 0`,
then for all large `n` the mean under the row at `n`, with the factor `g`, of `1 + w(ψ)/(n + j)` is
at most `1 + w(φ)/n`. -/
private theorem eventually_sum_refMean_levelProb_mul_one_add_div_le {φ : Φ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, φ)
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q φ p)) atTop (𝓝 (d φ p)))
    {g : ℤ × Φ → ℝ} (hα1 : ∑ y ∈ O.interiorRefs φ, O.refMean q φ y * g y = 1) {w : Φ → ℝ}
    {c : ℝ} (hw : ∑ y ∈ O.interiorRefs φ, O.refMean q φ y * g y * (w y.2 - w φ) =
      c - ∑ y ∈ O.interiorRefs φ, O.refMean d φ y * g y) (hc : c < 0) :
    ∀ᶠ n : ℕ in atTop, ∑ y ∈ O.interiorRefs φ,
      O.refMean (O.levelProb Q n) φ y * g y * (1 + w y.2 / ((n : ℝ) + y.1)) ≤ 1 + w φ / n := by
  have h1 : ∀ j : ℤ, Tendsto (fun n : ℕ => (n : ℝ) + j) atTop atTop := fun j =>
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : ∀ y : ℤ × Φ, Tendsto (fun n : ℕ => (n : ℝ) * (w y.2 / ((n : ℝ) + y.1))) atTop
      (𝓝 (w y.2)) := fun y => by
    have h3 := ((h1 y.1).const_div_atTop (w y.2 * y.1)).const_sub (w y.2)
    rw [sub_zero] at h3
    refine h3.congr' (((h1 y.1).eventually_gt_atTop 0).mono fun n hn => ?_)
    have := hn.ne'
    field_simp
    ring
  have h4 := tendsto_finsetSum (O.interiorRefs φ) fun y _ =>
    (((tendsto_mul_refMean_sub hlim y).2.mul_const (g y)).mul
      (((h1 y.1).const_div_atTop (w y.2)).const_add 1)).add
        ((h2 y).const_mul (O.refMean q φ y * g y))
  have h5 : ∑ y ∈ O.interiorRefs φ,
      (O.refMean d φ y * g y * (1 + 0) + O.refMean q φ y * g y * w y.2) = c + w φ := by
    simp only [mul_sub, Finset.sum_sub_distrib] at hw
    rw [← Finset.sum_mul, hα1, one_mul] at hw
    simp only [add_zero, mul_one, Finset.sum_add_distrib]
    linarith
  rw [h5] at h4
  have h7 := h4.sub_const (w φ)
  rw [add_sub_cancel_right] at h7
  filter_upwards [h7.eventually_lt_const hc, eventually_gt_atTop 0] with n hn hn0
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  have h8 : ∑ y ∈ O.interiorRefs φ, ((n : ℝ) * (O.refMean (O.levelProb Q n) φ y -
      O.refMean q φ y) * g y * (1 + w y.2 / ((n : ℝ) + y.1)) +
        O.refMean q φ y * g y * ((n : ℝ) * (w y.2 / ((n : ℝ) + y.1)))) - w φ =
      n * (∑ y ∈ O.interiorRefs φ, O.refMean (O.levelProb Q n) φ y * g y *
        (1 + w y.2 / ((n : ℝ) + y.1)) - (1 + w φ / n)) := by
    have h9 : (n : ℝ) * (1 + w φ / n) =
        n * ∑ y ∈ O.interiorRefs φ, O.refMean q φ y * g y + w φ := by
      rw [hα1]
      field_simp
    rw [mul_sub, h9, Finset.mul_sum, Finset.mul_sum, ← sub_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [h8] at hn
  linarith [neg_of_mul_neg_right hn hn1.le]

/-- **A local rate above one from a positive first-order term, several rules per level.** The
interior row at the level `i + n_∂` is `q + d/i + o(1/i)`; `C` is the class of an index with an
up-cycle at the productions with `q(p) > 0`; at some `𝔷 > 0` the matrix `B` of `q` over `C` has
`B v = v`, `π B = π`, `v, π > 0`, and `π B' v = 0`. If `π D v > 0`, `D` the matrix of `d`, then
`ρ_loc > 1` at some rule. -/
theorem exists_one_lt_localRate_of_expMatrix [Finite Φ] [DecidableEq Φ]
    (hlim : ∀ φ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, φ)
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q φ p)) atTop (𝓝 (d φ p)))
    {φ₀ : Φ} (hup : HasUpCycle (O.supportMult q) φ₀) {C : Finset Φ}
    (hC : (C : Set Φ) = indexClass (O.supportMult q) φ₀) {z : ℝ} (hz : 0 < z) {v π : Φ → ℝ}
    (hv0 : ∀ φ ∈ C, 0 < v φ) (hπ0 : ∀ φ ∈ C, 0 < π φ)
    (hv : ∀ φ ∈ C, ∑ ψ ∈ C, O.expMatrix q z φ ψ * v ψ = v φ)
    (hπ : ∀ ψ ∈ C, ∑ φ ∈ C, π φ * O.expMatrix q z φ ψ = π ψ)
    (hcrit : ∑ φ ∈ C, π φ * ∑ ψ ∈ C, O.shiftExpMatrix q z φ ψ * v ψ = 0)
    (hd : 0 < ∑ φ ∈ C, π φ * ∑ ψ ∈ C, O.expMatrix d z φ ψ * v ψ) :
    ∃ R, 1 < (oneCounter O).localRate Q.rows R := by
  have hq0 : ∀ φ p, 0 ≤ q φ p := fun φ p =>
    ge_of_tendsto' (tendsto_mul_levelProb_sub (hlim φ p)).1 fun n => levelProb_nonneg _ _ _
  have hmemC : ∀ φ, φ ∈ C ↔ φ ∈ indexClass (O.supportMult q) φ₀ := fun φ => by
    rw [← hC, Finset.mem_coe]
  -- the stochastic form
  let J : Φ → Finset (ℤ × Φ) := fun φ => (O.interiorRefs φ).filter fun y => y.2 ∈ C
  let g : Φ → ℤ × Φ → ℝ := fun φ y => if φ ∈ C ∧ y.2 ∈ C then z ^ y.1 * v y.2 / v φ else 0
  have hg0 : ∀ φ y, 0 ≤ g φ y := fun φ y => by
    simp only [g]
    split_ifs with h
    · exact div_nonneg (mul_nonneg (zpow_pos hz _).le (hv0 _ h.2).le) (hv0 _ h.1).le
    · exact le_rfl
  have hgeq : ∀ φ ∈ C, ∀ y ∈ J φ, g φ y = z ^ y.1 * v y.2 / v φ := fun φ hφ y hy =>
    if_pos ⟨hφ, (Finset.mem_filter.1 hy).2⟩
  let a : ℕ → Φ → ℤ × Φ → ℝ := fun n φ y => O.refMean (O.levelProb Q n) φ y * g φ y
  let α : Φ → ℤ × Φ → ℝ := fun φ y => O.refMean q φ y * g φ y
  let δ : Φ → ℤ × Φ → ℝ := fun φ y => O.refMean d φ y * g φ y
  have hsumC : ∀ (r : ∀ φ, O.InteriorProduction φ → ℝ) (F : ℤ × Φ → ℝ), ∀ φ ∈ C,
      ∑ y ∈ J φ, O.refMean r φ y * g φ y * F y =
        (∑ y ∈ J φ, O.refMean r φ y * (z ^ y.1 * F y) * v y.2) / v φ := fun r F φ hφ => by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hgeq φ hφ y hy]
    ring
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ, φ ∈ C := ⟨φ₀, (hmemC _).2 (mem_indexClass_self _)⟩
  have hα1 : ∀ φ ∈ C, ∑ y ∈ J φ, α φ y = 1 := fun φ hφ => by
    have h2 := hsumC q (fun _ => 1) φ hφ
    simp only [mul_one] at h2
    have h3 := hv φ hφ
    simp only [expMatrix] at h3
    rw [sum_fiberwise_mul] at h3
    change ∑ y ∈ J φ, O.refMean q φ y * g φ y = 1
    rw [h2, h3, div_self (hv0 φ hφ).ne']
  -- irreducibility along the class
  have hirr : ∀ φ ∈ C, ∀ ψ ∈ C, Relation.ReflTransGen
      (fun φ ψ => φ ∈ C ∧ ∃ y ∈ J φ, y.2 = ψ ∧ α φ y ≠ 0) φ ψ := fun φ hφ ψ hψ => by
    obtain ⟨j, hj⟩ := ((hmemC φ).1 hφ).2.trans ((hmemC ψ).1 hψ).1
    have h2 := reflTransGen_indexClass hq0 (φ₀ := φ₀) hj ((hmemC φ).1 hφ) ((hmemC ψ).1 hψ)
    exact h2.lift Prod.snd fun x y hxy => ⟨(hmemC _).2 hxy.1, (y.1 - x.1, y.2),
      Finset.mem_filter.2 ⟨hxy.2.2.1, (hmemC _).2 hxy.2.1⟩, rfl, by
        simp only [α, g]
        rw [if_pos ⟨(hmemC _).2 hxy.1, (hmemC _).2 hxy.2.1⟩]
        exact (mul_pos hxy.2.2.2 (div_pos (mul_pos (zpow_pos hz _)
          (hv0 _ ((hmemC _).2 hxy.2.1))) (hv0 _ ((hmemC _).2 hxy.1)))).ne'⟩
  have hπα : ∀ ψ ∈ C, ∑ φ ∈ C, π φ * v φ * ∑ y ∈ J φ with y.2 = ψ, α φ y = π ψ * v ψ :=
    fun ψ hψ => by
      have hJψ : ∀ φ, ((J φ).filter fun y => y.2 = ψ) =
          (O.interiorRefs φ).filter fun y => y.2 = ψ := fun φ => by
        simp only [J, Finset.filter_filter]
        exact Finset.filter_congr fun y _ => and_iff_right_of_imp fun h => h.symm ▸ hψ
      simp only [hJψ]
      exact sum_mul_refMean_tilted_eq (fun φ hφ => (hv0 φ hφ).ne') (hπ ψ hψ) fun φ hφ y _ hy =>
        if_pos ⟨hφ, hy.symm ▸ hψ⟩
  have hcritα : ∑ φ ∈ C, π φ * v φ * ∑ y ∈ J φ, α φ y * y.1 = 0 := by
    rw [← hcrit]
    refine Finset.sum_congr rfl fun φ hφ => ?_
    have := (hv0 φ hφ).ne'
    simp only [shiftExpMatrix]
    rw [sum_fiberwise_mul]
    change π φ * v φ * ∑ y ∈ J φ, O.refMean q φ y * g φ y * y.1 = _
    rw [hsumC q (fun y => y.1) φ hφ, mul_assoc, mul_div_cancel₀ _ this]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    ring
  -- the up-cycle
  have hX : ∀ s : Φ → ℝ, ∃ φ ∈ C, ∃ y ∈ J φ, α φ y ≠ 0 ∧ (y.1 : ℝ) + s y.2 - s φ ≠ 0 :=
    fun s => by
      obtain ⟨φ, hφ, y, hy, hy2, hpos, hne⟩ :=
        exists_refMean_pos_add_sub_ne_zero_of_hasUpCycle hq0 hup s
      have hφC := (hmemC _).2 hφ
      have hyC := (hmemC _).2 hy2
      have hyJ : y ∈ J φ := Finset.mem_filter.2 ⟨hy, hyC⟩
      refine ⟨φ, hφC, y, hyJ, ?_, hne⟩
      simp only [α]
      rw [hgeq φ hφC y hyJ]
      exact (mul_pos hpos (div_pos (mul_pos (zpow_pos hz _) (hv0 _ hyC)) (hv0 _ hφC))).ne'
  have hdα : 0 < ∑ φ ∈ C, π φ * v φ * ∑ y ∈ J φ, δ φ y := by
    refine hd.trans_eq (Finset.sum_congr rfl fun φ hφ => ?_)
    have := (hv0 φ hφ).ne'
    have h2 := hsumC d (fun _ => 1) φ hφ
    simp only [mul_one] at h2
    simp only [expMatrix]
    rw [sum_fiberwise_mul]
    change _ = π φ * v φ * ∑ y ∈ J φ, O.refMean d φ y * g φ y
    rw [h2, mul_assoc, mul_div_cancel₀ _ this]
  obtain ⟨F, h, hF, hh0, hF1, hF0, hlt⟩ := Subharmonic.exists_finset_lt_sum_strip_of_invariant
    (C := C) ⟨φ₁, hφ₁⟩ (J := J) (a := a) (α := α) (d := δ) (π := fun φ => π φ * v φ)
    (fun φ _ y hy => (Finset.mem_filter.1 hy).2)
    (fun n φ y => mul_nonneg (refMean_nonneg (levelProb_nonneg (Q := Q) n) φ y) (hg0 φ y))
    (fun φ y => mul_nonneg (refMean_nonneg hq0 φ y) (hg0 φ y))
    (fun φ _ y _ => ((tendsto_mul_refMean_sub (hlim φ) y).2.mul_const (g φ y)).congr fun n => by
      simp only [a, α]
      ring)
    hα1 hirr (fun φ hφ => mul_pos (hπ0 φ hφ) (hv0 φ hφ)) hπα hcritα hX hdα O.nBd
  exact exists_one_lt_localRate_of_lt_sum_tilted hz hv0 hF hh0
    hF1 hF0 fun R hR =>
      (hlt R hR).trans_eq (Finset.sum_congr rfl fun y hy => by
        simp only [a]
        rw [hgeq _ (hF1 R hR).2.1 y hy])

/-- **A positive first-order term, several rules per level: the law does not finish**: on a
productive pattern let a strictly positive law have the interior row `q + d/i + o(1/i)` at the level
`i + n_∂`, and let `C` be the class of an index with an up-cycle at the productions with `q(p) > 0`.
At some `𝔷 > 0` let the matrix `B` of `q` over `C` have `B v = v`, `π B = π`, `v, π > 0`, and
`π B' v = 0`, `B'` its derivative in `log 𝔷`. If `π D v > 0`, `D` the matrix of `d`, the law does
not finish. -/
theorem not_isFinishing_of_expMatrix [Finite Φ] [DecidableEq Φ]
    (hG : (oneCounter O).Productive)
    (hpos : IsPositiveLaw Q)
    (hlim : ∀ φ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, φ)
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q φ p)) atTop (𝓝 (d φ p)))
    {φ₀ : Φ} (hup : HasUpCycle (O.supportMult q) φ₀) {C : Finset Φ}
    (hC : (C : Set Φ) = indexClass (O.supportMult q) φ₀) {z : ℝ} (hz : 0 < z) {v π : Φ → ℝ}
    (hv0 : ∀ φ ∈ C, 0 < v φ) (hπ0 : ∀ φ ∈ C, 0 < π φ)
    (hv : ∀ φ ∈ C, ∑ ψ ∈ C, O.expMatrix q z φ ψ * v ψ = v φ)
    (hπ : ∀ ψ ∈ C, ∑ φ ∈ C, π φ * O.expMatrix q z φ ψ = π ψ)
    (hcrit : ∑ φ ∈ C, π φ * ∑ ψ ∈ C, O.shiftExpMatrix q z φ ψ * v ψ = 0)
    (hd : 0 < ∑ φ ∈ C, π φ * ∑ ψ ∈ C, O.expMatrix d z φ ψ * v ψ) :
    ¬ (oneCounter O).IsFinishing Q.rows := fun hfin => by
  obtain ⟨R, hR⟩ := exists_one_lt_localRate_of_expMatrix hlim hup hC hz hv0 hπ0 hv hπ hcrit hd
  exact absurd hR (not_lt.2
    (localRate_le_one_of_extinctionVector_eq_one hG hpos (congrFun hfin R)))

/-- **The finishing criterion at a critical limiting row, several rules per level**: productive
pattern, strictly positive law with interior rows `q + d/i + o(1/i)`; the indices form one class
with an up-cycle at the productions with `q(p) > 0`; at some `𝔷 > 1` the matrix `B` of `q` has
`B v = v`, `π B = π`, `v, π > 0`, and `π B' v = 0`. If `π D v ≠ 0`, `D` the matrix of `d`, the law
finishes iff `ρ_loc ≤ 1` at every rule. -/
theorem isFinishing_iff_localRate_of_expMatrix [Fintype Φ] [DecidableEq Φ]
    (hG : (oneCounter O).Productive)
    (hpos : IsPositiveLaw Q)
    (hlim : ∀ φ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, φ)
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q φ p)) atTop (𝓝 (d φ p)))
    {φ₀ : Φ} (hup : HasUpCycle (O.supportMult q) φ₀)
    (hone : indexClass (O.supportMult q) φ₀ = Set.univ) {z : ℝ} (hz : 1 < z) {v π : Φ → ℝ}
    (hv0 : ∀ φ, 0 < v φ) (hπ0 : ∀ φ, 0 < π φ)
    (hv : ∀ φ, ∑ ψ, O.expMatrix q z φ ψ * v ψ = v φ)
    (hπ : ∀ ψ, ∑ φ, π φ * O.expMatrix q z φ ψ = π ψ)
    (hcrit : ∑ φ, π φ * ∑ ψ, O.shiftExpMatrix q z φ ψ * v ψ = 0)
    (hd : ∑ φ, π φ * ∑ ψ, O.expMatrix d z φ ψ * v ψ ≠ 0) :
    (oneCounter O).IsFinishing Q.rows ↔ ∀ R, (oneCounter O).localRate Q.rows R ≤ 1 := by
  have hq0 : ∀ φ p, 0 ≤ q φ p := fun φ p =>
    ge_of_tendsto' (tendsto_mul_levelProb_sub (hlim φ p)).1 fun n => levelProb_nonneg _ _ _
  have hz0 : 0 < z := one_pos.trans hz
  rcases lt_or_gt_of_ne hd with hneg | hgt
  swap
  · obtain ⟨R, hR⟩ := exists_one_lt_localRate_of_expMatrix hlim hup (C := Finset.univ)
      (by rw [hone, Finset.coe_univ]) hz0 (fun φ _ => hv0 φ) (fun φ _ => hπ0 φ)
      (fun φ _ => hv φ) (fun ψ _ => hπ ψ) hcrit hgt
    exact ⟨fun hfin => absurd hR (not_lt.2
      (localRate_le_one_of_extinctionVector_eq_one hG hpos (congrFun hfin R))),
      fun hloc => absurd hR (not_lt.2 (hloc R))⟩
  -- the stochastic form
  let g : Φ → ℤ × Φ → ℝ := fun φ y => z ^ y.1 * v y.2 / v φ
  have hg0 : ∀ φ y, 0 < g φ y := fun φ y =>
    div_pos (mul_pos (zpow_pos hz0 _) (hv0 _)) (hv0 _)
  let α : Φ → ℤ × Φ → ℝ := fun φ y => O.refMean q φ y * g φ y
  have hsum : ∀ (r : ∀ φ, O.InteriorProduction φ → ℝ) φ,
      ∑ y ∈ O.interiorRefs φ, O.refMean r φ y * g φ y =
        (∑ ψ, O.expMatrix r z φ ψ * v ψ) / v φ := fun r φ => by
    simp only [expMatrix]
    rw [sum_fiberwise_mul, Finset.sum_div]
    simp only [Finset.mem_univ, Finset.filter_true]
    exact Finset.sum_congr rfl fun y _ => by simp only [g]; ring
  have hα1 : ∀ φ, ∑ y ∈ O.interiorRefs φ, α φ y = 1 := fun φ => by
    simp only [α]
    rw [hsum, hv, div_self (hv0 φ).ne']
  set Δ := ∑ φ, π φ * ∑ ψ, O.expMatrix d z φ ψ * v ψ with hΔ
  set P := ∑ φ, π φ * v φ with hP
  have hP0 : 0 < P := Finset.sum_pos (fun φ _ => mul_pos (hπ0 φ) (hv0 φ)) ⟨φ₀, Finset.mem_univ _⟩
  -- the correction of order one over the level
  obtain ⟨w, hw⟩ := Subharmonic.exists_forall_sum_mul_sub_eq (C := Finset.univ)
    (J := O.interiorRefs) (α := α) (π := fun φ => π φ * v φ)
    (f := fun φ => Δ / P - ∑ y ∈ O.interiorRefs φ, O.refMean d φ y * g φ y)
    (fun _ _ _ _ => Finset.mem_univ _)
    (fun φ y => mul_nonneg (refMean_nonneg hq0 φ y) (hg0 φ y).le) (fun φ _ => hα1 φ)
    (fun φ _ ψ _ => by
      have hall : ∀ φ, φ ∈ indexClass (O.supportMult q) φ₀ := fun φ => hone ▸ Set.mem_univ φ
      obtain ⟨j, hj⟩ := (hall φ).2.trans (hall ψ).1
      have h2 := reflTransGen_indexClass hq0 (φ₀ := φ₀) hj (hall φ) (hall ψ)
      exact h2.lift Prod.snd fun x y hxy => ⟨Finset.mem_univ _, (y.1 - x.1, y.2), hxy.2.2.1, rfl,
        (mul_pos hxy.2.2.2 (hg0 _ _)).ne'⟩)
    (fun φ _ => mul_pos (hπ0 φ) (hv0 φ))
    (fun ψ _ => sum_mul_refMean_tilted_eq (fun φ _ => (hv0 φ).ne') (hπ ψ) fun _ _ _ _ _ => rfl)
    (by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, ← hP, mul_div_cancel₀ _ hP0.ne', hΔ, sub_eq_zero]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [hsum, mul_assoc, mul_div_cancel₀ _ (hv0 φ).ne'])
  -- the mean step of the corrected exponential
  have hstep : ∀ φ, ∀ᶠ n : ℕ in atTop, ∑ y ∈ O.interiorRefs φ,
      O.refMean (O.levelProb Q n) φ y * g φ y * (1 + w y.2 / ((n : ℝ) + y.1)) ≤ 1 + w φ / n :=
    fun φ => eventually_sum_refMean_levelProb_mul_one_add_div_le (hlim φ) (hα1 φ)
      (hw φ (Finset.mem_univ _)) (div_neg_of_neg_of_pos hneg hP0)
  -- a level from which the corrected exponential is positive
  have hhalf : ∀ φ, ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ 1 + w φ / n := fun φ => by
    have h1 : Tendsto (fun n : ℕ => 1 + w φ / n) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (w φ)).const_add 1
    exact h1.eventually_const_le (by norm_num)
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : ℕ, ∀ φ, ∀ y ∈ O.interiorRefs φ, |y.1| ≤ J₀ := by
    obtain ⟨J₀, hJ₀⟩ := exists_abs_displacement_le O.interiorMult
    refine ⟨J₀, fun φ y hy => ?_⟩
    obtain ⟨p, hp⟩ := mem_interiorRefs.1 hy
    exact hJ₀ φ p y hp
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_all.2 fun φ => (hstep φ).and (hhalf φ))
  set N := max (N₀ + J₀ + 1) O.nBd with hN
  obtain ⟨φ₁, hφ₁⟩ := @Finite.exists_min Φ ℝ _ ⟨φ₀⟩ _ v
  refine isFinishing_iff_localRate_of_sum_refMean_le hG hpos
    (W := fun a => z ^ a.1 * v a.2 * |1 + w a.2 / a.1|)
    (fun a => mul_nonneg (mul_pos (zpow_pos hz0 _) (hv0 _)).le (abs_nonneg _)) (N := N)
    (le_max_right _ _) (fun n φ hn => ?_) (fun x => ?_) fun n φ hn => ?_
  · have h1 := (hN₀ n (by omega) φ).2
    simp only [Int.cast_natCast]
    exact mul_pos (mul_pos (zpow_pos hz0 _) (hv0 _)) (abs_pos.2 (by linarith))
  · obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 * |x| / v φ₁) hz
    refine ⟨max M N₀, fun n φ hn => ?_⟩
    have h1 := (hN₀ n ((le_max_right _ _).trans hn) φ).2
    simp only [Int.cast_natCast, zpow_natCast]
    rw [abs_of_nonneg (by linarith)]
    have h2 : z ^ M ≤ z ^ n := pow_le_pow_right₀ hz.le ((le_max_left _ _).trans hn)
    rw [div_lt_iff₀ (hv0 φ₁)] at hM
    have h3 : z ^ M * v φ₁ ≤ z ^ n * v φ :=
      mul_le_mul h2 (hφ₁ φ) (hv0 _).le (pow_pos hz0 _).le
    have h4 : 0 < z ^ n * v φ := mul_pos (pow_pos hz0 _) (hv0 φ)
    have h5 := mul_le_mul_of_nonneg_left h1 h4.le
    linarith [le_abs_self x]
  · obtain ⟨h1, h2⟩ := hN₀ n (by omega) φ
    simp only [Int.cast_natCast]
    rw [abs_of_nonneg (show 0 ≤ 1 + w φ / (n : ℝ) by linarith)]
    calc _ = z ^ (n : ℤ) * v φ * ∑ y ∈ O.interiorRefs φ,
          O.refMean (O.levelProb Q n) φ y * g φ y * (1 + w y.2 / ((n : ℝ) + y.1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy => ?_
          have h3 := (abs_le.1 (hJ₀ φ y hy)).1
          obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (n : ℤ) + y.1 by omega)
          have h4 := (hN₀ k (by omega) y.2).2
          have h5 : (((n : ℤ) + y.1 : ℤ) : ℝ) = k := by rw [hk]; simp
          have h6 : (n : ℝ) + y.1 = k := by rw [← h5]; push_cast; ring
          rw [h5, h6, abs_of_nonneg (by linarith), zpow_add₀ hz0.ne']
          have := (hv0 φ).ne'
          simp only [g]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_pos (zpow_pos hz0 _) (hv0 _)).le

end Limit

end OneCounterPattern

end PricedGrammars

end
