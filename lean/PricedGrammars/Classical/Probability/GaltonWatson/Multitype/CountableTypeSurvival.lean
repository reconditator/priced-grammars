/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealUnionBound

/-!
# Survival above the bounded Collatz–Wielandt number one, at any set of types

A multitype branching mechanism on an arbitrary type set `V` (no finiteness, no countability): at
every type `R` a row `w R` of masses in `[0, ∞]` on a mark space `P R`, and at every mark `p` a
finitely supported count vector `c R p : V →₀ ℕ` of children. Its generating map
`f(s)(R) = Σ_p w R p · Π_S s S ^ c R p S` and its mean kernel `M(R, S) = Σ_p w R p · c R p S` are
defined here; the tree total is the least fixed point `OrderHom.lfp f` in `[0, ∞]^V`. This module
proves Maillard–Tough's survival theorem in analytic form: for rows of mass exactly one, survival
from `R` forces the bounded Collatz–Wielandt number `ρ_1c(R)` of `M` up to one, and, for rows of
mass at most one with the degrees of the count vectors bounded, `ρ_1c(R) > 1` forces survival from
`R`; a bounded second moment of the degrees replaces bounded degrees when the growth vector is
bounded below.

## Main definitions

* `MultitypeGaltonWatson.markGenFun` — the generating map of marked offspring rows.
* `MultitypeGaltonWatson.markMeanKernel` — their mean kernel.

## Main results

* `Finsupp.prod_pow_one_sub_add_le` — `Π_i (1 − x i) ^ b i + a ≤ 1 + a²`, `a = Σ_i b i · x i`,
  for `x ≤ 1`.
* `MultitypeGaltonWatson.markGenFun_one_sub_add_le` — rows of mass at most one, `y ≤ 1`:
  `f(1 − y) + M y ≤ 1 + Σ_p w · ⟨c, y⟩²` at every type.
* `MultitypeGaltonWatson.one_le_boundedCollatzWielandt_of_lfp_lt_one` — probability rows (mass
  exactly one): survival from `R` forces `ρ_1c(R) ≥ 1` (Maillard–Tough, Thm 2.4(1)).
* `MultitypeGaltonWatson.exists_markGenFun_one_sub_smul_le` — rows of mass at most one, degrees at
  most `bd`, `u` bounded with `ρ u ≤ M u`, `ρ > 1`: `f(1 − δu) ≤ 1 − δu` for some `δ > 0`.
* `MultitypeGaltonWatson.exists_markGenFun_one_sub_smul_le_of_secondMoment` — the same with a
  bounded second moment of the degrees in place of bounded degrees, and `u` bounded below by a
  positive constant.
* `MultitypeGaltonWatson.lfp_markGenFun_lt_one`,
  `MultitypeGaltonWatson.lfp_markGenFun_lt_one_of_one_lt_boundedCollatzWielandt` — bounded degrees,
  rows of mass at most one: survival where `u > 0`, and where `ρ_1c > 1` (Thm 2.4(3)).
* `MultitypeGaltonWatson.lfp_markGenFun_lt_one_iff_one_lt_boundedCollatzWielandt` — bounded
  degrees, probability rows, `ρ_1c(R) ≠ 1`: survival from `R` iff `ρ_1c(R) > 1`.
* `MultitypeGaltonWatson.lfp_markGenFun_lt_one_of_secondMoment`,
  `MultitypeGaltonWatson.lfp_markGenFun_lt_one_of_boundedPerronVector` — for rows of mass at most
  one, survival at every type under a bounded second moment with `u` bounded below, and under a
  bounded Perron vector with eigenvalue above one and bounded degrees or a bounded second moment.

## Modeling decisions

* **Marks instead of count-vector laws.** A row is a family of masses on an arbitrary mark space,
  each mark carrying its count vector; the usual offspring law on count vectors is the instance
  `P R := V →₀ ℕ`, `c R := id`. Sums are `tsum`s in `[0, ∞]`; nothing is assumed of the mark
  spaces or of `V`.
* **Rows of mass at most one.** The supersolution and survival results ask only `Σ_p w R p ≤ 1`
  (defective rows included); the lower bound `ρ_1c ≥ 1` and the iff ask mass exactly one.
* **Survival is analytic.** "Survival from `R`" is `OrderHom.lfp f R < 1`, the least fixed point of
  the generating map in `[0, ∞]^V`; no probability space is built.
* **`ρ_1c` is `NonnegKernel.boundedCollatzWielandt`**, the supremum of the `ρ` with `ρ u ≤ M u` for
  a bounded `u ≥ 0` positive at `R`; the bounded degrees are `(c R p).degree ≤ bd`.

## Scope

* At `ρ_1c(R) = 1` nothing is claimed about survival from `R`.
* The second-moment form needs `u` bounded below by a positive constant; a second-moment form for
  a `u` positive at one type only is not proved.
* No converse of the second-moment or Perron-vector forms is given, and no rate of the bound
  `lfp ≤ 1 − δu` beyond the existence of `δ`.

## References

* P. Maillard, O. Tough, arXiv:2505.12127 (2025), Thm 2.4 (1), (3).

## Tags

multitype branching process, countably many types, survival, generating function, generalised
principal eigenvalue, Collatz–Wielandt
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace Finsupp

variable {ι : Type*}

/-- **The second-order bound for a product of complements**: for `x ≤ 1` and a finitely supported
`b : ι →₀ ℕ`, with `a = Σ' i, b i · x i`, `Π_i (1 − x i) ^ b i + a ≤ 1 + a ²`. -/
theorem prod_pow_one_sub_add_le (b : ι →₀ ℕ) {x : ι → ℝ≥0∞} (hx : x ≤ 1) :
    (b.prod fun i k => (1 - x i) ^ k) + ∑' i, (b i : ℝ≥0∞) * x i ≤
      1 + (∑' i, (b i : ℝ≥0∞) * x i) ^ 2 := by
  have hxt : ∀ i, x i ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.one_ne_top (hx i)
  rw [tsum_eq_sum (s := b.support) fun i hi => by
    rw [Finsupp.notMem_support_iff.mp hi, Nat.cast_zero, zero_mul]]
  set A : ℝ := ∑ i ∈ b.support, (b i : ℝ) * (x i).toReal with hA
  have hA0 : 0 ≤ A :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hsum : ∑ i ∈ b.support, (b i : ℝ≥0∞) * x i = ENNReal.ofReal A := by
    rw [hA, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (hxt i)]
  have hprod : (b.prod fun i k => (1 - x i) ^ k) ≤ ENNReal.ofReal (Real.exp (-A)) := by
    have hfac : ∀ i, (1 - x i) ^ b i ≤ ENNReal.ofReal (Real.exp (-((b i : ℝ) * (x i).toReal))) := by
      intro i
      rw [show -((b i : ℝ) * (x i).toReal) = (b i : ℕ) * (-(x i).toReal) by ring, Real.exp_nat_mul,
        ENNReal.ofReal_pow (Real.exp_pos _).le]
      gcongr
      have hxi : x i ≤ 1 := hx i
      rw [← ENNReal.ofReal_toReal (a := 1 - x i) (by finiteness), ENNReal.toReal_sub_of_le hxi
        ENNReal.one_ne_top, ENNReal.toReal_one]
      exact ENNReal.ofReal_le_ofReal (by simpa [sub_eq_add_neg] using Real.one_sub_le_exp_neg _)
    calc (b.prod fun i k => (1 - x i) ^ k)
        ≤ ∏ i ∈ b.support, ENNReal.ofReal (Real.exp (-((b i : ℝ) * (x i).toReal))) :=
          Finset.prod_le_prod' fun i _ => hfac i
      _ = ENNReal.ofReal (Real.exp (-A)) := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum, hA,
            Finset.sum_neg_distrib]
  have hreal : Real.exp (-A) + A ≤ 1 + A ^ 2 := by
    rcases le_total A 1 with h1 | h1
    · have h := Real.abs_exp_sub_one_sub_id_le (x := -A)
        (by rw [abs_neg, abs_of_nonneg hA0]; exact h1)
      have h' := (abs_le.mp h).2
      nlinarith
    · have : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
  rw [hsum]
  calc (b.prod fun i k => (1 - x i) ^ k) + ENNReal.ofReal A
      ≤ ENNReal.ofReal (Real.exp (-A)) + ENNReal.ofReal A := by gcongr
    _ = ENNReal.ofReal (Real.exp (-A) + A) := (ENNReal.ofReal_add (Real.exp_pos _).le hA0).symm
    _ ≤ ENNReal.ofReal (1 + A ^ 2) := ENNReal.ofReal_le_ofReal hreal
    _ = 1 + ENNReal.ofReal A ^ 2 := by
      rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one, ENNReal.ofReal_pow hA0]

/-- The sum of the entries of a finitely supported count vector, in `[0, ∞]`, is its degree. -/
theorem tsum_natCast_eq_degree (b : ι →₀ ℕ) : ∑' i, (b i : ℝ≥0∞) = b.degree := by
  rw [tsum_eq_sum (s := b.support) fun i hi => by rw [Finsupp.notMem_support_iff.mp hi,
    Nat.cast_zero], Finsupp.degree_apply, Nat.cast_sum]

end Finsupp

namespace MultitypeGaltonWatson

variable {V : Type*} {P : V → Type*}

/-- **The generating map of marked offspring rows**: at every type `R` a row `w R` of masses on
the marks `P R`, and at every mark `p` the count vector `c R p : V →₀ ℕ` of its children; the map
`s ↦ (R ↦ Σ_p w R p · Π_S s S ^ c R p S)` of `[0, ∞]^V`. For probability rows it is the offspring
generating function of the multitype branching process whose type-`R` individual draws a mark
from `w R` and has the children it counts. -/
def markGenFun (w : ∀ R, P R → ℝ≥0∞) (c : ∀ R, P R → V →₀ ℕ) :
    (V → ℝ≥0∞) →o (V → ℝ≥0∞) where
  toFun s R := ∑' p, w R p * (c R p).prod fun S k => s S ^ k
  monotone' := fun _ _ hst R =>
    ENNReal.tsum_le_tsum fun p => by
      simp only [Finsupp.prod]
      gcongr
      exact hst _

/-- **The mean kernel of marked offspring rows**: `M(R, S) = Σ_p w R p · c R p S`, the mean number
of children of type `S` of an individual of type `R` for probability rows. -/
def markMeanKernel (w : ∀ R, P R → ℝ≥0∞) (c : ∀ R, P R → V →₀ ℕ) : NonnegKernel V :=
  fun R S => ∑' p, w R p * c R p S

variable (w : ∀ R, P R → ℝ≥0∞) (c : ∀ R, P R → V →₀ ℕ)

theorem markGenFun_apply (s : V → ℝ≥0∞) (R : V) :
    markGenFun w c s R = ∑' p, w R p * (c R p).prod fun S k => s S ^ k := rfl

/-- The action of the mean kernel: `(M y)(R) = Σ_p w R p · Σ_S c R p S · y S`. -/
theorem markMeanKernel_smul_apply (y : V → ℝ≥0∞) (R : V) :
    (markMeanKernel w c • y) R = ∑' p, w R p * ∑' S, (c R p S : ℝ≥0∞) * y S := by
  rw [NonnegKernel.smul_apply]
  simp_rw [markMeanKernel, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]

variable {w c}

/-- **The second-order bound for the generating map**: for rows of mass at most one and `y ≤ 1`,
`f(1 − y)(R) + (M y)(R) ≤ 1 + Σ_p w R p · (Σ_S c R p S · y S) ²`. -/
theorem markGenFun_one_sub_add_le {R : V} (hw : ∑' p, w R p ≤ 1) {y : V → ℝ≥0∞} (hy : y ≤ 1) :
    markGenFun w c (1 - y) R + (markMeanKernel w c • y) R ≤
      1 + ∑' p, w R p * (∑' S, (c R p S : ℝ≥0∞) * y S) ^ 2 := by
  rw [markGenFun_apply, markMeanKernel_smul_apply, ← ENNReal.tsum_add]
  calc ∑' p, (w R p * ((c R p).prod fun S k => (1 - y) S ^ k) +
        w R p * ∑' S, (c R p S : ℝ≥0∞) * y S)
      ≤ ∑' p, w R p * (1 + (∑' S, (c R p S : ℝ≥0∞) * y S) ^ 2) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        rw [← mul_add]
        exact mul_le_mul' le_rfl (Finsupp.prod_pow_one_sub_add_le (c R p) hy)
    _ = ∑' p, w R p + ∑' p, w R p * (∑' S, (c R p S : ℝ≥0∞) * y S) ^ 2 := by
        simp_rw [mul_add, mul_one]
        exact ENNReal.tsum_add
    _ ≤ _ := by gcongr

/-! ### Survival forces the bounded Collatz–Wielandt number up to one -/

/-- **The tangent bound at the least fixed point**: for probability rows, with `q` the least fixed
point of the generating map, `1 − q ≤ M (1 − q)`. -/
theorem one_sub_lfp_le_markMeanKernel_smul (hw : ∀ R, ∑' p, w R p = 1) :
    1 - OrderHom.lfp (markGenFun w c) ≤
      markMeanKernel w c • (1 - OrderHom.lfp (markGenFun w c)) := by
  intro R
  set q := OrderHom.lfp (markGenFun w c) with hqdef
  have hq1 : q ≤ 1 := by
    refine OrderHom.lfp_le _ fun S => ?_
    rw [markGenFun_apply]
    simp only [Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
    exact (hw S).le
  have hfix : markGenFun w c q = q := OrderHom.map_lfp _
  have key : 1 ≤ q R + (markMeanKernel w c • (1 - q)) R := by
    rw [markMeanKernel_smul_apply, ← congrFun hfix R, markGenFun_apply, ← ENNReal.tsum_add, ← hw R]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rw [← mul_add]
    exact le_of_eq_of_le (mul_one _).symm
      (mul_le_mul' le_rfl (Finsupp.one_le_prod_pow_add_tsum (c R p) hq1))
  rw [Pi.sub_apply, Pi.one_apply]
  exact tsub_le_iff_left.mpr key

/-- **Survival from `R` forces `ρ_1c(R) ≥ 1`** (Maillard–Tough, Thm 2.4(1)): for probability rows,
if the least fixed point of the generating map is below one at `R`, the bounded Collatz–Wielandt
number of the mean kernel at `R` is at least one. -/
theorem one_le_boundedCollatzWielandt_of_lfp_lt_one (hw : ∀ R, ∑' p, w R p = 1) {R : V}
    (hR : OrderHom.lfp (markGenFun w c) R < 1) :
    1 ≤ (markMeanKernel w c).boundedCollatzWielandt R := by
  refine NonnegKernel.le_boundedCollatzWielandt (u := 1 - OrderHom.lfp (markGenFun w c)) ?_ ?_ ?_
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun S => tsub_le_self)
  · exact (tsub_pos_of_lt hR).ne'
  · rw [one_smul]
    exact one_sub_lfp_le_markMeanKernel_smul hw

/-! ### A supersolution below one from a bounded growth vector -/

/-- With every count vector of degree at most `bd` and `y ≤ η` at every type, the inner sum
`Σ_S c R p S · y S` is at most `bd · η`. -/
theorem tsum_mul_le_of_degree_le {bd : ℕ} {R : V} {p : P R} (hc : (c R p).degree ≤ bd)
    {y : V → ℝ≥0∞} {η : ℝ≥0∞} (hy : ∀ S, y S ≤ η) :
    ∑' S, (c R p S : ℝ≥0∞) * y S ≤ bd * η := by
  calc ∑' S, (c R p S : ℝ≥0∞) * y S ≤ ∑' S, (c R p S : ℝ≥0∞) * η :=
        ENNReal.tsum_le_tsum fun S => mul_le_mul' le_rfl (hy S)
    _ = (c R p).degree * η := by rw [ENNReal.tsum_mul_right, Finsupp.tsum_natCast_eq_degree]
    _ ≤ bd * η := mul_le_mul' (by exact_mod_cast hc) le_rfl

/-- **The supersolution `1 − δu`** (Maillard–Tough, Thm 2.4(3), analytic form): rows of mass at
most one, every count vector of degree at most `bd`, and a bounded `u` with `ρ u ≤ M u` for some
`ρ > 1`. Then for some `δ > 0`, `δu ≤ 1` and `f(1 − δu) ≤ 1 − δu`. -/
theorem exists_markGenFun_one_sub_smul_le {bd : ℕ} (hc : ∀ R p, (c R p).degree ≤ bd)
    (hw : ∀ R, ∑' p, w R p ≤ 1) {u : V → ℝ≥0∞} (hu : ⨆ S, u S ≠ ⊤) {ρ : ℝ≥0∞} (hρ : 1 < ρ)
    (hMu : ρ • u ≤ markMeanKernel w c • u) :
    ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ≥0∞) • u ≤ 1 ∧
      markGenFun w c (1 - (δ : ℝ≥0∞) • u) ≤ 1 - (δ : ℝ≥0∞) • u := by
  obtain ⟨r, hr1, hrρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hρ
  have hr1' : 1 < r := by exact_mod_cast hr1
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1').ne'
  obtain ⟨U, hU⟩ : ∃ U : ℝ≥0, ∀ S, u S ≤ U :=
    ⟨(⨆ S, u S).toNNReal, fun S => by rw [ENNReal.coe_toNNReal hu]; exact le_iSup u S⟩
  set ε : ℝ≥0 := 1 - r⁻¹ with hεdef
  have hε1 : ε ≤ 1 := tsub_le_self
  have hεr : ε + r⁻¹ = 1 := tsub_add_cancel_of_le (inv_le_one_of_one_le₀ hr1'.le)
  have hε : 0 < ε := tsub_pos_of_lt (inv_lt_one_of_one_lt₀ hr1')
  set δ : ℝ≥0 := ε / (1 + (bd + 1) * U) with hδdef
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδX : δ * ((bd + 1) * U) ≤ ε := by
    rw [hδdef, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_of_le_one_right' (div_le_one_of_le₀ le_add_self bot_le)
  have hδU : δ * U ≤ ε := le_trans (mul_le_mul' le_rfl (le_mul_of_one_le_left bot_le
    (le_add_self))) hδX
  have hκ : bd * (δ * U) + r⁻¹ ≤ 1 := by
    rw [← hεr]
    gcongr
    calc bd * (δ * U) = δ * (bd * U) := by ring
      _ ≤ δ * ((bd + 1) * U) := by gcongr; exact le_self_add
      _ ≤ ε := hδX
  refine ⟨δ, hδ, fun S => ?_, fun R => ?_⟩
  · calc ((δ : ℝ≥0∞) • u) S = δ * u S := rfl
      _ ≤ δ * U := mul_le_mul' le_rfl (hU S)
      _ ≤ 1 := by exact_mod_cast hδU.trans hε1
  set y : V → ℝ≥0∞ := (δ : ℝ≥0∞) • u with hydef
  have hyU : ∀ S, y S ≤ (δ * U : ℝ≥0) := fun S => by
    rw [ENNReal.coe_mul]; exact mul_le_mul' le_rfl (hU S)
  have hy1 : y ≤ 1 := fun S =>
    (hyU S).trans (by rw [Pi.one_apply]; exact_mod_cast hδU.trans hε1)
  set κ : ℝ≥0∞ := (bd : ℝ≥0∞) * (δ * U : ℝ≥0) with hκdef
  have hap : ∀ p, ∑' S, (c R p S : ℝ≥0∞) * y S ≤ κ := fun p => tsum_mul_le_of_degree_le (hc R p) hyU
  set m := (markMeanKernel w c • y) R with hmdef
  have hmκ : m ≤ κ := by
    rw [hmdef, markMeanKernel_smul_apply]
    calc ∑' p, w R p * ∑' S, (c R p S : ℝ≥0∞) * y S ≤ ∑' p, w R p * κ :=
          ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl (hap p)
      _ = (∑' p, w R p) * κ := ENNReal.tsum_mul_right
      _ ≤ 1 * κ := mul_le_mul' (hw R) le_rfl
      _ = κ := one_mul κ
  have hκtop : κ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
  have hsq : ∑' p, w R p * (∑' S, (c R p S : ℝ≥0∞) * y S) ^ 2 ≤ κ * m := by
    rw [hmdef, markMeanKernel_smul_apply, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rw [sq, mul_comm κ, ← mul_assoc]
    exact mul_le_mul' le_rfl (hap p)
  have hcore := (markGenFun_one_sub_add_le (c := c) (hw R) hy1).trans (add_le_add le_rfl hsq)
  have hlow : (r : ℝ≥0∞) * (δ * u R) ≤ m := by
    rw [hmdef, hydef, smul_comm, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_le_mul' le_rfl ((mul_le_mul' hrρ.le le_rfl).trans (hMu R))
  have hδu : (δ : ℝ≥0∞) * u R ≤ (r : ℝ≥0∞)⁻¹ * m := by
    calc (δ : ℝ≥0∞) * u R = (r : ℝ≥0∞)⁻¹ * ((r : ℝ≥0∞) * (δ * u R)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hr0) ENNReal.coe_ne_top,
            one_mul]
      _ ≤ (r : ℝ≥0∞)⁻¹ * m := mul_le_mul' le_rfl hlow
  have hκr : κ + (r : ℝ≥0∞)⁻¹ ≤ 1 := by
    rw [hκdef, ← ENNReal.coe_inv hr0, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    exact_mod_cast hκ
  have hsum : markGenFun w c (1 - y) R + (δ : ℝ≥0∞) * u R + κ * m ≤ 1 + κ * m := by
    calc markGenFun w c (1 - y) R + (δ : ℝ≥0∞) * u R + κ * m
        ≤ markGenFun w c (1 - y) R + ((r : ℝ≥0∞)⁻¹ * m + κ * m) := by
          rw [add_assoc]; gcongr
      _ = markGenFun w c (1 - y) R + (κ + (r : ℝ≥0∞)⁻¹) * m := by ring
      _ ≤ markGenFun w c (1 - y) R + 1 * m := by gcongr
      _ = markGenFun w c (1 - y) R + m := by rw [one_mul]
      _ ≤ 1 + κ * m := hcore
  have hκm : κ * m ≠ ⊤ := ENNReal.mul_ne_top hκtop (ne_top_of_le_ne_top hκtop hmκ)
  have h1 := (ENNReal.add_le_add_iff_right hκm).mp hsum
  rw [Pi.sub_apply, Pi.one_apply, hydef, Pi.smul_apply, smul_eq_mul]
  exact ENNReal.le_sub_of_add_le_right
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top hu (le_iSup u R))) h1

/-- **The supersolution `1 − δu` under a bounded second moment**: rows of mass at most one with
`Σ_p w R p · |c R p|² ≤ B` at every type, and `u` bounded above and below by positive constants
with `ρ u ≤ M u` for some `ρ > 1`. Then for some `δ > 0`, `δu ≤ 1` and `f(1 − δu) ≤ 1 − δu`. -/
theorem exists_markGenFun_one_sub_smul_le_of_secondMoment (hw : ∀ R, ∑' p, w R p ≤ 1)
    {B : ℝ≥0} (hB : ∀ R, ∑' p, w R p * ((c R p).degree : ℝ≥0∞) ^ 2 ≤ B) {u : V → ℝ≥0∞}
    (hu : ⨆ S, u S ≠ ⊤) (hlow : ∃ a : ℝ≥0, 0 < a ∧ ∀ S, (a : ℝ≥0∞) ≤ u S) {ρ : ℝ≥0∞}
    (hρ : 1 < ρ) (hMu : ρ • u ≤ markMeanKernel w c • u) :
    ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ≥0∞) • u ≤ 1 ∧
      markGenFun w c (1 - (δ : ℝ≥0∞) • u) ≤ 1 - (δ : ℝ≥0∞) • u := by
  obtain ⟨r, hr1, hrρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hρ
  have hr1' : 1 < r := by exact_mod_cast hr1
  obtain ⟨a, ha, hau⟩ := hlow
  obtain ⟨U, hU⟩ : ∃ U : ℝ≥0, ∀ S, u S ≤ U :=
    ⟨(⨆ S, u S).toNNReal, fun S => by rw [ENNReal.coe_toNNReal hu]; exact le_iSup u S⟩
  set t : ℝ≥0 := r - 1 with htdef
  have hrt : r = 1 + t := (add_tsub_cancel_of_le hr1'.le).symm
  have ht : 0 < t := tsub_pos_of_lt hr1'
  set η : ℝ≥0 := min 1 (t * a) with hηdef
  have hη : 0 < η := lt_min zero_lt_one (mul_pos ht ha)
  set δ : ℝ≥0 := η / (1 + (U + U ^ 2 * B)) with hδdef
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hδX : δ * (U + U ^ 2 * B) ≤ η := by
    rw [hδdef, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_of_le_one_right' (div_le_one_of_le₀ le_add_self bot_le)
  have hδU : δ * U ≤ 1 :=
    ((mul_le_mul' le_rfl le_self_add).trans hδX).trans (min_le_left _ _)
  have hδB : B * (δ * U) ^ 2 ≤ δ * (t * a) := by
    calc B * (δ * U) ^ 2 = δ * (δ * (U ^ 2 * B)) := by ring
      _ ≤ δ * (t * a) := mul_le_mul' le_rfl (((mul_le_mul' le_rfl le_add_self).trans hδX).trans
          (min_le_right _ _))
  refine ⟨δ, hδ, fun S => ?_, fun R => ?_⟩
  · calc ((δ : ℝ≥0∞) • u) S = δ * u S := rfl
      _ ≤ δ * U := mul_le_mul' le_rfl (hU S)
      _ ≤ 1 := by exact_mod_cast hδU
  set y : V → ℝ≥0∞ := (δ : ℝ≥0∞) • u with hydef
  have hyU : ∀ S, y S ≤ (δ * U : ℝ≥0) := fun S => by
    rw [ENNReal.coe_mul]; exact mul_le_mul' le_rfl (hU S)
  have hy1 : y ≤ 1 := fun S => (hyU S).trans (by rw [Pi.one_apply]; exact_mod_cast hδU)
  have hsq : ∑' p, w R p * (∑' S, (c R p S : ℝ≥0∞) * y S) ^ 2 ≤ (δ * (t * a) : ℝ≥0) := by
    calc ∑' p, w R p * (∑' S, (c R p S : ℝ≥0∞) * y S) ^ 2
        ≤ ∑' p, w R p * ((c R p).degree : ℝ≥0∞) ^ 2 * ((δ * U : ℝ≥0) : ℝ≥0∞) ^ 2 := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul' le_rfl (pow_le_pow_left₀ bot_le
            (tsum_mul_le_of_degree_le le_rfl hyU) 2)
      _ = (∑' p, w R p * ((c R p).degree : ℝ≥0∞) ^ 2) * ((δ * U : ℝ≥0) : ℝ≥0∞) ^ 2 :=
          ENNReal.tsum_mul_right
      _ ≤ (B : ℝ≥0∞) * ((δ * U : ℝ≥0) : ℝ≥0∞) ^ 2 := mul_le_mul' (hB R) le_rfl
      _ ≤ (δ * (t * a) : ℝ≥0) := by exact_mod_cast hδB
  have hcore := (markGenFun_one_sub_add_le (c := c) (hw R) hy1).trans (add_le_add le_rfl hsq)
  have hlowm : (r : ℝ≥0∞) * (δ * u R) ≤ (markMeanKernel w c • y) R := by
    rw [hydef, smul_comm, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_le_mul' le_rfl ((mul_le_mul' hrρ.le le_rfl).trans (hMu R))
  have hsplit : (δ : ℝ≥0∞) * u R + (δ * (t * a) : ℝ≥0) ≤ (r : ℝ≥0∞) * (δ * u R) := by
    rw [hrt, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    gcongr
    rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_left_comm]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hau R))
  have hsum : markGenFun w c (1 - y) R + (δ : ℝ≥0∞) * u R + (δ * (t * a) : ℝ≥0) ≤
      1 + (δ * (t * a) : ℝ≥0) := by
    calc markGenFun w c (1 - y) R + (δ : ℝ≥0∞) * u R + (δ * (t * a) : ℝ≥0)
        ≤ markGenFun w c (1 - y) R + (markMeanKernel w c • y) R := by
          rw [add_assoc]; gcongr; exact hsplit.trans hlowm
      _ ≤ _ := hcore
  have h1 := (ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).mp hsum
  rw [Pi.sub_apply, Pi.one_apply, hydef, Pi.smul_apply, smul_eq_mul]
  exact ENNReal.le_sub_of_add_le_right
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top hu (le_iSup u R))) h1

/-! ### Survival above `ρ_1c = 1` -/

/-- **Maillard–Tough, Thm 2.4(3)**: rows of mass at most one, every count vector of degree at most
`bd`, and a bounded `u` with `ρ u ≤ M u` for some `ρ > 1`. Then the least fixed point of the
generating map is below one wherever `u` is positive. -/
theorem lfp_markGenFun_lt_one {bd : ℕ} (hc : ∀ R p, (c R p).degree ≤ bd)
    (hw : ∀ R, ∑' p, w R p ≤ 1) {u : V → ℝ≥0∞} (hu : ⨆ S, u S ≠ ⊤) {ρ : ℝ≥0∞} (hρ : 1 < ρ)
    (hMu : ρ • u ≤ markMeanKernel w c • u) {R : V} (huR : u R ≠ 0) :
    OrderHom.lfp (markGenFun w c) R < 1 := by
  obtain ⟨δ, hδ, -, hsup⟩ := exists_markGenFun_one_sub_smul_le hc hw hu hρ hMu
  refine (OrderHom.lfp_le _ hsup R).trans_lt ?_
  rw [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (mul_ne_zero (by exact_mod_cast hδ.ne') huR)

/-- **`ρ_1c(R) > 1` forces survival from `R`** (Maillard–Tough, Thm 2.4(3)): with rows of mass at
most one and every count vector of degree at most `bd`, if the bounded Collatz–Wielandt number of
the mean kernel at `R` exceeds one, the least fixed point of the generating map is below one at
`R`. -/
theorem lfp_markGenFun_lt_one_of_one_lt_boundedCollatzWielandt {bd : ℕ}
    (hc : ∀ R p, (c R p).degree ≤ bd) (hw : ∀ R, ∑' p, w R p ≤ 1) {R : V}
    (h : 1 < (markMeanKernel w c).boundedCollatzWielandt R) :
    OrderHom.lfp (markGenFun w c) R < 1 := by
  simp only [NonnegKernel.boundedCollatzWielandt, lt_iSup_iff] at h
  obtain ⟨ρ, u, hu, huR, hMu, hρ⟩ := h
  exact lfp_markGenFun_lt_one hc hw hu hρ hMu huR

/-- **Off `ρ_1c = 1` the mean kernel decides survival**: for probability rows with every count
vector of degree at most `bd`, at a type `R` where the bounded Collatz–Wielandt number of the mean
kernel is not one, the least fixed point is below one at `R` exactly when that number exceeds
one. -/
theorem lfp_markGenFun_lt_one_iff_one_lt_boundedCollatzWielandt {bd : ℕ}
    (hc : ∀ R p, (c R p).degree ≤ bd) (hw : ∀ R, ∑' p, w R p = 1) {R : V}
    (h : (markMeanKernel w c).boundedCollatzWielandt R ≠ 1) :
    OrderHom.lfp (markGenFun w c) R < 1 ↔ 1 < (markMeanKernel w c).boundedCollatzWielandt R :=
  ⟨fun hR => lt_of_le_of_ne (one_le_boundedCollatzWielandt_of_lfp_lt_one hw hR) (Ne.symm h),
    lfp_markGenFun_lt_one_of_one_lt_boundedCollatzWielandt hc fun R => (hw R).le⟩

/-- **Survival everywhere under a bounded second moment**: rows of mass at most one with
`Σ_p w R p · |c R p|²` bounded over the types, and `u` bounded above and below by positive
constants with `ρ u ≤ M u` for some `ρ > 1`. Then the least fixed point is below one at every
type. -/
theorem lfp_markGenFun_lt_one_of_secondMoment (hw : ∀ R, ∑' p, w R p ≤ 1)
    (hB : ∃ B : ℝ≥0, ∀ R, ∑' p, w R p * ((c R p).degree : ℝ≥0∞) ^ 2 ≤ B) {u : V → ℝ≥0∞}
    (hu : ⨆ S, u S ≠ ⊤) (hlow : ∃ a : ℝ≥0, 0 < a ∧ ∀ S, (a : ℝ≥0∞) ≤ u S) {ρ : ℝ≥0∞}
    (hρ : 1 < ρ) (hMu : ρ • u ≤ markMeanKernel w c • u) (R : V) :
    OrderHom.lfp (markGenFun w c) R < 1 := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨δ, hδ, -, hsup⟩ :=
    exists_markGenFun_one_sub_smul_le_of_secondMoment hw hB hu hlow hρ hMu
  obtain ⟨a, ha, hau⟩ := hlow
  refine (OrderHom.lfp_le _ hsup R).trans_lt ?_
  rw [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (mul_ne_zero (by exact_mod_cast hδ.ne') ((ENNReal.coe_pos.mpr ha).trans_le (hau R)).ne')

/-- **A bounded Perron vector above one forces survival everywhere**: rows of mass at most one,
a bounded Perron vector of the mean kernel with eigenvalue `ρ_pf > 1`, and either a bound on the
degrees of the count vectors or a bound on their second moments over the types. Then the least
fixed point is below one at every type. -/
theorem lfp_markGenFun_lt_one_of_boundedPerronVector (hw : ∀ R, ∑' p, w R p ≤ 1)
    (v : (markMeanKernel w c).BoundedPerronVector) (h1 : 1 < v.radius)
    (hT2 : (∃ bd : ℕ, ∀ R p, (c R p).degree ≤ bd) ∨
      ∃ B : ℝ≥0, ∀ R, ∑' p, w R p * ((c R p).degree : ℝ≥0∞) ^ 2 ≤ B) (R : V) :
    OrderHom.lfp (markGenFun w c) R < 1 := by
  have hu : ⨆ S, v.vec S ≠ ⊤ := by
    obtain ⟨b, hb⟩ := v.upper
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (iSup_le hb)
  have hMu : v.radius • v.vec ≤ markMeanKernel w c • v.vec := v.eq.symm.le
  rcases hT2 with ⟨bd, hc⟩ | hB
  · obtain ⟨a, ha, hav⟩ := v.lower
    exact lfp_markGenFun_lt_one hc hw hu h1 hMu ((ENNReal.coe_pos.mpr ha).trans_le (hav R)).ne'
  · exact lfp_markGenFun_lt_one_of_secondMoment hw hB hu v.lower h1 hMu R

end MultitypeGaltonWatson
