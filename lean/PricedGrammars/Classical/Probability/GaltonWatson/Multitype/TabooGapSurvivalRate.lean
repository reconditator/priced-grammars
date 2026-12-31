/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.TabooWeight
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.CountableTypeSurvival
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.TabooGap
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.ConditionedJacobian
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SubcriticalSurvivalRate

/-!
# Subcritical survival under a taboo gap: the geometric order at each type

A multitype branching mechanism on an arbitrary type set is given by probability rows with count
vectors of degree at most `bd`; `f` is its generating map, `M` its mean kernel and
`yₙ = 1 − f^n(0)` the survival probability to generation `n`. Let `M` have a taboo gap at a type
`o` (the paths that do not return to `o` grow at a rate strictly below the convergence norm `ρ` of
`M` at `o`) and let `ρ < 1`. Then `yₙ(o)` is of the exact order `ρ^n`. The order passes to every
type that leads to `o` and is led to by `o`, with constants that depend on the type.

No Perron vector bounded away from zero and infinity is assumed, and no moment condition: with
bounded degrees the weight `W_ρ` of `NonnegKernel.tabooWeight` is at most a power below one of
the weight at a smaller rate, which is integrable along the paths from `o`; so the loss of the
second-order bound is summable over the generations.

## Main results

* `MultitypeGaltonWatson.mul_markMeanKernel_smul_le_one_sub_markGenFun_add` — one generation with a
  truncated loss.
* `MultitypeGaltonWatson.exists_mul_pow_le_one_sub_iterate_markGenFun_zero_of_hasTabooGap` — the
  lower bound at every type that leads to `o`.
* `MultitypeGaltonWatson.exists_one_sub_iterate_markGenFun_zero_le_mul_pow_of_hasTabooGap` — the
  upper bound at every type that `o` leads to.

## Modeling decisions

* As in `MultitypeGaltonWatson.exists_mul_pow_le_one_sub_iterate_markGenFun_zero`: everything is
  analytic, in `[0, ∞]`, and nothing is assumed of the type set.
* "Leads to" is a positive entry of some power of `M`.

## Scope

* The constants depend on the type; constants serving every type are not claimed.
* The lower bound is treated at `ρ < 1` only. The convergence of `yₙ/ρ^n` is not stated.

## Tags

multitype branching process, countably many types, subcritical, survival probability, taboo
probability, R-positive
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter NonnegKernel

namespace MultitypeGaltonWatson

variable {V : Type*} {P : V → Type*} {w : ∀ R, P R → ℝ≥0∞} {c : ∀ R, P R → V →₀ ℕ}

/-- **One generation with a truncated loss**: for probability rows, `y ≤ 1` and `a·m ≤ y + a·E`,
`a·M m ≤ (1 − f(1 − y)) + a·M E + a·Σ_p w(p) (Σ_S c_p(S) m(S)) min(1, Σ_S c_p(S) y(S))`. Here `f` is
the generating map and `M` the mean kernel. -/
theorem mul_markMeanKernel_smul_le_one_sub_markGenFun_add (hw : ∀ R, ∑' p, w R p = 1)
    {y m E : V → ℝ≥0∞} {a : ℝ≥0∞} (hy : y ≤ 1) (h : ∀ S, a * m S ≤ y S + a * E S) (R : V) :
    a * (markMeanKernel w c • m) R ≤ (1 - markGenFun w c (1 - y) R) +
      (a * (markMeanKernel w c • E) R + a * ∑' p, w R p *
        ((∑' S, (c R p S : ℝ≥0∞) * m S) * min 1 (∑' S, (c R p S : ℝ≥0∞) * y S))) := by
  have hf1 : markGenFun w c (1 - y) R ≤ 1 :=
    ((markGenFun w c).monotone (fun S => tsub_le_self) R).trans
      (markGenFun_one_le (fun R => (hw R).le) R)
  have hft : markGenFun w c (1 - y) R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hf1
  have hpt : ∀ p, a * (∑' S, (c R p S : ℝ≥0∞) * m S) + ((c R p).prod fun S k => (1 - y) S ^ k) ≤
      1 + (a * (∑' S, (c R p S : ℝ≥0∞) * E S) + a * ((∑' S, (c R p S : ℝ≥0∞) * m S) *
        min 1 (∑' S, (c R p S : ℝ≥0∞) * y S))) := fun p => by
    set X := ∑' S, (c R p S : ℝ≥0∞) * m S
    set Y := ∑' S, (c R p S : ℝ≥0∞) * y S
    set Z := ∑' S, (c R p S : ℝ≥0∞) * E S
    set U := (c R p).prod fun S k => (1 - y) S ^ k
    have hU1 : U ≤ 1 := Finset.prod_le_one' fun x _ => pow_le_one₀ bot_le tsub_le_self
    rcases le_or_gt 1 Y with hY | hY
    · rw [min_eq_left hY, mul_one]
      calc a * X + U ≤ a * X + 1 := by gcongr
        _ ≤ _ := by rw [add_comm]; gcongr; exact le_add_self
    · have hYt : Y ≠ ⊤ := ne_top_of_lt hY
      have hsq : U + Y ≤ 1 + Y ^ 2 := Finsupp.prod_pow_one_sub_add_le (c R p) hy
      have hone : (1 - Y) + Y = 1 := tsub_add_cancel_of_le hY.le
      have hcancel : U + Y * (1 - Y) ≤ 1 := by
        refine (ENNReal.add_le_add_iff_right (ENNReal.pow_ne_top hYt (n := 2))).1 ?_
        calc U + Y * (1 - Y) + Y ^ 2 = U + Y * ((1 - Y) + Y) := by ring
          _ ≤ _ := by rw [hone, mul_one]; exact hsq
      have haX : a * X ≤ Y + a * Z := by
        calc a * X = ∑' S, (c R p S : ℝ≥0∞) * (a * m S) := by
              rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun S => by ring
          _ ≤ ∑' S, (c R p S : ℝ≥0∞) * (y S + a * E S) :=
              ENNReal.tsum_le_tsum fun S => mul_le_mul' le_rfl (h S)
          _ = Y + a * Z := by
              rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
              exact tsum_congr fun S => by ring
      rw [min_eq_right hY.le]
      calc a * X + U = a * X * ((1 - Y) + Y) + U := by rw [hone, mul_one]
        _ = a * X * (1 - Y) + a * (X * Y) + U := by ring
        _ ≤ (Y + a * Z) * (1 - Y) + a * (X * Y) + U := by gcongr
        _ = (U + Y * (1 - Y)) + (a * Z * (1 - Y) + a * (X * Y)) := by ring
        _ ≤ 1 + (a * Z * 1 + a * (X * Y)) := by gcongr; exact tsub_le_self
        _ = _ := by rw [mul_one]
  have hsum : a * (markMeanKernel w c • m) R + markGenFun w c (1 - y) R ≤
      1 + (a * (markMeanKernel w c • E) R + a * ∑' p, w R p *
        ((∑' S, (c R p S : ℝ≥0∞) * m S) * min 1 (∑' S, (c R p S : ℝ≥0∞) * y S))) := by
    rw [markMeanKernel_smul_apply, markMeanKernel_smul_apply, markGenFun_apply,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_add, ← ENNReal.tsum_add, ← hw R, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun p => ?_
    calc _ = w R p * (a * (∑' S, (c R p S : ℝ≥0∞) * m S) +
          ((c R p).prod fun S k => (1 - y) S ^ k)) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (hpt p)
      _ = _ := by rw [hw R]; ring
  refine (ENNReal.add_le_add_iff_right hft).1 (hsum.trans (le_of_eq ?_))
  rw [add_right_comm, tsub_add_cancel_of_le hf1]

/-- **The truncated loss is of a higher geometric order**: where `m ≤ A·Vw`, `y ≤ B·Vw` and
`Vw ≤ C·W^β` with `1/2 ≤ β < 1`, for a count vector `c` of degree at most `bd` the loss
`(Σ_S c(S) m(S)) min(1, Σ_S c(S) y(S))` is at most `A B^θ (C bd)^{1+θ} Σ_S c(S) W(S)`,
`θ = 1/β − 1`. -/
theorem _root_.Finsupp.tsum_mul_min_one_tsum_le {b : V →₀ ℕ} {bd : ℕ} (hb : b.degree ≤ bd)
    {m y Vw W : V → ℝ≥0∞} {A B C : ℝ≥0∞} {β : ℝ} (h2 : 2⁻¹ ≤ β) (h1 : β < 1)
    (hm : ∀ S, m S ≤ A * Vw S) (hy : ∀ S, y S ≤ B * Vw S) (hV : ∀ S, Vw S ≤ C * W S ^ β) :
    (∑' S, (b S : ℝ≥0∞) * m S) * min 1 (∑' S, (b S : ℝ≥0∞) * y S) ≤
      A * B ^ (β⁻¹ - 1) * (C * bd) ^ β⁻¹ * ∑' S, (b S : ℝ≥0∞) * W S := by
  set N := ∑' S, (b S : ℝ≥0∞) * W S
  set θ := β⁻¹ - 1 with hθ
  have h0 : 0 < β := lt_of_lt_of_le (by norm_num) h2
  have hθ1 : θ ≤ 1 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2⁻¹) h2
    rw [inv_inv] at this
    linarith
  have hθ0 : 0 < θ := sub_pos.2 ((one_lt_inv₀ h0).2 h1)
  have hVN : ∑' S, (b S : ℝ≥0∞) * Vw S ≤ C * bd * N ^ β := by
    have hS : ∀ S, (b S : ℝ≥0∞) * Vw S ≤ (b S : ℝ≥0∞) * (C * N ^ β) := fun S => by
      rcases eq_or_ne (b S) 0 with hS | hS
      · simp [hS]
      refine mul_le_mul' le_rfl ((hV S).trans ?_)
      gcongr
      calc W S = 1 * W S := (one_mul _).symm
        _ ≤ (b S : ℝ≥0∞) * W S := by
            gcongr; exact_mod_cast Nat.one_le_iff_ne_zero.2 hS
        _ ≤ N := ENNReal.le_tsum S
    calc _ ≤ ∑' S, (b S : ℝ≥0∞) * (C * N ^ β) := ENNReal.tsum_le_tsum hS
      _ = (b.degree : ℝ≥0∞) * (C * N ^ β) := by
          rw [ENNReal.tsum_mul_right, Finsupp.tsum_natCast_eq_degree]
      _ ≤ bd * (C * N ^ β) := by gcongr
      _ = _ := by ring
  have hlin : ∀ {z : V → ℝ≥0∞} {D : ℝ≥0∞}, (∀ S, z S ≤ D * Vw S) →
      ∑' S, (b S : ℝ≥0∞) * z S ≤ D * (C * bd * N ^ β) := fun {z D} hz => by
    calc _ ≤ ∑' S, D * ((b S : ℝ≥0∞) * Vw S) := ENNReal.tsum_le_tsum fun S => by
            rw [mul_left_comm]; exact mul_le_mul' le_rfl (hz S)
      _ = D * ∑' S, (b S : ℝ≥0∞) * Vw S := ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr
  have hmin : ∀ z : ℝ≥0∞, min 1 z ≤ z ^ θ := fun z => by
    rcases le_total 1 z with hz | hz
    · rw [min_eq_left hz]; exact ENNReal.one_le_rpow hz hθ0
    · rw [min_eq_right hz]
      calc z = z ^ (1 : ℝ) := (ENNReal.rpow_one z).symm
        _ ≤ z ^ θ := ENNReal.rpow_le_rpow_of_exponent_ge hz hθ1
  calc _ ≤ A * (C * bd * N ^ β) * (B * (C * bd * N ^ β)) ^ θ :=
        mul_le_mul' (hlin hm) ((hmin _).trans (ENNReal.rpow_le_rpow (hlin hy) hθ0.le))
    _ = A * B ^ θ * ((C * bd * N ^ β) * (C * bd * N ^ β) ^ θ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le]; ring
    _ = A * B ^ θ * (C * bd * N ^ β) ^ β⁻¹ := by
        congr 1
        nth_rewrite 1 [← ENNReal.rpow_one (C * bd * N ^ β)]
        rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one hθ0.le, hθ, add_sub_cancel]
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.2 h0).le, ← ENNReal.rpow_mul,
          mul_inv_cancel₀ h0.ne', ENNReal.rpow_one, mul_assoc _ _ N]

/-- The survival probabilities decrease in the generation. -/
theorem one_sub_iterate_markGenFun_zero_anti (R : V) :
    Antitone fun n => 1 - (markGenFun w c)^[n] 0 R := fun _ _ h =>
  tsub_le_tsub_left (Monotone.monotone_iterate_of_le_map (markGenFun w c).monotone
    (show (0 : V → ℝ≥0∞) ≤ _ from fun _ => bot_le) h R) 1

/-- **The return masses against the survival probabilities**: for probability rows with generating
map `f` and mean kernel `M`, and count vectors of degree at most `bd`, let `yₖ = 1 − f^k(0)`; with
`M^k 𝟙 ≤ C₀ρ^k Vw` and `Vw ≤ C W^β`, `1/2 ≤ β < 1`, the numbers `y_K(o) M^m(·, o)` are at most
`y_{K+m}` plus `y_K(o)` times the accumulated loss. -/
theorem mul_pow_apply_le_one_sub_iterate_add (hw : ∀ R, ∑' p, w R p = 1) {bd : ℕ}
    (hbd : ∀ R p, (c R p).degree ≤ bd) {o : V} {ρ C₀ C : ℝ≥0∞} {Vw W : V → ℝ≥0∞} {β : ℝ}
    (h2 : 2⁻¹ ≤ β) (h1 : β < 1)
    (hM : ∀ (k : ℕ) (S : V), (markMeanKernel w c ^ k • fun _ => 1) S ≤ C₀ * ρ ^ k * Vw S)
    (hV : ∀ S, Vw S ≤ C * W S ^ β) (K m : ℕ) (S : V) :
    (1 - (markGenFun w c)^[K] 0 o) * (markMeanKernel w c ^ m) S o ≤
      (1 - (markGenFun w c)^[K + m] 0 S) + (1 - (markGenFun w c)^[K] 0 o) *
        ∑ j ∈ Finset.range m, C₀ * ρ ^ j * (C₀ * ρ ^ (K + j)) ^ (β⁻¹ - 1) * (C * bd) ^ β⁻¹ *
          (markMeanKernel w c ^ (m - j) • W) S := by
  classical
  set M := markMeanKernel w c
  set a := 1 - (markGenFun w c)^[K] 0 o
  induction m generalizing S with
  | zero =>
      rw [pow_zero, Finset.sum_range_zero, mul_zero, add_zero, add_zero]
      by_cases hS : S = o
      · subst hS; simp [a]
      · simp [NonnegKernel.one_apply, hS]
  | succ m ih =>
      set F : ℕ → ℝ≥0∞ := fun j =>
        C₀ * ρ ^ j * (C₀ * ρ ^ (K + j)) ^ (β⁻¹ - 1) * (C * bd) ^ β⁻¹ with hF
      set E : V → ℝ≥0∞ := fun S => ∑ j ∈ Finset.range m, F j * (M ^ (m - j) • W) S with hE
      set y : V → ℝ≥0∞ := 1 - (markGenFun w c)^[K + m] 0 with hy
      have hyV : ∀ S, y S ≤ C₀ * ρ ^ (K + m) * Vw S := fun S => by
        have h := one_sub_iterate_add_markGenFun_zero_le hw (c := c) 0 (K + m) S
        have h0 : (1 : V → ℝ≥0∞) - (markGenFun w c)^[0] 0 = fun _ => 1 := by funext; simp
        rw [zero_add, h0] at h
        exact h.trans (hM _ S)
      have hmV : ∀ S, (M ^ m) S o ≤ C₀ * ρ ^ m * Vw S := fun S => by
        refine le_trans ?_ (hM m S)
        rw [smul_apply]
        simpa using ENNReal.le_tsum (f := fun j => (M ^ m) S j * 1) o
      have hstep := mul_markMeanKernel_smul_le_one_sub_markGenFun_add hw (c := c) (y := y)
        (m := fun S => (M ^ m) S o) (E := E) (a := a) (fun S => tsub_le_self) ih S
      have hcol : (M • fun S => (M ^ m) S o) S = (M ^ (m + 1)) S o := by
        rw [pow_succ', mul_apply, smul_apply]
      have hEs : (M • E) S = ∑ j ∈ Finset.range m, F j * (M ^ (m + 1 - j) • W) S := by
        have hE' : E = ∑ j ∈ Finset.range m, F j • (M ^ (m - j) • W) := by
          funext S; simp [hE, Finset.sum_apply]
        rw [hE', Finset.smul_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m := Finset.mem_range.1 hj
        rw [smul_comm, Pi.smul_apply, smul_eq_mul, show m + 1 - j = m - j + 1 by omega,
          (pow_succ_smul M (m - j) W).2]
      have hloss : ∑' p, w S p * ((∑' T, (c S p T : ℝ≥0∞) * (M ^ m) T o) *
          min 1 (∑' T, (c S p T : ℝ≥0∞) * y T)) ≤ F m * (M ^ (m + 1 - m) • W) S := by
        rw [show m + 1 - m = 1 by omega, pow_one, markMeanKernel_smul_apply,
          ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun p => ?_
        calc _ ≤ w S p * (F m * ∑' T, (c S p T : ℝ≥0∞) * W T) :=
              mul_le_mul' le_rfl (Finsupp.tsum_mul_min_one_tsum_le (hbd S p) h2 h1 hmV hyV hV)
          _ = _ := by ring
      rw [hcol, hy, ← iterate_succ_markGenFun_zero (fun R => (hw R).le), hEs] at hstep
      rw [Finset.sum_range_succ, mul_add]
      refine hstep.trans (add_le_add le_rfl (add_le_add le_rfl ?_))
      exact mul_le_mul' le_rfl hloss

/-- **The data of a taboo gap**: for probability rows, at a taboo gap at `o` and count vectors of
degree at most `bd`, the `j`-th power of the taboo kernel at `o` sends `𝟙` to at most `(bd + 1)^j`,
the convergence norm `ρ` is positive and finite, the first-return series is one at `ρ⁻¹`, and some
`0 < t < ρ` has a weight finite at `o`. -/
theorem exists_tabooWeight_ne_top_of_hasTabooGap (hw : ∀ R, ∑' p, w R p = 1) {bd : ℕ}
    (hbd : ∀ R p, (c R p).degree ≤ bd) {o : V} (h : (markMeanKernel w c).HasTabooGap o) :
    (∀ (j : ℕ) (i : V), (taboo (markMeanKernel w c) {o} ^ j • fun _ => (1 : ℝ≥0∞)) i ≤
      ((bd + 1 : ℕ) : ℝ≥0∞) ^ j) ∧
    convergenceNorm (markMeanKernel w c) o ≠ ⊤ ∧
    PowerSeries.evalENNReal (firstReturnSeries (markMeanKernel w c) o)
      (convergenceNorm (markMeanKernel w c) o)⁻¹ = 1 ∧
    ∃ t : ℝ≥0, t ≠ 0 ∧ (t : ℝ≥0∞) < convergenceNorm (markMeanKernel w c) o ∧
      tabooWeight (markMeanKernel w c) o t o ≠ ⊤ := by
  set M := markMeanKernel w c
  have hM1 : ∀ i, (M • fun _ => (1 : ℝ≥0∞)) i ≤ ((bd + 1 : ℕ) : ℝ≥0∞) := fun i => by
    rw [markMeanKernel_smul_apply]
    calc _ ≤ ∑' p, w i p * ((bd + 1 : ℕ) : ℝ≥0∞) := by
          refine ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl ?_
          simp only [mul_one]
          rw [Finsupp.tsum_natCast_eq_degree]
          exact_mod_cast (hbd i p).trans (Nat.le_succ bd)
      _ = _ := by rw [ENNReal.tsum_mul_right, hw, one_mul]
  have hg : ∀ (j : ℕ) (i : V), (taboo M {o} ^ j • fun _ => (1 : ℝ≥0∞)) i ≤
      ((bd + 1 : ℕ) : ℝ≥0∞) ^ j := fun j => by
    induction j with
    | zero => intro i; simp
    | succ j ih =>
        intro i
        rw [(pow_succ_smul _ j _).2]
        calc (taboo M {o} • taboo M {o} ^ j • fun _ => (1 : ℝ≥0∞)) i
            ≤ (M • (((bd + 1 : ℕ) : ℝ≥0∞) ^ j • fun _ => (1 : ℝ≥0∞))) i := by
              refine ((taboo M {o}).smul_mono_right (fun S => ?_) i).trans
                (NonnegKernel.smul_mono_left (taboo_le M {o}) _ i)
              simpa using ih S
          _ ≤ _ := by
              rw [smul_comm, Pi.smul_apply, smul_eq_mul, pow_succ]
              gcongr
              exact hM1 i
  have hfin : ∀ m, PowerSeries.coeff m (tabooRowSumSeries M o) ≠ ⊤ := fun m => by
    rw [coeff_tabooRowSumSeries]
    exact ne_top_of_le_ne_top (by finiteness) (hg m o)
  refine ⟨hg, h.convergenceNorm_ne_top hfin, h.evalENNReal_firstReturnSeries_eq_one hfin, ?_⟩
  obtain ⟨t, ht1, ht2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h.1
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact absurd ht1 (by simp)
  refine ⟨t, ht0, ht2, ?_⟩
  rw [tabooWeight_self]
  exact PowerSeries.evalENNReal_ne_top_of_lt_radiusENNReal hfin (ENNReal.inv_lt_inv.2 ht1)

/-- **The upper geometric bound at each type led to by `o`**: for probability rows, at a taboo gap
at `o` with convergence norm `ρ` and count vectors of degree at most `bd`, for some finite constant
`C₀` the powers of the mean kernel have `M^n 𝟙 ≤ C₀ρ^n W_ρ`, and the weight `W_ρ` is finite at every
type that `o` leads to. -/
theorem exists_pow_smul_one_le_tabooWeight_of_hasTabooGap (hw : ∀ R, ∑' p, w R p = 1) {bd : ℕ}
    (hbd : ∀ R p, (c R p).degree ≤ bd) {o : V} (h : (markMeanKernel w c).HasTabooGap o) :
    ∃ C₀ : ℝ≥0∞, C₀ ≠ ⊤ ∧
      (∀ (n : ℕ) (i : V), (markMeanKernel w c ^ n • fun _ => (1 : ℝ≥0∞)) i ≤
        C₀ * convergenceNorm (markMeanKernel w c) o ^ n *
          tabooWeight (markMeanKernel w c) o (convergenceNorm (markMeanKernel w c) o) i) ∧
      ∀ (d : ℕ) (R : V), (markMeanKernel w c ^ d) o R ≠ 0 →
        tabooWeight (markMeanKernel w c) o (convergenceNorm (markMeanKernel w c) o) R ≠ ⊤ := by
  obtain ⟨hg, hρ, hF, t, ht0, htρ, hW⟩ := exists_tabooWeight_ne_top_of_hasTabooGap hw hbd h
  set M := markMeanKernel w c
  set ρ := convergenceNorm M o
  have hρ0 : ρ ≠ 0 := (pos_of_gt htρ).ne'
  have ht0' : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ht0
  set C := tabooWeight M o t o * ∑' j, ((t : ℝ≥0∞) * ρ⁻¹) ^ j
  have hq1 : (t : ℝ≥0∞) * ρ⁻¹ < 1 := by
    rw [← div_eq_mul_inv]; exact ENNReal.div_lt_of_lt_mul' (by rwa [mul_one])
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top hW (by
    rw [ENNReal.tsum_geometric]; exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq1).ne')
  have hKW : ∀ n, (M ^ n • tabooWeight M o t) o ≤ ρ ^ n * C := fun n =>
    pow_smul_tabooWeight_apply_self_le M o ht0' hρ0 hρ ENNReal.coe_ne_top n
  have ha : ∀ i, M i o ≤ ⨆ i, M i o := le_iSup fun i => M i o
  refine ⟨1 + (⨆ i, M i o) * C * ρ⁻¹, ?_, fun n i => ?_, fun d R hd htop => ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top h.2.ne hC) (ENNReal.inv_ne_top.2 hρ0)⟩
  · refine pow_smul_one_le_tabooWeight M o hρ0 hρ ha (fun n => ?_) n i
    calc _ ≤ (M ^ n • tabooWeight M o t) o :=
          (M ^ n).smul_mono_right (one_le_tabooWeight M o t) o
      _ ≤ _ := (hKW n).trans_eq (mul_comm _ _)
  · have h1 : (M ^ d) o R * tabooWeight M o t R ≤ ρ ^ d * C := by
      refine le_trans ?_ (hKW d)
      rw [smul_apply]
      exact ENNReal.le_tsum R
    have h2 : tabooWeight M o t R = ⊤ := top_le_iff.1 (htop ▸ tabooWeight_anti M o htρ.le R)
    rw [h2, ENNReal.mul_top hd] at h1
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hρ) hC (top_le_iff.1 h1)

/-- **The upper bound**: for probability rows with generating map `f`, at a taboo gap at `o` with
convergence norm `ρ` and count vectors of degree at most `bd`, at every type `R` that `o` leads to
some `c₂ < ∞` has `1 − f^n(0)(R) ≤ c₂ ρ^n` at every `n`. -/
theorem exists_one_sub_iterate_markGenFun_zero_le_mul_pow_of_hasTabooGap
    (hw : ∀ R, ∑' p, w R p = 1) {bd : ℕ} (hbd : ∀ R p, (c R p).degree ≤ bd) {o : V}
    (h : (markMeanKernel w c).HasTabooGap o) {R : V} {d : ℕ}
    (hR : (markMeanKernel w c ^ d) o R ≠ 0) :
    ∃ c₂ : ℝ≥0∞, c₂ ≠ ⊤ ∧ ∀ n, 1 - (markGenFun w c)^[n] 0 R ≤
      c₂ * convergenceNorm (markMeanKernel w c) o ^ n := by
  obtain ⟨C₀, hC₀, hM, hfin⟩ := exists_pow_smul_one_le_tabooWeight_of_hasTabooGap hw hbd h
  refine ⟨C₀ * _, ENNReal.mul_ne_top hC₀ (hfin d R hR), fun n => ?_⟩
  have h := one_sub_iterate_add_markGenFun_zero_le hw (c := c) 0 n R
  have h0 : (1 : V → ℝ≥0∞) - (markGenFun w c)^[0] 0 = fun _ => 1 := by funext; simp
  rw [zero_add, h0] at h
  exact (h.trans (hM n R)).trans_eq (by ring)

/-- **The lower bound at `o`**: for probability rows with generating map `f`, at a taboo gap at `o`
with convergence norm `ρ < 1` and count vectors of degree at most `bd`, some `c₁ > 0` has
`c₁ ρ^n ≤ 1 − f^n(0)(o)` at every `n`. -/
theorem exists_mul_pow_le_one_sub_iterate_markGenFun_zero_self_of_hasTabooGap
    (hw : ∀ R, ∑' p, w R p = 1) {bd : ℕ} (hbd : ∀ R p, (c R p).degree ≤ bd) {o : V}
    (h : (markMeanKernel w c).HasTabooGap o) (hρ1 : convergenceNorm (markMeanKernel w c) o < 1) :
    ∃ c₁ : ℝ≥0∞, c₁ ≠ 0 ∧ ∀ n, c₁ * convergenceNorm (markMeanKernel w c) o ^ n ≤
      1 - (markGenFun w c)^[n] 0 o := by
  obtain ⟨hg, hρ, hF, t, ht0, htρ, hW⟩ := exists_tabooWeight_ne_top_of_hasTabooGap hw hbd h
  obtain ⟨C₀, hC₀, hM, -⟩ := exists_pow_smul_one_le_tabooWeight_of_hasTabooGap hw hbd h
  set M := markMeanKernel w c
  set ρ := convergenceNorm M o with hρdef
  set y : ℕ → ℝ≥0∞ := fun n => 1 - (markGenFun w c)^[n] 0 o with hy
  have hρ0 : ρ ≠ 0 := (pos_of_gt htρ).ne'
  have ht0' : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ht0
  have hy1 : ∀ n, y n ≤ 1 := fun n => tsub_le_self
  have hyt : ∀ n, y n ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (hy1 n)
  have hanti : Antitone y := one_sub_iterate_markGenFun_zero_anti o
  obtain ⟨L, δ, hδ, hwin⟩ := exists_window_pow_apply_self M o ht0' htρ hρ hF hW h.2.ne
    (le_iSup fun i => M i o)
  -- the interpolation between the two weights
  obtain ⟨β, C, h2, h1, hC, hV⟩ : ∃ (β : ℝ) (C : ℝ≥0∞), 2⁻¹ ≤ β ∧ β < 1 ∧ C ≠ ⊤ ∧
      ∀ i, tabooWeight M o ρ i ≤ C * tabooWeight M o t i ^ β := by
    have := exists_tabooWeight_le_rpow M o (t := t) (ρ := ρ.toNNReal) (b := (bd + 1 : ℕ)) ht0
      (by positivity) (by rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hρ])
      (fun j i => by simpa using hg j i)
    rwa [ENNReal.coe_toNNReal hρ] at this
  have h0 : 0 < β := lt_of_lt_of_le (by norm_num) h2
  set θ := β⁻¹ - 1 with hθ
  have hθ0 : 0 < θ := sub_pos.2 ((one_lt_inv₀ h0).2 h1)
  -- the weight from `o`
  set CW := tabooWeight M o t o * ∑' j, ((t : ℝ≥0∞) * ρ⁻¹) ^ j
  have hq1 : (t : ℝ≥0∞) * ρ⁻¹ < 1 := by
    rw [← div_eq_mul_inv]; exact ENNReal.div_lt_of_lt_mul' (by rwa [mul_one])
  have hCW : CW ≠ ⊤ := ENNReal.mul_ne_top hW (by
    rw [ENNReal.tsum_geometric]; exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq1).ne')
  have hKW : ∀ n, (M ^ n • tabooWeight M o t) o ≤ ρ ^ n * CW := fun n =>
    pow_smul_tabooWeight_apply_self_le M o ht0' hρ0 hρ ENNReal.coe_ne_top n
  set r := ρ ^ θ with hr
  have hr1 : r < 1 := ENNReal.rpow_lt_one hρ1 hθ0
  set D := C₀ * C₀ ^ θ * (C * bd) ^ β⁻¹ * CW * (1 - r)⁻¹ with hD
  have hDt : D ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC₀ ?_)
      ?_) hCW) (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr1).ne')
    · exact ENNReal.rpow_ne_top_of_nonneg hθ0.le hC₀
    · exact ENNReal.rpow_ne_top_of_nonneg (inv_pos.2 h0).le
        (ENNReal.mul_ne_top hC (ENNReal.natCast_ne_top bd))
  -- the accumulated loss at `o`
  have hloss : ∀ K m, ∑ j ∈ Finset.range m, C₀ * ρ ^ j * (C₀ * ρ ^ (K + j)) ^ θ *
      (C * bd) ^ β⁻¹ * (M ^ (m - j) • tabooWeight M o t) o ≤ D * r ^ K * ρ ^ m := fun K m => by
    calc _ ≤ ∑ j ∈ Finset.range m,
          C₀ * C₀ ^ θ * (C * bd) ^ β⁻¹ * CW * r ^ K * ρ ^ m * r ^ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j < m := Finset.mem_range.1 hj
          have hpow : (C₀ * ρ ^ (K + j)) ^ θ = C₀ ^ θ * (r ^ K * r ^ j) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, hr, ← pow_add,
              ← ENNReal.rpow_natCast ρ, ← ENNReal.rpow_natCast (ρ ^ θ), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul, mul_comm θ]
          calc _ ≤ C₀ * ρ ^ j * (C₀ * ρ ^ (K + j)) ^ θ * (C * bd) ^ β⁻¹ * (ρ ^ (m - j) * CW) := by
                gcongr; exact hKW _
            _ = C₀ * C₀ ^ θ * (C * bd) ^ β⁻¹ * CW * r ^ K * ρ ^ (j + (m - j)) * r ^ j := by
                rw [hpow, pow_add ρ]; ring
            _ = _ := by rw [Nat.add_sub_cancel' hjm.le]
      _ ≤ C₀ * C₀ ^ θ * (C * bd) ^ β⁻¹ * CW * r ^ K * ρ ^ m * (1 - r)⁻¹ := by
          rw [← Finset.mul_sum, ← ENNReal.tsum_geometric]
          gcongr
          exact ENNReal.sum_le_tsum _
      _ = _ := by rw [hD]; ring
  -- a generation from which the loss is at most half the window's mass
  set δ' := min δ 1 with hδ'
  have hδ'0 : δ' ≠ 0 := (lt_min (pos_iff_ne_zero.2 hδ) one_pos).ne'
  have hδ't : δ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, D * r ^ K < δ' / 2 := by
    have hlim : Tendsto (fun K : ℕ => D * r ^ K) atTop (nhds 0) := by
      simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr1)
        (Or.inr hDt)
    exact (hlim.eventually (gt_mem_nhds (ENNReal.half_pos hδ'0))).exists
  have hyK : y K ≠ 0 := by
    obtain ⟨k, hk1, hk2, hk⟩ := hwin (K + L)
    have hKk : K ≤ k := by omega
    have hpos : (M ^ k • fun _ => (1 : ℝ≥0∞)) o ≠ 0 := by
      have h3 : (M ^ k) o o ≤ (M ^ k • fun _ => (1 : ℝ≥0∞)) o := by
        rw [smul_apply]
        simpa using ENNReal.le_tsum (f := fun j => (M ^ k) o j * 1) o
      exact ((pos_iff_ne_zero.2 (mul_ne_zero hδ (pow_ne_zero k hρ0))).trans_le
        (hk.trans h3)).ne'
    intro hzero
    have h4 := pow_smul_one_le_mul_one_sub_iterate_markGenFun_zero hw hbd k o
    have h5 : 1 - (markGenFun w c)^[k] 0 o = 0 := le_zero_iff.1 ((hanti hKk).trans hzero.le)
    rw [h5, mul_zero] at h4
    exact hpos (le_zero_iff.1 h4)
  have hmain : ∀ k, δ * ρ ^ k ≤ (M ^ k) o o → y K * (δ' / 2) * ρ ^ k ≤ y (K + k) := fun k hk => by
    have h3 := mul_pow_apply_le_one_sub_iterate_add hw hbd (o := o) h2 h1 hM hV K k o
    have h4 : y K * (δ' * ρ ^ k) ≤ y (K + k) + y K * (δ' / 2 * ρ ^ k) := by
      calc _ ≤ y K * (M ^ k) o o := by
            gcongr
            exact (mul_le_mul' (min_le_left _ _) le_rfl).trans hk
        _ ≤ y (K + k) + y K * (D * r ^ K * ρ ^ k) :=
            h3.trans (add_le_add le_rfl (mul_le_mul' le_rfl (hloss K k)))
        _ ≤ _ := by gcongr
    have h5 : y K * (δ' / 2 * ρ ^ k) ≠ ⊤ := ENNReal.mul_ne_top (hyt K)
      (ENNReal.mul_ne_top (ENNReal.div_ne_top hδ't (by simp)) (ENNReal.pow_ne_top hρ))
    refine (ENNReal.add_le_add_iff_right h5).1 (le_trans (le_of_eq ?_) h4)
    calc y K * (δ' / 2) * ρ ^ k + y K * (δ' / 2 * ρ ^ k)
        = y K * ((δ' / 2 + δ' / 2) * ρ ^ k) := by ring
      _ = _ := by rw [ENNReal.add_halves]
  refine ⟨y K * (δ' / 2) * ρ ^ L, mul_ne_zero (mul_ne_zero hyK (ENNReal.half_pos hδ'0).ne')
    (pow_ne_zero L hρ0), fun N => ?_⟩
  obtain ⟨k, hk1, hk2, hk⟩ := hwin (N + L)
  calc y K * (δ' / 2) * ρ ^ L * ρ ^ N = y K * (δ' / 2) * ρ ^ (N + L) := by rw [pow_add]; ring
    _ ≤ y K * (δ' / 2) * ρ ^ k := mul_le_mul' le_rfl (pow_le_pow_of_le_one bot_le hρ1.le hk1)
    _ ≤ y (K + k) := hmain k hk
    _ ≤ y N := hanti (by omega)

/-- **The first-order lower bound from a later generation**: for probability rows and count vectors
of degree at most `bd`, `M^d (1 − f^n(0)) ≤ bd^d (1 − f^{n+d}(0))`. Here `f` is the generating map
and `M` the mean kernel. -/
theorem pow_smul_one_sub_iterate_le_mul (hw : ∀ R, ∑' p, w R p = 1) {bd : ℕ}
    (hbd : ∀ R p, (c R p).degree ≤ bd) (n d : ℕ) (R : V) :
    (markMeanKernel w c ^ d • (1 - (markGenFun w c)^[n] 0)) R ≤
      (bd : ℝ≥0∞) ^ d * (1 - (markGenFun w c)^[n + d] 0 R) := by
  induction d generalizing R with
  | zero => simp
  | succ d ih =>
      rw [(pow_succ_smul _ _ _).2]
      calc _ ≤ (markMeanKernel w c • ((bd : ℝ≥0∞) ^ d • (1 - (markGenFun w c)^[n + d] 0))) R :=
            (markMeanKernel w c).smul_mono_right (fun S => by simpa using ih S) R
        _ = (bd : ℝ≥0∞) ^ d * (markMeanKernel w c • (1 - (markGenFun w c)^[n + d] 0)) R := by
            rw [smul_comm, Pi.smul_apply, smul_eq_mul]
        _ ≤ (bd : ℝ≥0∞) ^ d * (bd * (1 - (markGenFun w c)^[n + d + 1] 0 R)) := by
            gcongr
            rw [iterate_succ_markGenFun_zero (fun R => (hw R).le)]
            exact markMeanKernel_smul_le_mul_one_sub_markGenFun_one_sub hw hbd
              (fun S => tsub_le_self) R
        _ = _ := by rw [← add_assoc]; ring

/-- **The lower bound**: for probability rows with generating map `f`, at a taboo gap at `o` with
convergence norm `ρ < 1` and count vectors of degree at most `bd`, at every type `R` that leads to
`o` some `c₁ > 0` has `c₁ ρ^n ≤ 1 − f^n(0)(R)` at every `n`. -/
theorem exists_mul_pow_le_one_sub_iterate_markGenFun_zero_of_hasTabooGap
    (hw : ∀ R, ∑' p, w R p = 1) {bd : ℕ} (hbd : ∀ R p, (c R p).degree ≤ bd) {o : V}
    (h : (markMeanKernel w c).HasTabooGap o) (hρ1 : convergenceNorm (markMeanKernel w c) o < 1)
    {R : V} {d : ℕ} (hR : (markMeanKernel w c ^ d) R o ≠ 0) :
    ∃ c₁ : ℝ≥0∞, c₁ ≠ 0 ∧ ∀ n, c₁ * convergenceNorm (markMeanKernel w c) o ^ n ≤
      1 - (markGenFun w c)^[n] 0 R := by
  obtain ⟨c₁, hc₁, hlow⟩ :=
    exists_mul_pow_le_one_sub_iterate_markGenFun_zero_self_of_hasTabooGap hw hbd h hρ1
  have hb : ∀ R p, (c R p).degree ≤ bd + 1 := fun R p => (hbd R p).trans (Nat.le_succ bd)
  have hb0 : ((bd + 1 : ℕ) : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero _ (by simp)
  have hbt : ((bd + 1 : ℕ) : ℝ≥0∞) ^ d ≠ ⊤ := by finiteness
  refine ⟨(((bd + 1 : ℕ) : ℝ≥0∞) ^ d)⁻¹ * ((markMeanKernel w c ^ d) R o * c₁),
    mul_ne_zero (ENNReal.inv_ne_zero.2 hbt) (mul_ne_zero hR hc₁), fun n => ?_⟩
  have h1 : (markMeanKernel w c ^ d) R o * (1 - (markGenFun w c)^[n] 0 o) ≤
      ((bd + 1 : ℕ) : ℝ≥0∞) ^ d * (1 - (markGenFun w c)^[n + d] 0 R) := by
    refine le_trans ?_ (pow_smul_one_sub_iterate_le_mul hw hb n d R)
    rw [smul_apply]
    exact ENNReal.le_tsum (f := fun S => (markMeanKernel w c ^ d) R S *
      (1 - (markGenFun w c)^[n] 0) S) o
  calc _ = (((bd + 1 : ℕ) : ℝ≥0∞) ^ d)⁻¹ * ((markMeanKernel w c ^ d) R o *
          (c₁ * convergenceNorm (markMeanKernel w c) o ^ n)) := by ring
    _ ≤ (((bd + 1 : ℕ) : ℝ≥0∞) ^ d)⁻¹ *
          (((bd + 1 : ℕ) : ℝ≥0∞) ^ d * (1 - (markGenFun w c)^[n + d] 0 R)) :=
        mul_le_mul' le_rfl ((mul_le_mul' le_rfl (hlow n)).trans h1)
    _ = 1 - (markGenFun w c)^[n + d] 0 R := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hb0 hbt, one_mul]
    _ ≤ _ := one_sub_iterate_markGenFun_zero_anti R (Nat.le_add_right n d)

end MultitypeGaltonWatson
