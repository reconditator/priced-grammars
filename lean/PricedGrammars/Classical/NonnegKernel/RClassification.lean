/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Classical.NonnegKernel.TabooSeries
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.GreenSupport

/-!
# Vere-Jones' classification: R-transience, R-recurrence, R-positivity

For a nonnegative kernel `K` on an arbitrary type `ι` and a state `o`, write `ρ` for the
convergence norm `NonnegKernel.convergenceNorm K o` and `R = ρ⁻¹` for the convergence parameter,
the radius of the transition series `P_oo(z) = ∑ n, (K ^ n) o o zⁿ`. By the renewal identity
`P_oo = 1 / (1 - F_oo)` (`NonnegKernel.transitionSeries_self_eq_renewalSeries`), the first-return
series satisfies `F_oo(R) ≤ 1`, with no hypothesis. Vere-Jones' classes: `K` is *R-transient* at
`o` when `P_oo(R) < ∞` and *R-recurrent* when `P_oo(R) = ∞`, which happens exactly when
`F_oo(R) = 1`; an R-recurrent state is *R-positive* or *R-null* according as its mean return time
`∑ n, n f_n Rⁿ` is finite or infinite. For an irreducible kernel R-transience and R-recurrence do
not depend on the state; the same for R-positivity and R-nullity is not proved here.

## Main definitions

* `NonnegKernel.IsRTransient K o`, `NonnegKernel.IsRRecurrent K o`.
* `NonnegKernel.meanReturnTime K o` — `∑' n, n * f_n * Rⁿ`.
* `NonnegKernel.IsRPositive K o`, `NonnegKernel.IsRNull K o`.

## Main results

* `NonnegKernel.pow_apply_self_rpow_le_convergenceNorm` — `((K ^ n) o o) ^ (1 / n) ≤ ρ` for
  `n ≠ 0`; `NonnegKernel.pow_apply_self_ne_top` — every `(K ^ n) o o` is finite when `ρ < ∞`.
* `NonnegKernel.evalENNReal_transitionSeries_self_ne_top_of_lt` — `P_oo(z) < ∞` for every
  `z < R`, with no hypothesis (in particular every `r > ρ` is transient: `∑ (K ^ n) o o r⁻ⁿ < ∞`).
* `NonnegKernel.evalENNReal_firstReturnSeries_le_one` — `F_oo(R) ≤ 1`, with no hypothesis.
* `NonnegKernel.isRRecurrent_iff` — R-recurrent iff `F_oo(R) = 1`; `NonnegKernel.isRTransient_iff`
  — R-transient iff `F_oo(R) < 1`.
* `NonnegKernel.IsRPositive.isRRecurrent`, `NonnegKernel.IsRNull.isRRecurrent`,
  `NonnegKernel.IsRRecurrent.isRPositive_or_isRNull`, `NonnegKernel.IsRPositive.not_isRNull`.
* `NonnegKernel.green_apply_self_ne_top_iff` — `green K o o < ∞ ↔ ρ < 1 ∨ (ρ = 1 ∧ R-transient)`,
  with no hypothesis.
* `NonnegKernel.IsIrreducible.convergenceNorm_ne_zero` — an irreducible kernel has `ρ > 0`.
* `NonnegKernel.IsIrreducible.isRTransient_iff`, `NonnegKernel.IsIrreducible.isRRecurrent_iff` —
  solidarity: R-transience does not depend on the state of an irreducible kernel.
* `NonnegKernel.IsIrreducible.green_eq_top_iff` — for an irreducible kernel one entry of the Green
  kernel is infinite iff every entry is.

## Modeling decisions

* The classes are defined at the convergence parameter `R = (convergenceNorm K o)⁻¹`, through the
  transition series and its radius (`PowerSeries.ConvergesAtRadius`). At `ρ = ∞` (`R = 0`) the
  state is R-transient (`P_oo(0) = 1`); at `ρ = 0` (`R = ∞`) the classes read the series at `∞`.
* The mean return time is a sum in `[0, ∞]`, defined for every kernel.

## Scope

* The renewal theorem (`(K ^ n) o o Rⁿ → 1 / μ`) and the solidarity of R-positivity are not
  proved here.

## References

D. Vere-Jones, *Geometric ergodicity in denumerable Markov chains*, Quart. J. Math. 13 (1962);
D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967);
E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, §6.1–6.3.

## Tags

nonnegative kernel, convergence parameter, R-transient, R-recurrent, R-positive, R-null

-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter PowerSeries

namespace PowerSeries

/-- A coefficientwise shifted domination passes to the values:
`c * coeff n b ≤ coeff (n + s) a` for all `n` gives `c * z ^ s * b(z) ≤ a(z)`. -/
theorem mul_pow_mul_evalENNReal_le {a b : PowerSeries ℝ≥0∞} {c : ℝ≥0∞} {s : ℕ}
    (h : ∀ n, c * coeff n b ≤ coeff (n + s) a) (z : ℝ≥0∞) :
    c * z ^ s * evalENNReal b z ≤ evalENNReal a z := by
  rw [evalENNReal_apply, evalENNReal_apply, ← ENNReal.tsum_mul_left]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective s)
    (fun m => coeff m a * z ^ m))
  refine ENNReal.tsum_le_tsum fun n => ?_
  calc c * z ^ s * (coeff n b * z ^ n) = c * coeff n b * z ^ (n + s) := by ring
    _ ≤ coeff (n + s) a * z ^ (n + s) := by gcongr; exact h n

end PowerSeries

namespace NonnegKernel

variable {ι : Type*}

/-! ## Return masses and the convergence norm -/

theorem pow_apply_self_pow_le (K : NonnegKernel ι) (o : ι) (m k : ℕ) :
    (K ^ m) o o ^ k ≤ (K ^ (m * k)) o o := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_add, mul_one, pow_add, mul_apply]
    calc (K ^ m) o o ^ k * (K ^ m) o o ≤ (K ^ (m * k)) o o * (K ^ m) o o := by gcongr
      _ ≤ _ := ENNReal.le_tsum (f := fun l => (K ^ (m * k)) o l * (K ^ m) l o) o

/-- Every return mass bounds the convergence norm from below: `((K ^ m) o o) ^ (1 / m) ≤ ρ`. -/
theorem pow_apply_self_rpow_le_convergenceNorm (K : NonnegKernel ι) (o : ι) {m : ℕ}
    (hm : m ≠ 0) : (K ^ m) o o ^ (1 / (m : ℝ)) ≤ convergenceNorm K o := by
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [frequently_atTop]
  intro N
  refine ⟨m * (N + 1), by nlinarith [Nat.pos_of_ne_zero hm], ?_⟩
  have hk : (N + 1 : ℕ) ≠ 0 := by omega
  calc (K ^ m) o o ^ (1 / (m : ℝ)) = ((K ^ m) o o ^ (N + 1)) ^ (1 / ((m * (N + 1) : ℕ) : ℝ)) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        push_cast
        field_simp
    _ ≤ (K ^ (m * (N + 1))) o o ^ (1 / ((m * (N + 1) : ℕ) : ℝ)) :=
        ENNReal.rpow_le_rpow (pow_apply_self_pow_le K o m (N + 1)) (by positivity)

/-- Where the convergence norm is finite, every return mass is finite. -/
theorem pow_apply_self_ne_top {K : NonnegKernel ι} {o : ι} (h : convergenceNorm K o ≠ ⊤)
    (n : ℕ) : (K ^ n) o o ≠ ⊤ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  intro htop
  have := pow_apply_self_rpow_le_convergenceNorm K o hn
  rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at this
  exact h (top_le_iff.1 this)

/-- **Below the radius the transition series is finite**: `P_oo(z) < ∞` for `z < R`, with no
hypothesis. -/
theorem evalENNReal_transitionSeries_self_ne_top_of_lt (K : NonnegKernel ι) (o : ι)
    {z : ℝ≥0∞} (hz : z < (convergenceNorm K o)⁻¹) : evalENNReal (transitionSeries K o o) z ≠ ⊤ := by
  have hρ : convergenceNorm K o ≠ ⊤ := by
    rintro h
    rw [h, ENNReal.inv_top] at hz
    exact absurd hz (not_lt.2 zero_le)
  refine evalENNReal_ne_top_of_lt_radiusENNReal (fun n => ?_) ?_
  · rw [coeff_transitionSeries]; exact pow_apply_self_ne_top hρ n
  · rwa [radiusENNReal_transitionSeries]

/-- Below the radius the first-return series is below one. -/
theorem evalENNReal_firstReturnSeries_lt_one (K : NonnegKernel ι) (o : ι) {z : ℝ≥0∞}
    (hz : z < (convergenceNorm K o)⁻¹) : evalENNReal (firstReturnSeries K o) z < 1 := by
  by_contra h
  have h1 := (evalENNReal_renewalSeries_eq_top_iff _ z).2 (not_lt.1 h)
  rw [← transitionSeries_self_eq_renewalSeries] at h1
  exact evalENNReal_transitionSeries_self_ne_top_of_lt K o hz h1

/-- **The first-return bound** `F_oo(R) ≤ 1`, with no hypothesis. -/
theorem evalENNReal_firstReturnSeries_le_one (K : NonnegKernel ι) (o : ι) :
    evalENNReal (firstReturnSeries K o) (convergenceNorm K o)⁻¹ ≤ 1 := by
  set R := (convergenceNorm K o)⁻¹ with hR
  rcases eq_or_ne R 0 with h0 | h0
  · rw [h0, evalENNReal_zero_right, firstReturnSeries, coeff_zero_firstPassageSeries]
    exact zero_le
  have hne : Nonempty (Set.Iio R) := ⟨⟨0, pos_iff_ne_zero.2 h0⟩⟩
  have hsup : (⨆ z : Set.Iio R, (z : ℝ≥0∞)) = R := by
    rw [← sSup_eq_iSup']
    exact isLUB_Iio.sSup_eq
  rw [← hsup, evalENNReal_iSup _ (z := fun z : Set.Iio R => (z : ℝ≥0∞)) (fun a b hab => hab)]
  exact iSup_le fun z => (evalENNReal_firstReturnSeries_lt_one K o z.2).le

/-! ## The classes -/

/-- `K` is **R-transient** at `o`: the transition series converges at its radius,
`∑ n, (K ^ n) o o Rⁿ < ∞`. -/
def IsRTransient (K : NonnegKernel ι) (o : ι) : Prop := (transitionSeries K o o).ConvergesAtRadius

/-- `K` is **R-recurrent** at `o`: `∑ n, (K ^ n) o o Rⁿ = ∞`. -/
def IsRRecurrent (K : NonnegKernel ι) (o : ι) : Prop := ¬ IsRTransient K o

theorem isRTransient_iff_evalENNReal (K : NonnegKernel ι) (o : ι) :
    IsRTransient K o ↔ evalENNReal (transitionSeries K o o) (convergenceNorm K o)⁻¹ ≠ ⊤ := by
  rw [IsRTransient, ConvergesAtRadius, radiusENNReal_transitionSeries]

/-- R-transient iff the first-return series at `R` is below one. -/
theorem isRTransient_iff (K : NonnegKernel ι) (o : ι) :
    IsRTransient K o ↔ evalENNReal (firstReturnSeries K o) (convergenceNorm K o)⁻¹ < 1 := by
  rw [isRTransient_iff_evalENNReal, transitionSeries_self_eq_renewalSeries, Ne,
    evalENNReal_renewalSeries_eq_top_iff, not_le]

/-- **R-recurrent iff the first-return series at `R` is one.** -/
theorem isRRecurrent_iff (K : NonnegKernel ι) (o : ι) :
    IsRRecurrent K o ↔ evalENNReal (firstReturnSeries K o) (convergenceNorm K o)⁻¹ = 1 := by
  rw [IsRRecurrent, isRTransient_iff, not_lt]
  exact ⟨fun h => le_antisymm (evalENNReal_firstReturnSeries_le_one K o) h, fun h => h.ge⟩

/-- The **mean return time at the convergence parameter** `R` (weights `Rⁿ`):
`∑' n, n * f_n * Rⁿ`, with `f_n` the first-return coefficients; it is the mean return time of a
stochastic kernel only when `R = 1`. -/
def meanReturnTime (K : NonnegKernel ι) (o : ι) : ℝ≥0∞ :=
  ∑' n : ℕ, (n : ℝ≥0∞) * coeff n (firstReturnSeries K o) * (convergenceNorm K o)⁻¹ ^ n

/-- `K` is **R-positive** at `o`: R-recurrent with finite mean return time. -/
def IsRPositive (K : NonnegKernel ι) (o : ι) : Prop := IsRRecurrent K o ∧ meanReturnTime K o ≠ ⊤

/-- `K` is **R-null** at `o`: R-recurrent with infinite mean return time. -/
def IsRNull (K : NonnegKernel ι) (o : ι) : Prop := IsRRecurrent K o ∧ meanReturnTime K o = ⊤

/-- **R-positivity implies R-recurrence**: a kernel R-positive at `o` is R-recurrent at `o`. -/
theorem IsRPositive.isRRecurrent {K : NonnegKernel ι} {o : ι} (h : IsRPositive K o) :
    IsRRecurrent K o := h.1

/-- **R-nullity implies R-recurrence**: a kernel R-null at `o` is R-recurrent at `o`. -/
theorem IsRNull.isRRecurrent {K : NonnegKernel ι} {o : ι} (h : IsRNull K o) :
    IsRRecurrent K o := h.1

/-- **The R-recurrent dichotomy**: a kernel R-recurrent at `o` is R-positive or R-null at `o`. -/
theorem IsRRecurrent.isRPositive_or_isRNull {K : NonnegKernel ι} {o : ι} (h : IsRRecurrent K o) :
    IsRPositive K o ∨ IsRNull K o := by
  by_cases hm : meanReturnTime K o = ⊤
  · exact Or.inr ⟨h, hm⟩
  · exact Or.inl ⟨h, hm⟩

/-- **R-positivity excludes R-nullity**: a kernel R-positive at `o` is not R-null at `o`. -/
theorem IsRPositive.not_isRNull {K : NonnegKernel ι} {o : ι} (h : IsRPositive K o) :
    ¬ IsRNull K o := fun h' => h.2 h'.2

/-! ## The Green kernel at `(o, o)` -/

/-- **Finiteness of the Green kernel at `(o, o)`**: `green K o o < ∞` iff `ρ < 1`, or `ρ = 1` and
`K` is R-transient at `o`; with no hypothesis. -/
theorem green_apply_self_ne_top_iff (K : NonnegKernel ι) (o : ι) :
    green K o o ≠ ⊤ ↔ convergenceNorm K o < 1 ∨ (convergenceNorm K o = 1 ∧ IsRTransient K o) := by
  rw [← evalENNReal_transitionSeries_one]
  rcases lt_trichotomy (convergenceNorm K o) 1 with h | h | h
  · simp only [h, true_or, iff_true]
    exact evalENNReal_transitionSeries_self_ne_top_of_lt K o (ENNReal.one_lt_inv.2 h)
  · simp only [h, lt_irrefl, true_and, false_or, isRTransient_iff_evalENNReal, inv_one]
  · simp only [not_lt.2 h.le, h.ne', false_and, or_false, iff_false, not_not]
    refine evalENNReal_eq_top_of_radiusENNReal_lt ?_
    rw [radiusENNReal_transitionSeries]
    exact ENNReal.inv_lt_one.2 h

/-! ## Irreducible kernels -/

/-- An irreducible kernel has a positive convergence norm. -/
theorem IsIrreducible.convergenceNorm_ne_zero {K : NonnegKernel ι} (hK : K.IsIrreducible)
    (o : ι) : convergenceNorm K o ≠ 0 := by
  obtain ⟨j, hoj, hjo⟩ := Relation.TransGen.head'_iff.1 (hK o o)
  obtain ⟨a, ha⟩ := (exists_pow_apply_ne_zero_iff K j o).2 hjo
  have hpos : (K ^ (a + 1)) o o ≠ 0 := by
    intro h0
    have hle : K o j * (K ^ a) j o ≤ (K ^ (a + 1)) o o := by
      rw [pow_succ', mul_apply]
      exact ENNReal.le_tsum (f := fun l => K o l * (K ^ a) l o) j
    rw [h0, nonpos_iff_eq_zero] at hle
    exact mul_ne_zero hoj ha hle
  intro h
  have := pow_apply_self_rpow_le_convergenceNorm K o (m := a + 1) (by omega)
  rw [h, nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff] at this
  rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact hpos h1
  · exact absurd h2 (not_lt.2 (by positivity))

/-- A loop `i → j → j → i` in front of the return masses at `j`, coefficientwise. -/
theorem coeff_transitionSeries_ge (K : NonnegKernel ι) (a b : ℕ) (i j : ι) (n : ℕ) :
    (K ^ a) i j * (K ^ b) j i * coeff n (transitionSeries K j j) ≤
      coeff (n + (a + b)) (transitionSeries K i i) := by
  rw [coeff_transitionSeries, coeff_transitionSeries]
  exact pow_apply_mul_le_pow_add_apply K a b n i j

/-- **Solidarity**: R-transience of an irreducible kernel does not depend on the state. -/
theorem IsIrreducible.isRTransient_iff {K : NonnegKernel ι} (hK : K.IsIrreducible) (i j : ι) :
    IsRTransient K i ↔ IsRTransient K j := by
  have key : ∀ i j, IsRTransient K i → IsRTransient K j := fun i j hi => by
    rw [isRTransient_iff_evalENNReal] at hi ⊢
    rw [hK.convergenceNorm_eq j i]
    set z := (convergenceNorm K i)⁻¹
    rcases eq_or_ne z 0 with hz | hz
    · rw [hz, evalENNReal_zero_right, coeff_transitionSeries]; simp
    obtain ⟨a, ha⟩ := hK.exists_pow_apply_ne_zero i j
    obtain ⟨b, hb⟩ := hK.exists_pow_apply_ne_zero j i
    intro htop
    have h := PowerSeries.mul_pow_mul_evalENNReal_le (coeff_transitionSeries_ge K a b i j) z
    rw [htop, ENNReal.mul_top (mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero _ hz)),
      top_le_iff] at h
    exact hi h
  exact ⟨key i j, key j i⟩

/-- **Solidarity of R-recurrence**: an irreducible kernel is R-recurrent at one state exactly when
it is at another. -/
theorem IsIrreducible.isRRecurrent_iff {K : NonnegKernel ι} (hK : K.IsIrreducible) (i j : ι) :
    IsRRecurrent K i ↔ IsRRecurrent K j :=
  not_congr (hK.isRTransient_iff i j)

/-- The Green kernel dominates a path in front and a path behind. -/
theorem pow_apply_mul_green_mul_pow_apply_le (K : NonnegKernel ι) (a b : ℕ) (i j k l : ι) :
    (K ^ a) i j * green K j k * (K ^ b) k l ≤ green K i l := by
  rw [green_apply, green_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => a + n + b)
    (by intro m n h; simp only at h; omega) (fun m => (K ^ m) i l))
  refine ENNReal.tsum_le_tsum fun n => ?_
  calc (K ^ a) i j * (K ^ n) j k * (K ^ b) k l = (K ^ a) i j * ((K ^ n) j k * (K ^ b) k l) := by
        ring
    _ ≤ (K ^ a) i j * (K ^ n * K ^ b) j l := by
        gcongr
        rw [mul_apply]
        exact ENNReal.le_tsum (f := fun m => (K ^ n) j m * (K ^ b) m l) k
    _ ≤ (K ^ a * (K ^ n * K ^ b)) i l := by
        rw [mul_apply]
        exact ENNReal.le_tsum (f := fun m => (K ^ a) i m * (K ^ n * K ^ b) m l) j
    _ = (K ^ (a + n + b)) i l := by rw [pow_add, pow_add, mul_assoc]

/-- For an irreducible kernel, one entry of the Green kernel is infinite iff every entry is. -/
theorem IsIrreducible.green_eq_top_iff {K : NonnegKernel ι} (hK : K.IsIrreducible)
    (i j k l : ι) : green K i j = ⊤ ↔ green K k l = ⊤ := by
  have key : ∀ i j k l, green K i j = ⊤ → green K k l = ⊤ := fun i j k l h => by
    obtain ⟨a, ha⟩ := hK.exists_pow_apply_ne_zero k i
    obtain ⟨b, hb⟩ := hK.exists_pow_apply_ne_zero j l
    have := pow_apply_mul_green_mul_pow_apply_le K a b k i j l
    rw [h, ENNReal.mul_top ha, ENNReal.top_mul hb, top_le_iff] at this
    exact this
  exact ⟨key i j k l, key k l i j⟩

end NonnegKernel
