/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.RingTheory.PowerSeries.Basic
import PricedGrammars.Classical.Analysis.ENNRealSeries

/-!
# Power series with coefficients in `[0, ∞]`

Mathlib's `PowerSeries ℝ≥0∞` is a commutative semiring with the Cauchy product. This module adds
what a nonnegative series needs: its value `∑' n, aₙ * z ^ n ∈ [0, ∞]` at every `z ∈ [0, ∞]`, its
radius of convergence (Cauchy–Hadamard), and the renewal series `u = 1 + f * u` of a series `f`.
Every sum exists in `[0, ∞]`, so evaluation is additive and multiplicative with no hypothesis, and
monotone convergence makes it continuous from below in `z`.

## Main definitions

* `PowerSeries.evalENNReal a z` — the value `∑' n, coeff n a * z ^ n`.
* `PowerSeries.coeffGrowthRate a` — `limsup_n (coeff n a) ^ (1 / n)`, the growth rate of the
  coefficients (the inverse radius).
* `PowerSeries.radiusENNReal a` — the radius of convergence `(coeffGrowthRate a)⁻¹`.
* `PowerSeries.ConvergesAtRadius a` — the series has a finite value at its radius.
* `PowerSeries.renewalSeries f` — the renewal series `∑ k, f ^ k`, coefficient by coefficient.

## Main results

* `PowerSeries.evalENNReal_add`, `PowerSeries.evalENNReal_mul`, `PowerSeries.evalENNReal_pow`,
  `PowerSeries.evalENNReal_one` — evaluation is a semiring map at every `z`, with no hypothesis
  (the Cauchy product formula in `[0, ∞]`, `ENNReal.tsum_mul_tsum_eq_tsum_sum_antidiagonal`).
* `PowerSeries.evalENNReal_mono_left`, `PowerSeries.evalENNReal_mono_right` — monotone in the
  coefficients and in `z`; `PowerSeries.evalENNReal_zero_right` — the value at `0` is `coeff 0`.
* `PowerSeries.evalENNReal_iSup` — continuity from below: the value at the supremum of a
  monotone family of points is the supremum of the values (so the value at the radius is the
  limit of the values below it, finite or `∞`).
* `PowerSeries.evalENNReal_ne_top_of_lt_radiusENNReal` — below the radius the value is finite,
  for finite coefficients; `PowerSeries.evalENNReal_eq_top_of_radiusENNReal_lt` — above the
  radius it is `∞`, with no hypothesis (Cauchy–Hadamard, nonnegative form).
* `PowerSeries.min_le_radiusENNReal_mul` — the radius of a product is at least the smaller
  radius, for finite coefficients.
* `PowerSeries.renewalSeries_eq_one_add_mul` — `u = 1 + f * u`, with no hypothesis;
  `PowerSeries.eq_renewalSeries_of_eq_one_add_mul` — it is the only solution when
  `coeff 0 f = 0`.
* `PowerSeries.evalENNReal_renewalSeries` — `u(z) = ∑' k, f(z) ^ k`, which is `(1 - f(z))⁻¹`
  (`PowerSeries.evalENNReal_renewalSeries_eq_inv`);
  `PowerSeries.evalENNReal_renewalSeries_eq_top_iff` — `u(z) = ∞` iff `1 ≤ f(z)`;
  `PowerSeries.evalENNReal_renewalSeries_mul_sub` — `u(z) * (1 - f(z)) = 1` when `f(z) < 1`.
* `PowerSeries.radiusENNReal_renewalSeries` — for `coeff 0 f = 0` and finite coefficients, the
  radius of `u` is the infimum of the `z` with `1 ≤ f(z)` (it is at most the radius of `f`, because
  `f(z) = ∞` beyond it, and it need not be attained).

## Modeling decisions

* The carrier is Mathlib's `PowerSeries ℝ≥0∞`: the algebra (Cauchy product, powers, `mk`,
  `coeff`) comes for free, and only evaluation and the radius are added.
* `x ^ (1 / n : ℝ)` is the real power in `[0, ∞]`; at `n = 0` the exponent is `0` and the term is
  `1`, which does not change a `limsup`. The radius is `(coeffGrowthRate a)⁻¹`, with `0⁻¹ = ∞` and
  `∞⁻¹ = 0`.
* The renewal series is defined for every `f`, with coefficients `∑' k, coeff n (f ^ k)` in
  `[0, ∞]`; when `coeff 0 f = 0` each is a finite sum.

## Scope

* Finiteness below the radius needs finite coefficients: one infinite coefficient makes every
  positive value infinite while the `limsup` ignores it (`coeff 1 a = ∞`, the others `0`, has
  radius `∞`).
* At the radius itself either value occurs; no criterion is given. No analytic continuation,
  no Abel summation with signs, no complex argument.

## References

W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed., Wiley
1968, ch. XIII (renewal sequences); E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd
ed., Springer 1981, ch. 6.

## Tags

power series, nonnegative coefficients, radius of convergence, Cauchy–Hadamard, Pringsheim,
renewal sequence

-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter

namespace ENNReal

/-- **The Cauchy product formula in `[0, ∞]`**, with no hypothesis. -/
theorem tsum_mul_tsum_eq_tsum_sum_antidiagonal (f g : ℕ → ℝ≥0∞) :
    (∑' n, f n) * (∑' n, g n) =
      ∑' n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f kl.1 * g kl.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod (f := fun p q => f p * g q),
    ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq,
    ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  exact Finset.sum_coe_sort (Finset.antidiagonal n) (fun kl => f kl.1 * g kl.2)

end ENNReal

namespace PowerSeries

/-! ## Evaluation -/

/-- The **value** of a series with coefficients in `[0, ∞]` at `z ∈ [0, ∞]`:
`∑' n, coeff n a * z ^ n`. -/
def evalENNReal (a : PowerSeries ℝ≥0∞) (z : ℝ≥0∞) : ℝ≥0∞ := ∑' n, coeff n a * z ^ n

theorem evalENNReal_apply (a : PowerSeries ℝ≥0∞) (z : ℝ≥0∞) :
    evalENNReal a z = ∑' n, coeff n a * z ^ n := rfl

/-- **The value at `0` is the constant coefficient** of the series. -/
theorem evalENNReal_zero_right (a : PowerSeries ℝ≥0∞) : evalENNReal a 0 = coeff 0 a := by
  rw [evalENNReal_apply, tsum_eq_single 0 fun n hn => by simp [hn]]
  simp

/-- **The value is nondecreasing in the point**: the value `a(z)` of a series with coefficients in
`[0, ∞]` grows with `z`. -/
theorem evalENNReal_mono_right (a : PowerSeries ℝ≥0∞) : Monotone (evalENNReal a) :=
  fun _ _ h => ENNReal.tsum_le_tsum fun _ => by gcongr

/-- **The value is monotone in the coefficients**: if `coeff n a ≤ coeff n b` for every `n`, then
the value of `a` at `z` is at most that of `b`. -/
theorem evalENNReal_mono_left {a b : PowerSeries ℝ≥0∞} (h : ∀ n, coeff n a ≤ coeff n b)
    (z : ℝ≥0∞) : evalENNReal a z ≤ evalENNReal b z :=
  ENNReal.tsum_le_tsum fun n => by gcongr; exact h n

/-- **Evaluation is additive**: the value of `a + b` at `z ∈ [0, ∞]` is the sum of the values of `a`
and `b`. -/
theorem evalENNReal_add (a b : PowerSeries ℝ≥0∞) (z : ℝ≥0∞) :
    evalENNReal (a + b) z = evalENNReal a z + evalENNReal b z := by
  simp only [evalENNReal_apply, map_add, add_mul, ENNReal.tsum_add]

/-- **The series `1` has the value `1`** at every `z ∈ [0, ∞]`. -/
theorem evalENNReal_one (z : ℝ≥0∞) : evalENNReal 1 z = 1 := by
  rw [evalENNReal_apply, tsum_eq_single 0 fun n hn => by simp [coeff_one, hn]]
  simp

/-- **Evaluation is multiplicative** (Cauchy product), with no hypothesis. -/
theorem evalENNReal_mul (a b : PowerSeries ℝ≥0∞) (z : ℝ≥0∞) :
    evalENNReal (a * b) z = evalENNReal a z * evalENNReal b z := by
  rw [evalENNReal_apply, evalENNReal_apply, evalENNReal_apply,
    ENNReal.tsum_mul_tsum_eq_tsum_sum_antidiagonal]
  refine tsum_congr fun n => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.mem_antidiagonal] at hkl
  rw [← hkl, pow_add]
  ring

/-- **The value of a power** `a ^ k` at `z ∈ [0, ∞]` is the `k`-th power of the value of `a`. -/
theorem evalENNReal_pow (a : PowerSeries ℝ≥0∞) (k : ℕ) (z : ℝ≥0∞) :
    evalENNReal (a ^ k) z = evalENNReal a z ^ k := by
  induction k with
  | zero => simp [evalENNReal_one]
  | succ k ih => rw [pow_succ, evalENNReal_mul, ih, pow_succ]

/-- **Continuity from below**: the value at the supremum of a monotone family of points is the
supremum of the values. -/
theorem evalENNReal_iSup {κ : Type*} [Preorder κ] [IsDirectedOrder κ] [Nonempty κ]
    (a : PowerSeries ℝ≥0∞) {z : κ → ℝ≥0∞} (hz : Monotone z) :
    evalENNReal a (⨆ k, z k) = ⨆ k, evalENNReal a (z k) := by
  simp only [evalENNReal_apply, ENNReal.iSup_pow, ENNReal.mul_iSup]
  exact ENNReal.tsum_iSup_of_monotone fun n k l hkl => by gcongr; exact hz hkl

/-! ## The radius -/

/-- The **growth rate of the coefficients**, `limsup_n (coeff n a) ^ (1 / n)` (Cauchy–Hadamard). -/
def coeffGrowthRate (a : PowerSeries ℝ≥0∞) : ℝ≥0∞ :=
  limsup (fun n : ℕ => coeff n a ^ (1 / (n : ℝ))) atTop

/-- The **radius of convergence** `(coeffGrowthRate a)⁻¹` of a series with coefficients in
`[0, ∞]`. -/
def radiusENNReal (a : PowerSeries ℝ≥0∞) : ℝ≥0∞ := (coeffGrowthRate a)⁻¹

/-- The series **converges at its radius**: its value there is finite. At radius `0` (growth rate
`∞`) this says only that `coeff 0 a` is finite; at radius `∞` (growth rate `0`) it says that the
value at `∞` is finite, which holds exactly when every coefficient past the first is `0` and the
first is finite. -/
def ConvergesAtRadius (a : PowerSeries ℝ≥0∞) : Prop := evalENNReal a (radiusENNReal a) ≠ ⊤

/-- **Below the radius the value is finite** (Cauchy–Hadamard), for finite coefficients. -/
theorem evalENNReal_ne_top_of_lt_radiusENNReal {a : PowerSeries ℝ≥0∞}
    (ha : ∀ n, coeff n a ≠ ⊤) {z : ℝ≥0∞} (hz : z < radiusENNReal a) : evalENNReal a z ≠ ⊤ := by
  rw [radiusENNReal, ENNReal.lt_inv_iff_lt_inv] at hz
  obtain ⟨r, hLr, hrz⟩ := exists_between hz
  have hztop : z ≠ ⊤ := by
    rintro rfl
    simp at hrz
  have hrz1 : r * z < 1 := ENNReal.mul_lt_of_lt_div (by rwa [one_div])
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hLr)
  have hbound : ∀ n, N + 1 ≤ n → coeff n a * z ^ n ≤ (r * z) ^ n := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    rw [mul_pow]
    gcongr
    calc coeff n a = (coeff n a ^ (1 / (n : ℝ))) ^ n := by
          rw [one_div, ENNReal.rpow_inv_natCast_pow hn0]
      _ ≤ r ^ n := by gcongr; exact (hN n (by omega)).le
  rw [evalENNReal_apply, ← ENNReal.summable.sum_add_tsum_nat_add' (k := N + 1)]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun n _ =>
    ENNReal.mul_ne_top (ha n) (ENNReal.pow_ne_top hztop), ?_⟩
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => hbound (n + N + 1) (by omega))
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n =>
    pow_le_pow_of_le_one zero_le hrz1.le (Nat.le_add_right n (N + 1)))
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hrz1).ne'

/-- **Above the radius the value is `∞`** (Cauchy–Hadamard), with no hypothesis. -/
theorem evalENNReal_eq_top_of_radiusENNReal_lt {a : PowerSeries ℝ≥0∞} {z : ℝ≥0∞}
    (hz : radiusENNReal a < z) : evalENNReal a z = ⊤ := by
  rw [radiusENNReal, ENNReal.inv_lt_iff_inv_lt] at hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hfreq : ∃ᶠ n in atTop, 1 ≤ coeff n a * z ^ n := by
    refine ((frequently_lt_of_lt_limsup (by isBoundedDefault) hz).and_eventually
      (eventually_ge_atTop 1)).mono ?_
    rintro n ⟨hn, hn1⟩
    have hn0 : n ≠ 0 := by omega
    have hlt : z⁻¹ ^ n < coeff n a := by
      calc z⁻¹ ^ n < (coeff n a ^ (1 / (n : ℝ))) ^ n := by gcongr
        _ = coeff n a := by rw [one_div, ENNReal.rpow_inv_natCast_pow hn0]
    rcases eq_or_ne z ⊤ with rfl | hztop
    · have hne : coeff n a ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
      rw [ENNReal.top_pow hn0, ENNReal.mul_top hne]
      exact le_top
    · calc (1 : ℝ≥0∞) = z⁻¹ ^ n * z ^ n := by
            rw [← mul_pow, ENNReal.inv_mul_cancel hz0 hztop, one_pow]
        _ ≤ coeff n a * z ^ n := by gcongr
  by_contra hne
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hne
  obtain ⟨n, hn1, hnlt⟩ := (hfreq.and_eventually
    (ht.eventually (gt_mem_nhds one_pos))).exists
  exact absurd hn1 (not_le.2 hnlt)

theorem le_radiusENNReal_of_evalENNReal_ne_top {a : PowerSeries ℝ≥0∞} {z : ℝ≥0∞}
    (h : evalENNReal a z ≠ ⊤) : z ≤ radiusENNReal a :=
  not_lt.1 fun hlt => h (evalENNReal_eq_top_of_radiusENNReal_lt hlt)

theorem radiusENNReal_le_of_evalENNReal_eq_top {a : PowerSeries ℝ≥0∞}
    (ha : ∀ n, coeff n a ≠ ⊤) {z : ℝ≥0∞} (h : evalENNReal a z = ⊤) : radiusENNReal a ≤ z :=
  not_lt.1 fun hlt => evalENNReal_ne_top_of_lt_radiusENNReal ha hlt h

/-- **The radius of a product** is at least the smaller of the two radii, for finite
coefficients. -/
theorem min_le_radiusENNReal_mul {a b : PowerSeries ℝ≥0∞} (ha : ∀ n, coeff n a ≠ ⊤)
    (hb : ∀ n, coeff n b ≠ ⊤) :
    min (radiusENNReal a) (radiusENNReal b) ≤ radiusENNReal (a * b) := by
  refine le_of_forall_lt_imp_le_of_dense fun z hz => le_radiusENNReal_of_evalENNReal_ne_top ?_
  rw [evalENNReal_mul]
  exact ENNReal.mul_ne_top (evalENNReal_ne_top_of_lt_radiusENNReal ha (lt_min_iff.1 hz).1)
    (evalENNReal_ne_top_of_lt_radiusENNReal hb (lt_min_iff.1 hz).2)

/-! ## The renewal series -/

/-- The **renewal series** of `f`: `∑ k, f ^ k`, coefficient by coefficient in `[0, ∞]` (the
renewal sequence `u = 1 / (1 - f)`). -/
def renewalSeries (f : PowerSeries ℝ≥0∞) : PowerSeries ℝ≥0∞ := mk fun n => ∑' k, coeff n (f ^ k)

theorem coeff_renewalSeries (f : PowerSeries ℝ≥0∞) (n : ℕ) :
    coeff n (renewalSeries f) = ∑' k, coeff n (f ^ k) := coeff_mk _ _

/-- **The renewal equation** `u = 1 + f * u`, with no hypothesis. -/
theorem renewalSeries_eq_one_add_mul (f : PowerSeries ℝ≥0∞) :
    renewalSeries f = 1 + f * renewalSeries f := by
  ext n
  rw [map_add, coeff_renewalSeries, coeff_mul]
  simp_rw [coeff_renewalSeries, ← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, tsum_eq_zero_add' ENNReal.summable,
    pow_zero]
  congr 1
  refine tsum_congr fun k => ?_
  rw [pow_succ', coeff_mul]

/-- **Uniqueness**: when `coeff 0 f = 0`, the renewal series is the only solution of
`u = 1 + f * u`. -/
theorem eq_renewalSeries_of_eq_one_add_mul {f u : PowerSeries ℝ≥0∞} (hf : coeff 0 f = 0)
    (hu : u = 1 + f * u) : u = renewalSeries f := by
  have hv := renewalSeries_eq_one_add_mul f
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hu, hv, map_add, map_add, coeff_mul, coeff_mul]
    congr 1
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.mem_antidiagonal] at hkl
    rcases Nat.eq_zero_or_pos kl.1 with h0 | hpos
    · rw [h0, hf, zero_mul, zero_mul]
    · rw [ih kl.2 (by omega)]

theorem coeff_pow_eq_zero_of_lt {f : PowerSeries ℝ≥0∞} (hf : coeff 0 f = 0) {n k : ℕ}
    (h : n < k) : coeff n (f ^ k) = 0 := by
  have hX : X ∣ f := X_dvd_iff.2 (by rwa [← coeff_zero_eq_constantCoeff_apply])
  exact X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd hX k) n h

theorem coeff_pow_ne_top {f : PowerSeries ℝ≥0∞} (hf : ∀ n, coeff n f ≠ ⊤) (k n : ℕ) :
    coeff n (f ^ k) ≠ ⊤ := by
  induction k generalizing n with
  | zero => rw [pow_zero, coeff_one]; split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ', coeff_mul]
    exact ENNReal.sum_ne_top.2 fun kl _ => ENNReal.mul_ne_top (hf _) (ih _)

/-- For `coeff 0 f = 0` and finite coefficients, the renewal series has finite coefficients. -/
theorem coeff_renewalSeries_ne_top {f : PowerSeries ℝ≥0∞} (hf0 : coeff 0 f = 0)
    (hf : ∀ n, coeff n f ≠ ⊤) (n : ℕ) : coeff n (renewalSeries f) ≠ ⊤ := by
  rw [coeff_renewalSeries, tsum_eq_sum (s := Finset.range (n + 1)) fun k hk =>
    coeff_pow_eq_zero_of_lt hf0 (by simp at hk; omega)]
  exact ENNReal.sum_ne_top.2 fun k _ => coeff_pow_ne_top hf k n

/-- **The value of the renewal series** is the geometric series of the value of `f`:
`u(z) = ∑' k, f(z) ^ k`, with no hypothesis. -/
theorem evalENNReal_renewalSeries (f : PowerSeries ℝ≥0∞) (z : ℝ≥0∞) :
    evalENNReal (renewalSeries f) z = ∑' k, evalENNReal f z ^ k := by
  simp_rw [evalENNReal_apply, coeff_renewalSeries, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun k => evalENNReal_pow f k z

/-- The value of the renewal series as `(1 - f(z))⁻¹`, with the truncated subtraction of `[0, ∞]`:
`1 - f(z) = 0` when `1 ≤ f(z)`, and then the value is `0⁻¹ = ∞`. -/
theorem evalENNReal_renewalSeries_eq_inv (f : PowerSeries ℝ≥0∞) (z : ℝ≥0∞) :
    evalENNReal (renewalSeries f) z = (1 - evalENNReal f z)⁻¹ := by
  rw [evalENNReal_renewalSeries, ENNReal.tsum_geometric]

/-- The value of the renewal series is infinite exactly where `1 ≤ f(z)`. -/
theorem evalENNReal_renewalSeries_eq_top_iff (f : PowerSeries ℝ≥0∞) (z : ℝ≥0∞) :
    evalENNReal (renewalSeries f) z = ⊤ ↔ 1 ≤ evalENNReal f z := by
  rw [evalENNReal_renewalSeries_eq_inv, ENNReal.inv_eq_top, tsub_eq_zero_iff_le]

/-- Where `f(z) < 1`: `u(z) * (1 - f(z)) = 1`. -/
theorem evalENNReal_renewalSeries_mul_sub {f : PowerSeries ℝ≥0∞} {z : ℝ≥0∞}
    (h : evalENNReal f z < 1) : evalENNReal (renewalSeries f) z * (1 - evalENNReal f z) = 1 := by
  rw [evalENNReal_renewalSeries_eq_inv]
  exact ENNReal.inv_mul_cancel (tsub_pos_of_lt h).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)

/-- **The radius of the renewal series** is the infimum of the points `z` where `1 ≤ f(z)`, for
`coeff 0 f = 0` and finite coefficients. -/
theorem radiusENNReal_renewalSeries {f : PowerSeries ℝ≥0∞} (hf0 : coeff 0 f = 0)
    (hf : ∀ n, coeff n f ≠ ⊤) :
    radiusENNReal (renewalSeries f) = sInf {z | 1 ≤ evalENNReal f z} := by
  refine le_antisymm (le_sInf fun z hz => radiusENNReal_le_of_evalENNReal_eq_top
    (coeff_renewalSeries_ne_top hf0 hf) ((evalENNReal_renewalSeries_eq_top_iff f z).2 hz))
    (le_of_forall_lt_imp_le_of_dense fun z hz => le_radiusENNReal_of_evalENNReal_ne_top ?_)
  rw [Ne, evalENNReal_renewalSeries_eq_top_iff]
  exact fun h => absurd (sInf_le (show z ∈ {z | 1 ≤ evalENNReal f z} from h)) (not_le.2 hz)

end PowerSeries
