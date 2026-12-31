/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ProductOfSmallSteps

/-!
# The constant `e^{θ−1}` of the rule cut is sharp from an upper bound to a lower one

An upper cut-output bound `θ` at a solved charge of the grammar gives the lower cut-output bound
`e^{θ−1}` at the partner solved charge of the rule cut. No smaller function of `θ` does. On the
pass/stop chain `R_i → a | ⟨R_{i+1}⟩` cut the stop at the first `n` levels. With the value `1/q` at
those levels before the cut, each stop is drawn with probability `1 − 1/q`, so that `θ` multiplies
by `q` at each level and is `q^n = t` at `R_0`. After the cut the values grow along the levels, the
cut stop would be drawn more, and a lower bound multiplies by `1 + (q − 1)y` with `y` near
`1, q, q², …`. The product approaches `e^{t−1}` as the levels are refined.

## Main results

* `CountableSkeleton.RuleCutSharpConstantWitness.exists_isUpperCutOutputBound_lt` — for every
  `t > 1` and every `b < e^{t−1}` there are a positive charge, unnormalised shares and kept sets on
  the pass/stop chain, a solved charge `x` of the grammar and one `y` of the rule cut, and an upper
  cut-output bound `θ` at `x`, finite and tending to one along the rules, with `x ≤ y ≤ θ·x` and
  `θ(R_0) = t`, such that every lower cut-output bound at `y` exceeds `b` at `R_0`.

## Modeling decisions

* Values are written as functions of the number `n − i` of levels left before the cut ends, in
  `ℝ≥0`, and read in `[0, ∞]`; past level `n` every production is kept and every value is one.
* On the cut the pass is charged `η` times the next value, with `η = 1/(n(n + 1))`: a positive
  charge, small enough that the growth of the values after the cut is that of the powers of `q` up
  to the factor `n/(n + 1)`.

## Scope

* That `e^{θ−1}` is a lower cut-output bound at `y` is
  `CountableSkeleton.isLowerCutOutputBound_of_isUpperCutOutputBound`.

## Tags

countable skeleton, rule cut, cut-output bound, sharp constant, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace RuleCutSharpConstantWitness


/-! ### The pass/stop chain at values in `ℝ≥0` -/

/-- The stop's production charge is its charge. -/
theorem prodCharge_stop (γ : ∀ i, passStop.Production i → ℝ≥0) (x : ℕ → ℝ≥0∞) (i : ℕ) :
    passStop.prodCharge γ x (R := i) false = γ i false := by
  simp [prodCharge]

/-- The pass's production charge is its charge plus the next value. -/
theorem prodCharge_pass (γ : ∀ i, passStop.Production i → ℝ≥0) (x : ℕ → ℝ≥0∞) (i : ℕ) :
    passStop.prodCharge γ x (R := i) true = γ i true + x (i + 1) := by
  simp [prodCharge]

/-- A sum over the two productions of a level. -/
theorem tsum_level {i : ℕ} (f : passStop.Production i → ℝ≥0∞) :
    ∑' b, f b = f false + f true := by
  change ∑' b : Bool, f b = _
  rw [tsum_bool]

/-- The charged operator at values in `ℝ≥0`, at positive charges. Here
`m(a)/γ(a) + m(pass)/(γ(pass) + x(R_{i+1}))` is not zero. -/
theorem chargedPhiAtShares_coe {γ : ∀ i, passStop.Production i → ℝ≥0}
    (hγ : passStop.IsPositiveCharge γ) (m : ∀ i, passStop.Production i → ℝ≥0) (x : ℕ → ℝ≥0) (i : ℕ)
    (hne : m i false / γ i false + m i true / (γ i true + x (i + 1)) ≠ 0) :
    passStop.chargedPhiAtShares γ (fun i b => (m i b : ℝ≥0∞)) (fun i => (x i : ℝ≥0∞)) i =
      (((m i false / γ i false + m i true / (γ i true + x (i + 1)))⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have h1 : γ i true + x (i + 1) ≠ 0 := (add_pos_of_pos_of_nonneg (hγ i true) bot_le).ne'
  rw [chargedPhiAtShares_apply, tsum_level, prodCharge_stop, prodCharge_pass, ENNReal.coe_inv hne,
    ENNReal.coe_add, ENNReal.coe_div (hγ i false).ne', ENNReal.coe_div h1, ENNReal.coe_add]

/-! ### The family -/

/-- The value of the grammar's solved charge with `j` cut levels ahead: `1` past the cut, `1/q`
on it. -/
def gVal (q : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 1
  | _ + 1 => q⁻¹

/-- The value of the rule cut's solved charge with `j` cut levels ahead. -/
def cVal (q η : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 1
  | j + 1 => (η + cVal q η j / gVal q j) / (1 + η)

/-- The charge: past the cut `2` on the stop and `1` on the pass; on the cut `1` on the stop and
`η` times the next value on the pass. -/
def charge (q η : ℝ≥0) (n : ℕ) : ∀ i, passStop.Production i → ℝ≥0 := fun i b =>
  match n - i with
  | 0 => if b then 1 else 2
  | j + 1 => if b then η * gVal q j else 1

/-- The shares, in `ℝ≥0`: past the cut `1` and `1`; on the cut `q − 1` on the stop and `1 + η`
times the next value on the pass. -/
def share (q η : ℝ≥0) (n : ℕ) : ∀ i, passStop.Production i → ℝ≥0 := fun i b =>
  match n - i with
  | 0 => 1
  | j + 1 => if b then (1 + η) * gVal q j else q - 1

/-- The kept sets: everything past the cut, the pass alone on it. -/
def keep (n : ℕ) : ∀ i, Set (passStop.Production i) := fun i => {b | n ≤ i ∨ b = true}

/-- The upper bound: `q` to the number of cut levels ahead. -/
def bound (q : ℝ≥0) (n : ℕ) : ℕ → ℝ≥0∞ := fun i => ((q ^ (n - i) : ℝ≥0) : ℝ≥0∞)

/-- A level is past the cut, or one step before the next. -/
theorem level_cases (n i : ℕ) :
    (n - i = 0 ∧ n - (i + 1) = 0 ∧ n ≤ i) ∨ ∃ j, n - i = j + 1 ∧ n - (i + 1) = j ∧ i < n := by
  rcases Nat.lt_or_ge i n with h | h
  · exact Or.inr ⟨n - (i + 1), by omega, rfl, h⟩
  · exact Or.inl ⟨by omega, by omega, h⟩

variable {q η : ℝ≥0}

/-- The grammar's values are positive. Here `q > 1`. -/
theorem gVal_pos (hq : 1 < q) (j : ℕ) : 0 < gVal q j := by
  cases j
  · exact one_pos
  · exact inv_pos.mpr (zero_lt_one.trans hq)

/-- The rule cut's value over the grammar's is at least one. Here `q > 1`. -/
theorem one_le_cVal_div (hq : 1 < q) (j : ℕ) : 1 ≤ cVal q η j / gVal q j := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  induction j with
  | zero => simp [cVal, gVal]
  | succ j ih =>
    have h1 : 1 ≤ cVal q η (j + 1) := by
      rw [cVal, le_div_iff₀ (by positivity), one_mul, add_comm]
      gcongr
    rw [gVal, div_inv_eq_mul]
    exact one_le_mul h1 hq.le

/-- The rule cut's value over the grammar's is at most `q^j`. Here `q > 1`. -/
theorem cVal_div_le (hq : 1 < q) (j : ℕ) : cVal q η j / gVal q j ≤ q ^ j := by
  induction j with
  | zero => simp [cVal, gVal]
  | succ j ih =>
    have h1 : cVal q η (j + 1) ≤ cVal q η j / gVal q j := by
      rw [cVal, div_le_iff₀ (by positivity), mul_add, mul_one, add_comm]
      gcongr
      exact le_mul_of_one_le_left bot_le (one_le_cVal_div hq j)
    rw [gVal, div_inv_eq_mul, pow_succ]
    exact mul_le_mul' (h1.trans ih) le_rfl

/-- The rule cut's value on the cut is at least `q^j` over a power of `1 + η`. -/
theorem le_cVal_succ (j : ℕ) : q ^ j / (1 + η) ^ (j + 1) ≤ cVal q η (j + 1) := by
  induction j with
  | zero =>
    simp only [cVal, gVal, pow_zero, zero_add, pow_one, div_one]
    gcongr
    exact le_add_self
  | succ j ih =>
    rw [cVal, gVal, div_inv_eq_mul, pow_succ (1 + η), ← div_div]
    gcongr
    calc q ^ (j + 1) / (1 + η) ^ (j + 1) = q ^ j / (1 + η) ^ (j + 1) * q := by ring
      _ ≤ cVal q η (j + 1) * q := by gcongr
      _ ≤ η + cVal q η (j + 1) * q := le_add_self

/-- The charge is positive. Here `q > 1` and `η > 0`. -/
theorem isPositiveCharge_charge (hq : 1 < q) (hη : 0 < η) (n : ℕ) :
    passStop.IsPositiveCharge (charge q η n) := fun i b => by
  rcases level_cases n i with ⟨h, -, -⟩ | ⟨j, h, -, -⟩
  · simp only [charge, h]; cases b <;> simp
  · simp only [charge, h]
    cases b
    · simp
    · simpa using mul_pos hη (gVal_pos hq j)

/-- The shares are unnormalised shares. Here `q > 1`. -/
theorem isUnnormalizedShares_share (hq : 1 < q) (n : ℕ) :
    passStop.IsUnnormalizedShares fun i b => (share q η n i b : ℝ≥0∞) := fun i b => by
  refine ⟨ENNReal.coe_pos.mpr ?_, ENNReal.coe_ne_top⟩
  rcases level_cases n i with ⟨h, -, -⟩ | ⟨j, h, -, -⟩
  · simp only [share, h]; exact one_pos
  · simp only [share, h]
    cases b
    · simpa using hq
    · simpa using mul_pos (by positivity : (0 : ℝ≥0) < 1 + η) (gVal_pos hq j)

/-- **The grammar's solved charge.** Here `q > 1` and `η > 0`. -/
theorem isSolvedCharge_gVal (hq : 1 < q) (hη : 0 < η) (n : ℕ) :
    passStop.IsSolvedCharge (charge q η n) (fun i b => (share q η n i b : ℝ≥0∞))
      fun i => (gVal q (n - i) : ℝ≥0∞) := by
  refine ⟨fun i => ENNReal.coe_pos.mpr (gVal_pos hq _), fun _ => ENNReal.coe_ne_top,
    funext fun i => ?_⟩
  have hkey : share q η n i false / charge q η n i false +
      share q η n i true / (charge q η n i true + gVal q (n - (i + 1))) = (gVal q (n - i))⁻¹ := by
    rcases level_cases n i with ⟨h, h', -⟩ | ⟨j, h, h', -⟩
    · simp only [share, charge, h, h', gVal]
      apply NNReal.coe_injective; push_cast; norm_num
    · have hg := (gVal_pos hq j).ne'
      simp only [share, charge, h, h', if_true, Bool.false_eq_true, if_false, div_one]
      have : (1 + η) * gVal q j / (η * gVal q j + gVal q j) = 1 := by
        rw [show η * gVal q j + gVal q j = (1 + η) * gVal q j by ring]
        exact div_self (mul_ne_zero (by positivity) hg)
      rw [this, tsub_add_cancel_of_le hq.le, gVal, inv_inv]
  rw [chargedPhiAtShares_coe (isPositiveCharge_charge hq hη n) (share q η n) _ i
    (by rw [hkey]; exact inv_ne_zero (gVal_pos hq _).ne'), hkey, inv_inv]

/-- The kept shares, in `ℝ≥0`. -/
theorem keptShares_eq (n : ℕ) :
    passStop.keptShares (fun i b => (share q η n i b : ℝ≥0∞)) (keep n) =
      fun i b => ((if n ≤ i ∨ b = true then share q η n i b else 0 : ℝ≥0) : ℝ≥0∞) := by
  funext i b
  simp only [keptShares_apply, Set.indicator_apply, keep, Set.mem_ofPred_eq]
  split_ifs <;> simp

/-- The rule cut's value is positive. Here `q > 1`. -/
theorem cVal_pos (hq : 1 < q) (j : ℕ) : 0 < cVal q η j := by
  have h := one_le_cVal_div (η := η) hq j
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  rw [h0, zero_div] at h
  exact absurd h (by norm_num)

/-- **The rule cut's solved charge.** Here `q > 1` and `η > 0`. -/
theorem isSolvedCharge_cVal (hq : 1 < q) (hη : 0 < η) (n : ℕ) :
    passStop.IsSolvedCharge (charge q η n)
      (passStop.keptShares (fun i b => (share q η n i b : ℝ≥0∞)) (keep n))
      fun i => (cVal q η (n - i) : ℝ≥0∞) := by
  refine ⟨fun i => ENNReal.coe_pos.mpr (cVal_pos hq _), fun _ => ENNReal.coe_ne_top,
    funext fun i => ?_⟩
  set m : ∀ i, passStop.Production i → ℝ≥0 :=
    fun i b => if n ≤ i ∨ b = true then share q η n i b else 0 with hm
  have hkey : m i false / charge q η n i false +
      m i true / (charge q η n i true + cVal q η (n - (i + 1))) = (cVal q η (n - i))⁻¹ := by
    rcases level_cases n i with ⟨h, h', hi⟩ | ⟨j, h, h', hi⟩
    · simp only [hm, hi, true_or, if_true, share, charge, h, h', cVal]
      apply NNReal.coe_injective; push_cast; norm_num
    · have hg := (gVal_pos hq j).ne'
      have hc := (cVal_pos (η := η) hq j).ne'
      simp only [hm, share, charge, h, h', if_true, Bool.false_eq_true, or_false, or_true,
        not_le.mpr hi, if_false, zero_div, zero_add, cVal]
      rw [inv_div]
      have h1 : η * gVal q j + cVal q η j ≠ 0 := (add_pos_of_nonneg_of_pos bot_le
        (cVal_pos hq j)).ne'
      have h2 : η + cVal q η j / gVal q j ≠ 0 := (add_pos_of_pos_of_nonneg hη bot_le).ne'
      rw [div_eq_div_iff h1 h2]
      field_simp
  rw [keptShares_eq, chargedPhiAtShares_coe (isPositiveCharge_charge hq hη n) m _ i
    (by rw [hkey]; exact inv_ne_zero (cVal_pos hq _).ne'), hkey, inv_inv]

/-- Past the cut nothing is drawn from the dropped productions. -/
theorem cutOutput_past {n i : ℕ} (hi : n ≤ i) (f : passStop.Production i → ℝ≥0∞) :
    ∑' b, (keep n i)ᶜ.indicator f b = 0 := by
  rw [tsum_level]; simp [keep, hi]

/-- On the cut the dropped production is the stop, and at values `z` in `ℝ≥0` the pricing output
dropped at `R_i` is `(q − 1)·z(R_i)`. -/
theorem cutOutput_on {n i j : ℕ} (hi : i < n) (h : n - i = j + 1) (z : ℕ → ℝ≥0) :
    ∑' b, (keep n i)ᶜ.indicator (passStop.pricingOutput (charge q η n)
      (fun i b => (share q η n i b : ℝ≥0∞)) (fun i => (z i : ℝ≥0∞)) i) b =
      (((q - 1) * z i : ℝ≥0) : ℝ≥0∞) := by
  rw [tsum_level]
  simp [keep, not_le.mpr hi, pricingOutput_apply, prodCharge_stop, charge, share, h]

/-- The references of the chain. -/
theorem eq_of_refs {i S : ℕ} (h : passStop.Refs i S) : S = i + 1 := by
  obtain ⟨b, hb⟩ := h
  by_contra hne
  exact hb (by simp [Ne.symm hne])

/-- **The bound `q^{n−i}` is an upper cut-output bound at the grammar's solved charge.** Here
`q > 1`. -/
theorem isUpperCutOutputBound_bound (hq : 1 < q) (n : ℕ) :
    passStop.IsUpperCutOutputBound (charge q η n) (fun i b => (share q η n i b : ℝ≥0∞)) (keep n)
      (fun i => (gVal q (n - i) : ℝ≥0∞)) (bound q n) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  intro i
  rcases level_cases n i with ⟨h, h', hi⟩ | ⟨j, h, h', hi⟩
  · rw [cutOutput_past hi]
    refine ⟨by simp [bound, h], fun S hS => ?_⟩
    rw [eq_of_refs hS]; simp [bound, h, h']
  · have hone : (1 : ℝ≥0∞) - (((q - 1) * gVal q (n - i) : ℝ≥0) : ℝ≥0∞) = ((q⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [h, gVal, ← ENNReal.coe_one, ← ENNReal.coe_sub]
      congr 1
      rw [tsub_mul, mul_inv_cancel₀ hq0.ne', one_mul]
      exact tsub_tsub_cancel_of_le (inv_le_one_of_one_le₀ hq.le)
    have hb : bound q n i * ((q⁻¹ : ℝ≥0) : ℝ≥0∞) = bound q n (i + 1) := by
      rw [bound, bound, h, h', ← ENNReal.coe_mul, pow_succ, mul_assoc, mul_inv_cancel₀ hq0.ne',
        mul_one]
    rw [cutOutput_on hi h (fun i => gVal q (n - i)), hone, hb]
    refine ⟨?_, fun S hS => (eq_of_refs hS ▸ le_rfl)⟩
    rw [bound]
    exact_mod_cast one_le_pow₀ hq.le

/-- A lower cut-output bound at the rule cut's solved charge is at least a product over the cut
levels ahead. Here `j ≤ n`. -/
theorem prod_le_of_isLowerCutOutputBound {n : ℕ} {θ : ℕ → ℝ≥0∞}
    (hθ : passStop.IsLowerCutOutputBound (charge q η n) (fun i b => (share q η n i b : ℝ≥0∞))
      (keep n) (fun i => (cVal q η (n - i) : ℝ≥0∞)) θ) (j : ℕ) (hj : j ≤ n) :
    ((∏ k ∈ Finset.range j, (1 + (q - 1) * cVal q η (k + 1)) : ℝ≥0) : ℝ≥0∞) ≤ θ (n - j) := by
  induction j with
  | zero =>
    have := (hθ n).1
    rw [cutOutput_past le_rfl, add_zero] at this
    simpa using this
  | succ j ih =>
    have hi : n - (j + 1) < n := by omega
    have h : n - (n - (j + 1)) = j + 1 := by omega
    have hs : n - (j + 1) + 1 = n - j := by omega
    have := (hθ (n - (j + 1))).2 (n - j)
      (hs ▸ ⟨true, by simp⟩)
    rw [cutOutput_on hi h (fun i => cVal q η (n - i)), h] at this
    refine le_trans ?_ this
    rw [Finset.prod_range_succ, mul_comm, ENNReal.coe_mul]
    gcongr
    · simp
    · exact ih (by omega)

/-- With `η = 1/(n(n + 1))` the powers of `1 + η` up to the `n`-th stay below `(n + 1)/n`. -/
theorem one_add_pow_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {e : ℝ}
    (he : e = ((n : ℝ) * (n + 1))⁻¹) : (n : ℝ) / (n + 1) ≤ ((1 + e) ^ k)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have he0 : 0 < e := by rw [he]; positivity
  have he1 : e ≤ 1 := by
    rw [he]; exact inv_le_one_of_one_le₀ (by nlinarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)])
  have h1 : (n : ℝ) / (n + 1) = 1 + n * (-e) := by rw [he]; field_simp; ring
  have h2 : 1 + (n : ℝ) * (-e) ≤ (1 + -e) ^ n := one_add_mul_le_pow (by linarith) n
  have h3 : (1 + -e) ^ n * (1 + e) ^ n ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h4 : (1 + e) ^ k ≤ (1 + e) ^ n := pow_le_pow_right₀ (by linarith) hk
  rw [h1]
  refine h2.trans ?_
  rw [← one_div, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h4 (pow_nonneg (by linarith) n)).trans h3

/-- **The constant `e^{θ−1}` is sharp from an upper bound to a lower one.** -/
theorem exists_isUpperCutOutputBound_lt {t b : ℝ} (ht : 1 < t) (hb : b < Real.exp (t - 1)) :
    ∃ (γ : ∀ i, passStop.Production i → ℝ≥0) (m : ∀ i, passStop.Production i → ℝ≥0∞)
      (A : ∀ i, Set (passStop.Production i)) (x y θ : ℕ → ℝ≥0∞),
      passStop.IsPositiveCharge γ ∧ passStop.IsUnnormalizedShares m ∧
      passStop.IsSolvedCharge γ m x ∧ passStop.IsSolvedCharge γ (passStop.keptShares m A) y ∧
      x ≤ y ∧ (∀ i, y i ≤ θ i * x i) ∧ (∀ i, θ i ≠ ⊤) ∧ Tendsto θ cofinite (𝓝 1) ∧
      passStop.IsUpperCutOutputBound γ m A x θ ∧ θ 0 = ENNReal.ofReal t ∧
      ∀ θ', passStop.IsLowerCutOutputBound γ m A y θ' → ENNReal.ofReal b < θ' 0 := by
  obtain ⟨n, q', hn, hq', hqn, hlt⟩ := Real.exists_lt_prod_one_add_geometric_step ht hb
  lift q' to ℝ≥0 using zero_le_one.trans hq'.le with q
  have hq : 1 < q := by exact_mod_cast hq'
  have hn0 : (0 : ℝ≥0) < n := by exact_mod_cast hn
  set η : ℝ≥0 := (n * (n + 1) : ℝ≥0)⁻¹ with hηdef
  have hη : 0 < η := by positivity
  have hxy : ∀ i, gVal q (n - i) ≤ cVal q η (n - i) := fun i => by
    have := one_le_cVal_div (η := η) hq (n - i)
    rwa [le_div_iff₀ (gVal_pos hq _), one_mul] at this
  refine ⟨charge q η n, fun i b => (share q η n i b : ℝ≥0∞), keep n,
    fun i => (gVal q (n - i) : ℝ≥0∞), fun i => (cVal q η (n - i) : ℝ≥0∞), bound q n,
    isPositiveCharge_charge hq hη n, isUnnormalizedShares_share hq n, isSolvedCharge_gVal hq hη n,
    isSolvedCharge_cVal hq hη n, fun i => ENNReal.coe_le_coe.mpr (hxy i), fun i => ?_,
    fun _ => ENNReal.coe_ne_top, ?_, isUpperCutOutputBound_bound hq n, ?_, fun θ' hθ' => ?_⟩
  · rw [bound, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← div_le_iff₀ (gVal_pos hq _)]
    exact cVal_div_le hq _
  · refine tendsto_const_nhds.congr' ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop n] with i hi
    simp [bound, Nat.sub_eq_zero_of_le hi]
  · rw [bound, tsub_zero, ← hqn]
    rw [← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
  · have h := prod_le_of_isLowerCutOutputBound hθ' n le_rfl
    rw [Nat.sub_self] at h
    refine lt_of_lt_of_le ?_ h
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff
      (NNReal.coe_pos.mpr (Finset.prod_pos fun k _ => by positivity))]
    refine hlt.trans_le ?_
    rw [NNReal.coe_prod]
    refine Finset.prod_le_prod (fun k _ => ?_) fun k hk => ?_
    · have : (0 : ℝ) ≤ q - 1 := by linarith
      positivity
    · have hk' : k + 1 ≤ n := Finset.mem_range.mp hk
      rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hq.le, NNReal.coe_one, mul_assoc]
      have hq1 : (0 : ℝ) ≤ q - 1 := by linarith
      gcongr
      have h1 : ((q ^ k / (1 + η) ^ (k + 1) : ℝ≥0) : ℝ) ≤ cVal q η (k + 1) :=
        NNReal.coe_le_coe.mpr (le_cVal_succ k)
      refine le_trans ?_ h1
      push_cast
      rw [div_eq_mul_inv ((q : ℝ) ^ k)]
      gcongr
      exact one_add_pow_le hn hk' (by rw [hηdef]; push_cast; rfl)

end RuleCutSharpConstantWitness

end CountableSkeleton

end PricedGrammars
