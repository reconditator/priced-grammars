/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import PricedGrammars.Classical.Convex.LogSumExpConvex
import PricedGrammars.Classical.InformationTheory.CountableGibbs
import PricedGrammars.Classical.InformationTheory.EntropyPowerSum
import PricedGrammars.Classical.InformationTheory.Gibbs

/-!
# The Rényi entropies of a countable probability vector descend in the order

For a strictly positive family `p` of masses summing to one on any index type, the Rényi entropy
of order `α` is `H_α(p) = ln(Σ_i p_i^α)/(1 − α)` away from order one, the Shannon entropy
`H_1(p) = Σ_i −p_i ln p_i` at order one, and the min-entropy is `H_∞(p) = −ln sup_i p_i`. On an
infinite index set the power sum may diverge below order one and the entropy series may diverge;
the orders at which the entropy is finite form an up-set of the real line containing every order
above one, and on that set `α ↦ H_α(p)` is nonincreasing and bounded below by `H_∞(p) ≥ 0`. On a
finite index set every order is admissible, `H_0(p) = ln n`, and every order `α > 0` and the
min-entropy give at most `ln n`, with equality exactly at the uniform vector.

## Main definitions

* `InformationTheory.renyiEntropy` — `H_α(p)`, the Shannon entropy at `α = 1`.
* `InformationTheory.minEntropy` — `H_∞(p) = −ln sup_i p_i`.
* `InformationTheory.renyiOrders` — the orders `α` at which `Σ_i p_i^α` converges, together, at
  order one, with the entropy series.

## Main results

All for `p > 0` with `Σ_i p_i = 1`:
* `InformationTheory.summable_rpow_of_le`, `InformationTheory.summable_negMulLog_of_summable_rpow`
  — a power sum convergent at an order converges at every larger order, and below order one it
  forces a convergent entropy series.
* `InformationTheory.convexOn_log_tsum_rpow` — `α ↦ ln Σ_i p_i^α` is convex on the orders where
  the power sum converges (Hölder's inequality; the power sums are logarithmically convex).
* `InformationTheory.sub_one_mul_tsum_mul_log_le` — Gibbs' inequality at order `α`:
  `(α − 1)·Σ_i p_i ln p_i ≤ ln Σ_i p_i^α`, where both series converge.
* `InformationTheory.mem_renyiOrders_of_le` — the admissible orders form an up-set;
  `InformationTheory.mem_renyiOrders_of_one_lt` — every order above one is admissible.
* `InformationTheory.renyiEntropy_antitoneOn` — `α ↦ H_α(p)` is nonincreasing on the admissible
  orders.
* `InformationTheory.minEntropy_le_renyiEntropy`, `InformationTheory.minEntropy_nonneg`,
  `InformationTheory.renyiEntropy_nonneg` — `0 ≤ H_∞(p) ≤ H_α(p)` at every admissible order.
* `InformationTheory.renyiOrders_eq_univ`, `InformationTheory.renyiEntropy_zero` — on a finite
  index set every order is admissible and `H_0(p) = ln n` (for every family).
* `InformationTheory.renyiEntropy_le_log_card`, `InformationTheory.minEntropy_le_log_card` — on a
  finite index set, `H_α(p) ≤ ln n` for `α > 0` and `H_∞(p) ≤ ln n`, each with equality exactly
  when all masses agree.

## Modeling decisions

* **Real values.** Masses and entropies are real; series are `tsum`s, which read `0` where they
  diverge. The admissible orders `renyiOrders p` are therefore part of every statement that
  compares orders: outside them `H_α(p)` is `+∞` in the extended reading and the real value is a
  junk value. Since the admissible orders form an up-set, "nonincreasing on `[0, ∞]` with the
  value `+∞` where the power sum diverges" is exactly the antitone statement on `renyiOrders p`
  together with the up-set property.
* **Conventions at the ends.** Order one is the Shannon entropy, the min-entropy is the separate
  value `−ln sup_i p_i`, and `H_0(p) = ln Σ_i p_i^0`, which is `ln n` on `n` indices.
* **Strict positivity** of the masses is a hypothesis of every comparison of orders.

## Scope

* Families with zero masses are not treated (at order `0` the convention `0^0 = 1` would count
  every index, not the support).
* No limit of `H_α(p)` as `α → ∞` is proved; the min-entropy enters by the floor inequality only.
* Strict monotonicity in the order is not proved. The antitone statement covers every admissible
  order, negative ones included.
* The equality case `H_α = ln n` is proved on a finite index set only (on an infinite one `ln n`
  has no meaning).

## References

* A. Rényi, *On measures of entropy and information*, Proc. Fourth Berkeley Symp. Math. Statist.
  Prob., vol. 1, 1961, pp. 547–561.
* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge, 1934, ch. II–III.

## Tags

Rényi entropy, min-entropy, Shannon entropy, power sum, logarithmic convexity, Hölder inequality,
Gibbs inequality
-/

@[expose] public section

noncomputable section

namespace InformationTheory

open Real

variable {ι : Type*}

/-- **The Rényi entropy of order `α`** of a family of masses: `ln(Σ_i p_i^α)/(1 − α)` away from
order one, and the Shannon entropy `Σ_i −p_i ln p_i` at order one. JUNK VALUES: `0` where the series
diverges; `0 ^ α` enters as `1` at `α = 0` and as `0` at `α < 0`. -/
def renyiEntropy (p : ι → ℝ) (α : ℝ) : ℝ :=
  if α = 1 then ∑' i, negMulLog (p i) else Real.log (∑' i, p i ^ α) / (1 - α)

/-- **The min-entropy** of a family of masses: `−ln sup_i p_i`. JUNK VALUE: `0` where
`sup_i p_i = 0` or the family is unbounded above. -/
def minEntropy (p : ι → ℝ) : ℝ :=
  -Real.log (⨆ i, p i)

/-- **The admissible orders** of a family of masses: the orders `α` at which the power sum
`Σ_i p_i^α` converges and, at order one, the entropy series converges too — the orders at which
the Rényi entropy is finite. -/
def renyiOrders (p : ι → ℝ) : Set ℝ :=
  {α | Summable (fun i => p i ^ α) ∧ (α = 1 → Summable fun i => negMulLog (p i))}

variable {p : ι → ℝ}

theorem renyiEntropy_of_ne_one (p : ι → ℝ) {α : ℝ} (hα : α ≠ 1) :
    renyiEntropy p α = Real.log (∑' i, p i ^ α) / (1 - α) := if_neg hα

theorem renyiEntropy_one (p : ι → ℝ) : renyiEntropy p 1 = ∑' i, negMulLog (p i) := if_pos rfl

/-- The Shannon rung is minus the mean log-mass (both sides `0` where the series diverge). -/
theorem renyiEntropy_one_eq_neg_tsum (p : ι → ℝ) :
    renyiEntropy p 1 = -∑' i, p i * Real.log (p i) := by
  rw [renyiEntropy_one, ← tsum_neg]
  exact tsum_congr fun i => by rw [negMulLog, neg_mul]

/-! ### Masses at most one and the power sums -/

section Positive

variable (hp0 : ∀ i, 0 < p i) (hp : HasSum p 1)
include hp0 hp

omit hp0 in
theorem le_one_of_hasSum_one (hp0 : ∀ i, 0 ≤ p i) (i : ι) : p i ≤ 1 :=
  le_hasSum hp i fun j _ => hp0 j

/-- A power sum that converges at an order converges at every larger order: the masses are at most
one. Here the family `p` is strictly positive and sums to one. -/
theorem summable_rpow_of_le {a b : ℝ} (hab : a ≤ b) (ha : Summable fun i => p i ^ a) :
    Summable fun i => p i ^ b :=
  ha.of_nonneg_of_le (fun i => (Real.rpow_pos_of_pos (hp0 i) b).le)
    fun i => Real.rpow_le_rpow_of_exponent_ge (hp0 i)
      (le_one_of_hasSum_one hp (fun j => (hp0 j).le) i) hab

/-- The entropy series converges as soon as a power sum below order one converges. Here the family
`p` is strictly positive and sums to one. -/
theorem summable_negMulLog_of_summable_rpow {a : ℝ} (ha1 : a < 1)
    (ha : Summable fun i => p i ^ a) : Summable fun i => negMulLog (p i) :=
  (ha.div_const (Real.exp 1 * (1 - a))).of_nonneg_of_le
    (fun i => negMulLog_nonneg (hp0 i).le (le_one_of_hasSum_one hp (fun j => (hp0 j).le) i))
    fun i => Real.negMulLog_le_rpow_div (hp0 i).le ha1

/-- **The admissible orders form an up-set.** Here the family `p` is strictly positive and sums to
one. -/
theorem mem_renyiOrders_of_le {a b : ℝ} (ha : a ∈ renyiOrders p) (hab : a ≤ b) :
    b ∈ renyiOrders p := by
  refine ⟨summable_rpow_of_le hp0 hp hab ha.1, fun hb => ?_⟩
  subst hb
  rcases hab.lt_or_eq with h | rfl
  · exact summable_negMulLog_of_summable_rpow hp0 hp h ha.1
  · exact ha.2 rfl

/-- **Every order above one is admissible.** Here the family `p` is strictly positive and sums to
one. -/
theorem mem_renyiOrders_of_one_lt {α : ℝ} (hα : 1 < α) : α ∈ renyiOrders p := by
  refine ⟨summable_rpow_of_le hp0 hp hα.le ?_, fun h => absurd h hα.ne'⟩
  simpa only [Real.rpow_one] using hp.summable

theorem tsum_rpow_pos_of_hasSum_one {α : ℝ} (hα : Summable fun i => p i ^ α) :
    0 < ∑' i, p i ^ α := by
  obtain ⟨i⟩ := nonempty_of_hasSum hp
  exact hα.tsum_pos (fun j => (Real.rpow_pos_of_pos (hp0 j) α).le) i
    (Real.rpow_pos_of_pos (hp0 i) α)

/-- **The power sums are logarithmically convex**: `α ↦ ln Σ_i p_i^α` is convex on the set of orders
where the power sum converges (Hölder's inequality). Here the family `p` is strictly positive and
sums to one. -/
theorem convexOn_log_tsum_rpow :
    ConvexOn ℝ {α : ℝ | Summable fun i => p i ^ α} (fun α => Real.log (∑' i, p i ^ α)) := by
  have rpow_eq_exp : ∀ {α : ℝ} (i : ι), p i ^ α = Real.exp (α * Real.log (p i)) := fun i => by
    rw [Real.rpow_def_of_pos (hp0 i), mul_comm]
  have hE : ∀ α : ℝ, (fun i => p i ^ α) = fun i => Real.exp (α * Real.log (p i)) :=
    fun α => funext fun i => rpow_eq_exp i
  have key : ∀ x y a b : ℝ, Summable (fun i => p i ^ x) → Summable (fun i => p i ^ y) →
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (Summable fun i => p i ^ (a * x + b * y)) ∧
        ∑' i, p i ^ (a * x + b * y) ≤ (∑' i, p i ^ x) ^ a * (∑' i, p i ^ y) ^ b := by
    intro x y a b hx hy ha hb hab
    rw [hE] at hx hy
    have h := Real.summable_and_tsum_exp_add_mul_le ha hb hab hx hy
    have e : (fun i => Real.exp (a * (x * Real.log (p i)) + b * (y * Real.log (p i)))) =
        fun i => p i ^ (a * x + b * y) := by
      funext i; rw [rpow_eq_exp i]; ring_nf
    rw [e] at h
    rw [hE x, hE y]
    exact h
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    exact (key x y a b hx hy ha hb hab).1
  · intro x hx y hy a b ha hb hab
    obtain ⟨hs, hle⟩ := key x y a b hx hy ha hb hab
    simp only [smul_eq_mul]
    have hX := tsum_rpow_pos_of_hasSum_one hp0 hp hx
    have hY := tsum_rpow_pos_of_hasSum_one hp0 hp hy
    calc Real.log (∑' i, p i ^ (a * x + b * y))
        ≤ Real.log ((∑' i, p i ^ x) ^ a * (∑' i, p i ^ y) ^ b) :=
          Real.log_le_log (tsum_rpow_pos_of_hasSum_one hp0 hp hs) hle
      _ = a * Real.log (∑' i, p i ^ x) + b * Real.log (∑' i, p i ^ y) := by
          rw [Real.log_mul (Real.rpow_pos_of_pos hX a).ne' (Real.rpow_pos_of_pos hY b).ne',
            Real.log_rpow hX, Real.log_rpow hY]

/-- **Gibbs' inequality at order `α`**: for a family of strictly positive masses `p` of total one,
where the power sum at `α` and the series `Σ_i p_i ln p_i` converge,
`(α − 1)·Σ_i p_i ln p_i ≤ ln Σ_i p_i^α` (the entropy is at most the cross entropy against the escort
vector `p^α/Σ p^α`). -/
theorem sub_one_mul_tsum_mul_log_le {α : ℝ} (hα : Summable fun i => p i ^ α)
    (hl : Summable fun i => p i * Real.log (p i)) :
    (α - 1) * ∑' i, p i * Real.log (p i) ≤ Real.log (∑' i, p i ^ α) := by
  set Z := ∑' i, p i ^ α
  have hZ : 0 < Z := tsum_rpow_pos_of_hasSum_one hp0 hp hα
  have hq : HasSum (fun i => p i ^ α / Z) 1 := by
    have := hα.hasSum.div_const Z
    rwa [div_self hZ.ne'] at this
  have hlog : ∀ i, p i * Real.log (p i ^ α / Z) = α * (p i * Real.log (p i)) - p i * Real.log Z :=
    fun i => by
      rw [Real.log_div (Real.rpow_pos_of_pos (hp0 i) α).ne' hZ.ne', Real.log_rpow (hp0 i)]; ring
  have hsl : Summable fun i => p i * Real.log (p i ^ α / Z) := by
    simp_rw [hlog]; exact (hl.mul_left α).sub (hp.summable.mul_right _)
  have h := tsum_negMulLog_le_neg_tsum_mul_log (fun i => (hp0 i).le) hp
    (fun i => div_pos (Real.rpow_pos_of_pos (hp0 i) α) hZ) hq hsl
  have e1 : ∑' i, negMulLog (p i) = -∑' i, p i * Real.log (p i) := by
    rw [← tsum_neg]; exact tsum_congr fun i => by rw [negMulLog, neg_mul]
  have e2 : ∑' i, p i * Real.log (p i ^ α / Z) = α * ∑' i, p i * Real.log (p i) - Real.log Z := by
    simp_rw [hlog]
    rw [(hl.mul_left α).tsum_sub (hp.summable.mul_right _), tsum_mul_left, tsum_mul_right,
      hp.tsum_eq, one_mul]
  rw [e1, e2] at h
  linarith

omit hp0 in
/-- Away from order one the Rényi entropy is minus the secant slope of `α ↦ ln Σ_i p_i^α` from order
one. Here the family `p` sums to one. -/
theorem renyiEntropy_eq_neg_slope {α : ℝ} (hα : α ≠ 1) :
    renyiEntropy p α =
      -((Real.log (∑' i, p i ^ α) - Real.log (∑' i, p i ^ (1 : ℝ))) / (α - 1)) := by
  have h1 : ∑' i, p i ^ (1 : ℝ) = 1 := by simp only [Real.rpow_one]; exact hp.tsum_eq
  rw [renyiEntropy_of_ne_one p hα, h1, Real.log_one, sub_zero,
    show (1 : ℝ) - α = -(α - 1) by ring, div_neg]

/-- Above order one the Rényi entropy is at most the Shannon entropy, where the entropy series
converges. Here the family `p` is strictly positive and sums to one. -/
theorem renyiEntropy_le_one {α : ℝ} (hα : 1 < α) (hl : Summable fun i => negMulLog (p i)) :
    renyiEntropy p α ≤ renyiEntropy p 1 := by
  have hl' : Summable fun i => p i * Real.log (p i) := by
    simpa [negMulLog, neg_mul] using hl.neg
  have h := sub_one_mul_tsum_mul_log_le hp0 hp (mem_renyiOrders_of_one_lt hp0 hp hα).1 hl'
  rw [renyiEntropy_of_ne_one p hα.ne', renyiEntropy_one_eq_neg_tsum,
    div_le_iff_of_neg (by linarith)]
  nlinarith

/-- Below order one, at an order whose power sum converges, the Rényi entropy is at least the
Shannon entropy. Here the family `p` is strictly positive and sums to one. -/
theorem renyiEntropy_one_le {α : ℝ} (hα : α < 1) (hs : Summable fun i => p i ^ α) :
    renyiEntropy p 1 ≤ renyiEntropy p α := by
  have hl' : Summable fun i => p i * Real.log (p i) := by
    simpa [negMulLog, neg_mul] using (summable_negMulLog_of_summable_rpow hp0 hp hα hs).neg
  have h := sub_one_mul_tsum_mul_log_le hp0 hp hs hl'
  rw [renyiEntropy_of_ne_one p hα.ne, renyiEntropy_one_eq_neg_tsum, le_div_iff₀ (by linarith)]
  nlinarith

/-- **The Rényi entropies descend**: `α ↦ H_α(p)` is nonincreasing on the admissible orders (the
secant slopes of the convex `α ↦ ln Σ_i p_i^α` from order one, and Gibbs' inequality at order one).
Here the family `p` is strictly positive and sums to one. -/
theorem renyiEntropy_antitoneOn : AntitoneOn (renyiEntropy p) (renyiOrders p) := by
  have hconv := convexOn_log_tsum_rpow hp0 hp
  have h1 : (1 : ℝ) ∈ {α | Summable fun i => p i ^ α} := by
    simpa only [Set.mem_ofPred_eq, Real.rpow_one] using hp.summable
  intro a ha b hb hab
  rcases hab.lt_or_eq with hlt | rfl
  · by_cases ha1 : a = 1
    · subst ha1; exact renyiEntropy_le_one hp0 hp hlt (ha.2 rfl)
    by_cases hb1 : b = 1
    · subst hb1; exact renyiEntropy_one_le hp0 hp hlt ha.1
    rw [renyiEntropy_eq_neg_slope hp ha1, renyiEntropy_eq_neg_slope hp hb1, neg_le_neg_iff]
    exact hconv.secant_mono h1 ha.1 hb.1 ha1 hb1 hlt.le
  · exact le_rfl

theorem bddAbove_range_of_hasSum_one : BddAbove (Set.range p) :=
  ⟨1, by rintro _ ⟨i, rfl⟩; exact le_one_of_hasSum_one hp (fun j => (hp0 j).le) i⟩

/-- **The min-entropy is nonnegative.** Here the family `p` is strictly positive and sums to one. -/
theorem minEntropy_nonneg : 0 ≤ minEntropy p := by
  have hne := nonempty_of_hasSum hp
  have i : ι := hne.some
  have hM : 0 < ⨆ j, p j := (hp0 i).trans_le (le_ciSup (bddAbove_range_of_hasSum_one hp0 hp) i)
  have hM1 : (⨆ j, p j) ≤ 1 := ciSup_le fun j => le_one_of_hasSum_one hp (fun k => (hp0 k).le) j
  rw [minEntropy, neg_nonneg]
  exact Real.log_nonpos hM.le hM1

/-- **The min-entropy is the floor of the ladder**: `H_∞(p) ≤ H_α(p)` at every admissible order.
Here the family `p` is strictly positive and sums to one. -/
theorem minEntropy_le_renyiEntropy {α : ℝ} (hα : α ∈ renyiOrders p) :
    minEntropy p ≤ renyiEntropy p α := by
  obtain ⟨i₀⟩ := nonempty_of_hasSum hp
  set M := ⨆ i, p i with hM
  have hle : ∀ i, p i ≤ M := fun i => le_ciSup (bddAbove_range_of_hasSum_one hp0 hp) i
  have hMpos : 0 < M := (hp0 i₀).trans_le (hle i₀)
  have hsplit : ∀ i, p i ^ α = p i * p i ^ (α - 1) := fun i => by
    conv_lhs => rw [show α = 1 + (α - 1) by ring]
    rw [Real.rpow_add (hp0 i), Real.rpow_one]
  have hS : 0 < ∑' i, p i ^ α := tsum_rpow_pos_of_hasSum_one hp0 hp hα.1
  have hpM : ∑' i, p i * M ^ (α - 1) = M ^ (α - 1) := by rw [tsum_mul_right, hp.tsum_eq, one_mul]
  rw [minEntropy]
  rcases lt_trichotomy α 1 with h | rfl | h
  · rw [renyiEntropy_of_ne_one p h.ne, le_div_iff₀ (by linarith)]
    have hlow : M ^ (α - 1) ≤ ∑' i, p i ^ α := by
      rw [← hpM]
      refine (hp.summable.mul_right _).tsum_le_tsum (fun i => ?_) hα.1
      rw [hsplit i]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hp0 i) (hle i) (by linarith)) (hp0 i).le
    have := Real.log_le_log (Real.rpow_pos_of_pos hMpos _) hlow
    rw [Real.log_rpow hMpos] at this
    nlinarith
  · have hl : Summable fun i => p i * Real.log (p i) := by
      simpa [negMulLog, neg_mul] using (hα.2 rfl).neg
    rw [renyiEntropy_one_eq_neg_tsum, neg_le_neg_iff]
    calc ∑' i, p i * Real.log (p i) ≤ ∑' i, p i * Real.log M :=
          hl.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left
            (Real.log_le_log (hp0 i) (hle i)) (hp0 i).le) (hp.summable.mul_right _)
      _ = Real.log M := by rw [tsum_mul_right, hp.tsum_eq, one_mul]
  · rw [renyiEntropy_of_ne_one p h.ne', le_div_iff_of_neg (by linarith)]
    have hup : ∑' i, p i ^ α ≤ M ^ (α - 1) := by
      rw [← hpM]
      refine hα.1.tsum_le_tsum (fun i => ?_) (hp.summable.mul_right _)
      rw [hsplit i]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hp0 i).le (hle i) (by linarith))
        (hp0 i).le
    have := Real.log_le_log hS hup
    rw [Real.log_rpow hMpos] at this
    nlinarith

/-- **The Rényi entropies are nonnegative** at every admissible order. Here the family `p` is
strictly positive and sums to one. -/
theorem renyiEntropy_nonneg {α : ℝ} (hα : α ∈ renyiOrders p) : 0 ≤ renyiEntropy p α :=
  (minEntropy_nonneg hp0 hp).trans (minEntropy_le_renyiEntropy hp0 hp hα)

end Positive

/-! ### A finite index set -/

/-- On a finite index set every order is admissible. -/
theorem renyiOrders_eq_univ [Finite ι] (p : ι → ℝ) : renyiOrders p = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨Summable.of_finite, fun _ => Summable.of_finite⟩

section Finite

variable [Fintype ι]

/-- **The Rényi entropy of order zero** of a family on a finite index set is
`ln n`, `n` the number of indices. -/
theorem renyiEntropy_zero (p : ι → ℝ) :
    renyiEntropy p 0 = Real.log (Fintype.card ι) := by
  rw [renyiEntropy_of_ne_one p zero_ne_one, sub_zero, div_one]
  congr 1
  rw [tsum_fintype]
  simp only [fun i => Real.rpow_zero (p i)]
  simp

/-- A family summing to one on a finite index set is uniform exactly when its masses agree. -/
theorem forall_eq_inv_card_iff (hs : ∑ i, p i = 1) :
    (∀ i, p i = ((Fintype.card ι : ℝ))⁻¹) ↔ ∀ i j, p i = p j := by
  constructor
  · intro h i j; rw [h i, h j]
  · intro h i
    have hsum : ∑ j, p j = (Fintype.card ι : ℝ) * p i := by
      rw [Finset.sum_congr rfl fun j _ => h j i, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have hn : (Fintype.card ι : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hsum; rw [hsum] at hs; exact zero_ne_one hs
    rw [hs] at hsum
    field_simp
    linarith

/-- **The min-entropy is at most `ln n`** on a finite index set, with equality exactly when all
masses agree. -/
theorem minEntropy_le_log_card (hp0 : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) :
    minEntropy p ≤ Real.log (Fintype.card ι) ∧
      (minEntropy p = Real.log (Fintype.card ι) ↔ ∀ i j, p i = p j) := by
  have hne : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hs
  set M := ⨆ i, p i with hM
  have hle : ∀ i, p i ≤ M := fun i => Finite.le_ciSup p i
  have i₀ : ι := hne.some
  have hMpos : 0 < M := (hp0 i₀).trans_le (hle i₀)
  have hnpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i₀⟩)
  have hnM : 1 ≤ (Fintype.card ι : ℝ) * M := by
    calc (1 : ℝ) = ∑ i, p i := hs.symm
      _ ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ => hle i
      _ = (Fintype.card ι : ℝ) * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [minEntropy]
  have hlog : -Real.log M = Real.log (Fintype.card ι) - Real.log ((Fintype.card ι : ℝ) * M) := by
    rw [Real.log_mul hnpos.ne' hMpos.ne']; ring
  rw [hlog]
  refine ⟨by linarith [Real.log_nonneg hnM], ?_⟩
  rw [← forall_eq_inv_card_iff hs]
  constructor
  · intro h
    have h0 : Real.log ((Fintype.card ι : ℝ) * M) = 0 := by linarith
    have h1 : (Fintype.card ι : ℝ) * M = 1 := by
      rcases Real.log_eq_zero.1 h0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    have hzero : ∑ i, (M - p i) = 0 := by
      rw [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1,
        sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (hle i)).1 hzero
    intro i
    have := hall i (Finset.mem_univ _)
    have hpM : p i = M := by linarith
    rw [hpM]
    exact eq_inv_of_mul_eq_one_right h1
  · intro h
    have hMeq : M = ((Fintype.card ι : ℝ))⁻¹ := by
      apply le_antisymm
      · exact ciSup_le fun i => (h i).le
      · rw [← h i₀]; exact hle i₀
    rw [hMeq, mul_inv_cancel₀ hnpos.ne', Real.log_one, sub_zero]

/-- **The power-mean inequality for the ladder, strict form**: on a finite index set, for a
strictly positive family summing to one and an order `α > 0`, `H_α(p) ≤ ln n`, with equality
exactly when all masses agree. -/
theorem renyiEntropy_le_log_card (hp0 : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) {α : ℝ}
    (hα : 0 < α) :
    renyiEntropy p α ≤ Real.log (Fintype.card ι) ∧
      (renyiEntropy p α = Real.log (Fintype.card ι) ↔ ∀ i j, p i = p j) := by
  have hne : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hs
  obtain ⟨i₀⟩ := hne
  have hnpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i₀⟩)
  have hw1 : ∑ _i ∈ (Finset.univ : Finset ι), ((Fintype.card ι : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hnpos.ne'
  have hmean : ∑ i ∈ (Finset.univ : Finset ι), ((Fintype.card ι : ℝ))⁻¹ • p i =
      ((Fintype.card ι : ℝ))⁻¹ := by
    simp only [smul_eq_mul, ← Finset.mul_sum, hs, mul_one]
  rw [← forall_eq_inv_card_iff hs]
  set c : ℝ := ((Fintype.card ι : ℝ))⁻¹ with hc
  have hcpos : 0 < c := inv_pos.2 hnpos
  have hw : ∀ i ∈ (Finset.univ : Finset ι), 0 < c := fun _ _ => hcpos
  have hw0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ c := fun _ _ => hcpos.le
  have hmem : ∀ i ∈ (Finset.univ : Finset ι), p i ∈ Set.Ici (0 : ℝ) := fun i _ => (hp0 i).le
  have hlogc : Real.log c = -Real.log (Fintype.card ι) := by rw [hc, Real.log_inv]
  have hS : 0 < ∑ i, p i ^ α :=
    Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hp0 i) α) ⟨i₀, Finset.mem_univ _⟩
  have hsm : ∑ i ∈ (Finset.univ : Finset ι), c • p i ^ α = c * ∑ i, p i ^ α := by
    simp only [smul_eq_mul, ← Finset.mul_sum]
  have hlogeq : Real.log (c * ∑ i, p i ^ α) - Real.log (c ^ α) =
      Real.log (∑ i, p i ^ α) - (1 - α) * Real.log (Fintype.card ι) := by
    rw [Real.log_mul hcpos.ne' hS.ne', Real.log_rpow hcpos, hlogc]; ring
  have hceq : (c ^ α = c * ∑ i, p i ^ α) ↔
      Real.log (∑ i, p i ^ α) = (1 - α) * Real.log (Fintype.card ι) := by
    constructor
    · intro h; rw [h, sub_self] at hlogeq; linarith
    · intro h
      exact Real.log_injOn_pos (Set.mem_Ioi.2 (Real.rpow_pos_of_pos hcpos α))
        (Set.mem_Ioi.2 (mul_pos hcpos hS)) (by linarith)
  have huniv : (∀ i, p i = c) ↔ ∀ j ∈ (Finset.univ : Finset ι), p j = c := by simp
  rcases lt_trichotomy α 1 with h1 | rfl | h1
  · have hconc := strictConcaveOn_rpow hα h1
    have hjen := hconc.concaveOn.le_map_sum hw0 hw1 hmem
    have hiff := hconc.map_sum_eq_iff hw hw1 hmem
    simp only [hmean, hsm] at hjen hiff
    have hsub : 0 < 1 - α := by linarith
    rw [renyiEntropy_of_ne_one p h1.ne, tsum_fintype, div_le_iff₀ hsub, div_eq_iff hsub.ne']
    have hl := Real.log_le_log (mul_pos hcpos hS) hjen
    refine ⟨by linarith, ?_⟩
    rw [huniv, ← hiff, eq_comm, hceq, mul_comm]
    exact eq_comm
  · have hconc := Real.strictConcaveOn_negMulLog
    have hjen := hconc.concaveOn.le_map_sum hw0 hw1 hmem
    have hiff := hconc.map_sum_eq_iff hw hw1 hmem
    simp only [hmean] at hjen hiff
    have hnml : negMulLog c = c * Real.log (Fintype.card ι) := by
      rw [negMulLog, hlogc]; ring
    have hsum : ∑ i ∈ (Finset.univ : Finset ι), c • negMulLog (p i) = c * renyiEntropy p 1 := by
      rw [renyiEntropy_one, tsum_fintype]
      simp only [smul_eq_mul, ← Finset.mul_sum]
    rw [hsum, hnml] at hjen hiff
    refine ⟨le_of_mul_le_mul_left hjen hcpos, ?_⟩
    rw [huniv, ← hiff]
    constructor
    · intro h; rw [h]
    · intro h; exact (mul_left_cancel₀ hcpos.ne' h).symm
  · have hconv := strictConvexOn_rpow h1
    have hjen := hconv.convexOn.map_sum_le hw0 hw1 hmem
    have hiff := hconv.map_sum_eq_iff hw hw1 hmem
    simp only [hmean, hsm] at hjen hiff
    have hsub : 1 - α < 0 := by linarith
    rw [renyiEntropy_of_ne_one p h1.ne', tsum_fintype, div_le_iff_of_neg hsub,
      div_eq_iff hsub.ne]
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hcpos α) hjen
    refine ⟨by linarith, ?_⟩
    rw [huniv, ← hiff, hceq, mul_comm]

end Finite

end InformationTheory
