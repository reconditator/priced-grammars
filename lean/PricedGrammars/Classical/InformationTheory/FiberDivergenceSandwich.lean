/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
import PricedGrammars.Classical.InformationTheory.Gibbs

/-!
# The divergence of a pushforward, sandwiched in `[0, ∞]`

Let `μ` be a probability table on a countable set `α`, `f : α → β` a map, `ν = f_* μ` its image
(the fibre sums `InformationTheory.coverSum`) and `P` a probability table on `β` positive
at every point where `ν` is positive. With

* `H(μ) = Σ_a −μ_a ln μ_a` the entropy,
* `C(μ ‖ P) = Σ_a μ_a·(−ln P(f a))` the cross-reading of `μ` against `P` through `f`,
* `H(μ | f) = Σ_a μ_a·(−ln(μ_a / ν_{f a}))` the conditional entropy of `μ` given `f`,
* `KL(ν ‖ P) = InformationTheory.discDiv ν P`,

all in `[0, ∞]`, this file proves the identity `KL(ν ‖ P) + H(μ) = C(μ ‖ P) + H(μ | f)` with no
finiteness hypothesis, hence the lower bound `C(μ ‖ P) ≤ KL(ν ‖ P) + H(μ)`, and, when every fibre
of `f` is finite, the bracket `H(μ | f) ≤ Σ_a μ_a·ln #f⁻¹(f a)` and the upper bound
`KL(ν ‖ P) + H(μ) ≤ C(μ ‖ P) + Σ_a μ_a·ln #f⁻¹(f a)`. Where `H(μ)` and `C(μ ‖ P)` are finite these
are the real sandwich `max(C − H, 0) ≤ KL ≤ C − H + Σ_a μ_a·ln #f⁻¹(f a)`.

## Main results

* `InformationTheory.klTerm_add_negMulLog_add` — the pointwise identity behind the file:
  `klTerm a b + (−a ln a) + a = −a ln b + b` for `a ∈ [0, 1]`, `b ≤ 1`, `b > 0` where `a > 0`.
* `InformationTheory.discDiv_add_tsum_negMulLog` — `KL(ν ‖ P) + H(ν) = C(ν ‖ P)` for probability
  tables, `P` positive at every point where `ν` is positive.
* `InformationTheory.tsum_negMulLog_eq_coverSum_add` — the chain rule
  `H(μ) = H(f_* μ) + H(μ | f)` for a probability table, any map.
* `InformationTheory.discDiv_coverSum_add_entropy_eq` — the identity
  `KL(f_* μ ‖ P) + H(μ) = C(μ ‖ P) + H(μ | f)`.
* `InformationTheory.cross_le_discDiv_coverSum_add_entropy` — the lower bound.
* `InformationTheory.condEntropy_le_tsum_log_card_fiber` — the bracket on the conditional
  entropy, at finite fibres and any table of finite total.
* `InformationTheory.discDiv_coverSum_add_entropy_le` — the upper bound, at finite fibres.

## Modeling decisions

* Tables are maps to `[0, ∞]`; the entropy, the cross-reading and the conditional entropy are
  series of `ENNReal.ofReal` of nonnegative reals, so every identity is stated additively in
  `[0, ∞]` and none needs a finiteness hypothesis or a subtraction.
* "Probability table" is a total of one. `P` must be positive at every point where `ν` is positive;
  elsewhere it may vanish.
* The number of points of a fibre is `Nat.card`, with the fibres assumed finite where it is read.

## Scope

The real form of the sandwich (with `C − H` written as a difference) is not restated: it follows
from the additive forms wherever `H(μ)` and `C(μ ‖ P)` are finite.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006
  (chain rules for entropy and relative entropy, chapter 2).

## Tags

relative entropy, entropy, conditional entropy, chain rule, pushforward, countable set
-/

@[expose] public section

open scoped ENNReal

namespace InformationTheory

variable {α β : Type*}

/-- **The pointwise identity**: for `a ∈ [0, 1]`, `b ≤ 1` with `b > 0` where `a > 0`,
`klTerm a b + (−a ln a) + a = −a ln b + b` in `[0, ∞]`. -/
theorem klTerm_add_negMulLog_add {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hab : 0 < a → 0 < b) :
    klTerm a b + ENNReal.ofReal (Real.negMulLog a) + ENNReal.ofReal a =
      ENNReal.ofReal (a * -Real.log b) + ENNReal.ofReal b := by
  rcases ha0.eq_or_lt with ha | ha
  · subst ha
    simp [klTerm_of_nonpos le_rfl]
  have hb := hab ha
  have hX := sub_add_nonneg_of_pos ha hb
  have hH : 0 ≤ Real.negMulLog a := Real.negMulLog_nonneg ha.le ha1
  have hC : 0 ≤ a * -Real.log b := mul_nonneg ha.le (neg_nonneg.2 (Real.log_nonpos hb.le hb1))
  rw [klTerm_of_pos ha hb, ← ENNReal.ofReal_add hX hH,
    ← ENNReal.ofReal_add (add_nonneg hX hH) ha.le, ← ENNReal.ofReal_add hC hb.le]
  congr 1
  rw [Real.negMulLog, Real.log_div ha.ne' hb.ne']
  ring

/-- **Relative entropy plus entropy is the cross-reading**: for tables `ν`, `P` of total one, `P`
positive at every point where `ν` is positive, `KL(ν ‖ P) + H(ν) = Σ_b ν_b·(−ln P_b)` in `[0, ∞]`.
-/
theorem discDiv_add_tsum_negMulLog (ν P : β → ℝ≥0∞) (hν : ∑' b, ν b = 1) (hP : ∑' b, P b = 1)
    (hsupp : ∀ b, ν b ≠ 0 → P b ≠ 0) :
    discDiv ν P + ∑' b, ENNReal.ofReal (Real.negMulLog (ν b).toReal) =
      ∑' b, ν b * ENNReal.ofReal (-Real.log (P b).toReal) := by
  have hν1 : ∀ b, ν b ≤ 1 := fun b => hν ▸ ENNReal.le_tsum b
  have hP1 : ∀ b, P b ≤ 1 := fun b => hP ▸ ENNReal.le_tsum b
  have hνt : ∀ b, ν b ≠ ⊤ := fun b => ne_top_of_le_ne_top ENNReal.one_ne_top (hν1 b)
  have hPt : ∀ b, P b ≠ ⊤ := fun b => ne_top_of_le_ne_top ENNReal.one_ne_top (hP1 b)
  have key : discDiv ν P + ∑' b, ENNReal.ofReal (Real.negMulLog (ν b).toReal) + ∑' b, ν b =
      ∑' b, ν b * ENNReal.ofReal (-Real.log (P b).toReal) + ∑' b, P b := by
    rw [discDiv, ← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine tsum_congr fun b => ?_
    have h := klTerm_add_negMulLog_add (a := (ν b).toReal) (b := (P b).toReal)
      ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hν1 b))
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hP1 b))
      (fun h => ENNReal.toReal_pos (hsupp b fun h0 => by simp [h0] at h) (hPt b))
    rwa [ENNReal.ofReal_toReal (hνt b), ENNReal.ofReal_toReal (hPt b),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hνt b)] at h
  rw [hν, hP] at key
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 key

/-- The mass of a point is at most the mass of its fibre. -/
theorem le_coverSum_self (μ : α → ℝ≥0∞) (f : α → β) (a : α) : μ a ≤ coverSum μ f (f a) :=
  ENNReal.le_tsum (⟨a, rfl⟩ : {x : α // f x = f a})

/-- **The chain rule for the entropy of a probability table along any map**: `H(μ) = H(f_* μ) + H(μ
| f)` in `[0, ∞]`, with `H(μ | f) = Σ_a μ_a·(−ln(μ_a / ν_{f a}))`, `ν = f_* μ` the table of the
fibre sums. -/
theorem tsum_negMulLog_eq_coverSum_add (μ : α → ℝ≥0∞) (f : α → β) (hμ : ∑' a, μ a = 1) :
    ∑' a, ENNReal.ofReal (Real.negMulLog (μ a).toReal) =
      ∑' b, ENNReal.ofReal (Real.negMulLog (coverSum μ f b).toReal) +
        ∑' a, μ a * ENNReal.ofReal (-Real.log ((μ a).toReal / (coverSum μ f (f a)).toReal)) := by
  have hone : ∀ b, coverSum μ f b ≤ 1 := fun b => hμ ▸ coverSum_le_tsum μ f b
  have hνt : ∀ b, coverSum μ f b ≠ ⊤ := fun b => ne_top_of_le_ne_top ENNReal.one_ne_top (hone b)
  have hμt : ∀ a, μ a ≠ ⊤ := fun a => ne_top_of_le_ne_top (hνt (f a)) (le_coverSum_self μ f a)
  have hterm : ∀ a, ENNReal.ofReal (Real.negMulLog (μ a).toReal) =
      μ a * ENNReal.ofReal (-Real.log (coverSum μ f (f a)).toReal) +
        μ a * ENNReal.ofReal (-Real.log ((μ a).toReal / (coverSum μ f (f a)).toReal)) := by
    intro a
    by_cases hx : μ a = 0
    · simp [hx]
    have hx0 : 0 < (μ a).toReal := ENNReal.toReal_pos hx (hμt a)
    have hxy : (μ a).toReal ≤ (coverSum μ f (f a)).toReal :=
      ENNReal.toReal_mono (hνt _) (le_coverSum_self μ f a)
    have hy0 : 0 < (coverSum μ f (f a)).toReal := hx0.trans_le hxy
    have hy1 : (coverSum μ f (f a)).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hone (f a))
    have hA : 0 ≤ -Real.log (coverSum μ f (f a)).toReal := neg_nonneg.2 (Real.log_nonpos hy0.le hy1)
    have hB : 0 ≤ -Real.log ((μ a).toReal / (coverSum μ f (f a)).toReal) :=
      neg_nonneg.2 (Real.log_nonpos (div_nonneg hx0.le hy0.le) (div_le_one_of_le₀ hxy hy0.le))
    have hsplit : Real.negMulLog (μ a).toReal =
        (μ a).toReal * -Real.log (coverSum μ f (f a)).toReal +
          (μ a).toReal * -Real.log ((μ a).toReal / (coverSum μ f (f a)).toReal) := by
      rw [Real.negMulLog, Real.log_div hx0.ne' hy0.ne']
      ring
    rw [hsplit, ENNReal.ofReal_add (mul_nonneg hx0.le hA) (mul_nonneg hx0.le hB),
      ENNReal.ofReal_mul hx0.le, ENNReal.ofReal_mul hx0.le, ENNReal.ofReal_toReal (hμt a)]
  rw [tsum_congr hterm, ENNReal.tsum_add]
  congr 1
  rw [← tsum_coverSum_mul μ f (fun b => ENNReal.ofReal (-Real.log (coverSum μ f b).toReal))]
  refine tsum_congr fun b => ?_
  rw [Real.negMulLog, neg_mul, ← mul_neg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (hνt b)]

/-- **The divergence of a pushforward, as an identity in `[0, ∞]`**: for a probability table `μ` on
`α`, any map `f` and a probability table `P` on `β` positive at every point where `f_* μ` is
positive, `KL(f_* μ ‖ P) + H(μ) = C(μ ‖ P) + H(μ | f)`, with `C(μ ‖ P) = Σ_a μ_a·(−ln P(f a))`. -/
theorem discDiv_coverSum_add_entropy_eq (μ : α → ℝ≥0∞) (f : α → β) (P : β → ℝ≥0∞)
    (hμ : ∑' a, μ a = 1) (hP : ∑' b, P b = 1) (hsupp : ∀ b, coverSum μ f b ≠ 0 → P b ≠ 0) :
    discDiv (coverSum μ f) P + ∑' a, ENNReal.ofReal (Real.negMulLog (μ a).toReal) =
      ∑' a, μ a * ENNReal.ofReal (-Real.log (P (f a)).toReal) +
        ∑' a, μ a * ENNReal.ofReal (-Real.log ((μ a).toReal / (coverSum μ f (f a)).toReal)) := by
  rw [tsum_negMulLog_eq_coverSum_add μ f hμ, ← add_assoc,
    discDiv_add_tsum_negMulLog _ P (by rw [tsum_coverSum, hμ]) hP hsupp, tsum_coverSum_mul]

/-- **The lower bound**: `C(μ ‖ P) ≤ KL(f_* μ ‖ P) + H(μ)` in `[0, ∞]`; where `H(μ)` is finite this
is `max(C − H, 0) ≤ KL`. Here `C(μ ‖ P)` is `Σ_a μ_a·(−ln P(f a))` and `H(μ)` the entropy of `μ`;
`μ` and `P` are probability tables, `f` is any map and `P` is positive at every point where `f_* μ`
is positive. -/
theorem cross_le_discDiv_coverSum_add_entropy (μ : α → ℝ≥0∞) (f : α → β) (P : β → ℝ≥0∞)
    (hμ : ∑' a, μ a = 1) (hP : ∑' b, P b = 1) (hsupp : ∀ b, coverSum μ f b ≠ 0 → P b ≠ 0) :
    ∑' a, μ a * ENNReal.ofReal (-Real.log (P (f a)).toReal) ≤
      discDiv (coverSum μ f) P + ∑' a, ENNReal.ofReal (Real.negMulLog (μ a).toReal) := by
  rw [discDiv_coverSum_add_entropy_eq μ f P hμ hP hsupp]
  exact le_self_add

/-- **The bracket on the conditional entropy**: at finite fibres and any table of finite total,
`H(μ | f) ≤ Σ_a μ_a·ln #f⁻¹(f a)`; on each fibre the conditional table has entropy at most the
logarithm of the fibre's size. -/
theorem condEntropy_le_tsum_log_card_fiber (μ : α → ℝ≥0∞) (f : α → β) (hμ : ∑' a, μ a ≠ ⊤)
    (hfin : ∀ b, Finite {x : α // f x = b}) :
    ∑' a, μ a * ENNReal.ofReal (-Real.log ((μ a).toReal / (coverSum μ f (f a)).toReal)) ≤
      ∑' a, μ a * ENNReal.ofReal (Real.log (Nat.card {x : α // f x = f a} : ℝ)) := by
  classical
  have hνt : ∀ b, coverSum μ f b ≠ ⊤ := fun b =>
    ne_top_of_le_ne_top hμ (coverSum_le_tsum μ f b)
  have hμt : ∀ a, μ a ≠ ⊤ := fun a => ne_top_of_le_ne_top (hνt (f a)) (le_coverSum_self μ f a)
  have hfib : ∀ g : α → ℝ≥0∞, ∑' a, g a = ∑' b : β, ∑' t : {x : α // f x = b}, g t.1 :=
    fun g => by
      rw [← (Equiv.sigmaFiberEquiv f).tsum_eq, ENNReal.tsum_sigma']
      rfl
  rw [hfib, hfib]
  refine ENNReal.tsum_le_tsum fun b => ?_
  have : Fintype {x : α // f x = b} := Fintype.ofFinite _
  have hN : (Nat.card {x : α // f x = b} : ℝ) = Fintype.card {x : α // f x = b} := by
    exact_mod_cast Nat.card_eq_fintype_card
  have hνb : coverSum μ f b = ∑ t : {x : α // f x = b}, μ t.1 := by
    rw [coverSum, tsum_fintype]
  rw [tsum_fintype, tsum_fintype]
  have hterm : ∀ t : {x : α // f x = b},
      μ t.1 * ENNReal.ofReal (-Real.log ((μ t.1).toReal / (coverSum μ f (f t.1)).toReal)) =
        ENNReal.ofReal ((μ t.1).toReal * -Real.log ((μ t.1).toReal / (coverSum μ f b).toReal)) := by
    intro t
    rw [t.2, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hμt _)]
  have hterm' : ∀ t : {x : α // f x = b},
      μ t.1 * ENNReal.ofReal (Real.log (Nat.card {x : α // f x = f t.1} : ℝ)) =
        ENNReal.ofReal (Real.log (Nat.card {x : α // f x = b} : ℝ)) * μ t.1 := fun t => by
    rw [t.2, mul_comm]
  simp only [hterm, hterm']
  rw [← Finset.mul_sum, ← hνb]
  have hle : ∀ t : {x : α // f x = b}, μ t.1 ≤ coverSum μ f b := fun t => by
    have := le_coverSum_self μ f t.1
    rwa [t.2] at this
  by_cases h0 : coverSum μ f b = 0
  · have hz : ∀ t : {x : α // f x = b}, (μ t.1).toReal = 0 := fun t => by
      have := hle t
      rw [h0, nonpos_iff_eq_zero] at this
      rw [this, ENNReal.toReal_zero]
    simp [hz]
  have hy0 : 0 < (coverSum μ f b).toReal := ENNReal.toReal_pos h0 (hνt b)
  have hxy : ∀ t : {x : α // f x = b}, (μ t.1).toReal ≤ (coverSum μ f b).toReal := fun t =>
    ENNReal.toReal_mono (hνt b) (hle t)
  have hA : ∀ t : {x : α // f x = b},
      0 ≤ (μ t.1).toReal * -Real.log ((μ t.1).toReal / (coverSum μ f b).toReal) := fun t =>
    mul_nonneg ENNReal.toReal_nonneg (neg_nonneg.2 (Real.log_nonpos
      (div_nonneg ENNReal.toReal_nonneg hy0.le) (div_le_one_of_le₀ (hxy t) hy0.le)))
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hA t]
  conv_rhs => rw [← ENNReal.ofReal_toReal (hνt b), ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : ∑ t : {x : α // f x = b}, (μ t.1).toReal = (coverSum μ f b).toReal := by
    rw [hνb, ENNReal.toReal_sum fun t _ => hμt _]
  have hq : ∑ t ∈ (Finset.univ : Finset {x : α // f x = b}),
      (μ t.1).toReal / (coverSum μ f b).toReal = 1 := by
    rw [← Finset.sum_div, hsum, div_self hy0.ne']
  have hJ := Real.sum_negMulLog_add_sum_mul_log_le (s := Finset.univ)
    (q := fun t : {x : α // f x = b} => (μ t.1).toReal / (coverSum μ f b).toReal)
    (b := fun _ => 1) (fun t _ => div_nonneg ENNReal.toReal_nonneg hy0.le) hq
    (fun _ _ => one_pos)
  simp only [Real.log_one, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at hJ
  rw [hN]
  have hrw : ∀ t : {x : α // f x = b},
      (μ t.1).toReal * -Real.log ((μ t.1).toReal / (coverSum μ f b).toReal) =
        (coverSum μ f b).toReal * Real.negMulLog ((μ t.1).toReal / (coverSum μ f b).toReal) :=
    fun t => by
      rw [Real.negMulLog]
      field_simp
  simp only [hrw]
  rw [← Finset.mul_sum, mul_comm (Real.log _)]
  exact mul_le_mul_of_nonneg_left hJ hy0.le

/-- **The upper bound**: at finite fibres, `KL(f_* μ ‖ P) + H(μ) ≤ C(μ ‖ P) + Σ_a μ_a·ln #f⁻¹(f a)`
in `[0, ∞]`. Here `C(μ ‖ P)` is `Σ_a μ_a·(−ln P(f a))` and `H(μ)` the entropy of `μ`; `μ` and `P`
are probability tables, `f` is any map and `P` is positive at every point where `f_* μ` is positive.
-/
theorem discDiv_coverSum_add_entropy_le (μ : α → ℝ≥0∞) (f : α → β) (P : β → ℝ≥0∞)
    (hμ : ∑' a, μ a = 1) (hP : ∑' b, P b = 1) (hsupp : ∀ b, coverSum μ f b ≠ 0 → P b ≠ 0)
    (hfin : ∀ b, Finite {x : α // f x = b}) :
    discDiv (coverSum μ f) P + ∑' a, ENNReal.ofReal (Real.negMulLog (μ a).toReal) ≤
      ∑' a, μ a * ENNReal.ofReal (-Real.log (P (f a)).toReal) +
        ∑' a, μ a * ENNReal.ofReal (Real.log (Nat.card {x : α // f x = f a} : ℝ)) := by
  rw [discDiv_coverSum_add_entropy_eq μ f P hμ hP hsupp]
  exact add_le_add_right (condEntropy_le_tsum_log_card_fiber μ f
    (by rw [hμ]; exact ENNReal.one_ne_top) hfin) _

end InformationTheory
