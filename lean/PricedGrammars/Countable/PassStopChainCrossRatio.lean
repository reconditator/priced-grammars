/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PassStopChain
public import PricedGrammars.Countable.PassStopChainUniqueness
import PricedGrammars.Countable.GreatestSecant
import PricedGrammars.Countable.LeastGreatestSecant
import PricedGrammars.Countable.PassStopChainSolvedChargeInterval

/-!
# The cross-ratio of solved charges on a pass/stop chain, and which are within a bounded factor

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{k_n}` (`k_n ≥ 1`) at positive finite shares `m` (not
normalised) and a positive charge `γ`, the pricing step at level `n` is a Möbius map of the value
at the next level. A Möbius map keeps the cross-ratio of four points, so the cross-ratio of four
solved charges is the same at every rule. With the order of the solved charges read at `R_0`, this
bounds the ratio of two solved charges: if `a(R_0) < x(R_0) ≤ y(R_0) < b(R_0)` for four solved
charges, then `y(R_n) ≤ CR · x(R_n)` at every rule, where `CR` is the cross-ratio of the four values
at `R_0`. Taking the least and the greatest fixed point for `a` and `b`: two solved charges are
within a bounded factor of each other exactly when they are equal or both lie strictly between the
least and the greatest fixed point at `R_0`.

## Main definitions

* `CountableSkeleton.crossRatio` — the cross-ratio `(y − a)(b − x) / ((x − a)(b − y))` of four
  reals.

## Main results

* `CountableSkeleton.passStopStep_crossRatio` — the real pricing step of a pass/stop level with
  `K ≠ 0` keeps the cross-ratio of four points of its domain.
* `CountableSkeleton.le_crossRatio_mul` — for `0 ≤ a < x ≤ y < b`, `y ≤ crossRatio a x y b · x`.
* `CountableSkeleton.IsSolvedCharge.crossRatio_toReal_passStop` — the cross-ratio of four solved
  charges is the same at every rule.
* `CountableSkeleton.IsSolvedCharge.lt_of_apply_zero_lt_passStop` — `x(R_0) < y(R_0)` gives
  `x(R_n) < y(R_n)` at every rule.
* `CountableSkeleton.IsSolvedCharge.toReal_le_crossRatio_mul_passStop` — for four solved charges
  with `a(R_0) < x(R_0) ≤ y(R_0) < b(R_0)`, `y(R_n) ≤ CR · x(R_n)` at every rule, `CR` the
  cross-ratio at `R_0`.
* `CountableSkeleton.IsSolvedCharge.exists_le_smul_passStop` — two solved charges strictly between
  the least and the greatest fixed point at `R_0` satisfy `y ≤ c • x` for a finite `c`.
* `CountableSkeleton.IsSolvedCharge.boundedFactor_iff_passStop` — two solved charges are each
  below a finite multiple of the other iff they are equal or both lie strictly between the least
  and the greatest fixed point at `R_0`.
* `CountableSkeleton.exists_isSolvedCharge_ne_boundedFactor_passStop` — when the sum of the pass
  resistances and the sum of the stop conductances are both finite, there are two different
  solved charges each below a finite multiple of the other: an interior solved charge is not
  alone.

All under the pass/stop chain's standing hypotheses: `k_n(a) = 0`, `k_n(p) ≥ 1`, shares positive
and finite at both productions, a positive charge.

## Modeling decisions

* **The chain and its fixed points** are those of `chain (fun _ => Bool) k` with `false` the
  terminal production and `true` the passing one; the least fixed point is `chargedLfp` and the
  greatest is `OrderHom.gfp` of `chargedPhiAtShares`, both solved charges on every pass/stop chain
  (`isSolvedCharge_chargedLfp_passStop`, `isSolvedCharge_gfp_passStop`).
* **Real and extended values.** The cross-ratio and the bound at a rule are stated on `toReal` of
  the values, which are finite and positive for a solved charge; the bounded-factor statements are
  in `[0, ∞]`, as `y ≤ c • x` with `c ≠ ⊤`, the form of `eq_chargedLfp_of_le_smul` and
  `eq_gfp_of_gfp_le_smul`.
* **The cross-ratio** is a plain real expression; real division by zero is zero, so the
  invariance `IsSolvedCharge.crossRatio_toReal_passStop` holds for any four solved charges, and
  the bound uses it only where the denominators are positive.
* **Route.** The step `t ↦ (C + K t)/(A (C + K t) + B)` (`passStopStep_eq`) is Möbius; the order
  at every rule comes from `IsSolvedCharge.le_of_apply_zero_le_passStop`, strictness from the step
  being a function; the converse of the bounded-factor statement is the least fixed point's and
  the greatest fixed point's isolation, `eq_chargedLfp_of_le_smul` and `eq_gfp_of_gfp_le_smul`.

## Scope

* Only pass/stop chains: two productions per level, one terminal, one passing `k_n` times to the
  next level. Chains with several productions per level are not treated here.
* The factor bound is the cross-ratio at `R_0`; it is not claimed sharp here, and no bound is
  given here in terms of the shares and the charge alone.
* When one of the two sums diverges there is one solved charge, the least and the greatest fixed
  point agree, and the interior is empty (`passStop_chargedLfp_apply_zero_eq_gfp_apply_zero_iff`);
  the statements here then say nothing beyond that.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- **The cross-ratio of four reals** `a, x, y, b`: `(y − a)(b − x) / ((x − a)(b − y))`. JUNK VALUE:
`0` when `x = a` or `y = b`. -/
def crossRatio (a x y b : ℝ) : ℝ := (y - a) * (b - x) / ((x - a) * (b - y))

/-- **The pass/stop step keeps the cross-ratio**: the real pricing step `t ↦ (A + B/(C + K t))⁻¹` of
a pass/stop level keeps the cross-ratio of any four points at which `C + K t > 0`, for `A, B > 0`
and `K ≠ 0` (it is then a Möbius map). -/
theorem passStopStep_crossRatio {A B C K : ℝ} (hA : 0 < A) (hB : 0 < B) (hK : K ≠ 0)
    {a x y b : ℝ} (ha : 0 < C + K * a) (hx : 0 < C + K * x) (hy : 0 < C + K * y)
    (hb : 0 < C + K * b) :
    crossRatio (passStopStep A B C K a) (passStopStep A B C K x) (passStopStep A B C K y)
      (passStopStep A B C K b) = crossRatio a x y b := by
  rw [passStopStep_eq hA hB ha, passStopStep_eq hA hB hx, passStopStep_eq hA hB hy,
    passStopStep_eq hA hB hb]
  unfold crossRatio
  have h1 : ∀ s t : ℝ, 0 < C + K * s → 0 < C + K * t →
      (C + K * s) / (A * (C + K * s) + B) - (C + K * t) / (A * (C + K * t) + B) =
        K * B * (s - t) / ((A * (C + K * s) + B) * (A * (C + K * t) + B)) := by
    intro s t hs ht
    field_simp
    ring
  rw [h1 y a hy ha, h1 b x hb hx, h1 x a hx ha, h1 b y hb hy]
  have : 0 < A * (C + K * a) + B := by positivity
  have : 0 < A * (C + K * x) + B := by positivity
  have : 0 < A * (C + K * y) + B := by positivity
  have : 0 < A * (C + K * b) + B := by positivity
  rcases eq_or_ne (x - a) 0 with h | h
  · simp [h]
  rcases eq_or_ne (b - y) 0 with h' | h'
  · simp [h']
  field_simp

/-- **The cross-ratio bounds the ratio of the two inner points**: for `0 ≤ a < x ≤ y < b`,
`y ≤ crossRatio a x y b · x`. -/
theorem le_crossRatio_mul {a x y b : ℝ} (ha : 0 ≤ a) (hax : a < x) (hxy : x ≤ y) (hyb : y < b) :
    y ≤ crossRatio a x y b * x := by
  unfold crossRatio
  have h1 : 0 < x - a := by linarith
  have h2 : 0 < b - y := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have key : (y - a) * (b - x) * x - y * ((x - a) * (b - y)) =
      (y - x) * (x * (y - a) + a * (b - y)) := by ring
  have : 0 ≤ (y - x) * (x * (y - a) + a * (b - y)) := by
    apply mul_nonneg (by linarith)
    have : 0 ≤ x * (y - a) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ a * (b - y) := mul_nonneg ha (by linarith)
    linarith
  linarith

section PassStop

variable {k : ℕ → Bool → ℕ} {γ : ℕ → Bool → ℝ≥0} {m : ℕ → Bool → ℝ≥0∞}

/-- **Equal at a rule, equal at the start**: two solved charges of a pass/stop chain with the same
value at `R_n` have the same value at `R_0` (the pricing step is a function of the next value). Here
the shares are positive and finite and the charge is positive. -/
theorem IsSolvedCharge.apply_zero_eq_of_apply_eq_passStop (hk : ∀ n, k n false = 0)
    (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) {x y : ℕ → ℝ≥0∞}
    (hx : (chain (fun _ => Bool) k).IsSolvedCharge γ m x)
    (hy : (chain (fun _ => Bool) k).IsSolvedCharge γ m y) {n : ℕ} (h : x n = y n) :
    x 0 = y 0 := by
  have hreal : ∀ n, (x n).toReal = (y n).toReal → (x 0).toReal = (y 0).toReal := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih =>
      intro h
      apply ih
      rw [toReal_passStop_eq hk hγ hm hx n, toReal_passStop_eq hk hγ hm hy n, h]
  rw [← ENNReal.ofReal_toReal (hx.ne_top 0), ← ENNReal.ofReal_toReal (hy.ne_top 0),
    hreal n (by rw [h])]

/-- **Strict order at the start is strict order at every rule**: on a pass/stop chain, two solved
charges with `x(R_0) < y(R_0)` satisfy `x(R_n) < y(R_n)` at every rule. Here the shares are positive
and finite and the charge is positive. -/
theorem IsSolvedCharge.lt_of_apply_zero_lt_passStop (hk : ∀ n, k n false = 0)
    (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    {x y : ℕ → ℝ≥0∞} (hx : (chain (fun _ => Bool) k).IsSolvedCharge γ m x)
    (hy : (chain (fun _ => Bool) k).IsSolvedCharge γ m y) (h0 : x 0 < y 0) (n : ℕ) :
    x n < y n :=
  lt_of_le_of_ne (hx.le_of_apply_zero_le_passStop hk hk1 hγ hm hy h0.le n) fun h =>
    h0.ne (hx.apply_zero_eq_of_apply_eq_passStop hk hγ hm hy h)

/-- **The cross-ratio of four solved charges is the same at every rule** of a pass/stop chain. -/
theorem IsSolvedCharge.crossRatio_toReal_passStop (hk : ∀ n, k n false = 0)
    (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    {a x y b : ℕ → ℝ≥0∞}
    (ha : (chain (fun _ => Bool) k).IsSolvedCharge γ m a)
    (hx : (chain (fun _ => Bool) k).IsSolvedCharge γ m x)
    (hy : (chain (fun _ => Bool) k).IsSolvedCharge γ m y)
    (hb : (chain (fun _ => Bool) k).IsSolvedCharge γ m b) (n : ℕ) :
    crossRatio (a n).toReal (x n).toReal (y n).toReal (b n).toReal =
      crossRatio (a 0).toReal (x 0).toReal (y 0).toReal (b 0).toReal := by
  have hA : ∀ n, 0 < (m n false).toReal / γ n false := fun n => by
    have := hγ n false
    have := ENNReal.toReal_pos (hm n false).1.ne' (hm n false).2
    positivity
  have hB : ∀ n, 0 < (m n true).toReal := fun n =>
    ENNReal.toReal_pos (hm n true).1.ne' (hm n true).2
  have hD : ∀ n (z : ℕ → ℝ≥0∞), 0 < (γ n true : ℝ) + k n true * (z (n + 1)).toReal :=
    fun n z => by
      have := hγ n true
      positivity
  have hK : ∀ n, (k n true : ℝ) ≠ 0 := fun n => Nat.cast_ne_zero.mpr (hk1 n)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih, toReal_passStop_eq hk hγ hm ha n, toReal_passStop_eq hk hγ hm hx n,
      toReal_passStop_eq hk hγ hm hy n, toReal_passStop_eq hk hγ hm hb n,
      passStopStep_crossRatio (hA n) (hB n) (hK n) (hD n a) (hD n x) (hD n y) (hD n b)]

/-- **Only the two ends are alone: the cross-ratio bound.** On a pass/stop chain, four solved
charges with `a(R_0) < x(R_0) ≤ y(R_0) < b(R_0)` satisfy `y(R_n) ≤ CR · x(R_n)` at every rule, where
`CR` is the cross-ratio of the four values at `R_0`. Here the shares are positive and finite and the
charge is positive. -/
theorem IsSolvedCharge.toReal_le_crossRatio_mul_passStop (hk : ∀ n, k n false = 0)
    (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    {a x y b : ℕ → ℝ≥0∞} (ha : (chain (fun _ => Bool) k).IsSolvedCharge γ m a)
    (hx : (chain (fun _ => Bool) k).IsSolvedCharge γ m x)
    (hy : (chain (fun _ => Bool) k).IsSolvedCharge γ m y)
    (hb : (chain (fun _ => Bool) k).IsSolvedCharge γ m b)
    (hax : a 0 < x 0) (hxy : x 0 ≤ y 0) (hyb : y 0 < b 0) (n : ℕ) :
    (y n).toReal ≤
      crossRatio (a 0).toReal (x 0).toReal (y 0).toReal (b 0).toReal * (x n).toReal := by
  rw [← ha.crossRatio_toReal_passStop hk hk1 hγ hm hx hy hb n]
  exact le_crossRatio_mul ENNReal.toReal_nonneg
    ((ENNReal.toReal_lt_toReal (ha.ne_top n) (hx.ne_top n)).2
      (ha.lt_of_apply_zero_lt_passStop hk hk1 hγ hm hx hax n))
    ((ENNReal.toReal_le_toReal (hx.ne_top n) (hy.ne_top n)).2
      (hx.le_of_apply_zero_le_passStop hk hk1 hγ hm hy hxy n))
    ((ENNReal.toReal_lt_toReal (hy.ne_top n) (hb.ne_top n)).2
      (hy.lt_of_apply_zero_lt_passStop hk hk1 hγ hm hb hyb n))

/-- **Two interior solved charges are within a bounded factor**: on a pass/stop chain, if two solved
charges `x`, `y` lie strictly between the least and the greatest fixed point at `R_0`, then
`y ≤ c • x` for a finite `c`. Here the shares are positive and finite and the charge is positive. -/
theorem IsSolvedCharge.exists_le_smul_passStop (hk : ∀ n, k n false = 0)
    (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    {x y : ℕ → ℝ≥0∞} (hx : (chain (fun _ => Bool) k).IsSolvedCharge γ m x)
    (hy : (chain (fun _ => Bool) k).IsSolvedCharge γ m y)
    (hx0 : (chain (fun _ => Bool) k).chargedLfp γ m 0 < x 0)
    (hy0 : y 0 < ((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp 0) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ y ≤ c • x := by
  rcases le_total (x 0) (y 0) with hxy | hyx
  · have ha := isSolvedCharge_chargedLfp_passStop hk hγ hm
    have hb := isSolvedCharge_gfp_passStop hk hγ hm
    refine ⟨ENNReal.ofReal (crossRatio ((chain (fun _ => Bool) k).chargedLfp γ m 0).toReal
      (x 0).toReal (y 0).toReal
      (((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp 0).toReal),
      ENNReal.ofReal_ne_top, fun n => ?_⟩
    have h := ha.toReal_le_crossRatio_mul_passStop hk hk1 hγ hm hx hy hb hx0 hxy hy0 n
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (hy.ne_top n),
      ← ENNReal.ofReal_toReal (hx.ne_top n), ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal h
  · exact ⟨1, ENNReal.one_ne_top, by
      rw [one_smul]
      exact hy.le_of_apply_zero_le_passStop hk hk1 hγ hm hx hyx⟩

/-- **Only the two ends are alone.** On a pass/stop chain, two solved charges `x`, `y` are each
below a finite multiple of the other iff they are equal or both lie strictly between the least and
the greatest fixed point at `R_0`. Here the shares are positive and finite and the charge is
positive. -/
theorem IsSolvedCharge.boundedFactor_iff_passStop (hk : ∀ n, k n false = 0)
    (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    {x y : ℕ → ℝ≥0∞} (hx : (chain (fun _ => Bool) k).IsSolvedCharge γ m x)
    (hy : (chain (fun _ => Bool) k).IsSolvedCharge γ m y) :
    ((∃ c : ℝ≥0∞, c ≠ ⊤ ∧ y ≤ c • x) ∧ ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ x ≤ c • y) ↔
      x = y ∨
        (((chain (fun _ => Bool) k).chargedLfp γ m 0 < x 0 ∧
          x 0 < ((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp 0) ∧
        ((chain (fun _ => Bool) k).chargedLfp γ m 0 < y 0 ∧
          y 0 < ((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp 0)) := by
  have ha := isSolvedCharge_chargedLfp_passStop hk hγ hm
  have hb := isSolvedCharge_gfp_passStop hk hγ hm
  have hγ' : (chain (fun _ => Bool) k).IsPositiveCharge γ := fun n b => hγ n b
  have hm' : (chain (fun _ => Bool) k).IsUnnormalizedShares m := fun n b => hm n b
  -- an end of the interval at `R_0` is the least or the greatest fixed point
  have hend : ∀ {z : ℕ → ℝ≥0∞}, (chain (fun _ => Bool) k).IsSolvedCharge γ m z →
      ¬ ((chain (fun _ => Bool) k).chargedLfp γ m 0 < z 0 ∧
        z 0 < ((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp 0) →
      z = (chain (fun _ => Bool) k).chargedLfp γ m ∨
        z = ((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp := by
    intro z hz hnot
    have hbd := chargedLfp_le_and_le_gfp hz.fixed
    rcases (hbd.1 0).lt_or_eq with h1 | h1
    · have h2 : z 0 = ((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp 0 :=
        (hbd.2 0).antisymm (not_lt.1 fun h2 => hnot ⟨h1, h2⟩)
      exact Or.inr (hz.eq_of_apply_zero_eq_passStop hk hk1 hγ hm hb h2)
    · exact Or.inl (hz.eq_of_apply_zero_eq_passStop hk hk1 hγ hm ha h1.symm)
  constructor
  · rintro ⟨⟨c, hc, hyx⟩, ⟨c', hc', hxy⟩⟩
    by_contra hne
    rw [not_or] at hne
    obtain ⟨hne, hint⟩ := hne
    rcases not_and_or.1 hint with hxe | hye
    · rcases hend hx hxe with rfl | rfl
      · exact hne (eq_chargedLfp_of_le_smul hγ' hm' ha hy hc hyx).symm
      · exact hne (eq_gfp_of_gfp_le_smul hγ' hm' hb hy hc' hxy).symm
    · rcases hend hy hye with rfl | rfl
      · exact hne (eq_chargedLfp_of_le_smul hγ' hm' ha hx hc' hxy)
      · exact hne (eq_gfp_of_gfp_le_smul hγ' hm' hb hx hc hyx)
  · rintro (rfl | ⟨hxi, hyi⟩)
    · exact ⟨⟨1, ENNReal.one_ne_top, by rw [one_smul]⟩, ⟨1, ENNReal.one_ne_top, by rw [one_smul]⟩⟩
    · exact ⟨hx.exists_le_smul_passStop hk hk1 hγ hm hy hxi.1 hyi.2,
        hy.exists_le_smul_passStop hk hk1 hγ hm hx hyi.1 hxi.2⟩

/-- **An interior solved charge is not alone**: on a pass/stop chain whose sum of pass resistances
and sum of stop conductances are both finite, there are two different solved charges, each below a
finite multiple of the other. Here the shares are positive and finite and the charge is positive. -/
theorem exists_isSolvedCharge_ne_boundedFactor_passStop (hk : ∀ n, k n false = 0)
    (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    (hρ : Summable (passStopPassResistance k γ m))
    (hg : Summable (passStopStopConductance k γ m)) :
    ∃ x y : ℕ → ℝ≥0∞, (chain (fun _ => Bool) k).IsSolvedCharge γ m x ∧
      (chain (fun _ => Bool) k).IsSolvedCharge γ m y ∧ x ≠ y ∧
      (∃ c : ℝ≥0∞, c ≠ ⊤ ∧ y ≤ c • x) ∧ ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ x ≤ c • y := by
  have ha := isSolvedCharge_chargedLfp_passStop hk hγ hm
  have hb := isSolvedCharge_gfp_passStop hk hγ hm
  obtain ⟨v, hv1, hv2⟩ := exists_between (passStop_chargedLfp_lt_gfp hk hk1 hγ hm hρ hg)
  obtain ⟨w, hw1, hw2⟩ := exists_between hv2
  obtain ⟨x, hx, hx0, -, -⟩ := exists_isSolvedCharge_passStop hk hk1 hγ hm ha hb hv1.le hv2.le
  obtain ⟨y, hy, hy0, -, -⟩ := exists_isSolvedCharge_passStop hk hk1 hγ hm ha hb
    (hv1.trans hw1).le hw2.le
  refine ⟨x, y, hx, hy, fun h => hw1.ne (by rw [← hx0, ← hy0, h]), ?_⟩
  refine (hx.boundedFactor_iff_passStop hk hk1 hγ hm hy).2 (Or.inr ⟨⟨?_, ?_⟩, ?_, ?_⟩)
  · rw [hx0]; exact hv1
  · rw [hx0]; exact hv2
  · rw [hy0]; exact hv1.trans hw1
  · rw [hy0]; exact hw2

end PassStop

end CountableSkeleton

end PricedGrammars
