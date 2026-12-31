/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.OneCounterPattern
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.GreatestFixedPointAgreement
import PricedGrammars.Countable.OneCounterPricing

/-!
# Witness: a one-counter pattern whose level ratios have no limit

On a productive one-counter pattern with finitely many rules per level and no interior terminal
production, at a share profile and a positive level-homogeneous charge, the solved charge `Γ̄(n)` is
unbounded in the level `n`, and the equation `shr = 1` for the share series `shr` has a root in
`[1, ∞)` (`OneCounterPattern.oneCounter_pricing_of_no_interior_terminal`). The ratio
`Γ̄(n + 1)/Γ̄(n)` need not tend to the largest root `zr`, nor to anything. In the pattern of this
module every step moves the level by two: an interior rule either references the level `n + 2` once
or the level `n − 2` twice, at equal shares and the unit charge, and the two boundary rules `R_0`
and `R_1` stop. The even and the odd levels never meet and are copies of each other, so
`Γ̄(2k + 1) = Γ̄(2k)`: the ratio is `1` at every even level, while the charge grows at least like
`3^k` along the levels `2k`, and `zr = √(2 + √2) > 1`.

## Main definitions

* `OneCounterPattern.StepTwoWitness.stepTwo` — the pattern.
* `OneCounterPattern.StepTwoWitness.equalShares` — its equal shares, as a share profile.
* `OneCounterPattern.StepTwoWitness.solved` — its solved charge at the unit charge, by level.

## Main results

* `OneCounterPattern.StepTwoWitness.isGreatest_shareHarmonic` — `√(2 + √2)` is the greatest
  nonzero root of `shr = 1`.
* `OneCounterPattern.StepTwoWitness.solved_two_mul_add_one` — `Γ̄(2k + 1) = Γ̄(2k)`.
* `OneCounterPattern.StepTwoWitness.three_pow_le_solved` — `3^k ≤ Γ̄(2k)`.
* `OneCounterPattern.StepTwoWitness.not_tendsto_ratio` — `Γ̄(n + 1)/Γ̄(n)` tends to no real limit.
* `OneCounterPattern.StepTwoWitness.stepTwo_witness` — the hypotheses and the failure together: a
  productive pattern, share-homogeneous at the unit charge and a share profile, with no interior
  terminal production and a non-degenerate interior.

## Modeling decisions

* The ratio is read in the reals; the solved charge is finite and at least one at every level.
* The interior production `true` steps down with two references and `false` steps up with one, so
  the pattern branches.

## Scope

* The pattern shows that a common divisor of the shifts can keep the level ratios from having a
  limit. Whether the ratio tends to `zr` when the shifts have no common divisor is not treated.
* The growth of `Γ̄(2k)` is bounded below only, and by `3^k`, not by `zr^{2k} = (2 + √2)^k`.

## Tags

witness, one-counter pattern, solved charge, level ratio, share series, periodic
-/

@[expose] public section

noncomputable section

open Filter
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace OneCounterPattern

namespace StepTwoWitness

open CountableSkeleton

/-- **The pattern**: boundary `2`, one rule per level; the boundary rules stop; an interior rule
steps down two levels with two references (`true`) or up two levels with one (`false`). -/
abbrev stepTwo : OneCounterPattern.{0} Unit where
  nBd := 2
  one_le_nBd := one_le_two
  BoundaryProduction _ _ := Unit
  InteriorProduction _ := Bool
  boundaryFinite _ _ := inferInstance
  boundaryNonempty _ _ _ := inferInstance
  interiorFintype _ := inferInstance
  interiorNonempty _ := inferInstance
  boundaryMult _ _ _ := 0
  interiorMult _ b := Bool.rec (Finsupp.single (2, ()) 1) (Finsupp.single (-2, ()) 2) b
  neg_nBd_le_shift _ b y hy := by
    cases b <;> rw [Finsupp.single_apply_ne_zero] at hy <;> rw [hy.1] <;> norm_num

/-- **The equal shares**: `1` at the production of a boundary rule, `1/2` at an interior one. -/
def equalShares : ∀ R, (oneCounter stepTwo).Production R → ℝ≥0∞ :=
  fun _ p => match p with
    | ⟨Sum.inl _, _⟩ => 1
    | ⟨Sum.inr _, _⟩ => 2⁻¹

/-- **The solved charge by level** at the equal shares and the unit charge. -/
def solved (n : ℕ) : ℝ≥0∞ :=
  (oneCounter stepTwo).chargedLfp (oneCounter stepTwo).unitCharge equalShares (n, ())

/-! ### The data -/

theorem isShareProfile_equalShares : (oneCounter stepTwo).IsShareProfile equalShares := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, ⟨⟩⟩ ⟨_ | _, h⟩ <;> simp [equalShares]
  · rintro ⟨n, ⟨⟩⟩
    rw [shareScale]
    by_cases hn : n < stepTwo.nBd
    · rw [← (stepTwo.boundaryEquiv hn ()).tsum_eq]
      simp [boundaryEquiv, equalShares]
    · rw [← (stepTwo.interiorEquiv (not_lt.1 hn) ()).tsum_eq]
      rw [tsum_fintype, Fintype.sum_bool]
      exact ENNReal.inv_two_add_inv_two

theorem isShareHomogeneous_equalShares :
    stepTwo.IsShareHomogeneous (oneCounter stepTwo).unitCharge equalShares :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem interiorMult_ne_zero (φ : Unit) (p : stepTwo.InteriorProduction φ) :
    stepTwo.interiorMult φ p ≠ 0 := by
  cases p <;> simp

theorem not_isDegenerateInterior : ¬ stepTwo.IsDegenerateInterior := fun h => by
  have h1 := h () true
  simp at h1

theorem productive_stepTwo : (oneCounter stepTwo).Productive := by
  rintro ⟨n, ⟨⟩⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < stepTwo.nBd
    · exact .step (stepTwo.boundaryEquiv hn () ()) fun S hS => absurd rfl hS
    · refine .step (stepTwo.interiorProd (not_lt.1 hn) (φ := ()) true) ?_
      rintro ⟨k, ⟨⟩⟩ hS
      rw [mult_interiorProd_apply] at hS
      have h1 := (Finsupp.single_apply_ne_zero.1 hS).1
      have h2 : (k : ℤ) - n = -2 := (Prod.mk.inj h1).1
      exact ih k (by omega)

/-! ### The share series -/

theorem shareHarmonic_equalShares {z : ℝ} (hz : z ≠ 0) :
    stepTwo.shareHarmonic equalShares () z = 1 / (2 * z ^ 2) + z ^ 2 / 4 := by
  have h1 : stepTwo.shiftPolynomial (φ := ()) true z = 2 * (z ^ 2)⁻¹ := by
    simp [shiftPolynomial]
  have h0 : stepTwo.shiftPolynomial (φ := ()) false z = z ^ 2 := by
    simp [shiftPolynomial]
  rw [shareHarmonic, Fintype.sum_bool, h1, h0]
  simp only [interiorRow, interiorProd, equalShares, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  field_simp
  ring

/-- **The greatest nonzero root of the share series** of the step-two pattern at the equal shares is
`√(2 + √2)`. -/
theorem isGreatest_shareHarmonic :
    IsGreatest {z : ℝ | z ≠ 0 ∧ stepTwo.shareHarmonic equalShares () z = 1} √(2 + √2) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hw : √(2 + √2) ^ 2 = 2 + √2 := Real.sq_sqrt (by linarith)
  have hp : 0 < √(2 + √2) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨hp.ne', ?_⟩, fun z hz => ?_⟩
  · rw [shareHarmonic_equalShares hp.ne', hw]
    have : (2 + √2) ≠ 0 := by linarith
    field_simp
    nlinarith
  · obtain ⟨hz0, hz1⟩ := hz
    rw [shareHarmonic_equalShares hz0] at hz1
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    field_simp at hz1
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (z ^ 2 - 2 - √2)]

/-! ### The two classes of levels are copies of each other -/

/-- The other level of the pair `{2k, 2k + 1}`. -/
def partner (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

theorem partner_two_mul (k : ℕ) : partner (2 * k) = 2 * k + 1 := by simp [partner]

theorem partner_two_mul_add_one (k : ℕ) : partner (2 * k + 1) = 2 * k := by
  rw [partner, if_neg (by omega)]; omega

/-- The charged operator at a boundary level reads `1`. Here the pattern is the step-two pattern, at
the unit charge and equal shares. -/
theorem chargedPhiAtShares_stepTwo_boundary (x : ℕ × Unit → ℝ≥0∞) {n : ℕ} (hn : n < 2) :
    (oneCounter stepTwo).chargedPhiAtShares (oneCounter stepTwo).unitCharge equalShares x
      (n, ()) = 1 := by
  change (∑' p, _)⁻¹ = _
  rw [← (stepTwo.boundaryEquiv hn ()).tsum_eq]
  simp [boundaryEquiv, equalShares, prodCharge, unitCharge]

/-- The charged operator at an interior level `n + 2` reads the levels `n + 4` and `n`. Here the
pattern is the step-two pattern, at the unit charge and equal shares. -/
theorem chargedPhiAtShares_stepTwo_interior (x : ℕ × Unit → ℝ≥0∞) (n : ℕ) :
    (oneCounter stepTwo).chargedPhiAtShares (oneCounter stepTwo).unitCharge equalShares x
      (n + 2, ()) = (2⁻¹ / (1 + 2 * x (n, ())) + 2⁻¹ / (1 + x (n + 4, ())))⁻¹ := by
  rw [chargedPhiAtShares_oneCounter_interior _ _ _ (Nat.le_add_left 2 n), Fintype.sum_bool]
  have h1 : (((n + 2 : ℕ) : ℤ) + -2).toNat = n := by omega
  have h2 : (((n + 2 : ℕ) : ℤ) + 2).toNat = n + 4 := by omega
  have h3 : ∀ (j : ℤ) (c : ℕ) (hc : c ≠ 0),
      ∑ y ∈ (Finsupp.single (j, ()) c).support,
        ((Finsupp.single (j, ()) c : ℤ × Unit →₀ ℕ) y : ℝ≥0∞) *
          x ((((n + 2 : ℕ) : ℤ) + y.1).toNat, y.2) = c * x ((((n + 2 : ℕ) : ℤ) + j).toNat, ()) :=
    fun j c hc => by
      rw [Finset.sum_eq_single (j, ())]
      · simp
      · intro y _ hy
        simp [Finsupp.single_eq_of_ne hy]
      · intro h
        exact absurd (Finsupp.mem_support_iff.2 (by simpa using hc)) h
  change (2⁻¹ / (((1 : ℝ≥0) : ℝ≥0∞) + _) + 2⁻¹ / (((1 : ℝ≥0) : ℝ≥0∞) + _))⁻¹ = _
  rw [h3 (-2) 2 two_ne_zero, h3 2 1 one_ne_zero, h1, h2]
  simp

/-- **The charge at the partner is at least the charge**, the partner of `2k` being `2k + 1` and
that of `2k + 1` being `2k`. Here the charge is the solved charge of the step-two pattern at the
unit charge and equal shares. -/
theorem solved_le_partner (n : ℕ) : solved n ≤ solved (partner n) := by
  refine OrderHom.lfp_le_fixed
    ((oneCounter stepTwo).chargedPhiAtShares (oneCounter stepTwo).unitCharge equalShares)
    (a := fun R => solved (partner R.1)) ?_ (n, ())
  funext ⟨n, u⟩
  obtain ⟨⟩ := u
  have hfix := chargedPhiAtShares_chargedLfp (oneCounter stepTwo).unitCharge equalShares
  rcases lt_or_ge n 2 with hn | hn
  · rw [chargedPhiAtShares_stepTwo_boundary _ hn]
    have hp : partner n < 2 := by unfold partner; split_ifs <;> omega
    exact (chargedPhiAtShares_stepTwo_boundary _ hp).symm.trans (congrFun hfix (partner n, ()))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [chargedPhiAtShares_stepTwo_interior]
    have h1 : partner (j + 2) = partner j + 2 := by unfold partner; split_ifs <;> omega
    have h2 : partner (j + 4) = partner j + 4 := by unfold partner; split_ifs <;> omega
    refine Eq.trans ?_ (congrFun hfix (partner (j + 2), ()))
    rw [h1, chargedPhiAtShares_stepTwo_interior]
    simp only [h2, solved]

/-- **The odd level carries the charge of the even one**: `Γ̄(2k + 1) = Γ̄(2k)`. Here `Γ̄` is the
solved charge of the step-two pattern at the unit charge and equal shares. -/
theorem solved_two_mul_add_one (k : ℕ) : solved (2 * k + 1) = solved (2 * k) := by
  refine le_antisymm ?_ ?_
  · simpa [partner_two_mul_add_one] using solved_le_partner (2 * k + 1)
  · simpa [partner_two_mul] using solved_le_partner (2 * k)

/-! ### The growth, and the failure of the ratio -/

theorem solved_ne_top (n : ℕ) : solved n ≠ ⊤ :=
  ((chargedLfp_le_structuralBound _ isShareProfile_equalShares.1 _).trans_lt
    (structuralBound_lt_top _ isShareProfile_equalShares.1 (productive_stepTwo _))).ne

/-- **One step of the lower bound**: `(1/2)/(1 + 2t) + (1/2)/(1 + 9t) ≤ 1/(3t)` at `t > 0`. -/
theorem lowerBound_step (t : ℝ≥0) (ht : 0 < t) :
    (2⁻¹ : ℝ≥0∞) / (1 + 2 * t) + 2⁻¹ / (1 + (9 * t : ℝ≥0)) ≤ ((3 * t : ℝ≥0) : ℝ≥0∞)⁻¹ := by
  have h : (2⁻¹ : ℝ≥0) / (1 + 2 * t) + 2⁻¹ / (1 + 9 * t) ≤ (3 * t)⁻¹ := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have ht' : (0 : ℝ) < t := ht
    rw [div_add_div _ _ (by positivity) (by positivity), ← one_div (3 * (t : ℝ)),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos ht' ht']
  have h' := ENNReal.coe_le_coe.2 h
  rw [ENNReal.coe_inv (by positivity), ENNReal.coe_add, ENNReal.coe_div (by positivity),
    ENNReal.coe_div (by positivity)] at h'
  simpa using h'

/-- **The charge grows at least like `3^k`** along the levels `2k`. Here the charge is the solved
charge of the step-two pattern at the unit charge and equal shares. -/
theorem three_pow_le_solved (k : ℕ) : (3 : ℝ≥0∞) ^ k ≤ solved (2 * k) := by
  have hsub : (oneCounter stepTwo).IsSubsolution (oneCounter stepTwo).unitCharge equalShares
      fun R => ((3 ^ (R.1 / 2) : ℝ≥0) : ℝ≥0∞) := by
    rintro ⟨n, ⟨⟩⟩
    rcases lt_or_ge n 2 with hn | hn
    · rw [chargedPhiAtShares_stepTwo_boundary _ hn]
      simp [Nat.div_eq_of_lt hn]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [chargedPhiAtShares_stepTwo_interior, ENNReal.le_inv_iff_le_inv]
      have h1 : (j + 2) / 2 = j / 2 + 1 := by omega
      have h2 : (j + 4) / 2 = j / 2 + 2 := by omega
      have h := lowerBound_step (3 ^ (j / 2)) (by positivity)
      simp only [h1, h2]
      convert h using 5 <;> ring_nf
  have h := OrderHom.le_gfp _ hsub (2 * k, ())
  rw [gfp_eq_chargedLfp_of_hasChargeFloor productive_stepTwo isShareProfile_equalShares.1
    hasChargeFloor_unitCharge fun R => (isShareProfile_equalShares.2 R).le] at h
  have h1 : 2 * k / 2 = k := by omega
  simp only [h1, ENNReal.coe_pow, ENNReal.coe_ofNat] at h
  exact h

/-- **The level ratios have no limit**: `Γ̄(n + 1)/Γ̄(n)` tends to no real number. Here `Γ̄` is the
solved charge of the step-two pattern at the unit charge and equal shares. -/
theorem not_tendsto_ratio (L : ℝ) :
    ¬ Tendsto (fun n => (solved (n + 1)).toReal / (solved n).toReal) atTop (𝓝 L) := by
  intro h
  have hlow : ∀ k, (3 : ℝ) ^ k ≤ (solved (2 * k)).toReal := fun k => by
    have := ENNReal.toReal_mono (solved_ne_top _) (three_pow_le_solved k)
    simpa using this
  have hpos : ∀ n, 0 < (solved n).toReal := fun n => by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact lt_of_lt_of_le (by positivity) (hlow k)
    · rw [solved_two_mul_add_one]; exact lt_of_lt_of_le (by positivity) (hlow k)
  have hL : L = 1 := by
    have h1 := h.comp (tendsto_id.const_mul_atTop' (r := 2) two_pos)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => ?_)
    simp only [Function.comp_apply, id, solved_two_mul_add_one]
    exact (div_self (hpos _).ne').symm
  subst hL
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h.eventually (gt_mem_nhds (show (1 : ℝ) < 3 / 2 by norm_num)))
  have hstep : ∀ j, (solved (2 * N + j)).toReal ≤ (solved (2 * N)).toReal * (3 / 2) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := (div_lt_iff₀ (hpos _)).1 (hN (2 * N + j) (by omega))
      calc (solved (2 * N + (j + 1))).toReal ≤ 3 / 2 * (solved (2 * N + j)).toReal := h1.le
        _ ≤ 3 / 2 * ((solved (2 * N)).toReal * (3 / 2) ^ j) := by gcongr
        _ = _ := by ring
  have hbd : ∀ k : ℕ, (4 / 3 : ℝ) ^ k ≤ (solved (2 * N)).toReal := fun k => by
    have h1 := (hlow (N + k)).trans (by simpa [mul_add] using hstep (2 * k))
    have h2 : (3 : ℝ) ^ k ≤ 3 ^ (N + k) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (4 / 3 : ℝ) ^ k * (3 / 2) ^ (2 * k) = 3 ^ k := by
      rw [pow_mul, ← mul_pow]; norm_num
    have h4 : (0 : ℝ) < (3 / 2) ^ (2 * k) := by positivity
    exact le_of_mul_le_mul_right (h3.trans_le (h2.trans h1)) h4
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (solved (2 * N)).toReal
    (show (1 : ℝ) < 4 / 3 by norm_num)
  exact absurd (hbd k) (not_le.2 hk)

/-- **The level ratios need not tend to the greatest root of the share series.** The step-two
pattern is productive, at the equal shares (a share profile) and the unit charge, both the same at
every interior level; it has no interior terminal production, and an interior production with two
references. The greatest root of `shr = 1` is `√(2 + √2) > 1`, the ratio `Γ̄(n + 1)/Γ̄(n)` is `1` at
every even level, and it tends to no limit. -/
theorem stepTwo_witness :
    (oneCounter stepTwo).Productive ∧ (oneCounter stepTwo).IsShareProfile equalShares ∧
      stepTwo.IsShareHomogeneous (oneCounter stepTwo).unitCharge equalShares ∧
      (∀ (φ : Unit) (p : stepTwo.InteriorProduction φ), stepTwo.interiorMult φ p ≠ 0) ∧
      ¬ stepTwo.IsDegenerateInterior ∧
      IsGreatest {z : ℝ | z ≠ 0 ∧ stepTwo.shareHarmonic equalShares () z = 1} √(2 + √2) ∧
      1 < √(2 + √2) ∧
      (∀ k, (solved (2 * k + 1)).toReal / (solved (2 * k)).toReal = 1) ∧
      ∀ L : ℝ, ¬ Tendsto (fun n => (solved (n + 1)).toReal / (solved n).toReal) atTop (𝓝 L) := by
  refine ⟨productive_stepTwo, isShareProfile_equalShares, isShareHomogeneous_equalShares,
    interiorMult_ne_zero, not_isDegenerateInterior, isGreatest_shareHarmonic, ?_, fun k => ?_,
    not_tendsto_ratio⟩
  · rw [Real.lt_sqrt zero_le_one]
    linarith [Real.sqrt_nonneg 2]
  · rw [solved_two_mul_add_one]
    refine div_self (ENNReal.toReal_pos (fun h => ?_) (solved_ne_top _)).ne'
    have := three_pow_le_solved k
    rw [h, nonpos_iff_eq_zero] at this
    exact pow_ne_zero k (by norm_num) this

end StepTwoWitness

end OneCounterPattern

end PricedGrammars

end
