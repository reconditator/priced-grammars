/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCutLowerEnd
public import PricedGrammars.Countable.SolveRate
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.SolvedChargeComparison

/-!
# The error of the rule cut in the tail's share

How far the two ends of the rule cut lie from the least fixed point `Γ̄_m`, in the tail's share.
With `υ = chargedFloorModulus γ m Γ̄_m` (the largest factor by which `Φ_m(0)` dominates `Γ̄_m`) and
`τ = sup_R t_A(R)·Γ̄_m(R)/g(R)` (the tail's share at each rule, times `Γ̄_m` over the tail stop's
charge), on a productive skeleton, at unnormalised shares of share scale at most one and a tail
stop's charge `g` with `c ≤ g(R) ≤ γ(p)` for some `c > 0`, the lower end
`CountableSkeleton.ruleCutLowerEnd` misses `Γ̄_m` by at most the fraction `τ/(υ + τ)` where `τ` is
finite, and the rule cut at the kept shares exceeds it by at most `4τ/υ` where `4τ ≤ υ`. Both are
read through the charged operator: a multiple of `Γ̄_m` is a subsolution of the operator with a tail
stop, and another a supersolution of the operator at the kept shares.

## Main results

* `CountableSkeleton.chargedLfp_sub_ruleCutLowerEnd_le` — on a productive skeleton, at
  unnormalised shares of share scale at most one, the tail stop's charge `g` with
  `c ≤ g(R) ≤ γ(p)` for some
  `c > 0`, any kept sets `A`, and `τ` finite: `Γ̄_m(R) − L_A(R) ≤ τ/(υ + τ)·Γ̄_m(R)`.
* `CountableSkeleton.chargedLfp_keptShares_sub_chargedLfp_le` — on a productive skeleton, at
  unnormalised shares of finite share scale, a positive tail stop's charge `g(R) ≤ γ(p)`, any kept
  sets `A`, where
  `4τ ≤ υ`: `Γ̄_{m^A}(R) − Γ̄_m(R) ≤ (4τ/υ)·Γ̄_m(R)`.
* `ENNReal.inv_mul_add_div_le_inv_mul` — `(a x)⁻¹ + τ/x ≤ (b x)⁻¹` from `a⁻¹ + τ ≤ b⁻¹` at a finite
  positive `x`.

## Modeling decisions

* **The modulus form.** The bounds are stated with the floor modulus `υ` of `Γ̄_m` and the quantity
  `τ`, both in `[0, ∞]`; no bound on `Γ̄_m` is a hypothesis of the modulus form. Where `υ` is `0`
  and `τ` positive the lower bound reads `Γ̄_m − L_A ≤ Γ̄_m` and says nothing.
* **The guard `τ ≠ ⊤`.** In `[0, ∞]`, `⊤/(υ + ⊤) = 0`, so without the guard the lower bound would
  claim `L_A = Γ̄_m` wherever `τ = ⊤`.
* **The tail stop's charge.** The tail stop's charge `g(R)` prices the tail of the rule `R` in the
  lower end and in `τ`; the lower bound needs a positive constant at most every `g(R)` (the
  subsolution comparison rests on the uniqueness of the solved charge under a charge floor), the
  upper bound only positivity.

## Scope

* The bounds are informative only as far as `υ` is positive and `τ` small: under a charge floor at
  shares of share scale at most one, `υ` is positive where `Γ̄_m` is bounded
  (`CountableSkeleton.chargedFloorModulus_pos_of_hasChargeFloor`), and `τ` is small where the tail
  shares are uniformly small.
* The upper bound asks `4τ ≤ υ`; outside that region nothing is stated.
* The forms read before solving, in a bound on `Γ̄_m` and the largest tail share, are in
  `PricedGrammars.Countable.RuleCutErrorBoundFiniteLeastFixedPoint`.
* A bound with the tail stop's charge below the row alone, without a positive constant below the
  tail stop's charges, is not stated for the lower end.

## Tags

countable skeleton, rule cut, lower end, error bound, floor modulus, subsolution, supersolution
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- `(a x)⁻¹ + τ/x ≤ (b x)⁻¹` at a finite positive `x` from `a⁻¹ + τ ≤ b⁻¹`. -/
theorem _root_.ENNReal.inv_mul_add_div_le_inv_mul {a b τ x : ℝ≥0∞} (hx0 : x ≠ 0)
    (hxt : x ≠ ⊤) (h : a⁻¹ + τ ≤ b⁻¹) : (a * x)⁻¹ + τ / x ≤ (b * x)⁻¹ := by
  rw [ENNReal.mul_inv (Or.inr hxt) (Or.inr hx0), ENNReal.mul_inv (Or.inr hxt) (Or.inr hx0),
    div_eq_mul_inv, ← add_mul]
  exact mul_le_mul_left h _

/-- **The error of the lower end in the tail's share**: on a productive skeleton, at unnormalised
shares of share scale at most one at every rule, with the tail stop's charge `g` bounded below by
some `c > 0` and `g(R) ≤ γ(p)` for every production `p` of every rule `R`, at any kept sets `A`,
with `υ = chargedFloorModulus γ m Γ̄_m` and `τ = sup_R t_A(R)·Γ̄_m(R)/g(R)` finite,
`Γ̄_m(R) − L_A(R) ≤ τ/(υ + τ)·Γ̄_m(R)` at every rule; by a subsolution comparison on the skeleton
with a tail stop. -/
theorem chargedLfp_sub_ruleCutLowerEnd_le {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hG : G.Productive) (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, G.shareScale m R ≤ 1) {c : ℝ≥0} (hc : 0 < c) {g : V → ℝ≥0}
    (hcg : ∀ R, c ≤ g R) (hg : ∀ R p, g R ≤ γ R p) (A : ∀ R, Set (G.Production R))
    (hτ : ⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S ≠ ⊤) (R : V) :
    G.chargedLfp γ m R - G.ruleCutLowerEnd γ m A g R ≤
      (⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S) /
        (G.chargedFloorModulus γ m (G.chargedLfp γ m) +
          ⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S) * G.chargedLfp γ m R := by
  -- the scalar inequality behind the subsolution
  have hscal : ∀ u t : ℝ≥0∞, u ≤ 1 → t ≠ ⊤ →
      (1 - t / (u + t) + (1 - (1 - t / (u + t))) * u)⁻¹ + t ≤ (1 - t / (u + t))⁻¹ := by
    intro u t hu ht
    rcases eq_or_ne t 0 with h0 | h0
    · simp [h0]
    rcases eq_or_ne u 0 with hu0 | hu0
    · simp [hu0, ENNReal.div_self h0 ht]
    have hut : u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hu
    lift u to ℝ≥0 using hut
    lift t to ℝ≥0 using ht
    have hu0' : (0 : ℝ≥0) < u := pos_iff_ne_zero.mpr (by exact_mod_cast hu0)
    have ht0' : (0 : ℝ≥0) < t := pos_iff_ne_zero.mpr (by exact_mod_cast h0)
    have hu1 : u ≤ 1 := by exact_mod_cast hu
    have hq : (t : ℝ≥0∞) / (u + t) = ((t / (u + t) : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, ENNReal.coe_div (by positivity)]
    have hq1 : t / (u + t) < 1 := (div_lt_one (by positivity)).mpr
      (lt_add_of_pos_left _ hu0')
    set q := t / (u + t) with hqdef
    rw [hq, ← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_sub, ← ENNReal.coe_mul,
      ← ENNReal.coe_add]
    have hl0 : (0 : ℝ≥0) < 1 - q := tsub_pos_of_lt hq1
    have ha0 : (0 : ℝ≥0) < 1 - q + (1 - (1 - q)) * u := lt_add_of_pos_of_le hl0 zero_le
    rw [← ENNReal.coe_inv ha0.ne', ← ENNReal.coe_inv hl0.ne', ← ENNReal.coe_add,
      ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    have h1q : (1 - (1 - q) : ℝ≥0) = q := tsub_tsub_cancel_of_le hq1.le
    rw [h1q]
    push_cast [NNReal.coe_sub hq1.le]
    have hqr : (q : ℝ) = t / (u + t) := by rw [hqdef]; push_cast; ring
    rw [hqr]
    have hu0r : (0 : ℝ) < u := hu0'
    have ht0r : (0 : ℝ) < t := ht0'
    have hu1r : (u : ℝ) ≤ 1 := hu1
    have e1 : (1 : ℝ) - t / (u + t) = u / (u + t) := by field_simp; ring
    rw [e1]
    have e2 : (u : ℝ) / (u + t) + t / (u + t) * u = u * (1 + t) / (u + t) := by field_simp
    rw [e2, inv_div, inv_div]
    have e3 : ((u : ℝ) + t) / u - ((u + t) / (u * (1 + t)) + t) =
        t ^ 2 * (1 - u) / (u * (1 + t)) := by field_simp; ring
    have h4 : 0 ≤ (t : ℝ) ^ 2 * (1 - u) / (u * (1 + t)) := by
      have : (0 : ℝ) ≤ 1 - u := by linarith
      positivity
    linarith
  set Γ := G.chargedLfp γ m with hΓdef
  set υ := G.chargedFloorModulus γ m Γ with hυdef
  set τ := ⨆ S, G.tailShare m A S * Γ S / g S with hτdef
  have hRF : G.HasPositiveRuleFloor γ m := HasPerRuleChargeFloor.hasPositiveRuleFloor
    (fun R => ⟨g R, hc.trans_le (hcg R), hg R⟩)
    fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hms R)
  have hΓfix : G.chargedPhiAtShares γ m Γ = Γ := chargedPhiAtShares_chargedLfp γ m
  have hΓ0 : ∀ S, Γ S ≠ 0 := fun S => (chargedLfp_pos hRF S).ne'
  have hΓtop : ∀ S, Γ S ≠ ⊤ := fun S => ne_top_of_le_ne_top
    (structuralBound_lt_top γ hm (hG S)).ne (chargedLfp_le_structuralBound γ hm S)
  have hυ1 : υ ≤ 1 := by
    have : Nonempty V := ⟨R⟩
    exact chargedFloorModulus_le_one hΓfix
  set l := 1 - τ / (υ + τ) with hldef
  have hq1 : τ / (υ + τ) ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
  have hl1 : l ≤ 1 := tsub_le_self
  have h1l : 1 - l = τ / (υ + τ) := ENNReal.sub_sub_cancel ENNReal.one_ne_top hq1
  -- `l Γ̄` lies below the lower end
  have hlL : l • Γ ≤ G.ruleCutLowerEnd γ m A g := by
    by_cases hl0 : l = 0
    · rw [hl0, zero_smul]
      exact zero_le
    refine le_chargedLfp_of_isSubsolution (s := Γ) ⟨c, hc, fun S o => ?_⟩
      (fun S => (shareScale_withTailStop_tailStopShares m A S).trans_le (hms S))
      (fun S => ?_) (fun S => ENNReal.mul_pos hl0 (hΓ0 S)) ?_
      (fun S => (mul_le_mul_left hl1 _).trans_eq (one_mul _)) hΓtop
    · cases o with
      | none => exact hcg S
      | some p => exact (hcg S).trans (hg S p)
    · -- the subsolution inequality at `S`
      change l * Γ S ≤ _
      rw [withTailStop_chargedPhiAtShares_apply, ← inv_inv (l * Γ S)]
      refine ENNReal.inv_le_inv.mpr ?_
      have hkept : ∑' p, G.keptShares m A S p / G.prodCharge γ (l • Γ) p ≤
          (G.chargedPhiAtShares γ m (l • Γ) S)⁻¹ := by
        rw [chargedPhiAtShares_apply, inv_inv]
        exact ENNReal.tsum_le_tsum fun p => ENNReal.div_le_div_right (keptShares_le _ _ _ _) _
      have hconc := chargedPhiAtShares_smul_concave γ hm hl1 Γ S
      rw [hΓfix] at hconc
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconc
      have hmod : υ * Γ S ≤ G.chargedPhiAtShares γ m 0 S := chargedFloorModulus_mul_le hΓtop S
      have hlow : (l + (1 - l) * υ) * Γ S ≤ G.chargedPhiAtShares γ m (l • Γ) S := by
        calc (l + (1 - l) * υ) * Γ S = l * Γ S + (1 - l) * (υ * Γ S) := by ring
          _ ≤ l * Γ S + (1 - l) * G.chargedPhiAtShares γ m 0 S := by gcongr
          _ ≤ _ := hconc
      have htail : G.tailShare m A S / g S ≤ τ / Γ S := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (hΓ0 S)) (Or.inl (hΓtop S))]
        calc G.tailShare m A S / g S * Γ S = G.tailShare m A S * Γ S / g S := by
              simp only [div_eq_mul_inv]; ring
          _ ≤ τ := le_iSup (fun S => G.tailShare m A S * Γ S / g S) S
      calc ∑' p, G.keptShares m A S p / G.prodCharge γ (l • Γ) p + G.tailShare m A S / g S
          ≤ ((l + (1 - l) * υ) * Γ S)⁻¹ + τ / Γ S :=
            add_le_add (hkept.trans (ENNReal.inv_le_inv.mpr hlow)) htail
        _ ≤ (l * Γ S)⁻¹ := ENNReal.inv_mul_add_div_le_inv_mul (hΓ0 S) (hΓtop S)
            (hscal υ τ hυ1 hτ)
    · -- `Γ̄_m` is a supersolution of the operator with a tail stop
      intro S
      calc G.withTailStop.chargedPhiAtShares (G.tailStopCharge γ g) (G.tailStopShares m A) Γ S
          ≤ G.withTailStop.chargedPhiAtShares (G.tailStopCharge γ g)
              (G.tailStopShares m fun _ => Set.univ) Γ S :=
            withTailStop_chargedPhiAtShares_mono (fun _ => Set.subset_univ _) le_rfl
              (fun R p _ => hg R p) Γ S
        _ = Γ S := by rw [withTailStop_chargedPhiAtShares_univ, hΓfix]
  calc Γ R - G.ruleCutLowerEnd γ m A g R ≤ Γ R - l * Γ R := tsub_le_tsub_left (hlL R) _
    _ = (1 - l) * Γ R := by
        rw [show (1 - l) * Γ R = 1 * Γ R - l * Γ R from ENNReal.sub_mul fun _ _ => hΓtop R,
          one_mul]
    _ = τ / (υ + τ) * Γ R := by rw [h1l]

/-- **The error of the rule cut at the kept shares in the tail's share**: on a productive skeleton,
at unnormalised shares of finite share scale at every rule, with a positive tail stop's charge `g`
and `g(R) ≤ γ(p)` for every production `p` of every rule `R`, at any kept sets `A`, with
`υ = chargedFloorModulus γ m Γ̄_m` and `τ = sup_R t_A(R)·Γ̄_m(R)/g(R)`: where `4τ ≤ υ`,
`Γ̄_{m^A}(R) − Γ̄_m(R) ≤ (4τ/υ)·Γ̄_m(R)` at every rule; by a supersolution comparison. -/
theorem chargedLfp_keptShares_sub_chargedLfp_le {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hG : G.Productive) (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, G.shareScale m R ≠ ⊤) {g : V → ℝ≥0} (hg0 : ∀ R, 0 < g R)
    (hg : ∀ R p, g R ≤ γ R p) (A : ∀ R, Set (G.Production R))
    (h4 : 4 * ⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S ≤
      G.chargedFloorModulus γ m (G.chargedLfp γ m)) (R : V) :
    G.chargedLfp γ (G.keptShares m A) R - G.chargedLfp γ m R ≤
      4 * (⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S) /
        G.chargedFloorModulus γ m (G.chargedLfp γ m) * G.chargedLfp γ m R := by
  -- the scalar inequality behind the supersolution
  have hscal : ∀ u t : ℝ≥0∞, u ≤ 1 → 4 * t ≤ u →
      (1 + 4 * t / u)⁻¹ + t ≤ (1 + 4 * t / u - 4 * t / u * u)⁻¹ := by
    intro u t hu h4
    rcases eq_or_ne t 0 with h0 | h0
    · simp [h0]
    have hu0 : u ≠ 0 := fun h => h0 (by
      have : 4 * t = 0 := le_antisymm (h ▸ h4) zero_le
      simpa using this)
    have hut : u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hu
    have htt : t ≠ ⊤ := fun h => hut (top_unique (by simpa [h] using h4))
    lift u to ℝ≥0 using hut
    lift t to ℝ≥0 using htt
    have hu0' : (0 : ℝ≥0) < u := pos_iff_ne_zero.mpr (by exact_mod_cast hu0)
    have ht0' : (0 : ℝ≥0) < t := pos_iff_ne_zero.mpr (by exact_mod_cast h0)
    have h4' : 4 * t ≤ u := by exact_mod_cast h4
    have hu1 : u ≤ 1 := by exact_mod_cast hu
    have hd : (4 : ℝ≥0∞) * t / u = ((4 * t / u : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div hu0'.ne']; push_cast; rfl
    set d := 4 * t / u with hddef
    have hdu : d * u = 4 * t := div_mul_cancel₀ _ hu0'.ne'
    have hd1 : d ≤ 1 := (div_le_one hu0').mpr h4'
    have hdule : d * u ≤ 1 + d := by rw [hdu]; exact h4'.trans (hu1.trans le_self_add)
    have hdpos : 0 < d := div_pos (by positivity) hu0'
    have hB0 : (0 : ℝ≥0) < 1 + d - d * u := by
      rw [hdu]
      exact tsub_pos_of_lt (h4'.trans_lt (hu1.trans_lt (lt_add_of_pos_right 1 hdpos)))
    rw [hd, ← ENNReal.coe_mul, ← ENNReal.coe_one, ← ENNReal.coe_add, ← ENNReal.coe_sub,
      ← ENNReal.coe_inv (by positivity), ← ENNReal.coe_add, ← ENNReal.coe_inv hB0.ne',
      ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast [NNReal.coe_sub hdule]
    have hdur : (d : ℝ) * u = 4 * t := by exact_mod_cast hdu
    have hd1r : (d : ℝ) ≤ 1 := hd1
    have ht0r : (0 : ℝ) < t := ht0'
    have hd0r : (0 : ℝ) ≤ d := d.2
    have hdposr : (0 : ℝ) < d := hdpos
    rw [hdur]
    have hB : (0 : ℝ) < 1 + d - 4 * t := by
      have : (4 : ℝ) * t ≤ u := by exact_mod_cast h4'
      have : (u : ℝ) ≤ 1 := by exact_mod_cast hu1
      linarith
    rw [inv_eq_one_div, inv_eq_one_div, div_add' _ _ _ (by positivity),
      div_le_div_iff₀ (by positivity) hB]
    nlinarith [mul_nonneg ht0r.le (by linarith : (0 : ℝ) ≤ 1 - d), mul_nonneg ht0r.le hd0r,
      mul_nonneg (mul_nonneg ht0r.le hd0r) (by linarith : (0 : ℝ) ≤ 1 - d)]
  set Γ := G.chargedLfp γ m with hΓdef
  set υ := G.chargedFloorModulus γ m Γ with hυdef
  set τ := ⨆ S, G.tailShare m A S * Γ S / g S with hτdef
  have hRF : G.HasPositiveRuleFloor γ m := HasPerRuleChargeFloor.hasPositiveRuleFloor
    (fun R => ⟨g R, hg0 R, hg R⟩) hms
  have hΓfix : G.chargedPhiAtShares γ m Γ = Γ := chargedPhiAtShares_chargedLfp γ m
  have hΓ0 : ∀ S, Γ S ≠ 0 := fun S => (chargedLfp_pos hRF S).ne'
  have hΓtop : ∀ S, Γ S ≠ ⊤ := fun S => ne_top_of_le_ne_top
    (structuralBound_lt_top γ hm (hG S)).ne (chargedLfp_le_structuralBound γ hm S)
  have hυ1 : υ ≤ 1 := by
    have : Nonempty V := ⟨R⟩
    exact chargedFloorModulus_le_one hΓfix
  set d := 4 * τ / υ with hddef
  have hd1 : d ≤ 1 := by
    rcases eq_or_ne υ 0 with hυ0 | hυ0
    · have h40 : 4 * τ = 0 := le_antisymm (hυ0 ▸ h4) zero_le
      rw [hddef, h40, ENNReal.zero_div]
      exact zero_le
    · exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact h4)
  have hdtop : d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hd1
  have hτtop : τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((le_mul_of_one_le_left zero_le (by norm_num)).trans (h4.trans hυ1))
  -- `(1 + d)·Γ̄_m` is a supersolution of the operator at the kept shares
  have hsup : G.IsSupersolution γ (G.keptShares m A) ((1 + d) • Γ) := by
    intro S
    have hstep := chargedPhiAtShares_one_add_smul_add_le hm hΓfix hdtop S
    have hmod : υ * Γ S ≤ G.chargedPhiAtShares γ m 0 S := chargedFloorModulus_mul_le hΓtop S
    have hdυ : d * υ * Γ S ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hdtop
      (ne_top_of_le_ne_top ENNReal.one_ne_top hυ1)) (hΓtop S)
    have hfull : G.chargedPhiAtShares γ m ((1 + d) • Γ) S ≤ (1 + d - d * υ) * Γ S := by
      rw [ENNReal.sub_mul fun _ _ => hΓtop S]
      refine ENNReal.le_sub_of_add_le_right hdυ ?_
      calc G.chargedPhiAtShares γ m ((1 + d) • Γ) S + d * υ * Γ S
          ≤ G.chargedPhiAtShares γ m ((1 + d) • Γ) S + d * G.chargedPhiAtShares γ m 0 S := by
            rw [mul_assoc]; gcongr
        _ ≤ (1 + d) * Γ S := hstep
    have hsplit : (G.chargedPhiAtShares γ m ((1 + d) • Γ) S)⁻¹ ≤
        (G.chargedPhiAtShares γ (G.keptShares m A) ((1 + d) • Γ) S)⁻¹ + τ / Γ S := by
      rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply, inv_inv, inv_inv]
      have hterm : ∀ p, m S p / G.prodCharge γ ((1 + d) • Γ) p =
          G.keptShares m A S p / G.prodCharge γ ((1 + d) • Γ) p +
            (A S)ᶜ.indicator (m S) p / G.prodCharge γ ((1 + d) • Γ) p := by
        intro p
        rw [← ENNReal.add_div, keptShares_apply]
        exact congrArg (· / _) (congrFun (Set.indicator_self_add_compl (A S) (m S)) p).symm
      rw [tsum_congr hterm, ENNReal.tsum_add]
      gcongr
      calc ∑' p, (A S)ᶜ.indicator (m S) p / G.prodCharge γ ((1 + d) • Γ) p
          ≤ ∑' p, (A S)ᶜ.indicator (m S) p / g S :=
            ENNReal.tsum_le_tsum fun p => ENNReal.div_le_div_left
              ((ENNReal.coe_le_coe.mpr (hg S p)).trans (le_prodCharge γ _ p)) _
        _ = G.tailShare m A S / g S := by
            rw [tailShare, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
            rfl
        _ ≤ τ / Γ S := by
            rw [ENNReal.le_div_iff_mul_le (Or.inl (hΓ0 S)) (Or.inl (hΓtop S))]
            calc G.tailShare m A S / g S * Γ S = G.tailShare m A S * Γ S / g S := by
                  simp only [div_eq_mul_inv]; ring
              _ ≤ τ := le_iSup (fun S => G.tailShare m A S * Γ S / g S) S
    have hkey : ((1 + d) * Γ S)⁻¹ + τ / Γ S ≤ ((1 + d - d * υ) * Γ S)⁻¹ :=
      ENNReal.inv_mul_add_div_le_inv_mul (hΓ0 S) (hΓtop S) (hscal υ τ hυ1 h4)
    have hτΓ : τ / Γ S ≠ ⊤ := ENNReal.div_ne_top hτtop (hΓ0 S)
    have hfin : ((1 + d) * Γ S)⁻¹ ≤
        (G.chargedPhiAtShares γ (G.keptShares m A) ((1 + d) • Γ) S)⁻¹ :=
      ENNReal.le_of_add_le_add_right hτΓ
        (hkey.trans ((ENNReal.inv_le_inv.mpr hfull).trans hsplit))
    exact ENNReal.inv_le_inv.mp hfin
  have hU := chargedLfp_le_of_isSupersolution hsup R
  calc G.chargedLfp γ (G.keptShares m A) R - Γ R ≤ (1 + d) * Γ R - Γ R := tsub_le_tsub_right hU _
    _ = d * Γ R := by rw [add_mul, one_mul, ENNReal.add_sub_cancel_left (hΓtop R)]

end CountableSkeleton

end PricedGrammars
