/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.Classical.Probability.PowerTailOccupancy
import PricedGrammars.Classical.Probability.SublinearOccupancy

/-!
# Karlin's occupancy theorem at a slowly varying mass of the rare values

Draw independently from a probability law `P` on a countable set, and let
`ℓ(x) = P{τ : P{τ} ≤ 1/x}` be the mass of the values of probability at most `1/x`. If `ℓ` varies
slowly at infinity, then for the number `U(N)` of distinct values among `N` draws

`𝔼 U(N) ~ N ℓ(N)`, `U(N) ~ N ℓ(N)` almost surely,

and the probability that the draw after the first `N` shows a value not seen before is `~ ℓ(N)`.

## Main definitions

* `ProbabilityTheory.Occupancy.rareMass` — the mass `ℓ(x)` of the rare values.
* `ProbabilityTheory.Occupancy.commonCount` — the number of the values of probability strictly above
  `1/x`.
* `ProbabilityTheory.Occupancy.newValueProb` — the new-value probability: the probability that the
  draw after the first `N` is a value not seen before.

## Main results

* `ProbabilityTheory.Occupancy.newValueProb_eq` — the new-value probability is
  `Σ_τ P{τ} (1 − P{τ}) ^ N`, at every law.
* `ProbabilityTheory.Occupancy.tendsto_integral_distinctCount_div_rareMass`,
  `ProbabilityTheory.Occupancy.ae_tendsto_distinctCountUpto_div_rareMass`,
  `ProbabilityTheory.Occupancy.tendsto_newValueProb_div_rareMass` — the three limits, as ratios, at
  a slowly varying mass of the rare values.

## Modeling decisions

* Slow variation is `RegularVariation.RegularlyVarying ℓ 0`, along the reals. It makes `ℓ` positive
  far out.
* The rare values are those of probability at most `1/x`, and the common ones those of probability
  strictly above `1/x`. The counting function `ProbabilityTheory.Occupancy.nu` has the weak
  inequality, probability at least `1/x`.

## Scope

* The hypothesis is on the mass of the rare values; no statement on their number is made. A count
  that varies regularly with an index in `(0, 1)` is treated in
  `PricedGrammars.Classical.Probability.KarlinOccupancy`.
* No rate and no central limit theorem is stated.

## References

* S. Karlin, *Central limit theorems for certain infinite urn schemes*, J. Math. Mech. 17 (1967),
  373–401.

## Tags

occupancy, distinct count, new-value probability, missing mass, slowly varying, urn scheme
-/

@[expose] public section

open Filter MeasureTheory Topology RegularVariation

noncomputable section

namespace ProbabilityTheory.Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
variable (P : Measure T) [IsProbabilityMeasure P]

/-- The **mass of the rare values**: the probability `P{τ : P{τ} ≤ 1/x}` of the values of
probability at most `1/x`. -/
def rareMass (P : Measure T) (x : ℝ) : ℝ := P.real {τ | atomMass P τ ≤ 1 / x}

omit [MeasurableSingletonClass T] [Countable T] [IsProbabilityMeasure P] in
/-- The rare mass is nonnegative. -/
theorem rareMass_nonneg (x : ℝ) : 0 ≤ rareMass P x := measureReal_nonneg

omit [MeasurableSingletonClass T] [Countable T] in
/-- The rare mass `ℓ(x)` is antitone in `x > 0`. -/
theorem rareMass_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : rareMass P y ≤ rareMass P x :=
  measureReal_mono fun _ h => le_trans h (one_div_le_one_div_of_le hx hxy)

/-- The number of the values of probability strictly above `1/x`; the values of probability exactly
`1/x` are rare. (`ProbabilityTheory.Occupancy.nu` counts the values of probability at least
`1/x`.) -/
def commonCount (P : Measure T) (x : ℝ) : ℝ := ∑' τ, if 1 / x < atomMass P τ then 1 else 0

/-- For `x > 0`, finitely many values have probability above `1/x`: the indicators are summable. -/
theorem summable_commonCount {x : ℝ} (hx : 0 < x) :
    Summable fun τ => if 1 / x < atomMass P τ then (1 : ℝ) else 0 := by
  refine ((summable_atomMass P).mul_left x).of_nonneg_of_le (fun τ => by split_ifs <;> norm_num)
    fun τ => ?_
  split_ifs with h
  · exact ((div_lt_iff₀' hx).1 h).le
  · exact mul_nonneg hx.le (atomMass_nonneg P τ)

/-- The probabilities at most `1/x` are summable. -/
theorem summable_rareMass (x : ℝ) :
    Summable fun τ => if atomMass P τ ≤ 1 / x then atomMass P τ else 0 :=
  (summable_atomMass P).of_nonneg_of_le
    (fun τ => by split_ifs <;> simp [atomMass_nonneg P τ])
    fun τ => by split_ifs <;> simp [atomMass_nonneg P τ]

/-- The rare mass is the sum of the probabilities at most `1/x`. -/
theorem tsum_rareMass (x : ℝ) :
    ∑' τ, (if atomMass P τ ≤ 1 / x then atomMass P τ else 0) = rareMass P x := by
  rw [rareMass, ← (hasSum_indicator_atomMass P {τ | atomMass P τ ≤ 1 / x}).tsum_eq]
  exact tsum_congr fun τ => by simp [Set.indicator_apply]

/-- For `x > 0`, at most `x` values have probability above `1/x`. -/
theorem commonCount_le {x : ℝ} (hx : 0 < x) : commonCount P x ≤ x := by
  have h := (summable_commonCount P hx).tsum_le_tsum (g := fun τ => x * atomMass P τ) (fun τ => ?_)
    ((summable_atomMass P).mul_left x)
  · rwa [tsum_mul_left, tsum_atomMass, mul_one] at h
  · split_ifs with h
    · exact ((div_lt_iff₀' hx).1 h).le
    · exact mul_nonneg hx.le (atomMass_nonneg P τ)

/-- Halving the threshold, for `x > 0`: at most `x ℓ(x/2)` of the values of probability above `1/x`
have probability at most `2/x`. Here `ℓ(x)` is the mass of the values of probability at most `1/x`.
-/
theorem commonCount_le_add {x : ℝ} (hx : 0 < x) :
    commonCount P x ≤ commonCount P (x / 2) + x * rareMass P (x / 2) := by
  have h1 := summable_commonCount P (half_pos hx)
  have h2 := (summable_rareMass P (x / 2)).mul_left x
  rw [commonCount, commonCount, ← tsum_rareMass, ← tsum_mul_left, ← h1.tsum_add h2]
  refine (summable_commonCount P hx).tsum_le_tsum (fun τ => ?_) (h1.add h2)
  by_cases h : 1 / (x / 2) < atomMass P τ
  · rw [if_pos h, if_neg (not_le.2 h), mul_zero, add_zero]
    split_ifs <;> norm_num
  · rw [if_neg h, if_pos (not_lt.1 h), zero_add]
    split_ifs with h3
    · exact ((div_lt_iff₀' hx).1 h3).le
    · exact mul_nonneg hx.le (atomMass_nonneg P τ)

variable {P}

/-- **The number of the common values** at a slowly varying mass of the rare ones is, from some `x`
on, at most a multiple of `x ℓ(x)`. Here `ℓ(x)`, the mass of the values of probability at most
`1/x`, is regularly varying of index `0`. -/
theorem exists_commonCount_le (hRV : RegularlyVarying (rareMass P) 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, commonCount P x ≤ C * (x * rareMass P x) := by
  have hpos := eventually_pos_of_regularlyVarying hRV (rareMass_nonneg P)
  have h1 : ∀ᶠ x in atTop, rareMass P (x / 2) ≤ 3 / 2 * rareMass P x := by
    have := hRV 2⁻¹ (by norm_num)
    rw [Real.rpow_zero] at this
    filter_upwards [this.eventually_le_const (by norm_num : (1 : ℝ) < 3 / 2), hpos] with x hx hx0
    rw [← inv_mul_eq_div]
    exact (div_le_iff₀ hx0).1 hx
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 ((h1.and hpos).and (eventually_gt_atTop 0))
  have hx0 : 0 < x₀ := (hx₀ x₀ le_rfl).2
  have hℓ : ∀ x, x₀ ≤ x → 0 < rareMass P x := fun x hx => (hx₀ x hx).1.2
  set B := max 6 (1 / rareMass P (2 * x₀))
  have hB6 : 6 ≤ B := le_max_left _ _
  refine ⟨B, by linarith, eventually_atTop.2 ⟨x₀, fun x hx => ?_⟩⟩
  have hx' : 0 < x := hx0.trans_le hx
  have h := forall_le_of_halving (g := fun x => commonCount P x / (x * rareMass P x)) (B := B) hx0
    (fun x h2 h3 => ?_) (fun x h2 h3 => ?_) hx
  · exact (div_le_iff₀ (mul_pos hx' (hℓ x hx))).1 h
  · have hx2 : 0 < x := hx0.trans_le h2
    refine le_trans ?_ (le_max_right _ _)
    calc commonCount P x / (x * rareMass P x) ≤ x / (x * rareMass P x) :=
          div_le_div_of_nonneg_right (commonCount_le P hx2) (mul_pos hx2 (hℓ x h2)).le
      _ = 1 / rareMass P x := by rw [div_mul_eq_div_div, div_self hx2.ne']
      _ ≤ _ := one_div_le_one_div_of_le (hℓ _ (by linarith)) (rareMass_anti P hx2 h3)
  · have hx2 : 0 < x := by linarith
    have h4 := (hx₀ x (by linarith)).1.1
    have h5 := hℓ (x / 2) (by linarith)
    have h6 := hℓ x (by linarith)
    rw [div_le_iff₀ (by positivity)] at h3 ⊢
    have h7 := commonCount_le_add P hx2
    have h8 : commonCount P x ≤ x * rareMass P (x / 2) * (B / 2 + 1) := by nlinarith
    have h9 : x * rareMass P (x / 2) * (B / 2 + 1) ≤
        x * (3 / 2 * rareMass P x) * (B / 2 + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hx2.le) (by linarith)
    have h10 : 0 < x * rareMass P x := mul_pos hx2 h6
    nlinarith

/-- The mean number of distinct values among `N` draws is at most the number of the common values at
`M` plus `N ℓ(M)`, for every `M > 0`. Here the draws are independent with the probability law `P`,
and `ℓ(x)` is the mass of the values of probability at most `1/x`. -/
theorem integral_distinctCount_le_commonCount_add (N : ℕ) {M : ℝ} (hM : 0 < M) :
    ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P) ≤
      commonCount P M + N * rareMass P M := by
  have h1 := summable_commonCount P hM
  have h2 := (summable_rareMass P M).mul_left (N : ℝ)
  rw [integral_distinctCount P N, commonCount, ← tsum_rareMass, ← tsum_mul_left, ← h1.tsum_add h2]
  refine (summable_one_sub_pow (atomMass_nonneg P) (atomMass_le_one P) (summable_atomMass P)
    N).tsum_le_tsum (fun τ => ?_) (h1.add h2)
  by_cases h : 1 / M < atomMass P τ
  · rw [if_pos h, if_neg (not_le.2 h), mul_zero, add_zero]
    exact sub_le_self _ (pow_nonneg (sub_nonneg.2 (atomMass_le_one P τ)) _)
  · rw [if_neg h, if_pos (not_lt.1 h), zero_add]
    exact one_sub_pow_le (atomMass_le_one P τ) N

omit [MeasurableSingletonClass T] [Countable T] [IsProbabilityMeasure P] in
/-- A slowly varying mass along the natural numbers: `ℓ(ε N) / ℓ(N) → 1` for every `ε > 0`. Here
`ℓ(x)`, the mass of the values of probability at most `1/x`, is regularly varying of index `0`. -/
theorem tendsto_rareMass_mul_div (hRV : RegularlyVarying (rareMass P) 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => rareMass P (ε * N) / rareMass P N) atTop (𝓝 1) := by
  have := (hRV ε hε).comp tendsto_natCast_atTop_atTop
  rwa [Real.rpow_zero] at this

/-- A sequence tends to one if for every small `ε > 0` it lies eventually between `(1 − ε)` and
`(1 + C ε)` times sequences that tend to one, for one constant `C > 0`. -/
theorem tendsto_one_of_forall_eps {u : ℕ → ℝ} {C : ℝ} (hC : 0 < C) {f : ℝ → ℕ → ℝ}
    (hf : ∀ ε, 0 < ε → Tendsto (f ε) atTop (𝓝 1))
    (hup : ∀ ε, 0 < ε → ∀ᶠ N in atTop, u N ≤ (1 + C * ε) * f ε N)
    (hlow : ∀ ε, 0 < ε → ε < 1 → ∀ᶠ N in atTop, (1 - ε) * f ε⁻¹ N ≤ u N) :
    Tendsto u atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨ε, hε0, hε⟩ := exists_between (lt_min (sub_pos.2 hb) one_pos)
    have h1 := (hf ε⁻¹ (inv_pos.2 hε0)).const_mul (1 - ε)
    rw [mul_one] at h1
    filter_upwards [hlow ε hε0 (hε.trans_le (min_le_right _ _)),
      h1.eventually_const_lt (show b < 1 - ε by
        linarith [hε.trans_le (min_le_left (1 - b) 1)])] with N h2 h3
    exact h3.trans_le h2
  · obtain ⟨ε, hε0, hε⟩ := exists_between (div_pos (sub_pos.2 hb) hC)
    have h1 := (hf ε hε0).const_mul (1 + C * ε)
    rw [mul_one] at h1
    rw [lt_div_iff₀ hC] at hε
    filter_upwards [hup ε hε0, h1.eventually_lt_const (show 1 + C * ε < b by linarith)] with N h2 h3
    exact h2.trans_lt h3

/-- **Karlin's occupancy theorem at a slowly varying mass of the rare values, in mean**: the mean
number of distinct values among `N` draws is `~ N ℓ(N)`. Here the draws are independent with the
probability law `P`, and `ℓ(x)`, the mass of the values of probability at most `1/x`, is regularly
varying of index `0`. -/
theorem tendsto_integral_distinctCount_div_rareMass (hRV : RegularlyVarying (rareMass P) 0) :
    Tendsto (fun N : ℕ => (∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)) /
      (N * rareMass P N)) atTop (𝓝 1) := by
  obtain ⟨C, hC, hCx⟩ := exists_commonCount_le hRV
  have hpos := tendsto_natCast_atTop_atTop.eventually
    (eventually_pos_of_regularlyVarying hRV (rareMass_nonneg P))
  refine tendsto_one_of_forall_eps hC (f := fun ε N => rareMass P (ε * N) / rareMass P N)
    (fun ε hε => tendsto_rareMass_mul_div hRV hε) (fun ε hε => ?_) fun ε hε hε1 => ?_
  · have h1 : Tendsto (fun N : ℕ => ε * (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hε
    filter_upwards [hpos, h1.eventually hCx, eventually_gt_atTop 0] with N h2 h3 hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hN' h2) h2]
    have h4 := integral_distinctCount_le_commonCount_add (P := P) N (mul_pos hε hN')
    have h5 := mul_le_mul_of_nonneg_right (h4.trans (add_le_add_left h3 _)) h2.le
    linarith
  · filter_upwards [hpos, eventually_gt_atTop 0] with N h2 hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [← mul_div_assoc, div_le_div_iff₀ h2 (mul_pos hN' h2)]
    have h4 := mul_measureReal_le_integral_distinctCount P N (s := 1 / (ε⁻¹ * N)) (by positivity)
    have h6 : (N : ℝ) * (1 / (ε⁻¹ * N)) = ε := by field_simp
    rw [h6] at h4
    have h5 := mul_le_mul_of_nonneg_right h4 h2.le
    change N * (1 - ε) * rareMass P (ε⁻¹ * N) * rareMass P N ≤ _ at h5
    linarith

/-- **Karlin's occupancy theorem at a slowly varying mass of the rare values, almost surely**: along
almost every sequence of draws the number of distinct values among the first `N` is `~ N ℓ(N)`. Here
the draws are independent with the probability law `P`, and `ℓ(x)`, the mass of the values of
probability at most `1/x`, is regularly varying of index `0`. -/
theorem ae_tendsto_distinctCountUpto_div_rareMass (hRV : RegularlyVarying (rareMass P) 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun N : ℕ => distinctCountUpto N ω / (N * rareMass P N)) atTop (𝓝 1) := by
  obtain ⟨c, hc, hcx⟩ := exists_mul_rpow_neg_le (f := rareMass P)
    (fun x hx y _ hxy => rareMass_anti P hx hxy) (rareMass_nonneg P) hRV
    (by norm_num : (0 : ℝ) < 1 / 8)
  have hsmall : Tendsto (fun N : ℕ => c⁻¹ * (N : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      tendsto_natCast_atTop_atTop).const_mul c⁻¹
    rwa [mul_zero] at this
  filter_upwards [ae_eventually_abs_distinctCountUpto_sub_lt_rpow P
    (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with ω hω
  have hd : Tendsto (fun N : ℕ => (distinctCountUpto N ω -
      ∫ x, ((distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)) /
        (N * rareMass P N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [hω, tendsto_natCast_atTop_atTop.eventually hcx, eventually_gt_atTop 0]
      with N h1 h2 hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h3 : 0 < c * (N : ℝ) ^ (-(1 / 8 : ℝ)) := mul_pos hc (Real.rpow_pos_of_pos hN' _)
    have h4 : 0 < (N : ℝ) * rareMass P N := mul_pos hN' (h3.trans_le h2)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h4, div_le_iff₀ h4]
    calc _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) := h1.le
      _ = c⁻¹ * (N : ℝ) ^ (-(1 / 8 : ℝ)) * (N * (c * (N : ℝ) ^ (-(1 / 8 : ℝ)))) := by
          have h5 : (N : ℝ) ^ (3 / 4 : ℝ) =
              (N : ℝ) ^ (-(1 / 8 : ℝ)) * (N * (N : ℝ) ^ (-(1 / 8 : ℝ))) := by
            nth_rewrite 3 [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN', ← Real.rpow_add hN']
            norm_num
          rw [h5]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hN'.le) (by positivity)
  have h := (tendsto_integral_distinctCount_div_rareMass hRV).add hd
  rw [add_zero] at h
  exact h.congr fun N => by rw [← add_div, add_sub_cancel]

/-! ### The next draw -/

/-- The **new-value probability**: the mass, under the product of `N + 1` copies of `P`, of the
sequences whose last value differs from all the others. At a probability measure it is the
probability that among `N + 1` independent draws the last one differs from all the others. -/
def newValueProb (P : Measure T) (N : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin (N + 1) => P).real {ω | ∀ i : Fin N, ω i.castSucc ≠ ω (Fin.last N)}

/-- The terms of the new-value probability are summable. -/
theorem summable_newValueProb (N : ℕ) :
    Summable fun τ => atomMass P τ * (1 - atomMass P τ) ^ N :=
  (summable_atomMass P).of_nonneg_of_le (fun τ => mul_nonneg (atomMass_nonneg P τ)
    (pow_nonneg (sub_nonneg.2 (atomMass_le_one P τ)) _)) fun τ =>
      mul_le_of_le_one_right (atomMass_nonneg P τ) (pow_le_one₀
        (sub_nonneg.2 (atomMass_le_one P τ)) (sub_le_self _ (atomMass_nonneg P τ)))

/-- The new-value probability after `N` draws is `Σ_τ P{τ} (1 − P{τ}) ^ N`. -/
theorem newValueProb_eq (N : ℕ) :
    newValueProb P N = ∑' τ, atomMass P τ * (1 - atomMass P τ) ^ N := by
  classical
  let B : T → Set (Fin (N + 1) → T) := fun τ =>
    Set.univ.pi fun j => if j = Fin.last N then {τ} else {τ}ᶜ
  have hB : ∀ τ ω, ω ∈ B τ ↔ ω (Fin.last N) = τ ∧ ∀ i : Fin N, ω i.castSucc ≠ τ := fun τ ω => by
    simp only [B, Set.mem_univ_pi, Fin.forall_fin_succ', if_neg (Fin.castSucc_ne_last _), if_true]
    exact and_comm
  have hset : {ω : Fin (N + 1) → T | ∀ i : Fin N, ω i.castSucc ≠ ω (Fin.last N)} = ⋃ τ, B τ := by
    ext ω
    simp only [Set.mem_iUnion, hB]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨τ, h1, h2⟩ i => h1 ▸ h2 i⟩
  have hmeas : ∀ τ, MeasurableSet (B τ) := fun τ => MeasurableSet.univ_pi fun j => by
    split_ifs
    exacts [measurableSet_singleton τ, (measurableSet_singleton τ).compl]
  have hdisj : Pairwise (Function.onFun Disjoint B) := fun τ τ' hne =>
    Set.disjoint_left.2 fun ω h1 h2 => hne (((hB τ ω).1 h1).1.symm.trans ((hB τ' ω).1 h2).1)
  have hval : ∀ τ, (Measure.pi fun _ : Fin (N + 1) => P) (B τ) = P {τ} * P {τ}ᶜ ^ N := fun τ => by
    rw [Measure.pi_pi, Fin.prod_univ_castSucc, if_pos rfl, mul_comm]
    simp
  rw [newValueProb, measureReal_def, hset, measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq fun τ => measure_ne_top _ _]
  refine tsum_congr fun τ => ?_
  rw [hval, ENNReal.toReal_mul, ENNReal.toReal_pow]
  congr 2
  exact probReal_compl_eq_one_sub (measurableSet_singleton τ)

/-- `p (1 − p) ^ N ≤ 1 / N` for `p` in `[0, 1]` and `N ≥ 1`. -/
theorem mul_one_sub_pow_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {N : ℕ} (hN : 0 < N) :
    p * (1 - p) ^ N ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [le_div_iff₀ hN']
  have h2 : (1 + N * p) * (1 - p) ^ N ≤ 1 :=
    calc (1 + N * p) * (1 - p) ^ N ≤ (1 + p) ^ N * (1 - p) ^ N :=
          mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith) N)
            (pow_nonneg (sub_nonneg.2 h1) _)
      _ = (1 - p ^ 2) ^ N := by rw [← mul_pow]; ring
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  nlinarith [pow_nonneg (sub_nonneg.2 h1) N]

/-- **The new-value probability** at a slowly varying mass of the rare values: the probability that
the draw after the first `N` shows a value not seen before is `~ ℓ(N)`. Here the draws are
independent with the probability law `P`, and `ℓ(x)`, the mass of the values of probability at most
`1/x`, is regularly varying of index `0`. -/
theorem tendsto_newValueProb_div_rareMass (hRV : RegularlyVarying (rareMass P) 0) :
    Tendsto (fun N : ℕ => newValueProb P N / rareMass P N) atTop (𝓝 1) := by
  obtain ⟨C, hC, hCx⟩ := exists_commonCount_le hRV
  have hpos := tendsto_natCast_atTop_atTop.eventually
    (eventually_pos_of_regularlyVarying hRV (rareMass_nonneg P))
  have h0 := atomMass_nonneg P
  have h1 := atomMass_le_one P
  refine tendsto_one_of_forall_eps hC (f := fun ε N => rareMass P (ε * N) / rareMass P N)
    (fun ε hε => tendsto_rareMass_mul_div hRV hε) (fun ε hε => ?_) fun ε hε hε1 => ?_
  · have h2 : Tendsto (fun N : ℕ => ε * (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hε
    filter_upwards [hpos, h2.eventually hCx, eventually_gt_atTop 0] with N h3 h4 hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ h3.le
    have hM := mul_pos hε hN'
    have hs1 := (summable_commonCount P hM).mul_left (1 / (N : ℝ))
    have hs2 := summable_rareMass P (ε * N)
    have h5 : newValueProb P N ≤ 1 / N * commonCount P (ε * N) + rareMass P (ε * N) := by
      rw [newValueProb_eq, commonCount, ← tsum_rareMass, ← tsum_mul_left, ← hs1.tsum_add hs2]
      refine (summable_newValueProb N).tsum_le_tsum (fun τ => ?_) (hs1.add hs2)
      by_cases h : 1 / (ε * N) < atomMass P τ
      · rw [if_pos h, if_neg (not_le.2 h), mul_one, add_zero]
        exact mul_one_sub_pow_le (h0 τ) (h1 τ) hN
      · rw [if_neg h, if_pos (not_lt.1 h), mul_zero, zero_add]
        exact mul_le_of_le_one_right (h0 τ)
          (pow_le_one₀ (sub_nonneg.2 (h1 τ)) (sub_le_self _ (h0 τ)))
    refine h5.trans ?_
    calc 1 / N * commonCount P (ε * N) + rareMass P (ε * N)
        ≤ 1 / N * (C * (ε * N * rareMass P (ε * N))) + rareMass P (ε * N) :=
          add_le_add_left (mul_le_mul_of_nonneg_left h4 (by positivity)) _
      _ = (1 + C * ε) * rareMass P (ε * N) := by field_simp; ring
  · filter_upwards [hpos, eventually_gt_atTop 0] with N h3 hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ h3.le
    rw [newValueProb_eq, ← tsum_rareMass, ← tsum_mul_left]
    refine ((summable_rareMass P _).mul_left _).tsum_le_tsum (fun τ => ?_)
      (summable_newValueProb N)
    split_ifs with h
    · have h4 : (N : ℝ) * atomMass P τ ≤ ε := by
        rw [le_div_iff₀ (by positivity)] at h
        have := mul_le_mul_of_nonneg_left h hε.le
        rw [mul_one] at this
        calc (N : ℝ) * atomMass P τ = ε * (atomMass P τ * (ε⁻¹ * N)) := by field_simp
          _ ≤ ε := this
      have h5 := one_add_mul_le_pow (a := -atomMass P τ) (by linarith [h1 τ]) N
      rw [← sub_eq_add_neg] at h5
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (h0 τ)
    · rw [mul_zero]
      exact mul_nonneg (h0 τ) (pow_nonneg (sub_nonneg.2 (h1 τ)) _)

end ProbabilityTheory.Occupancy
