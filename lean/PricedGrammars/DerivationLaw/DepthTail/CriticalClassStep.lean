/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.BranchingPerronPair
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.Classical.Analysis.CriticalStepRecursion
import PricedGrammars.Classical.NonnegMatrix.NearLinearOrbit
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.PolynomialSystem.RowSupportRemainder
import PricedGrammars.Classical.PolynomialSystem.SecondOrderRemainder
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.YaglomLimit
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainSteps

/-!
# One critical class above a forcing of the order of the square of the scale

The depth tail `1 - 𝔉^n(0)_R` of a probabilistic system is computed on a critical class with a
branching production when the depth tails of the rules it references outside it are of the order
`s n ^ 2`: it is of the order `s n`, with the constant `√(⟨u, M κ⟩ / B)` times the right Perron
vector. The lower bound climbs a segment of sub-solutions and the upper bound iterates a
super-solution. The module also proves the linear step, on a set of rules of spectral radius
below one.

## Main results

* `PricedGrammars.DepthTail.IsBranchingPerronPair.eventually_le_one_sub_iterate` — the lower
  comparison.
* `PricedGrammars.DepthTail.IsBranchingPerronPair.eventually_one_sub_iterate_le` — the upper
  comparison.
* `PricedGrammars.DepthTail.IsBranchingPerronPair.tendsto_one_sub_iterate_div` —
  `(1 - 𝔉^n(0)_R) / s n → √(⟨u, M κ⟩ / B) v R` on the class.
* `PricedGrammars.DepthTail.tendsto_one_sub_iterate_div_of_blockOn` — the linear step.

## Modeling decisions

* `κ S` is the limit of `(1 - 𝔉^n(0)_S) / s n ^ 2` at the rules referenced from the class outside
  it; it is taken nonnegative and zero on the class.
* On a critical class the scale `s` is positive, nonincreasing and tends to zero.
* `B = ½ ⟨u, 𝔉″(𝟙)[v, v]⟩` is the class constant.

## Scope

* Finite probabilistic systems.
* The limit on the class asks `⟨u, M κ⟩ > 0` and `(s n - s (n + 1)) / s n ^ 2 → 0`.
-/

@[expose] public section

open Filter MonotonePolySystem
open scoped Matrix Topology

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} {D : Set V} {u v : V → ℝ}
variable (hC : IsBranchingPerronPair F D u v) (hF : F.IsProbabilistic) {s : ℕ → ℝ}
  (hs0 : ∀ n, 0 < s n)
  (hsa : Antitone s) (hsl : Tendsto s atTop (𝓝 0)) {κ : V → ℝ}
  (hκD : ∀ S ∈ D, κ S = 0) (hκ0 : ∀ S, 0 ≤ κ S)
  (hκ : ∀ R ∈ D, ∀ S, S ∉ D → F.meanMatrix R S ≠ 0 →
    Tendsto (fun n => (1 - F.evalReal^[n] 0 S) / s n ^ 2) atTop (𝓝 (κ S)))

include hF in
open scoped Classical in
/-- On the class, the `n`-th iterate of the system at `0` is at most that of the block system, which
reads the variables outside the class as `1`. Here the system is probabilistic. -/
theorem IsBranchingPerronPair.iterate_le_extendOne_restrictSystem (n : ℕ) (R : D) :
    F.evalReal^[n] 0 R ≤
    (DepthTail.restrictSystem F D).evalReal^[n] 0 R := by
  induction n generalizing R with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      DepthTail.restrictSystem_evalReal]
    refine evalReal_le_evalReal (F.iterate_evalReal_nonneg n) (fun S => ?_) R
    by_cases h : S ∈ D
    · rw [DepthTail.extendOne, dif_pos h]; exact ih ⟨S, h⟩
    · rw [DepthTail.extendOne, dif_neg h]; exact F.iterate_evalReal_le_one hF n S

include hC hF in
open scoped Classical in
/-- In a probabilistic system `𝔉` the depth tail `1 - 𝔉^n(0)_R` of a rule `R` of the class is
positive at every `n`. Here the class is a critical class with a branching production and a Perron
pair. -/
theorem IsBranchingPerronPair.one_sub_iterate_pos (n : ℕ) {R : V} (hR : R ∈ D) : 0 <
    1 - F.evalReal^[n] 0 R := by
  obtain ⟨hirr, hum, hvm, huv, -⟩ := hC.restrictSystem
  have hH := DepthTail.restrictSystem_isProbabilistic F D hF
  have := (DepthTail.restrictSystem F D).isProbabilityMeasure_offspringMeasure hH
  have h := MultitypeGaltonWatson.iterate_genFun_offspringMeasure_zero_lt_one
    (F := DepthTail.restrictSystem F D) hirr (fun R => hC.left_pos R R.2)
      (fun R => hC.right_pos R R.2) hum hvm
    huv (DepthTail.exists_two_le_restrict F D hC.exists_two_le) ⟨R, hR⟩ n
  rw [show MultitypeGaltonWatson.genFun (DepthTail.restrictSystem F D).offspringMeasure =
    (DepthTail.restrictSystem F D).evalReal from
      funext fun s => (DepthTail.restrictSystem F D).genFun_offspringMeasure s] at h
  exact sub_pos.2 ((iterate_le_extendOne_restrictSystem hF n ⟨R, hR⟩).trans_lt h)

include hC hF hs0 hsl hκ in
open scoped Classical in
/-- The depth tail of a rule of the class tends to zero when the depth tails of the rules referenced
outside it are of the order `s n ^ 2`. Here the system `𝔉` is probabilistic, the class is a critical
class with a branching production and a Perron pair, the scale `s` is positive and tends to zero,
and `κ S` is the limit of `(1 - 𝔉^n(0)_S) / s n ^ 2` at the rules referenced from the class outside
it. -/
theorem IsBranchingPerronPair.tendsto_one_sub_iterate_zero {R : V} (hR : R ∈ D) :
    Tendsto (fun n => 1 - F.evalReal^[n] 0 R) atTop (𝓝 0) := by
  obtain ⟨hirr, hum, hvm, huv, -⟩ := hC.restrictSystem
  set H := DepthTail.restrictSystem F D with hHd
  have hH : H.IsProbabilistic := DepthTail.restrictSystem_isProbabilistic F D hF
  have hmono : ∀ S, Monotone fun n => F.evalReal^[n] 0 S := fun S =>
    monotone_nat_of_le_succ fun n => F.iterate_evalReal_le_iterate_evalReal_succ n S
  have hb : ∀ S, BddAbove (Set.range fun n => F.evalReal^[n] 0 S) := fun S =>
    ⟨1, by rintro _ ⟨n, rfl⟩; exact F.iterate_evalReal_le_one hF n S⟩
  set q : V → ℝ := fun S => ⨆ n, F.evalReal^[n] 0 S with hq
  have hqt : ∀ S, Tendsto (fun n => F.evalReal^[n] 0 S) atTop (𝓝 (q S)) := fun S =>
    tendsto_atTop_ciSup (hmono S) (hb S)
  have hq0 : ∀ S, 0 ≤ q S := fun S => ge_of_tendsto' (hqt S) fun n => F.iterate_evalReal_nonneg n S
  have hq1 : ∀ S, q S ≤ 1 := fun S => le_of_tendsto' (hqt S) fun n =>
      F.iterate_evalReal_le_one hF n S
  have hfix : F.evalReal q = q := by
    have hc : Continuous F.evalReal := by unfold MonotonePolySystem.evalReal; fun_prop
    have h1 := (hc.tendsto q).comp (tendsto_pi_nhds.2 hqt)
    refine tendsto_nhds_unique h1 ((tendsto_pi_nhds.2 fun S =>
      (hqt S).comp (tendsto_add_atTop_nat 1)).congr fun n => ?_)
    funext S
    simp only [Function.comp_apply, Function.iterate_succ_apply']
  have href : ∀ R ∈ D, ∀ S, S ∉ D → F.meanMatrix R S ≠ 0 → q S = 1 := fun R hR S hS hM => by
    have h1 := (hκ R hR S hS hM).mul (hsl.pow 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h1
    have h2 : Tendsto (fun n => 1 - F.evalReal^[n] 0 S) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n =>
        sub_nonneg.2 (F.iterate_evalReal_le_one hF n S)) ?_ h1
      filter_upwards with n
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 (hs0 n).ne')]
    have h3 := tendsto_nhds_unique h2 ((hqt S).const_sub 1)
    linarith
  set q' : D → ℝ := fun S => q S with hq'
  have hHq : H.evalReal q' = q' := by
    funext R
    rw [hHd, DepthTail.restrictSystem_evalReal]
    have hx : ∀ S, F.meanMatrix R S ≠ 0 → DepthTail.extendOne D q' S = q S := fun S hS => by
      by_cases h : S ∈ D
      · rw [DepthTail.extendOne, dif_pos h]
      · rw [DepthTail.extendOne, dif_neg h, href R R.2 S h hS]
    have hx0 : ∀ S, 0 ≤ DepthTail.extendOne D q' S := fun S => by
      rw [DepthTail.extendOne]; split
      · exact hq0 _
      · exact zero_le_one
    calc F.evalReal (DepthTail.extendOne D q') R = F.evalReal q R :=
          le_antisymm (evalReal_le_of_le_of_meanMatrix_ne_zero hx0 fun S hS => (hx S hS).le)
            (evalReal_le_of_le_of_meanMatrix_ne_zero hq0 fun S hS => (hx S hS).ge)
      _ = q' R := congrFun hfix R
  have hHn : ∀ n, H.evalReal^[n] q' = q' := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hHq]
  have hK := H.tendsto_mul_one_sub_iterate_evalReal hH hirr (fun R => hC.left_pos R R.2)
    (fun R => hC.right_pos R R.2) hum hvm huv
      (DepthTail.exists_two_le_restrict F D hC.exists_two_le)
  have hK1 := DepthTail.tendsto_zero_of_mul_tendsto (tendsto_pi_nhds.1 hK ⟨R, hR⟩)
  have h1 : 1 ≤ q R := by
    have := le_of_tendsto (hK1.const_sub 1) (Eventually.of_forall fun n => by
      have := iterate_evalReal_le_iterate_evalReal (F := H) (x := 0) (y := q') (fun _ => le_rfl)
        (fun S => hq0 S) n ⟨R, hR⟩
      rw [hHn] at this
      change 1 - (1 - H.evalReal^[n] 0 ⟨R, hR⟩) ≤ q R
      rw [sub_sub_cancel]; exact this)
    rwa [sub_zero] at this
  have := (hqt R).const_sub 1
  rwa [le_antisymm (hq1 R) h1, sub_self] at this

open scoped Classical in
/-- The inflow `⟨u, M a⟩` is at most `⟨u, M b⟩ + ε ⟨u, M 𝟙⟩` when `a S ≤ b S + ε` at every rule `S`
referenced from the class. Here the class is a critical class with a branching production and Perron
pair `u`, `v`. -/
theorem IsBranchingPerronPair.dotProduct_mulVec_le (hC : IsBranchingPerronPair F D u v)
    {a b : V → ℝ} {ε : ℝ}
    (h : ∀ R ∈ D, ∀ S, F.meanMatrix R S ≠ 0 → a S ≤ b S + ε) :
    u ⬝ᵥ (F.meanMatrix *ᵥ a) ≤
      u ⬝ᵥ (F.meanMatrix *ᵥ b) + ε * (u ⬝ᵥ (F.meanMatrix *ᵥ fun _ => 1)) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun S _ => ?_
  by_cases hR : R ∈ D
  · by_cases hM : F.meanMatrix R S = 0
    · simp [hM]
    · have := mul_le_mul_of_nonneg_left (h R hR S hM)
        (mul_nonneg (hC.left_pos R hR).le (F.meanMatrix_nonneg R S))
      linarith
  · simp [hC.left_eq_zero R hR]

open scoped Classical in
/-- The inflow `⟨u, M 𝟙⟩` of the constant vector `𝟙` is nonnegative. Here the class is a critical
class with a branching production and Perron pair `u`, `v`. -/
theorem IsBranchingPerronPair.dotProduct_mulVec_one_nonneg (hC : IsBranchingPerronPair F D u v) :
    0 ≤ u ⬝ᵥ (F.meanMatrix *ᵥ fun _ => (1 : ℝ)) := by
  refine Finset.sum_nonneg fun R _ => ?_
  by_cases hR : R ∈ D
  · exact mul_nonneg (hC.left_pos R hR).le (Finset.sum_nonneg fun S _ =>
      mul_nonneg (F.meanMatrix_nonneg R S) zero_le_one)
  · simp [hC.left_eq_zero R hR]

include hC hF hs0 hsa hsl hκD hκ in
open scoped Classical in
/-- **Lower comparison.** If `l > 0` and `l² B < ⟨u, M κ⟩`, then at a rule `R` of the class there is
`N` with `l v R s (n + N) ≤ 1 - 𝔉^n(0)_R` eventually. Here the system `𝔉` is probabilistic with mean
matrix `M`, the class is a critical class with a branching production and Perron pair `u`, `v`, the
scale `s` is positive, nonincreasing and tends to zero, `κ` vanishes on the class, `κ S` is the
limit of `(1 - 𝔉^n(0)_S) / s n ^ 2` at the rules referenced from the class outside it, and
`B = ⟨u, 𝔉″(𝟙)[v, v]⟩ / 2`. -/
theorem IsBranchingPerronPair.eventually_le_one_sub_iterate {l : ℝ} (hl : 0 < l)
    (hlt : l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) < u ⬝ᵥ (F.meanMatrix *ᵥ κ)) {R : V} (hR : R ∈ D) :
    ∃ N, ∀ᶠ n in atTop, l * v R * s (n + N) ≤ 1 - F.evalReal^[n] 0 R := by
  set y : ℕ → V → ℝ := fun n S => 1 - F.evalReal^[n] 0 S with hy
  have hy0 : ∀ n S, 0 ≤ y n S := fun n S => sub_nonneg.2 (F.iterate_evalReal_le_one hF n S)
  have hy1 : ∀ n S, y n S ≤ 1 := fun n S => sub_le_self _ (F.iterate_evalReal_nonneg n S)
  set C := u ⬝ᵥ (F.meanMatrix *ᵥ fun _ => (1 : ℝ)) with hCd
  have hC0 : 0 ≤ C := hC.dotProduct_mulVec_one_nonneg
  set gap := u ⬝ᵥ (F.meanMatrix *ᵥ κ) - l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) with hgap
  have hgap0 : 0 < gap := sub_pos.2 hlt
  set ε := gap / (2 * (C + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεC : ε * C ≤ gap / 2 := by
    have : ε * (C + 1) = gap / 2 := by rw [hε]; field_simp
    nlinarith
  let ref : V → Prop := fun S => S ∉ D ∧ ∃ R ∈ D, F.meanMatrix R S ≠ 0
  set τ : V → ℝ := fun S => if ref S then max (κ S - ε) 0 else 0 with hτ
  have hτ0 : ∀ S, 0 ≤ τ S := fun S => by simp only [hτ]; split <;> simp
  have hτD : ∀ S ∈ D, τ S = 0 := fun S hS => by
    simp only [hτ]; exact if_neg fun h => h.1 hS
  have hφ : u ⬝ᵥ (F.meanMatrix *ᵥ κ) ≤ u ⬝ᵥ (F.meanMatrix *ᵥ τ) + ε * C :=
    hC.dotProduct_mulVec_le fun R hR S hM => by
      by_cases h : S ∈ D
      · rw [hκD S h, hτD S h]; linarith
      · simp only [hτ]
        rw [if_pos ⟨h, R, hR, hM⟩]
        linarith [le_max_left (κ S - ε) 0]
  obtain ⟨w, hw0, hwD, hw⟩ := hC.exists_testVector hF hτ0 hl.le
  set δ := u ⬝ᵥ (F.meanMatrix *ᵥ τ) - l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2)
  have hδ : 0 < δ := by
    have : gap - ε * C ≤ δ := by simp only [hgap, δ]; linarith
    linarith
  set Y : ℝ → V → ℝ := fun σ => σ • (l • v) + σ ^ 2 • (w + τ) with hY
  have hv0 : ∀ S, 0 ≤ v S := fun S => by
    by_cases h : S ∈ D
    · exact (hC.right_pos S h).le
    · rw [hC.right_eq_zero S h]
  have hYm : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ∀ S, Y a S ≤ Y b S := fun {a b} ha hab S => by
    simp only [hY, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
    exact add_le_add (mul_le_mul_of_nonneg_right hab (mul_nonneg hl.le (hv0 S)))
      (mul_le_mul_of_nonneg_right h1 (add_nonneg (hw0 S) (hτ0 S)))
  have hYD : ∀ σ, ∀ S ∈ D, Y σ S = σ * (l * v S) + σ ^ 2 * w S := fun σ S hS => by
    simp [hY, hτD S hS]
  have hgain : ∀ᶠ σ : ℝ in 𝓝[>] 0, (∀ S, Y σ S ≤ 1) ∧
      ∀ R ∈ D, Y σ R ≤ 1 - F.evalReal (1 - Y σ) R := by
    refine (eventually_add_mul_sq_le_one _ _).and ?_
    have : ∀ R, ∀ᶠ σ : ℝ in 𝓝[>] 0, R ∈ D → Y σ R ≤ 1 - F.evalReal (1 - Y σ) R := fun R => by
      by_cases hR : R ∈ D
      · filter_upwards [(hw R hR).eventually (lt_mem_nhds (mul_pos hδ (hC.right_pos R hR))),
          self_mem_nhdsWithin] with σ hσ hσ0 _
        rw [hYD σ R hR]
        have := (div_pos_iff_of_pos_right (pow_pos (show (0 : ℝ) < σ from hσ0) 2)).1 hσ
        exact (sub_pos.1 this).le
      · exact Eventually.of_forall fun σ h => absurd h hR
    exact eventually_all.2 this
  obtain ⟨σ₀, hσ₀, hσ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hgain
  have hσ₀' : (0 : ℝ) < σ₀ := hσ₀
  have hout : ∀ᶠ n in atTop, ∀ S, ref S → τ S * s n ^ 2 ≤ y n S := by
    refine eventually_all.2 fun S => ?_
    by_cases h : ref S
    · obtain ⟨h1, R, hR, hM⟩ := h
      filter_upwards [(hκ R hR S h1 hM).eventually (lt_mem_nhds (sub_lt_self _ hε0))] with n hn h
      have hp := pow_pos (hs0 n) 2
      have h2 := (lt_div_iff₀ hp).1 hn
      simp only [hτ, if_pos h]
      rcases le_total (κ S - ε) 0 with h3 | h3
      · rw [max_eq_right h3, zero_mul]; exact hy0 n S
      · rw [max_eq_left h3]; exact h2.le
    · exact Eventually.of_forall fun n h' => absurd h' h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hout.and (hsl.eventually (gt_mem_nhds hσ₀')))
  have hstart : ∃ N, ∀ R ∈ D, Y (s (n₀ + N)) R ≤ y n₀ R := by
    have h1 : Tendsto (fun N => s (n₀ + N)) atTop (𝓝 0) :=
      (hsl.comp (tendsto_add_atTop_nat n₀)).congr fun N => by simp [add_comm]
    have : ∀ᶠ N in atTop, ∀ R, R ∈ D → Y (s (n₀ + N)) R ≤ y n₀ R := by
      refine eventually_all.2 fun R => ?_
      by_cases hR : R ∈ D
      · have h2 : Tendsto (fun N => Y (s (n₀ + N)) R) atTop (𝓝 0) := by
          simp only [hYD _ R hR]
          simpa using (h1.mul_const (l * v R)).add ((h1.pow 2).mul_const (w R))
        filter_upwards [h2.eventually (gt_mem_nhds (hC.one_sub_iterate_pos hF n₀ hR))] with N hN _
        exact hN.le
      · exact Eventually.of_forall fun σ h => absurd h hR
    exact this.exists
  obtain ⟨N, hN⟩ := hstart
  have hind : ∀ n, n₀ ≤ n → ∀ R ∈ D, Y (s (n + N)) R ≤ y n R := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact hN
    | succ n hn ih =>
      intro R hR
      have hle : s (n + N) ≤ s n := hsa (Nat.le_add_right _ _)
      have hsm : s (n + N) ∈ Set.Ioo 0 σ₀ := ⟨hs0 _, hle.trans_lt (hn₀ n hn).2⟩
      obtain ⟨g1, g2⟩ := hσ hsm
      calc Y (s (n + 1 + N)) R ≤ Y (s (n + N)) R := hYm (hs0 _).le (hsa (by omega)) R
        _ ≤ 1 - F.evalReal (1 - Y (s (n + N))) R := g2 R hR
        _ ≤ 1 - F.evalReal (1 - y n) R := by
          refine sub_le_sub_left (evalReal_le_evalReal (fun S => sub_nonneg.2 (hy1 n S))
            (fun S => sub_le_sub_left ?_ _) R) _
          by_cases hS : S ∈ D
          · exact ih S hS
          · by_cases h : ref S
            · have e : Y (s (n + N)) S = s (n + N) ^ 2 * τ S := by
                simp [hY, hC.right_eq_zero S hS, hwD S hS]
              rw [e]
              have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs0 (n + N)).le hle 2) (hτ0 S)
              linarith [(hn₀ n hn).1 S h]
            · have e : Y (s (n + N)) S = 0 := by
                simp [hY, hC.right_eq_zero S hS, hwD S hS, hτ, if_neg h]
              rw [e]; exact hy0 n S
        _ = y (n + 1) R := (one_sub_iterate_succ F n R).symm
  refine ⟨N, eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩⟩
  refine le_trans ?_ (hind n hn R hR)
  rw [hYD _ R hR]
  nlinarith [mul_nonneg (sq_nonneg (s (n + N))) (hw0 R)]

include hC hF hs0 hsa hsl hκ0 hκ in
open scoped Classical in
/-- **Upper comparison.** If `(s n - s (n + 1)) / s n ^ 2 → 0`, `l > 0` and `⟨u, M κ⟩ < l² B`, then
at a rule `R` of the class there are `w`, `j`, `N` with
`1 - 𝔉^(n + N + j)(0)_R ≤ s (n + j) l v R + s (n + j) ^ 2 w` for all `n`. Here the system `𝔉` is
probabilistic with mean matrix `M`, the class is a critical class with a branching production and
Perron pair `u`, `v`, the scale `s` is positive, nonincreasing and tends to zero, `κ ≥ 0`, `κ S` is
the limit of `(1 - 𝔉^n(0)_S) / s n ^ 2` at the rules referenced from the class outside it, and
`B = ⟨u, 𝔉″(𝟙)[v, v]⟩ / 2`. -/
theorem IsBranchingPerronPair.eventually_one_sub_iterate_le
    (hsv : Tendsto (fun n => (s n - s (n + 1)) / s n ^ 2) atTop (𝓝 0))
    {l : ℝ} (hl : 0 < l)
    (hlt : u ⬝ᵥ (F.meanMatrix *ᵥ κ) < l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2)) {R : V} (hR : R ∈ D) :
    ∃ (w : ℝ) (j N : ℕ), ∀ n, 1 - F.evalReal^[n + N + j] 0 R ≤
      s (n + j) * (l * v R) + s (n + j) ^ 2 * w := by
  set y : ℕ → V → ℝ := fun n S => 1 - F.evalReal^[n] 0 S with hy
  set C := u ⬝ᵥ (F.meanMatrix *ᵥ fun _ => (1 : ℝ)) with hCd
  have hC0 : 0 ≤ C := hC.dotProduct_mulVec_one_nonneg
  set gap := l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) - u ⬝ᵥ (F.meanMatrix *ᵥ κ) with hgap
  have hgap0 : 0 < gap := sub_pos.2 hlt
  set ε := gap / (2 * (C + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεC : ε * C ≤ gap / 2 := by
    have : ε * (C + 1) = gap / 2 := by rw [hε]; field_simp
    nlinarith
  let ref : V → Prop := fun S => S ∉ D ∧ ∃ R ∈ D, F.meanMatrix R S ≠ 0
  set τ : V → ℝ := fun S => if ref S then κ S + ε else 0 with hτ
  have hτ0 : ∀ S, 0 ≤ τ S := fun S => by
    simp only [hτ]; split
    · linarith [hκ0 S]
    · exact le_rfl
  have hτD : ∀ S ∈ D, τ S = 0 := fun S hS => by
    simp only [hτ]; exact if_neg fun h => h.1 hS
  have hφ : u ⬝ᵥ (F.meanMatrix *ᵥ τ) ≤ u ⬝ᵥ (F.meanMatrix *ᵥ κ) + ε * C :=
    hC.dotProduct_mulVec_le fun R hR S hM => by
      simp only [hτ]; split
      · exact le_rfl
      · linarith [hκ0 S]
  obtain ⟨w, hw0, hwD, hw⟩ := hC.exists_testVector hF hτ0 hl.le
  set δ := u ⬝ᵥ (F.meanMatrix *ᵥ τ) - l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2)
  have hδ : δ < 0 := by
    have : δ ≤ ε * C - gap := by simp only [hgap, δ]; linarith
    linarith
  set Y : ℝ → V → ℝ := fun σ => σ • (l • v) + σ ^ 2 • (w + τ) with hY
  have hv0 : ∀ S, 0 ≤ v S := fun S => by
    by_cases h : S ∈ D
    · exact (hC.right_pos S h).le
    · rw [hC.right_eq_zero S h]
  have hYD : ∀ σ, ∀ S ∈ D, Y σ S = σ * (l * v S) + σ ^ 2 * w S := fun σ S hS => by
    simp [hY, hτD S hS]
  have hgain : ∀ᶠ σ : ℝ in 𝓝[>] 0, (∀ S, Y σ S ≤ 1) ∧
      ∀ R ∈ D, 1 - F.evalReal (1 - Y σ) R ≤ Y σ R + δ * v R / 2 * σ ^ 2 := by
    refine (eventually_add_mul_sq_le_one _ _).and ?_
    have : ∀ R, ∀ᶠ σ : ℝ in 𝓝[>] 0, R ∈ D →
        1 - F.evalReal (1 - Y σ) R ≤ Y σ R + δ * v R / 2 * σ ^ 2 := fun R => by
      by_cases hR : R ∈ D
      · have hlt : δ * v R < δ * v R / 2 := by
          nlinarith [mul_neg_of_neg_of_pos hδ (hC.right_pos R hR)]
        filter_upwards [(hw R hR).eventually (gt_mem_nhds hlt), self_mem_nhdsWithin]
          with σ hσ hσ0 _
        rw [hYD σ R hR]
        have := (div_lt_iff₀ (pow_pos (show (0 : ℝ) < σ from hσ0) 2)).1 hσ
        linarith
      · exact Eventually.of_forall fun σ h => absurd h hR
    exact eventually_all.2 this
  obtain ⟨σ₀, hσ₀, hσ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hgain
  have hσ₀' : (0 : ℝ) < σ₀ := hσ₀
  -- the loss of the test vector in one step is smaller than the gain
  have hloss : ∀ᶠ j in atTop, ∀ R, R ∈ D →
      Y (s j) R + δ * v R / 2 * s j ^ 2 ≤ Y (s (j + 1)) R := by
    refine eventually_all.2 fun R => ?_
    by_cases hR : R ∈ D
    · have h1 : Tendsto (fun j => (s j - s (j + 1)) / s j ^ 2 *
          (l * v R + (s j + s (j + 1)) * w R)) atTop (𝓝 0) := by
        have := hsv.mul (((hsl.add (hsl.comp (tendsto_add_atTop_nat 1))).mul_const
          (w R)).const_add (l * v R))
        simpa using this
      have hneg : 0 < -(δ * v R / 2) := by nlinarith [mul_neg_of_neg_of_pos hδ (hC.right_pos R hR)]
      filter_upwards [h1.eventually (gt_mem_nhds hneg)] with j hj _
      rw [hYD _ R hR, hYD _ R hR]
      have hp := pow_pos (hs0 j) 2
      rw [div_mul_eq_mul_div, div_lt_iff₀ hp] at hj
      nlinarith
    · exact Eventually.of_forall fun σ h => absurd h hR
  have hout : ∀ᶠ n in atTop, ∀ S, ref S → y n S ≤ τ S * s n ^ 2 := by
    refine eventually_all.2 fun S => ?_
    by_cases h : ref S
    · obtain ⟨h1, R, hR, hM⟩ := h
      filter_upwards [(hκ R hR S h1 hM).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε0))]
        with n hn h
      have h2 := (div_lt_iff₀ (pow_pos (hs0 n) 2)).1 hn
      simp only [hτ, if_pos h]
      exact h2.le
    · exact Eventually.of_forall fun n h' => absurd h' h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hout
  obtain ⟨j, hj⟩ := eventually_atTop.1 (hloss.and (hsl.eventually (gt_mem_nhds hσ₀')))
  have hstart : ∃ N, n₀ ≤ N ∧ ∀ R ∈ D, y (N + j) R ≤ Y (s j) R := by
    have : ∀ᶠ N in atTop, ∀ R, R ∈ D → y (N + j) R ≤ Y (s j) R := by
      refine eventually_all.2 fun R => ?_
      by_cases hR : R ∈ D
      · have hpos : 0 < Y (s j) R := by
          rw [hYD _ R hR]
          have h1 := mul_pos (hs0 j) (mul_pos hl (hC.right_pos R hR))
          have h2 := mul_nonneg (sq_nonneg (s j)) (hw0 R)
          linarith
        filter_upwards [((hC.tendsto_one_sub_iterate_zero hF hs0 hsl hκ hR).comp
          (tendsto_add_atTop_nat j)).eventually (gt_mem_nhds hpos)] with N hN _
        exact hN.le
      · exact Eventually.of_forall fun σ h => absurd h hR
    obtain ⟨N, h1, h2⟩ := (this.and (eventually_ge_atTop n₀)).exists
    exact ⟨N, h2, h1⟩
  obtain ⟨N, hN0, hN⟩ := hstart
  have hind : ∀ n, ∀ R ∈ D, y (n + N + j) R ≤ Y (s (n + j)) R := fun n => by
    induction n with
    | zero => simpa using hN
    | succ n ih =>
      intro R hR
      obtain ⟨g3, g4⟩ := hj (n + j) (Nat.le_add_left _ _)
      obtain ⟨g1, g2⟩ := hσ ⟨hs0 (n + j), g4⟩
      calc y (n + 1 + N + j) R = y (n + N + j + 1) R := by congr 1; omega
        _ = 1 - F.evalReal (1 - y (n + N + j)) R := one_sub_iterate_succ F _ R
        _ ≤ 1 - F.evalReal (1 - Y (s (n + j))) R := by
          refine sub_le_sub_left (evalReal_le_of_le_of_meanMatrix_ne_zero
            (fun S => sub_nonneg.2 (g1 S)) fun S hM => ?_) _
          refine sub_le_sub_left ?_ _
          by_cases hS : S ∈ D
          · exact ih S hS
          · have h : ref S := ⟨hS, R, hR, hM⟩
            have e : Y (s (n + j)) S = s (n + j) ^ 2 * τ S := by
              simp [hY, hC.right_eq_zero S hS, hwD S hS]
            rw [e]
            have h1 := hn₀ (n + N + j) (by omega) S h
            have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs0 (n + N + j)).le
              (hsa (show n + j ≤ n + N + j by omega)) 2) (hτ0 S)
            linarith
        _ ≤ Y (s (n + j)) R + δ * v R / 2 * s (n + j) ^ 2 := g2 R hR
        _ ≤ Y (s (n + j + 1)) R := g3 R hR
        _ = Y (s (n + 1 + j)) R := by congr 2; omega
  refine ⟨w R, j, N, fun n => ?_⟩
  rw [← hYD _ R hR]
  exact hind n R hR

include hC hF hs0 hsa hsl hκD hκ0 hκ in
open scoped Classical in
/-- **One critical class above a forcing of order `s n ^ 2`.** If `(s n - s (n + 1)) / s n ^ 2 → 0`
and `⟨u, M κ⟩ > 0`, then at every rule `R` of the class
`(1 - 𝔉^n(0)_R) / s n → √(⟨u, M κ⟩ / B) v R`. No period hypothesis is made. Here the system `𝔉` is
probabilistic with mean matrix `M`, the class is a critical class with a branching production and
Perron pair `u`, `v`, the scale `s` is positive, nonincreasing and tends to zero, `κ ≥ 0` vanishes
on the class, `κ S` is the limit of `(1 - 𝔉^n(0)_S) / s n ^ 2` at the rules referenced from the
class outside it, and `B = ⟨u, 𝔉″(𝟙)[v, v]⟩ / 2`. -/
theorem IsBranchingPerronPair.tendsto_one_sub_iterate_div
    (hsv : Tendsto (fun n => (s n - s (n + 1)) / s n ^ 2) atTop (𝓝 0))
    (hφ : 0 < u ⬝ᵥ (F.meanMatrix *ᵥ κ)) {R : V} (hR : R ∈ D) :
    Tendsto (fun n => (1 - F.evalReal^[n] 0 R) / s n) atTop
      (𝓝 (Real.sqrt (u ⬝ᵥ (F.meanMatrix *ᵥ κ) / (u ⬝ᵥ F.hessianOne v / 2)) * v R)) := by
  have hB := hC.restrictSystem.2.2.2.2
  set B := u ⬝ᵥ F.hessianOne v / 2
  set φ := u ⬝ᵥ (F.meanMatrix *ᵥ κ)
  set Λ := Real.sqrt (φ / B)
  have hΛ : 0 < Λ := Real.sqrt_pos.2 (div_pos hφ hB)
  have hΛ2 : Λ ^ 2 * B = φ := by
    rw [Real.sq_sqrt (div_pos hφ hB).le, div_mul_cancel₀ _ hB.ne']
  have hv := hC.right_pos R hR
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨l, hl1, hl2⟩ := exists_between (max_lt ((div_lt_iff₀ hv).2 ha) hΛ)
    have hl0 : 0 < l := (le_max_right _ _).trans_lt hl1
    have hal : a < l * v R := (div_lt_iff₀ hv).1 ((le_max_left _ _).trans_lt hl1)
    obtain ⟨N, hN⟩ := hC.eventually_le_one_sub_iterate hF hs0 hsa hsl hκD hκ hl0 (by
      rw [show u ⬝ᵥ (F.meanMatrix *ᵥ κ) = φ from rfl, ← hΛ2]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hl2 hl0.le two_ne_zero) hB) hR
    have h1 := (tendsto_succ_div_of_tendsto_sub_div_sq hs0 hsl hsv N).const_mul (l * v R)
    rw [mul_one] at h1
    filter_upwards [hN, h1.eventually (lt_mem_nhds hal)] with n h2 h3
    refine h3.trans_le ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 (hs0 n).le
  · obtain ⟨l, hl1, hl2⟩ := exists_between ((lt_div_iff₀ hv).2 ha)
    have hl0 : 0 < l := hΛ.trans hl1
    have hal : l * v R < a := (lt_div_iff₀ hv).1 hl2
    obtain ⟨w, j, N, hN⟩ := hC.eventually_one_sub_iterate_le hF hs0 hsa hsl hκ0 hκ hsv hl0 (by
      rw [show u ⬝ᵥ (F.meanMatrix *ᵥ κ) = φ from rfl, ← hΛ2]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hl1 hΛ.le two_ne_zero) hB) hR
    have h1 : Tendsto (fun n => (s (n + j) * (l * v R) + s (n + j) ^ 2 * w) / s (n + j + N)) atTop
        (𝓝 (l * v R)) := by
      have h2 := ((tendsto_succ_div_of_tendsto_sub_div_sq hs0 hsl hsv N).comp
        (tendsto_add_atTop_nat j)).inv₀ one_ne_zero
      have h3 := h2.mul (((hsl.comp (tendsto_add_atTop_nat j)).mul_const w).const_add (l * v R))
      simp only [inv_one, zero_mul, add_zero, one_mul] at h3
      refine h3.congr fun n => ?_
      simp only [Function.comp_apply]
      have := (hs0 (n + j)).ne'
      have := (hs0 (n + j + N)).ne'
      field_simp
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hal))
    refine eventually_atTop.2 ⟨n₁ + N + j, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + N + j := ⟨n - N - j, by omega⟩
    refine lt_of_le_of_lt ?_ (hn₁ m (by omega))
    rw [show m + j + N = m + N + j by omega]
    exact div_le_div_of_nonneg_right (hN m) (hs0 _).le

end

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V}

open scoped Classical in
/-- **The linear step.** On a set `L` of rules whose block has spectral radius below one, at a
positive scale `s` tending to zero with `s (n + 1) / s n → 1`: if `(1 - 𝔉^n(0)_S) / s n → κ S` at
every rule `S` outside `L` referenced from `L`, and `κ = M κ` on `L`, then
`(1 - 𝔉^n(0)_R) / s n → κ R` on `L`. Here the system is probabilistic. -/
theorem tendsto_one_sub_iterate_div_of_blockOn [DecidableEq V] (hF : F.IsProbabilistic) {L : Set V}
    (hρ : spectralRadius ℂ ((Matrix.blockOn F.meanMatrix L).map Complex.ofReal) < 1)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hsl : Tendsto s atTop (𝓝 0))
    (hsr : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 1)) {κ : V → ℝ}
    (hκL : ∀ R ∈ L, (F.meanMatrix *ᵥ κ) R = κ R)
    (hκ : ∀ R ∈ L, ∀ S, S ∉ L → F.meanMatrix R S ≠ 0 →
      Tendsto (fun n => (1 - F.evalReal^[n] 0 S) / s n) atTop (𝓝 (κ S)))
    {R : V} (hR : R ∈ L) :
    Tendsto (fun n => (1 - F.evalReal^[n] 0 R) / s n) atTop (𝓝 (κ R)) := by
  obtain ⟨K, -, hK⟩ := F.exists_mulVec_sub_one_sub_evalReal_le_rowSupportSum hF
  have hy0 : ∀ n S, 0 ≤ 1 - F.evalReal^[n] 0 S := fun n S =>
    sub_nonneg.2 (F.iterate_evalReal_le_one hF n S)
  refine Matrix.tendsto_div_of_blockOn_of_defect_le (y := fun n S => 1 - F.evalReal^[n] 0 S)
    (t := fun _ => K) (r := fun _ => 0) F.meanMatrix_nonneg hρ hs0 hsr hy0 (fun n R _ => ?_)
    (by simpa using hsl.const_mul K) tendsto_const_nhds (fun n R _ => ?_) hκL hκ hR
  · rw [Function.iterate_succ_apply']
    exact F.one_sub_evalReal_le hF (F.iterate_evalReal_nonneg n) (F.iterate_evalReal_le_one hF n) R
  · have h1 := hK (fun S => 1 - F.evalReal^[n] 0 S) (hy0 n)
      (fun S => sub_le_self _ (F.iterate_evalReal_nonneg n S)) R
    have e : (1 - fun S => 1 - F.evalReal^[n] 0 S) = F.evalReal^[n] 0 :=
      funext fun S => sub_sub_cancel _ _
    rw [e, ← Function.iterate_succ_apply' F.evalReal n 0] at h1
    rw [zero_mul, add_zero]
    exact h1

end

end PricedGrammars.DepthTail
