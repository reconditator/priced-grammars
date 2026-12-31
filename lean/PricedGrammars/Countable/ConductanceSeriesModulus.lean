/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.ConductanceSeries
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.ConductanceSeriesBracket
import PricedGrammars.Countable.ConductanceSeriesDivergence
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.GreatestFixedPointAgreement
import PricedGrammars.Countable.TruncationLimit

/-!
# A modulus for the least fixed point from the conductance series

On a countable skeleton, at unnormalised shares `m` and under the positive rule floor, the
bracket `Φ_m^N(0)(R) ≤ Γ̄(R) ≤ Φ_m^N(∞)(R)` closes at the rate of the conductance series
`Σ_k 1/c_k(R)`. This module reads three consequences off that rate, one rule at a time.

* Where the conductance series diverges at a rule `R`, the greatest fixed point of the charged
  operator equals the least one at `R`. Nothing is asked at the other rules, and the skeleton
  need not be productive.
* Once the partial sum `S_N = Σ_{k<N} 1/c_k(R)` is at least `4·Φ_m^N(0)(R)`, the width of the
  bracket obeys `(Φ_m^N(∞)(R) − Φ_m^N(0)(R))²·S_N ≤ 4·Φ_m^N(0)(R)³`. With a rate `r` such that
  `4^j ≤ S_{r(j)}`, the width at depth `r(j)` is therefore at most `2·Γ̄(R)^{3/2}/2^j` as soon as
  `4^j ≥ 4·Γ̄(R)`.
* On a computable presentation with computable charge and share rows, the least fixed point is
  computable, uniformly, along every computable family of (parameter, rule) pairs at which the
  conductance series diverges. Given a computable rate of divergence, the iterates at depth
  `r(i, j)` from zero and from infinity are computable fraction codes that bracket the least
  fixed point with the width bound above.

## Main results

* `PricedGrammars.CountableSkeleton.gfp_apply_eq_chargedLfp_of_conductanceSeries_eq_top` — where
  the conductance series diverges at `R`, the greatest fixed point equals the least at `R`.
* `PricedGrammars.CountableSkeleton.sq_iterate_top_sub_iterate_zero_mul_sum_le` — the width of
  the bracket: `(Φ_m^N(∞)(R) − Φ_m^N(0)(R))²·S_N ≤ 4·Φ_m^N(0)(R)³` once `4·Φ_m^N(0)(R) ≤ S_N`.
* `PricedGrammars.CountableSkeleton.sq_iterate_top_sub_iterate_zero_mul_sum_le_chargedLfp` — the
  same with the least fixed point on the right: `… ≤ 4·Γ̄(R)³` once `4·Γ̄(R) ≤ S_N`.
* `ComputablePresentation.isComputable_chargedLfp_comp_of_conductanceSeries_eq_top` (in the
  namespace `PricedGrammars.CountableSkeleton`) — computable along a computable family of pairs
  at which the series diverges.
* `PricedGrammars.CountableSkeleton.ComputablePresentation.exists_computable_bracket_of_rate` —
  computable codes for the two iterates at depth `r(i, j)` (that they are the iterates is
  `CountableSkeleton.ComputablePresentation.exists_computable_iterate_zero` and
  `CountableSkeleton.ComputablePresentation.exists_computable_iterate_top`), bracketing the least
  fixed point, with the width bound at every `j` with `4·Γ̄ ≤ 4^j`.

## Modeling decisions

* Values are in `[0, ∞]`. The least fixed point may be `∞` at a rule that is not productive;
  the statements hold with that value, and the width bound is then empty.
* The shares are unnormalised (`CountableSkeleton.IsUnnormalizedShares`) and the rule floor is
  positive (`CountableSkeleton.HasPositiveRuleFloor`); together they make the charge positive.
  The least fixed point is not asked to be a solved charge.
* The rate of divergence is a computable function `r` with `4^j ≤ Σ_{k<r(i,j)} 1/c_k`; the terms
  `c_k` themselves are not asked to be computable.
* Computability is `ENNReal.IsComputable`: lower and upper semicomputable, uniformly in the
  index.

## Scope

* Divergence at a rule is sufficient for the computability there; no rate is needed for it. The
  rate gives the explicit iteration count of the width bound, not the computability.
* The width bound depends on `Γ̄(R)`, which the rate does not bound; no iteration count
  independent of `Γ̄(R)` is claimed.
* No converse is claimed.

## Tags

conductance series, bracket, modulus, computable presentation, least fixed point,
greatest fixed point, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **Where the conductance series diverges, the greatest fixed point is the least.** At
unnormalised shares under the positive rule floor, if the conductance series diverges at the rule
`R`, the greatest fixed point of the charged operator equals the least one at `R`. Nothing is
asked at the other rules and the skeleton need not be productive. -/
theorem gfp_apply_eq_chargedLfp_of_conductanceSeries_eq_top (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) {R : V} (hR : G.conductanceSeries γ m R = ⊤) :
    OrderHom.gfp (G.chargedPhiAtShares γ m) R = G.chargedLfp γ m R := by
  have hγ := hm.isPositiveCharge_of_hasPositiveRuleFloor hRF
  have hfix : G.chargedPhiAtShares γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)) =
      OrderHom.gfp (G.chargedPhiAtShares γ m) := OrderHom.map_gfp _
  refine le_antisymm ?_ ((chargedLfp_le_and_le_gfp hfix).1 R)
  rw [gfp_eq_iInf_iterate_top, iInf_apply]
  by_contra hlt
  rw [not_le] at hlt
  set L := G.chargedLfp γ m R with hLdef
  set Z := ⨅ n, (G.chargedPhiAtShares γ m)^[n] ⊤ R with hZdef
  have hL : L ≠ ⊤ := hlt.ne_top
  have hZ0 : Z ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hδ : (1 - L / Z) ^ 2 ≠ 0 :=
    pow_ne_zero _ (tsub_pos_of_lt ((ENNReal.div_lt_iff (Or.inl hZ0) (Or.inr hL)).2
      (by rwa [one_mul]))).ne'
  have hS : ∀ N, ∑ k ∈ Finset.range N, (G.conductanceTerm γ m k R)⁻¹ ≤ L / (1 - L / Z) ^ 2 := by
    intro N
    rw [ENNReal.le_div_iff_mul_le (Or.inl hδ) (Or.inr hL)]
    have hb := iterate_zero_le_chargedLfp_le_iterate (G := G) (γ := γ) (m := m)
      (y := ⊤) (fun _ ↦ le_top) N
    have hy : (G.chargedPhiAtShares γ m)^[N] 0 R ≤ L := hb.1 R
    have hz : Z ≤ (G.chargedPhiAtShares γ m)^[N] ⊤ R := iInf_le _ N
    have hdiv : (G.chargedPhiAtShares γ m)^[N] 0 R / (G.chargedPhiAtShares γ m)^[N] ⊤ R ≤
        L / Z := ENNReal.div_le_div hy hz
    calc (∑ k ∈ Finset.range N, (G.conductanceTerm γ m k R)⁻¹) * (1 - L / Z) ^ 2
        = (1 - L / Z) ^ 2 * ∑ k ∈ Finset.range N, (G.conductanceTerm γ m k R)⁻¹ := mul_comm _ _
      _ ≤ (1 - (G.chargedPhiAtShares γ m)^[N] 0 R / (G.chargedPhiAtShares γ m)^[N] ⊤ R) ^ 2 *
          ∑ k ∈ Finset.range N, (G.conductanceTerm γ m k R)⁻¹ := by
        gcongr
      _ ≤ L := sq_one_sub_iterate_div_iterate_top_mul_sum_le_chargedLfp hγ hm hRF N R
  have hle : G.conductanceSeries γ m R ≤ L / (1 - L / Z) ^ 2 := by
    rw [conductanceSeries, ENNReal.tsum_eq_iSup_nat]
    exact iSup_le hS
  rw [hR, top_le_iff] at hle
  exact ENNReal.div_ne_top hL hδ hle

/-- A real inequality behind the width of the bracket: for `0 < a ≤ b` and `s ≥ 4a`, if
`(1 − a/b)²·s ≤ a` then `(b − a)²·s ≤ 4a³`. -/
private theorem sq_sub_mul_le_four_mul_pow_three_of_sq_one_sub_div_mul_le {a b s : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hs : 4 * a ≤ s) (h : (1 - a / b) ^ 2 * s ≤ a) : (b - a) ^ 2 * s ≤ 4 * a ^ 3 := by
  have hb : 0 < b := ha.trans_le hab
  have hrw : 1 - a / b = (b - a) / b := by field_simp
  rw [hrw, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  have h4 : a * (4 * (b - a) ^ 2) ≤ a * b ^ 2 := by nlinarith [sq_nonneg (b - a)]
  have h4' : 4 * (b - a) ^ 2 ≤ b ^ 2 := le_of_mul_le_mul_left h4 ha
  have h2 : b ≤ 2 * a := by nlinarith
  calc (b - a) ^ 2 * s ≤ a * b ^ 2 := h
    _ ≤ a * (2 * a) ^ 2 := by gcongr
    _ = 4 * a ^ 3 := by ring

/-- **The width of the bracket.** At unnormalised shares under the positive rule floor, write
`y = Φ_m^N(0)(R)`, `z = Φ_m^N(∞)(R)` and `S_N = Σ_{k<N} 1/c_k(R)`. Once `4·y ≤ S_N`, the bracket
`[y, z]` around the least fixed point has `(z − y)²·S_N ≤ 4·y³`. -/
theorem sq_iterate_top_sub_iterate_zero_mul_sum_le (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) (N : ℕ) (R : V)
    (h4 : 4 * (G.chargedPhiAtShares γ m)^[N] 0 R ≤
      ∑ k ∈ Finset.range N, (G.conductanceTerm γ m k R)⁻¹) :
    ((G.chargedPhiAtShares γ m)^[N] ⊤ R - (G.chargedPhiAtShares γ m)^[N] 0 R) ^ 2 *
        ∑ k ∈ Finset.range N, (G.conductanceTerm γ m k R)⁻¹ ≤
      4 * ((G.chargedPhiAtShares γ m)^[N] 0 R) ^ 3 := by
  have hγ := hm.isPositiveCharge_of_hasPositiveRuleFloor hRF
  have hb := sq_one_sub_iterate_div_iterate_mul_sum_le hγ hm hRF ⊤ N R
  have hyt : (G.chargedPhiAtShares γ m)^[N] 0 R ≠ ⊤ :=
    iterate_chargedPhiAtShares_ne_top hm (fun _ ↦ ENNReal.zero_ne_top) N R
  have hyz : (G.chargedPhiAtShares γ m)^[N] 0 R ≤ (G.chargedPhiAtShares γ m)^[N] ⊤ R :=
    (G.chargedPhiAtShares γ m).monotone.iterate N (fun _ ↦ zero_le) R
  set y := (G.chargedPhiAtShares γ m)^[N] 0 R
  set z := (G.chargedPhiAtShares γ m)^[N] ⊤ R
  set S := ∑ k ∈ Finset.range N, (G.conductanceTerm γ m k R)⁻¹
  rcases eq_or_ne y 0 with hy0 | hy0
  · have hS : S = 0 := by simpa [hy0] using hb
    simp [hS]
  rcases eq_or_ne z ⊤ with hzt | hzt
  · exfalso
    rw [hzt, ENNReal.div_top, tsub_zero, one_pow, one_mul] at hb
    have h1 := (ENNReal.toReal_le_toReal (by finiteness) hyt).2 (h4.trans hb)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h1
    linarith [ENNReal.toReal_pos hy0 hyt]
  have hdiv1 : y / z ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])
  rcases eq_or_ne S ⊤ with hSt | hSt
  · have hzero : (1 - y / z) ^ 2 = 0 := by
      by_contra h0
      rw [hSt, ENNReal.mul_top h0] at hb
      exact hyt (top_le_iff.mp hb)
    have hzy : z ≤ y := by
      have h1 : 1 ≤ y / z := tsub_eq_zero_iff_le.mp (pow_eq_zero_iff two_ne_zero |>.mp hzero)
      have h1' := ENNReal.mul_le_of_le_div' h1
      rwa [mul_one] at h1'
    simp [tsub_eq_zero_of_le hzy]
  have hz0 : z ≠ 0 := ne_bot_of_le_ne_bot hy0 hyz
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  have hbr := (ENNReal.toReal_le_toReal (by finiteness) hyt).2 hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hyz hzt,
    ENNReal.toReal_ofNat] at hbr ⊢
  rw [ENNReal.toReal_sub_of_le hdiv1 ENNReal.one_ne_top, ENNReal.toReal_div,
    ENNReal.toReal_one] at hbr
  refine sq_sub_mul_le_four_mul_pow_three_of_sq_one_sub_div_mul_le
    (ENNReal.toReal_pos hy0 hyt) ((ENNReal.toReal_le_toReal hyt hzt).2 hyz) ?_ hbr
  have := (ENNReal.toReal_le_toReal (by finiteness) hSt).2 h4
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this

/-- **The width of the bracket against the least fixed point.** At unnormalised shares under the
positive rule floor, once `4·Γ̄(R) ≤ S_N = Σ_{k<N} 1/c_k(R)`, the iterates from zero and from
infinity obey `(Φ_m^N(∞)(R) − Φ_m^N(0)(R))²·S_N ≤ 4·Γ̄(R)³`, with `Γ̄` the least fixed point. -/
theorem sq_iterate_top_sub_iterate_zero_mul_sum_le_chargedLfp (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) (N : ℕ) (R : V)
    (h4 : 4 * G.chargedLfp γ m R ≤ ∑ k ∈ Finset.range N, (G.conductanceTerm γ m k R)⁻¹) :
    ((G.chargedPhiAtShares γ m)^[N] ⊤ R - (G.chargedPhiAtShares γ m)^[N] 0 R) ^ 2 *
        ∑ k ∈ Finset.range N, (G.conductanceTerm γ m k R)⁻¹ ≤
      4 * G.chargedLfp γ m R ^ 3 := by
  have hy : (G.chargedPhiAtShares γ m)^[N] 0 R ≤ G.chargedLfp γ m R :=
    (iterate_zero_le_chargedLfp_le_iterate (G := G) (γ := γ) (m := m) (y := ⊤)
      (fun _ ↦ le_top) N).1 R
  calc _ ≤ 4 * ((G.chargedPhiAtShares γ m)^[N] 0 R) ^ 3 :=
        sq_iterate_top_sub_iterate_zero_mul_sum_le hm hRF N R
          ((by gcongr : 4 * (G.chargedPhiAtShares γ m)^[N] 0 R ≤ 4 * G.chargedLfp γ m R).trans h4)
    _ ≤ 4 * G.chargedLfp γ m R ^ 3 := by gcongr

namespace ComputablePresentation

variable {α : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

/-- **Computable where the conductance series diverges, one rule at a time.** On a computable
presentation with computable charge and share rows, at unnormalised shares under the positive rule
floor in every skeleton of the family: along a computable family `f` of (parameter, rule) pairs at
each of which the conductance series diverges, the least fixed point is computable, uniformly in
the index. The skeletons need not be productive and nothing is asked at the other rules. -/
theorem isComputable_chargedLfp_comp_of_conductanceSeries_eq_top (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hmc : P.IsComputableRow m)
    (hm : ∀ a, (G a).IsUnnormalizedShares (m a))
    (hRF : ∀ a, (G a).HasPositiveRuleFloor (γ a) (m a)) {ι : Type*} [Primcodable ι]
    {f : ι → α × V} (hf : Computable f)
    (h : ∀ i, (G (f i).1).conductanceSeries (γ (f i).1) (m (f i).1) (f i).2 = ⊤) :
    ENNReal.IsComputable fun i ↦ (G (f i).1).chargedLfp (γ (f i).1) (m (f i).1) (f i).2 := by
  refine ⟨(P.isLowerSemicomputable_chargedLfp hγ hmc hRF).comp hf, ?_⟩
  have hu := (P.isUpperSemicomputable_gfp hγ hmc).comp hf
  have heq : (fun i ↦ (G (f i).1).chargedLfp (γ (f i).1) (m (f i).1) (f i).2) =
      fun i ↦ OrderHom.gfp ((G (f i).1).chargedPhiAtShares (γ (f i).1) (m (f i).1)) (f i).2 :=
    funext fun i ↦ (gfp_apply_eq_chargedLfp_of_conductanceSeries_eq_top (hm _) (hRF _) (h i)).symm
  rw [heq]
  exact hu

/-- **A computable bracket at a computable rate of divergence.** On a computable presentation with
computable charge and share rows, at unnormalised shares under the positive rule floor, along a
computable family `f` of (parameter, rule) pairs, let `r` be computable with
`4^j ≤ Σ_{k<r(i,j)} 1/c_k` at `f i`. Then the iterates from zero and from infinity at depth
`r(i, j)` are named by computable fraction codes
(`CountableSkeleton.ComputablePresentation.exists_computable_iterate_zero`,
`CountableSkeleton.ComputablePresentation.exists_computable_iterate_top`), and there are computable
fraction codes `lo`, `hi` with `lo ≤ Γ̄ ≤ hi`, and `(hi − lo)²·4^j ≤ 4·Γ̄³` at every `j` with
`4·Γ̄ ≤ 4^j`, where `Γ̄` is the least fixed point at `f i`. -/
theorem exists_computable_bracket_of_rate (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hmc : P.IsComputableRow m)
    (hm : ∀ a, (G a).IsUnnormalizedShares (m a))
    (hRF : ∀ a, (G a).HasPositiveRuleFloor (γ a) (m a)) {ι : Type*} [Primcodable ι]
    {f : ι → α × V} (hf : Computable f) {r : ι → ℕ → ℕ} (hr : Computable₂ r)
    (hrate : ∀ i j, (4 : ℝ≥0∞) ^ j ≤ ∑ k ∈ Finset.range (r i j),
      ((G (f i).1).conductanceTerm (γ (f i).1) (m (f i).1) k (f i).2)⁻¹) :
    ∃ lo hi : ι → ℕ → FracCode, Computable₂ lo ∧ Computable₂ hi ∧ ∀ i j,
      ENNReal.ofFracCode (lo i j) ≤ (G (f i).1).chargedLfp (γ (f i).1) (m (f i).1) (f i).2 ∧
      (G (f i).1).chargedLfp (γ (f i).1) (m (f i).1) (f i).2 ≤ ENNReal.ofFracCode (hi i j) ∧
      (4 * (G (f i).1).chargedLfp (γ (f i).1) (m (f i).1) (f i).2 ≤ 4 ^ j →
        (ENNReal.ofFracCode (hi i j) - ENNReal.ofFracCode (lo i j)) ^ 2 * 4 ^ j ≤
          4 * (G (f i).1).chargedLfp (γ (f i).1) (m (f i).1) (f i).2 ^ 3) := by
  obtain ⟨c0, hc0, hv0⟩ := P.exists_computable_iterate_zero hγ hmc
  obtain ⟨ct, hct, hvt⟩ := P.exists_computable_iterate_top hγ hmc
  refine ⟨fun i j ↦ c0 (f i).1 (r i j, (f i).2), fun i j ↦ ct (f i).1 (r i j, (f i).2),
    hc0.comp ((Computable.fst.comp hf).comp Computable.fst)
      (hr.pair ((Computable.snd.comp hf).comp Computable.fst)),
    hct.comp ((Computable.fst.comp hf).comp Computable.fst)
      (hr.pair ((Computable.snd.comp hf).comp Computable.fst)), fun i j ↦ ?_⟩
  rw [hv0, hvt]
  have hb := iterate_zero_le_chargedLfp_le_iterate (G := G (f i).1) (γ := γ (f i).1)
    (m := m (f i).1) (y := ⊤) (fun _ ↦ le_top) (r i j)
  refine ⟨hb.1 _, hb.2 _, fun h4 ↦ ?_⟩
  calc _ ≤ (((G (f i).1).chargedPhiAtShares (γ (f i).1) (m (f i).1))^[r i j] ⊤ (f i).2 -
        ((G (f i).1).chargedPhiAtShares (γ (f i).1) (m (f i).1))^[r i j] 0 (f i).2) ^ 2 *
        ∑ k ∈ Finset.range (r i j),
          ((G (f i).1).conductanceTerm (γ (f i).1) (m (f i).1) k (f i).2)⁻¹ := by
        gcongr
        exact hrate i j
    _ ≤ _ := sq_iterate_top_sub_iterate_zero_mul_sum_le_chargedLfp (hm _) (hRF _) _ _
        (h4.trans (hrate i j))

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
