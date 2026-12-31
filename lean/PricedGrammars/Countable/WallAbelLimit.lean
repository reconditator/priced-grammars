/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeBiasedRootLaw
public import PricedGrammars.Countable.FiniteRuleShareScale
public import PricedGrammars.Countable.LawRates
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealPowerSeriesAbelian
import PricedGrammars.Classical.Analysis.ENNRealPowerSeriesAbelianTop
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization
import PricedGrammars.Countable.LeastShareScaleByClass

/-!
# The read-off at a share scale as a pointed root law, and the wall as its Abel limit

For a law `Q`, a charge `γ` and a share scale `𝔰 ∈ (0, ∞)`, the read-off at share scale `𝔰` at a
rule `R` is the ratio of two series in `z = 𝔰⁻¹`: the expected charges at each depth of a
derivation from `R` whose root applies `p`, `Q(p|R)·(generation charge through p)`, and those of
all derivations from `R`, `(M_Q^k d^γ_Q)(R)`, each summed with the weights `𝔰^{−k}`. So the
read-off is the root production of a derivation pointed at one node, chosen with weight
`γ(p_u)·𝔰^{−depth}`; at `𝔰 = 1` it is the exact read-off (`shareScaleReadOff_one`).

With finitely many productions at every rule and charges with a floor and a bound: as `𝔰` decreases
to a global rate `ρ_glob(R) ∈ (0, ∞)` that is not attained, the denominator diverges, and the ratio
Abelian theorem carries a limit of the depth-`k` charge-biased root law (the ratio of the
coefficients) to the read-off: the wall, pointwise, is the Abel limit of the depth-`k` charge-biased
root law. At an attained global rate the read-off is continuous there: the threshold is an ordinary
read-off, not a wall.

## Main results

* `CountableSkeleton.discountedExpectedCharge_eq_inv_mul_evalENNReal` — any row function, any
  `𝔰`: `Γ̄^{γ,𝔰}_Q(R) = 𝔰⁻¹ · Σ_k 𝔰^{−k}(M_Q^k d^γ_Q)(R)`.
* `CountableSkeleton.shareScaleReadOff_eq_evalENNReal_div` — a law, `𝔰 ∈ (0, ∞)`: the read-off
  at share scale `𝔰` is
  `Σ_k 𝔰^{−k}Q(p|R)·(generation charge through p) / Σ_k 𝔰^{−k}(M_Q^k d^γ_Q)(R)`.
* `CountableSkeleton.tendsto_shareScaleReadOff_of_tendsto_chargeBiasedRootLaw` — finitely many
  productions at every rule, charges with a floor and a bound, `ρ_glob(R) > 0` not attained (at
  `ρ_glob(R) = ∞` the limit along `𝓝[>] ∞` is vacuous): if the depth-`k`
  charge-biased root law at `(R, p)` tends to `L` as `k → ∞`, the read-off at `(R, p)` tends to
  `L` as `𝔰 ↓ ρ_glob(R)`.
* `CountableSkeleton.tendsto_shareScaleReadOff_of_tendsto_chargeBiasedRootLaw_of_tsum_eq_one` — the
  same at EVERY global rate that is not attained, zero included, when the limit `L(·|R)` is a
  probability row.
* `CountableSkeleton.tendsto_shareScaleReadOff_of_isGlobalRateAttained` — finitely many productions
  at every rule, charges with a floor and a bound, `ρ_glob(R) > 0` attained: the read-off at `(R,
  p)` tends to the read-off at share scale `ρ_glob(R)` as `𝔰 ↓ ρ_glob(R)`.

## Modeling decisions

* Every expectation over generations is a kernel sum (`CountableSkeleton.generationChargeThrough`,
  the powers of the mean matrix acting on the charge per node `d^γ_Q`); no law on infinite
  derivations is used. The series are written as `PowerSeries.mk` of these sums and evaluated by
  `PowerSeries.evalENNReal` at `z = 𝔰⁻¹`.
* The limits are along `𝓝[>] ρ_glob(R)` in `[0, ∞]`, and are stated production by production.

## Scope

* At `ρ_glob(R) = 0` the limit is proved only at a rate that is not attained and for a limit row `L`
  of total mass one: there the Abel point `1/ρ_glob(R)` is infinite. At `ρ_glob(R) = ∞` the
  statements hold vacuously (no share scale lies above `∞`).
* The convergence of the depth-`k` charge-biased root law is a hypothesis; without it nothing is
  claimed, and the read-off need not converge
  (`CountableSkeleton.TwoChainOscillationWitness.not_tendsto_shareScaleReadOff_start`).
* The reading of the read-off as the root production of a derivation pointed at a node chosen at
  random is the kernel identity above; it is not stated as an event of a random derivation.

## Tags

countable skeleton, read-off at a share scale, wall, Abel limit, root law, global rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter Set PowerSeries

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The discounted expected charge as a series in `𝔰⁻¹`**:
`Γ̄^{γ,𝔰}_Q(R) = 𝔰⁻¹ · Σ_k 𝔰^{−k}(M_Q^k d^γ_Q)(R)`, for any row function and any `𝔰`. -/
theorem discountedExpectedCharge_eq_inv_mul_evalENNReal (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (s : ℝ≥0∞) (R : V) :
    G.discountedExpectedCharge γ Q s R =
      s⁻¹ * evalENNReal
        (PowerSeries.mk fun k => (G.meanMatrix Q ^ k • G.chargePerNode γ Q) R) s⁻¹ := by
  rw [discountedExpectedCharge_apply, evalENNReal_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [coeff_mk, pow_succ]
  ring

/-- The numerator series: `Q(p|R)·Γ̄^{γ,𝔰}_Q(p) = Σ_k 𝔰^{−k}Q(p|R)·(generation charge through p)`,
for any row function and any `𝔰`. -/
theorem mul_prodChargeAtDiscounted_eq_evalENNReal (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (s : ℝ≥0∞) (R : V) (p : G.Production R) :
    Q R p * G.prodChargeAtDiscounted γ Q s R p =
      evalENNReal (PowerSeries.mk fun k => Q R p * G.generationChargeThrough γ Q k R p) s⁻¹ := by
  rw [prodChargeAtDiscounted_eq_tsum_generationChargeThrough, evalENNReal_apply,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [coeff_mk]
  ring

/-- **The read-off at a share scale is a pointed root law**: for a law `Q` at `𝔰 ∈ (0, ∞)` the
read-off at `(R, p)` is `Σ_k 𝔰^{−k}Q(p|R)·(generation charge through p)` over
`Σ_k 𝔰^{−k}(M_Q^k d^γ_Q)(R)`, the expected charges at each depth, through `p` and in all, weighted
by `𝔰^{−k}`. -/
theorem shareScaleReadOff_eq_evalENNReal_div (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) (R : V) (p : G.Production R) :
    G.shareScaleReadOff γ s Q R p =
      evalENNReal
          (PowerSeries.mk fun k => Q.rows R p * G.generationChargeThrough γ Q.rows k R p) s⁻¹ /
        evalENNReal
          (PowerSeries.mk fun k => (G.meanMatrix Q.rows ^ k • G.chargePerNode γ Q.rows) R) s⁻¹ := by
  rw [← mul_prodChargeAtDiscounted_eq_evalENNReal]
  set A := evalENNReal
    (PowerSeries.mk fun k => (G.meanMatrix Q.rows ^ k • G.chargePerNode γ Q.rows) R) s⁻¹
  have hΓ : G.discountedExpectedCharge γ Q.rows s R = s⁻¹ * A :=
    discountedExpectedCharge_eq_inv_mul_evalENNReal γ Q.rows s R
  simp only [shareScaleReadOff, lawFamily_apply, ← ProperLaw.rows_apply,
    prodChargeAtDiscounted, hΓ]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hs)) (Or.inl (ENNReal.inv_ne_top.2 hs0)),
    inv_inv, mul_assoc, mul_assoc, mul_comm s, mul_assoc, ENNReal.mul_inv_cancel hs0 hs, mul_one]
  ring

/-- The left neighbourhoods of `ρ⁻¹` are reached from the right neighbourhoods of `ρ` by
inversion. -/
theorem tendsto_inv_nhdsGT_nhdsLT (ρ : ℝ≥0∞) :
    Tendsto (fun s : ℝ≥0∞ => s⁻¹) (𝓝[>] ρ) (𝓝[<] ρ⁻¹) :=
  tendsto_nhdsWithin_iff.2 ⟨(tendsto_inv_iff.2 tendsto_id).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ hs => ENNReal.inv_lt_inv.2 hs⟩

/-- The coefficients of the generation series are finite, and its value is finite below the inverse
global rate and infinite at it when the global rate is not attained: finitely many productions at
every rule, charges with a floor and a bound, a law, at a rule of positive and finite global rate.
-/
theorem evalENNReal_generationSeries_facts (hrow : G.HasFiniteProductions) {γ : ∀ R, G.Production R
    → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ) (Q : G.ProperLaw) {R : V}
    (hρ0 : G.globalRate Q.rows R ≠ 0) (hρ : G.globalRate Q.rows R ≠ ⊤) :
    (∀ z < (G.globalRate Q.rows R)⁻¹,
      evalENNReal
        (PowerSeries.mk fun k => (G.meanMatrix Q.rows ^ k • G.chargePerNode γ Q.rows) R) z ≠ ⊤) ∧
    (∀ k, (G.meanMatrix Q.rows ^ k • G.chargePerNode γ Q.rows) R ≠ ⊤) ∧
    (¬ G.IsGlobalRateAttained Q.rows R →
      evalENNReal (PowerSeries.mk fun k => (G.meanMatrix Q.rows ^ k • G.chargePerNode γ Q.rows) R)
        (G.globalRate Q.rows R)⁻¹ = ⊤) := by
  set ρ := G.globalRate Q.rows R
  set A := PowerSeries.mk fun k => (G.meanMatrix Q.rows ^ k • G.chargePerNode γ Q.rows) R
  have hz₀ : (0 : ℝ≥0∞) < ρ⁻¹ := ENNReal.inv_pos.2 hρ
  have hpos : ∀ z, 0 < z → z < ρ⁻¹ → evalENNReal A z ≠ ⊤ := by
    intro z hz0 hz
    have hs0 : z⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ne_top_of_lt hz)
    have hs : z⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hz0.ne'
    have hlt : ρ < z⁻¹ := by rwa [ENNReal.lt_inv_iff_lt_inv]
    have hfin := (discountedExpectedCharge_ne_top_iff hrow Q hfl hb hs0 hs R).2 (Or.inl hlt)
    rw [discountedExpectedCharge_eq_inv_mul_evalENNReal, inv_inv] at hfin
    intro htop
    rw [htop, ENNReal.mul_top hz0.ne'] at hfin
    exact hfin rfl
  have hbelow : ∀ z < ρ⁻¹, evalENNReal A z ≠ ⊤ := by
    intro z hz
    obtain ⟨w, hw0, hwz⟩ := exists_between hz₀
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ne_top_of_le_ne_top (hpos w hw0 hwz) (evalENNReal_mono_right A zero_le)
    · exact hpos z (pos_iff_ne_zero.2 hz0) hz
  refine ⟨hbelow, fun k => ?_, fun hna => ?_⟩
  · obtain ⟨w, hw0, hwz⟩ := exists_between hz₀
    have h := coeff_ne_top_of_evalENNReal_ne_top hw0.ne' (hbelow w hwz) k
    rwa [coeff_mk] at h
  · have h := (discountedExpectedCharge_ne_top_iff hrow Q hfl hb hρ0 hρ R).not.2
      (by rintro (h | ⟨-, h⟩); exacts [lt_irrefl _ h, hna h])
    rw [not_not, discountedExpectedCharge_eq_inv_mul_evalENNReal] at h
    by_contra hA
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hρ0) hA h

/-- **The wall, pointwise, is the Abel limit of the charge-biased root law.** Where every rule has
finitely many productions, at charges with a floor and a bound, at a rule whose global rate is
positive and not attained (at an infinite global rate the statement is vacuous): if the depth-`k`
charge-biased root law at `(R, p)` tends to `L` as `k → ∞`, the read-off at share scale `𝔰` at `(R,
p)` tends to `L` as `𝔰 ↓ ρ_glob(R)`. -/
theorem tendsto_shareScaleReadOff_of_tendsto_chargeBiasedRootLaw (hrow : G.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ)
    (Q : G.ProperLaw) {R : V} (hρ0 : G.globalRate Q.rows R ≠ 0)
    (hna : ¬ G.IsGlobalRateAttained Q.rows R) {p : G.Production R} {L : ℝ≥0∞}
    (hlim : Tendsto (fun k => Q.chargeBiasedRootLaw γ k R p) atTop (𝓝 L)) :
    Tendsto (fun s => G.shareScaleReadOff γ s Q R p) (𝓝[>] (G.globalRate Q.rows R)) (𝓝 L) := by
  set ρ := G.globalRate Q.rows R
  rcases eq_or_ne ρ ⊤ with hρ | hρ
  · rw [hρ, Set.Ioi_top, nhdsWithin_empty]
    exact tendsto_bot
  obtain ⟨hbelow, hcoef, htop⟩ := evalENNReal_generationSeries_facts hrow hfl hb Q hρ0 hρ
  have hbcoef : ∀ k, coeff k
      (PowerSeries.mk fun k => Q.rows R p * G.generationChargeThrough γ Q.rows k R p) ≠ ⊤ := by
    intro k
    rw [coeff_mk]
    refine ne_top_of_le_ne_top (hcoef k) ?_
    rw [← tsum_rows_mul_generationChargeThrough]
    exact ENNReal.le_tsum (f := fun q => Q.rows R q * G.generationChargeThrough γ Q.rows k R q) p
  have hratio := tendsto_evalENNReal_div_evalENNReal_of_tendsto_coeff_div
    (ENNReal.inv_ne_top.2 hρ0) (fun k => by rw [coeff_mk]; exact hcoef k) hbcoef hbelow (htop hna)
    (by simpa only [coeff_mk, ProperLaw.chargeBiasedRootLaw_apply] using hlim)
  refine (hratio.comp (tendsto_inv_nhdsGT_nhdsLT ρ)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_top_iff_ne_top.2 hρ)] with s hs
  exact (shareScaleReadOff_eq_evalENNReal_div γ Q (pos_of_gt hs.1).ne' hs.2.ne R p).symm

/-- **The wall as the Abel limit of a converging root law, at every global rate.** Where every rule
has finitely many productions, at charges with a floor and a bound, at a rule whose global rate is
not attained: if the depth-`k` charge-biased root law at `R` converges, production by production, to
a probability row `L`, the read-off at share scale `𝔰` at `R` tends to `L` as `𝔰 ↓ ρ_glob(R)` — at a
positive rate and at rate zero alike (at rate zero the row hypothesis rules out derivations from `R`
of bounded depth). -/
theorem tendsto_shareScaleReadOff_of_tendsto_chargeBiasedRootLaw_of_tsum_eq_one
    (hrow : G.HasFiniteProductions) {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ)
    (hb : G.IsBoundedCharge γ) (Q : G.ProperLaw) {R : V}
    (hna : ¬ G.IsGlobalRateAttained Q.rows R) {L : G.Production R → ℝ≥0∞}
    (hlim : ∀ p, Tendsto (fun k => Q.chargeBiasedRootLaw γ k R p) atTop (𝓝 (L p)))
    (hL : ∑' p, L p = 1) (p : G.Production R) :
    Tendsto (fun s => G.shareScaleReadOff γ s Q R p) (𝓝[>] (G.globalRate Q.rows R))
      (𝓝 (L p)) := by
  rcases ne_or_eq (G.globalRate Q.rows R) 0 with hρ0 | hρ0
  · exact tendsto_shareScaleReadOff_of_tendsto_chargeBiasedRootLaw hrow hfl hb Q hρ0 hna (hlim p)
  set A := PowerSeries.mk fun k => (G.meanMatrix Q.rows ^ k • G.chargePerNode γ Q.rows) R
  have hb_le : ∀ q k, Q.rows R q * G.generationChargeThrough γ Q.rows k R q ≤ coeff k A := by
    intro q k
    rw [coeff_mk, ← tsum_rows_mul_generationChargeThrough]
    exact ENNReal.le_tsum (f := fun q => Q.rows R q * G.generationChargeThrough γ Q.rows k R q) q
  have hpos : ∀ z, 0 < z → z < ⊤ → evalENNReal A z ≠ ⊤ := by
    intro z hz0 hz
    have hs0 : z⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hz.ne
    have hs : z⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hz0.ne'
    have hfin := (discountedExpectedCharge_ne_top_iff hrow Q hfl hb hs0 hs R).2
      (Or.inl (by rw [hρ0]; exact pos_iff_ne_zero.2 hs0))
    rw [discountedExpectedCharge_eq_inv_mul_evalENNReal, inv_inv] at hfin
    intro htop
    rw [htop, ENNReal.mul_top hz0.ne'] at hfin
    exact hfin rfl
  have hfin : ∀ z < ⊤, evalENNReal A z ≠ ⊤ := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ne_top_of_le_ne_top (hpos 1 one_pos ENNReal.one_lt_top)
        (evalENNReal_mono_right A zero_le)
    · exact hpos z (pos_iff_ne_zero.2 hz0) hz
  have hacoef : ∀ k, coeff k A ≠ ⊤ :=
    coeff_ne_top_of_evalENNReal_ne_top one_ne_zero (hfin 1 ENNReal.one_lt_top)
  -- infinitely many generations carry charge, or the root law would vanish
  have hfreq : ∃ᶠ k in atTop, coeff k A ≠ 0 := by
    by_contra hnf
    rw [not_frequently] at hnf
    have hzero : ∀ q, L q = 0 := by
      intro q
      refine tendsto_nhds_unique (hlim q) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hnf] with k hk
      have h0 : coeff k A = 0 := not_not.1 hk
      have hbq := hb_le q k
      rw [h0, nonpos_iff_eq_zero] at hbq
      rw [ProperLaw.chargeBiasedRootLaw_apply, hbq, ENNReal.zero_div]
    simp [hzero] at hL
  have hratio := tendsto_evalENNReal_div_evalENNReal_nhdsLT_top hacoef
    (fun k => by rw [coeff_mk]; exact ne_top_of_le_ne_top (hacoef k) (hb_le p k)) hfin hfreq
    (by simpa only [A, coeff_mk, ProperLaw.chargeBiasedRootLaw_apply] using hlim p)
  have hinv := tendsto_inv_nhdsGT_nhdsLT (G.globalRate Q.rows R)
  rw [hρ0, ENNReal.inv_zero] at hinv
  rw [hρ0]
  refine (hratio.comp hinv).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ENNReal.zero_lt_top] with s hs
  exact (shareScaleReadOff_eq_evalENNReal_div γ Q hs.1.ne' hs.2.ne R p).symm

/-- **At an attained global rate the threshold is not a wall**: where every rule has finitely many
productions, at charges with a floor and a bound, at a rule whose global rate is positive and
attained, the read-off at `(R, p)` tends to the read-off at share scale `ρ_glob(R)` as `𝔰 ↓
ρ_glob(R)`. -/
theorem tendsto_shareScaleReadOff_of_isGlobalRateAttained (hrow : G.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ)
    (Q : G.ProperLaw) {R : V} (hρ0 : G.globalRate Q.rows R ≠ 0)
    (ha : G.IsGlobalRateAttained Q.rows R) (p : G.Production R) :
    Tendsto (fun s => G.shareScaleReadOff γ s Q R p) (𝓝[>] (G.globalRate Q.rows R))
      (𝓝 (G.shareScaleReadOff γ (G.globalRate Q.rows R) Q R p)) := by
  set ρ := G.globalRate Q.rows R
  rcases eq_or_ne ρ ⊤ with hρ | hρ
  · rw [hρ, Set.Ioi_top, nhdsWithin_empty]
    exact tendsto_bot
  set A := PowerSeries.mk fun k => (G.meanMatrix Q.rows ^ k • G.chargePerNode γ Q.rows) R
  set B := PowerSeries.mk fun k => Q.rows R p * G.generationChargeThrough γ Q.rows k R p
  have hAfin : evalENNReal A ρ⁻¹ ≠ ⊤ := by
    have h := (discountedExpectedCharge_ne_top_iff hrow Q hfl hb hρ0 hρ R).2 (Or.inr ⟨rfl, ha⟩)
    rw [discountedExpectedCharge_eq_inv_mul_evalENNReal] at h
    intro hA
    rw [hA, ENNReal.mul_top (ENNReal.inv_ne_zero.2 hρ)] at h
    exact h rfl
  have hApos : evalENNReal A ρ⁻¹ ≠ 0 := by
    obtain ⟨c, hc0, hc⟩ := hfl
    have h0 : coeff 0 A ≠ 0 := by
      rw [coeff_mk, pow_zero, one_smul]
      have h := chargePerNode_ge_of_floor Q hc R
      rw [chargePerNode_unitCharge, Pi.one_apply, mul_one] at h
      exact (lt_of_lt_of_le (by exact_mod_cast hc0) h).ne'
    exact (lt_of_lt_of_le (pos_iff_ne_zero.2 h0) (coeff_zero_le_evalENNReal A _)).ne'
  have hlim := ENNReal.Tendsto.div (tendsto_evalENNReal_nhdsLT B ρ⁻¹) (Or.inr hApos)
    (tendsto_evalENNReal_nhdsLT A ρ⁻¹) (Or.inl hAfin)
  rw [← shareScaleReadOff_eq_evalENNReal_div γ Q hρ0 hρ R p] at hlim
  refine (hlim.comp (tendsto_inv_nhdsGT_nhdsLT ρ)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_top_iff_ne_top.2 hρ)] with s hs
  exact (shareScaleReadOff_eq_evalENNReal_div γ Q (pos_of_gt hs.1).ne' hs.2.ne R p).symm

end CountableSkeleton

end PricedGrammars
