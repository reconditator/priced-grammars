/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Subinvariant
public import PricedGrammars.Countable.BlockChargeSeries
public import PricedGrammars.Countable.FiniteRuleShareScale
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization
import PricedGrammars.Classical.NonnegKernel.RPositivity
import PricedGrammars.Classical.NonnegKernel.SimplePole
import PricedGrammars.Classical.NonnegKernel.TabooGap
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.WallAbelLimit

/-!
# The wall constant: the simple pole of the discounted expected charge at the local rate

Let `Q` be a row function, `γ` a charge, `o` a rule and `ρ = ρ_loc(o)` the local rate at `o`. The
discounted expected charge at share scale `𝔰` from a rule `R` is `𝔰⁻¹ B_R(1/𝔰)`, with
`B_R(z) = Σ_n (M_Q^n d^γ_Q)(R) zⁿ`; split at the first entrance to `o` and at the last visit to `o`,
`B_o` is read at its pole `1/ρ` when `o` is R-recurrent and the block series counted at the charge
per node, `dg_o`, is finite at `1/ρ`. Read at the share scale, `(𝔰 - ρ)Γ̄^{γ,𝔰}_Q(o)` tends to
`ρ dg_o(1/ρ)/frm_o′(1/ρ)` — block charge series over mean age — as `𝔰 ↓ ρ`: with `dg_o(1/ρ) > 0` it
is positive exactly at an R-positive `o`, and it is zero at an R-null `o`.

On a light-block law at `o` (finitely many productions at every rule, an irreducible mean matrix,
the taboo gap at `o`) at charges with a floor and a bound, the limit exists at every rule: it is the
*wall constant* `h(R)`, the first-passage series from `R` to `o` at `1/ρ` times the constant at `o`;
it is finite and positive, `M_Q h = ρ h`, and the read-off at share scale `𝔰` converges at every
rule to `Q(p|R) Σ_S c_p(S)h(S)/(ρ h(R))`.

## Main definitions

* `CountableSkeleton.wallConstant γ Q o R` — `ρ · F_Ro(1/ρ) · dg_o(1/ρ)/frm_o′(1/ρ)`, with
  `F_oo` read as `1` (`NonnegKernel.firstPassageVector`).

## Main results

* `CountableSkeleton.tendsto_sub_mul_discountedExpectedCharge_self` — any row function, any
  charge, `o` R-recurrent for the mean matrix with `dg_o(1/ρ) < ∞`:
  `(𝔰 - ρ)Γ̄^{γ,𝔰}_Q(o) → ρ dg_o(1/ρ)/frm_o′(1/ρ)` as `𝔰 ↓ ρ`.
* `CountableSkeleton.mul_blockChargeSeries_div_meanAge_ne_zero_iff` — with `dg_o(1/ρ) > 0` at an
  R-recurrent `o`, that constant is nonzero iff `o` is R-positive;
  `CountableSkeleton.tendsto_sub_mul_discountedExpectedCharge_self_of_isRNull` — at an R-null `o`
  with `dg_o(1/ρ) < ∞` the limit is `0`.
* `CountableSkeleton.tendsto_sub_mul_discountedExpectedCharge` — a light-block law at `o` on
  a skeleton with finitely many productions at every rule, with an irreducible mean matrix, charges
  with a floor and a bound: `(𝔰 - ρ)Γ̄^{γ,𝔰}_Q(R) → h(R)` at every rule, with `0 < h(R) < ∞`
  (`CountableSkeleton.wallConstant_ne_zero_and_ne_top`); through a production,
  `(𝔰 - ρ)Γ̄^{γ,𝔰}_Q(p) → Σ_S c_p(S)h(S)`
  (`CountableSkeleton.tendsto_sub_mul_prodChargeAtDiscounted`).
* `CountableSkeleton.IsLightBlock.wall_facts` — what light-block gives at `o` under these
  hypotheses: R-recurrence, `0 < ρ < ∞`, `0 < dg_o(1/ρ) < ∞`, `0 < frm_o′(1/ρ) < ∞`, finite taboo
  entries.
* `CountableSkeleton.meanMatrix_smul_wallConstant` — `M_Q h = ρ h`, under the same hypotheses.
* `CountableSkeleton.tendsto_shareScaleReadOff_wallConstant` — the read-off at share scale `𝔰`
  tends at every rule to `Q(p|R) Σ_S c_p(S)h(S)/(ρ h(R))` as `𝔰 ↓ ρ`, under the same hypotheses.

## Modeling decisions

* Every series is a kernel sum (powers of the mean matrix acting on the charge per node); nothing is
  read on infinite derivations. The mean age is `CountableSkeleton.meanAge`, the value at `1/ρ` of
  Mathlib's derivative of the first-return series; the block series counted at the charge per node
  is `CountableSkeleton.blockChargeSeries`.
* Light-block at `o` is the library's `CountableSkeleton.IsLightBlock` (the taboo gap of the mean
  matrix) together with finitely many productions at every rule and an irreducible mean matrix, as
  hypotheses of their own.
* Limits are along `𝓝[>] ρ` in `[0, ∞]`; the constant uses the division of `[0, ∞]` (an infinite
  mean age with a finite numerator gives `0`).

## Scope

* The constant at `o` needs only R-recurrence at `o` and a block charge series finite at `1/ρ`; the
  statements at the other rules and the limit of the read-off need the light-block hypotheses, and
  no uniformity over rules is claimed.
* Nothing is stated where `o` is R-transient.

## Tags

countable skeleton, wall, wall constant, mean age, block series, simple pole, R-positive
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter Set PowerSeries

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- The factor `(𝔰 - ρ)/𝔰` is `ρ (ρ⁻¹ - 𝔰⁻¹)` for `ρ ∈ (0, ∞)` and finite `𝔰 > ρ`. -/
theorem sub_mul_inv_eq_mul_inv_sub {ρ s : ℝ≥0∞} (hρ0 : ρ ≠ 0) (hρ : ρ ≠ ⊤) (hs : ρ < s)
    (hst : s ≠ ⊤) : (s - ρ) * s⁻¹ = ρ * (ρ⁻¹ - s⁻¹) := by
  have hs0 : s ≠ 0 := (pos_of_gt hs).ne'
  rw [ENNReal.sub_mul (fun _ _ => ENNReal.inv_ne_top.2 hs0),
    ENNReal.mul_sub (fun _ _ => hρ), ENNReal.mul_inv_cancel hs0 hst,
    ENNReal.mul_inv_cancel hρ0 hρ]

/-- Reading a simple pole of `B_R(z) = Σ_n (M_Q^n d^γ_Q)(R) zⁿ` at `1/ρ`, `0 < ρ < ∞`, on the share
scale: if `(ρ⁻¹ - z) B_R(z) → c` as `z ↑ ρ⁻¹`, then `(𝔰 - ρ)Γ̄^{γ,𝔰}_Q(R) → ρ c` as `𝔰 ↓ ρ`. -/
theorem tendsto_sub_mul_discountedExpectedCharge_of_tendsto (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) {ρ c : ℝ≥0∞} (hρ0 : ρ ≠ 0) (hρ : ρ ≠ ⊤)
    (h : Tendsto (fun z => (ρ⁻¹ - z) *
        evalENNReal (PowerSeries.mk fun n => (G.meanMatrix Q ^ n • G.chargePerNode γ Q) R) z)
      (𝓝[<] ρ⁻¹) (𝓝 c)) :
    Tendsto (fun s => (s - ρ) * G.discountedExpectedCharge γ Q s R) (𝓝[>] ρ) (𝓝 (ρ * c)) := by
  refine ((ENNReal.Tendsto.const_mul h (Or.inr hρ)).comp
    (tendsto_inv_nhdsGT_nhdsLT ρ)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_top_iff_ne_top.2 hρ)] with s hs
  rw [discountedExpectedCharge_eq_inv_mul_evalENNReal, ← mul_assoc,
    sub_mul_inv_eq_mul_inv_sub hρ0 hρ hs.1 hs.2.ne]
  simp only [Function.comp_apply, mul_assoc]

/-- **The wall constant at `o` reads the mean age.** For any row function and charge, at a rule `o`
that is R-recurrent for the mean matrix and whose block series counted at the charge per node is
finite at `1/ρ`, `ρ = ρ_loc(o)`: `(𝔰 - ρ)Γ̄^{γ,𝔰}_Q(o) → ρ dg_o(1/ρ)/frm_o′(1/ρ)` as `𝔰 ↓ ρ`, with
`dg_o` that block series and `frm_o′(1/ρ)` the mean age. -/
theorem tendsto_sub_mul_discountedExpectedCharge_self (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {o : V} (hrec : (G.meanMatrix Q).IsRRecurrent o)
    (hdg : evalENNReal (G.blockChargeSeries γ Q o) (G.localRate Q o)⁻¹ ≠ ⊤) :
    Tendsto (fun s => (s - G.localRate Q o) * G.discountedExpectedCharge γ Q s o)
      (𝓝[>] (G.localRate Q o))
      (𝓝 (G.localRate Q o * evalENNReal (G.blockChargeSeries γ Q o) (G.localRate Q o)⁻¹ /
        G.meanAge Q o (G.localRate Q o))) := by
  have hF := (NonnegKernel.isRRecurrent_iff _ o).1 hrec
  have hρ : G.localRate Q o ≠ ⊤ := NonnegKernel.convergenceNorm_ne_top_of_isRRecurrent hrec
  have hρ0 : G.localRate Q o ≠ 0 :=
    ENNReal.inv_ne_top.1 (NonnegKernel.ne_top_of_evalENNReal_firstReturnSeries_eq_one hF)
  have hpole := NonnegKernel.tendsto_sub_mul_evalENNReal_mk_pow_smul_apply_self
    (G.meanMatrix Q) o (G.chargePerNode γ Q) (ENNReal.inv_ne_top.2 hρ0) hF hdg
  rw [mul_div_assoc]
  exact tendsto_sub_mul_discountedExpectedCharge_of_tendsto γ Q o hρ0 hρ hpole

/-- **R-positivity is a nonzero wall constant at `o`**: at an R-recurrent `o` with `dg_o(1/ρ) > 0`,
where `ρ = ρ_loc(o)`, `dg_o` is the block series counted at the charge per node and `frm_o′(1/ρ)`
the mean age, the constant `ρ dg_o(1/ρ)/frm_o′(1/ρ)` is nonzero iff `o` is R-positive. -/
theorem mul_blockChargeSeries_div_meanAge_ne_zero_iff (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {o : V} (hrec : (G.meanMatrix Q).IsRRecurrent o)
    (hdg0 : evalENNReal (G.blockChargeSeries γ Q o) (G.localRate Q o)⁻¹ ≠ 0) :
    G.localRate Q o * evalENNReal (G.blockChargeSeries γ Q o) (G.localRate Q o)⁻¹ /
        G.meanAge Q o (G.localRate Q o) ≠ 0 ↔ (G.meanMatrix Q).IsRPositive o := by
  have hF := (NonnegKernel.isRRecurrent_iff _ o).1 hrec
  have hρ : G.localRate Q o ≠ ⊤ := NonnegKernel.convergenceNorm_ne_top_of_isRRecurrent hrec
  have hρ0 : G.localRate Q o ≠ 0 :=
    ENNReal.inv_ne_top.1 (NonnegKernel.ne_top_of_evalENNReal_firstReturnSeries_eq_one hF)
  rw [Ne, ENNReal.div_eq_zero_iff, not_or, NonnegKernel.IsRPositive,
    meanReturnTime_eq_inv_mul_meanAge]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨hrec, ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hρ0) h⟩
  · rintro ⟨-, h⟩
    refine ⟨mul_ne_zero hρ0 hdg0, fun htop => h ?_⟩
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.2 hρ)]

/-- **At an R-null `o` the wall constant is zero**: for any row function and charge, at an R-null
`o` with `dg_o(1/ρ) < ∞`, where `ρ = ρ_loc(o)` and `dg_o` is the block series counted at the charge
per node, `(𝔰 - ρ)Γ̄^{γ,𝔰}_Q(o) → 0` as `𝔰 ↓ ρ`. -/
theorem tendsto_sub_mul_discountedExpectedCharge_self_of_isRNull (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {o : V} (hnull : (G.meanMatrix Q).IsRNull o)
    (hdg : evalENNReal (G.blockChargeSeries γ Q o) (G.localRate Q o)⁻¹ ≠ ⊤) :
    Tendsto (fun s => (s - G.localRate Q o) * G.discountedExpectedCharge γ Q s o)
      (𝓝[>] (G.localRate Q o)) (𝓝 0) := by
  have h := tendsto_sub_mul_discountedExpectedCharge_self γ Q hnull.1 hdg
  have hρ : G.localRate Q o ≠ ⊤ := NonnegKernel.convergenceNorm_ne_top_of_isRRecurrent hnull.1
  have hage : G.meanAge Q o (G.localRate Q o) = ⊤ := by
    have h2 := hnull.2
    rw [meanReturnTime_eq_inv_mul_meanAge, ENNReal.mul_eq_top] at h2
    rcases h2 with ⟨-, h2⟩ | ⟨h2, -⟩
    · exact h2
    · exact absurd h2 (ENNReal.inv_ne_top.2 (ENNReal.inv_ne_top.1
        (NonnegKernel.ne_top_of_evalENNReal_firstReturnSeries_eq_one
          ((NonnegKernel.isRRecurrent_iff _ o).1 hnull.1))))
  rwa [hage, ENNReal.div_top] at h

variable (G) in
/-- **The wall constant** `h(R)` at a rule `o`: `ρ · F_Ro(1/ρ) · dg_o(1/ρ)/frm_o′(1/ρ)`, with
`ρ = ρ_loc(o)`, `F_Ro` the first-passage series from `R` to `o` (read as `1` at `R = o`), `dg_o` the
block series counted at the charge per node and `frm_o′(1/ρ)` the mean age. The quotient is taken in
`[0, ∞]`: it is `0` where the block charge series at `1/ρ` and the mean age are both zero or both
infinite, and at an infinite mean age with a finite block charge series (the R-null case). -/
def wallConstant (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) (o R : V) :
    ℝ≥0∞ :=
  G.localRate Q o * ((G.meanMatrix Q).firstPassageVector o (G.localRate Q o)⁻¹ R *
    (evalENNReal (G.blockChargeSeries γ Q o) (G.localRate Q o)⁻¹ / G.meanAge Q o (G.localRate Q o)))

/-- The analytic facts a light-block law gives at `o`, where every rule has finitely many
productions, at charges with a floor and a bound: `o` is R-recurrent and, with `ρ = ρ_loc(o)`,
`dg_o` the block charge series and `frm_o′(1/ρ)` the mean age, `0 < ρ < ∞`, `0 < dg_o(1/ρ) < ∞`,
`0 < frm_o′(1/ρ) < ∞`, and the taboo entries from `o` are finite. -/
theorem IsLightBlock.wall_facts (hrow : G.HasFiniteProductions) {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ) (Q : G.ProperLaw) {o : V}
    (hlb : G.IsLightBlock Q.rows o) :
    (G.meanMatrix Q.rows).IsRRecurrent o ∧ G.localRate Q.rows o ≠ 0 ∧
      G.localRate Q.rows o ≠ ⊤ ∧
      evalENNReal (G.blockChargeSeries γ Q.rows o) (G.localRate Q.rows o)⁻¹ ≠ 0 ∧
      evalENNReal (G.blockChargeSeries γ Q.rows o) (G.localRate Q.rows o)⁻¹ ≠ ⊤ ∧
      G.meanAge Q.rows o (G.localRate Q.rows o) ≠ 0 ∧
      G.meanAge Q.rows o (G.localRate Q.rows o) ≠ ⊤ ∧
      ∀ m i, (NonnegKernel.taboo (G.meanMatrix Q.rows) {o} ^ m) o i ≠ ⊤ := by
  set K := G.meanMatrix Q.rows
  have hfin : ∀ m, coeff m (K.tabooRowSumSeries o) ≠ ⊤ := fun m =>
    ne_top_of_le_ne_top (pow_smul_one_ne_top_of_hasFiniteProductions hrow Q m o)
      (NonnegKernel.coeff_tabooRowSumSeries_le K o m)
  have hrec := hlb.isRRecurrent hfin
  have hF := (NonnegKernel.isRRecurrent_iff _ o).1 hrec
  have hρ : G.localRate Q.rows o ≠ ⊤ := NonnegKernel.convergenceNorm_ne_top_of_isRRecurrent hrec
  have hρ0 : G.localRate Q.rows o ≠ 0 :=
    ENNReal.inv_ne_top.1 (NonnegKernel.ne_top_of_evalENNReal_firstReturnSeries_eq_one hF)
  obtain ⟨C, hC⟩ := hb
  obtain ⟨c, hc0, hc⟩ := hfl
  have hdle : ∀ S, G.chargePerNode γ Q.rows S ≤ C := fun S => by
    have h := chargePerNode_le_of_ceiling Q hC S
    rwa [chargePerNode_unitCharge, Pi.one_apply, mul_one] at h
  have hdge : (c : ℝ≥0∞) ≤ G.chargePerNode γ Q.rows o := by
    have h := chargePerNode_ge_of_floor Q hc o
    rwa [chargePerNode_unitCharge, Pi.one_apply, mul_one] at h
  refine ⟨hrec, hρ0, hρ, ?_, ?_, ?_, ?_, fun m i => ?_⟩
  · refine (lt_of_lt_of_le (lt_of_lt_of_le (by exact_mod_cast hc0) hdge) ?_).ne'
    have h := coeff_zero_le_evalENNReal (G.blockChargeSeries γ Q.rows o) (G.localRate Q.rows o)⁻¹
    rwa [coeff_blockChargeSeries, pow_zero, one_smul] at h
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (hlb.evalENNReal_tabooRowSumSeries_ne_top hfin))
      (NonnegKernel.evalENNReal_weightedTabooSeries_le_mul K o hdle _)
  · exact (lt_of_lt_of_le (ENNReal.inv_pos.2 (ENNReal.inv_ne_top.2 hρ0))
      (NonnegKernel.inv_le_evalENNReal_derivative_firstReturnSeries hF)).ne'
  · exact hlb.evalENNReal_derivative_firstReturnSeries_ne_top hfin
  · refine ne_top_of_le_ne_top (hfin m) ?_
    rw [NonnegKernel.coeff_tabooRowSumSeries, NonnegKernel.smul_apply]
    simpa using ENNReal.le_tsum (f := fun j => (NonnegKernel.taboo K {o} ^ m) o j) i

/-- **The wall at every rule of a light-block law**: where every rule has finitely many productions,
with an irreducible mean matrix, at charges with a floor and a bound, at a light-block law at `o`:
`(𝔰 - ρ)Γ̄^{γ,𝔰}_Q(R) → h(R)` as `𝔰 ↓ ρ = ρ_loc(o)`, at every rule `R`, with `h` the wall constant
at `o`. -/
theorem tendsto_sub_mul_discountedExpectedCharge (hrow : G.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ)
    (Q : G.ProperLaw) (hK : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hlb : G.IsLightBlock Q.rows o) (R : V) :
    Tendsto (fun s => (s - G.localRate Q.rows o) * G.discountedExpectedCharge γ Q.rows s R)
      (𝓝[>] (G.localRate Q.rows o)) (𝓝 (G.wallConstant γ Q.rows o R)) := by
  obtain ⟨hrec, hρ0, hρ, -, hdg, -, -, -⟩ := IsLightBlock.wall_facts hrow hfl hb Q hlb
  have hF := (NonnegKernel.isRRecurrent_iff _ o).1 hrec
  have hz : (G.localRate Q.rows o)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hρ0
  have hpole := NonnegKernel.tendsto_sub_mul_evalENNReal_mk_pow_smul_apply (G.meanMatrix Q.rows) o
    (G.chargePerNode γ Q.rows) hz hF hdg R
    (hK.evalENNReal_taboo_series_ne_top _ (ENNReal.inv_ne_zero.2 hρ) hdg R)
    (hK.evalENNReal_firstPassageSeries_ne_top o R)
  exact tendsto_sub_mul_discountedExpectedCharge_of_tendsto γ Q.rows R hρ0 hρ hpole

/-- The wall constant of a light-block law is finite and positive at every rule (finitely many
productions at every rule, an irreducible mean matrix, charges with a floor and a bound). -/
theorem wallConstant_ne_zero_and_ne_top (hrow : G.HasFiniteProductions) {γ : ∀ R, G.Production R
    → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ) (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) {o : V} (hlb : G.IsLightBlock Q.rows o) (R : V) :
    G.wallConstant γ Q.rows o R ≠ 0 ∧ G.wallConstant γ Q.rows o R ≠ ⊤ := by
  obtain ⟨-, hρ0, hρ, hdg0, hdg, hage0, hage, -⟩ := IsLightBlock.wall_facts hrow hfl hb Q hlb
  refine ⟨mul_ne_zero hρ0 (mul_ne_zero (hK.firstPassageVector_ne_zero hρ R)
    (ENNReal.div_pos hdg0 hage).ne'), ENNReal.mul_ne_top hρ (ENNReal.mul_ne_top
      (hK.firstPassageVector_ne_top o R) (ENNReal.div_ne_top hdg hage0))⟩

theorem tendsto_sub_nhdsGT_zero {ρ : ℝ≥0∞} (hρ : ρ ≠ ⊤) :
    Tendsto (fun s => s - ρ) (𝓝[>] ρ) (𝓝 0) := by
  have h := ENNReal.Tendsto.sub (tendsto_id (x := 𝓝 ρ)) tendsto_const_nhds (Or.inr hρ)
  rw [tsub_self] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Through a production the wall reads the wall constant of its references: on a light-block law
(finitely many productions at every rule, an irreducible mean matrix, charges with a floor and a
bound), `(𝔰 - ρ)·Γ̄^{γ,𝔰}_Q(p) → Σ_S c_p(S) h(S)` as `𝔰 ↓ ρ`, with `ρ = ρ_loc(o)` the local rate at
the rule `o` of the light block and `h` the wall constant there. -/
theorem tendsto_sub_mul_prodChargeAtDiscounted (hrow : G.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ)
    (Q : G.ProperLaw) (hK : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hlb : G.IsLightBlock Q.rows o) {R : V} (p : G.Production R) :
    Tendsto (fun s => (s - G.localRate Q.rows o) * G.prodChargeAtDiscounted γ Q.rows s R p)
      (𝓝[>] (G.localRate Q.rows o))
      (𝓝 (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.wallConstant γ Q.rows o S)) := by
  obtain ⟨-, -, hρ, -⟩ := IsLightBlock.wall_facts hrow hfl hb Q hlb
  have h1 := ENNReal.Tendsto.mul_const (tendsto_sub_nhdsGT_zero hρ)
    (Or.inr (ENNReal.coe_ne_top (r := γ R p)))
  rw [zero_mul] at h1
  have h2 := tendsto_finsetSum (G.mult R p).support fun S _ =>
    ENNReal.Tendsto.const_mul (tendsto_sub_mul_discountedExpectedCharge hrow hfl hb Q hK hlb S)
      (Or.inr (ENNReal.natCast_ne_top (G.mult R p S)))
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr' (Eventually.of_forall fun s => ?_)
  simp only [prodChargeAtDiscounted, prodCharge, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

/-- **The wall constant is an eigenvector at the local rate**: `M_Q h = ρ h`, on a light-block law
at `o` (finitely many productions at every rule, an irreducible mean matrix, charges with a floor
and a bound), with `h` the wall constant at `o` and `ρ = ρ_loc(o)`. -/
theorem meanMatrix_smul_wallConstant (hrow : G.HasFiniteProductions) {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ) (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) {o : V} (hlb : G.IsLightBlock Q.rows o) :
    G.meanMatrix Q.rows • G.wallConstant γ Q.rows o =
      G.localRate Q.rows o • G.wallConstant γ Q.rows o := by
  obtain ⟨-, hρ0, hρ, -⟩ := IsLightBlock.wall_facts hrow hfl hb Q hlb
  set ρ := G.localRate Q.rows o
  funext R
  have : Fintype (G.Production R) := @Fintype.ofFinite _ (hrow R)
  have : (𝓝[>] ρ).NeBot := nhdsGT_neBot_of_exists_gt ⟨⊤, lt_top_iff_ne_top.2 hρ⟩
  -- the left side, as the limit of `(𝔰 - ρ)·𝔰·Γ̄(R)`
  have hL : Tendsto (fun s => s * ((s - ρ) * G.discountedExpectedCharge γ Q.rows s R)) (𝓝[>] ρ)
      (𝓝 (ρ * G.wallConstant γ Q.rows o R)) :=
    ENNReal.Tendsto.mul (tendsto_id.mono_left nhdsWithin_le_nhds) (Or.inr
      (wallConstant_ne_zero_and_ne_top hrow hfl hb Q hK hlb R).2)
      (tendsto_sub_mul_discountedExpectedCharge hrow hfl hb Q hK hlb R) (Or.inr hρ)
  -- the right side, production by production
  have hRt : Tendsto (fun s => ∑ p, Q.rows R p *
      ((s - ρ) * G.prodChargeAtDiscounted γ Q.rows s R p)) (𝓝[>] ρ)
      (𝓝 (∑ p, Q.rows R p *
        ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.wallConstant γ Q.rows o S)) :=
    tendsto_finsetSum _ fun p _ => ENNReal.Tendsto.const_mul
      (tendsto_sub_mul_prodChargeAtDiscounted hrow hfl hb Q hK hlb p)
      (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (by
        rw [ProperLaw.rows_apply]; exact PMF.coe_le_one _ _)))
  have heq : ∀ s, ρ < s → s ≠ ⊤ → s * ((s - ρ) * G.discountedExpectedCharge γ Q.rows s R) =
      ∑ p, Q.rows R p * ((s - ρ) * G.prodChargeAtDiscounted γ Q.rows s R p) := by
    intro s hs hst
    have hsol := (isLeast_discountedExpectedCharge γ Q.rows (pos_of_gt hs).ne' hst).1
    have hR := congrFun hsol R
    rw [chargePerNode_add_meanMatrix_smul_apply, Pi.smul_apply, smul_eq_mul,
      tsum_fintype] at hR
    calc s * ((s - ρ) * G.discountedExpectedCharge γ Q.rows s R)
        = (s - ρ) * (s * G.discountedExpectedCharge γ Q.rows s R) := by ring
      _ = (s - ρ) * ∑ p, Q.rows R p * G.prodCharge γ (G.discountedExpectedCharge γ Q.rows s) p := by
        rw [hR]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [prodChargeAtDiscounted]
        ring
  have hRt' := hRt.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (lt_top_iff_ne_top.2 hρ)] with s hs
    exact (heq s hs.1 hs.2.ne).symm)
  rw [Pi.smul_apply, smul_eq_mul, tendsto_nhds_unique hL hRt', meanMatrix_smul_apply, tsum_fintype]

/-- **The read-off converges at every rule** to `Q(p|R) Σ_S c_p(S)h(S)/(ρ h(R))`, on a light-block
law at `o` (finitely many productions at every rule, an irreducible mean matrix, charges with a
floor and a bound), as `𝔰 ↓ ρ = ρ_loc(o)`, with `h` the wall constant at `o`. -/
theorem tendsto_shareScaleReadOff_wallConstant (hrow : G.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ)
    (Q : G.ProperLaw) (hK : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hlb : G.IsLightBlock Q.rows o) (R : V) (p : G.Production R) :
    Tendsto (fun s => G.shareScaleReadOff γ s Q R p) (𝓝[>] (G.localRate Q.rows o))
      (𝓝 (Q.rows R p *
        (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.wallConstant γ Q.rows o S) /
        (G.localRate Q.rows o * G.wallConstant γ Q.rows o R))) := by
  obtain ⟨-, hρ0, hρ, -⟩ := IsLightBlock.wall_facts hrow hfl hb Q hlb
  set ρ := G.localRate Q.rows o
  obtain ⟨hh0, hhtop⟩ := wallConstant_ne_zero_and_ne_top hrow hfl hb Q hK hlb R
  have hQ : Q.rows R p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [ProperLaw.rows_apply]; exact PMF.coe_le_one _ _)
  have hnum := ENNReal.Tendsto.const_mul
    (tendsto_sub_mul_prodChargeAtDiscounted hrow hfl hb Q hK hlb p) (Or.inr hQ)
  have hden : Tendsto (fun s => s * ((s - ρ) * G.discountedExpectedCharge γ Q.rows s R))
      (𝓝[>] ρ) (𝓝 (ρ * G.wallConstant γ Q.rows o R)) :=
    ENNReal.Tendsto.mul (tendsto_id.mono_left nhdsWithin_le_nhds) (Or.inr hhtop)
      (tendsto_sub_mul_discountedExpectedCharge hrow hfl hb Q hK hlb R) (Or.inr hρ)
  have hlim := ENNReal.Tendsto.div hnum (Or.inr (mul_ne_zero hρ0 hh0)) hden
    (Or.inr (ENNReal.mul_ne_top hQ (ENNReal.sum_ne_top.2 fun S _ => ENNReal.mul_ne_top
      (ENNReal.natCast_ne_top _) (wallConstant_ne_zero_and_ne_top hrow hfl hb Q hK hlb S).2)))
  refine hlim.congr' ?_
  -- eventually the denominator is finite and positive
  have hev : ∀ᶠ s in 𝓝[>] ρ, (s - ρ) * G.discountedExpectedCharge γ Q.rows s R ≠ ⊤ :=
    (tendsto_sub_mul_discountedExpectedCharge hrow hfl hb Q hK hlb R).eventually
      (eventually_ne_nhds hhtop)
  filter_upwards [hev, Ioo_mem_nhdsGT (lt_top_iff_ne_top.2 hρ)] with s hfin hs
  have hs0 : s ≠ 0 := (pos_of_gt hs.1).ne'
  have ht0 : s - ρ ≠ 0 := (tsub_pos_of_lt hs.1).ne'
  have htt : s - ρ ≠ ⊤ := ENNReal.sub_ne_top hs.2.ne
  have hΓ : G.discountedExpectedCharge γ Q.rows s R ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top ht0] at hfin
    exact hfin rfl
  simp only [shareScaleReadOff, lawFamily_apply, ← ProperLaw.rows_apply,
    prodChargeAtDiscounted]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hs0) (Or.inl hs.2.ne), ENNReal.mul_inv (Or.inl ht0) (Or.inl htt)]
  calc Q.rows R p * ((s - ρ) * G.prodCharge γ (G.discountedExpectedCharge γ Q.rows s) p) *
        (s⁻¹ * ((s - ρ)⁻¹ * (G.discountedExpectedCharge γ Q.rows s R)⁻¹))
      = Q.rows R p * G.prodCharge γ (G.discountedExpectedCharge γ Q.rows s) p *
          (G.discountedExpectedCharge γ Q.rows s R)⁻¹ * s⁻¹ * ((s - ρ) * (s - ρ)⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel ht0 htt, mul_one]

end CountableSkeleton

end PricedGrammars
