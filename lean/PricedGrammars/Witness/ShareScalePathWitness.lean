/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Pricing.SizeBiasedShares
public import PricedGrammars.Witness.CriticalPairWitness
import PricedGrammars.Pricing.PoleLimit

/-!
# Witnesses for the path of share vectors along the share scale

The read-off `m′(𝔰) = Skeleton.shareScaleReadOff γ 𝔰 Q` at unit charge, computed on two witness
grammars (in closed form on the first; by its limit at `𝔰 = 1` and bounds at one share scale on the
second): the one-rule skeleton `S → ⟨S⟩⟨S⟩ | ε` (`CriticalPair.branchOrHalt`) at the critical law
`(1/2, 1/2)` and at the supercritical law `(3/5, 2/5)`, and the two-rule skeleton
`A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b` at a critical law whose mean matrix is irreducible.

## Main definitions

* `ShareScalePathWitness.irredPair` — the skeleton `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b`.
* `ShareScalePathWitness.irredPairLaw` — the law `(2/5, 3/10, 3/10)` at `A`, `(6/7, 1/7)` at `B`.

## Main results

* `ShareScalePathWitness.critical_path` — at `(1/2, 1/2)` and `𝔰 > 1`: `Γ̄^{γ_u,𝔰}_Q = 1/(𝔰 − 1)`,
  `𝔰·m′(𝔰) = (𝔰 + 1, 𝔰 − 1)`, the size-biased shares `(2, 0)` are the limit as `𝔰 ↓ 1`, and
  `m′(𝔰) → (1, 1)` as `𝔰 → ∞`.
* `ShareScalePathWitness.super_path` — at `(3/5, 2/5)` and `𝔰 > 6/5`:
  `𝔰·m′(𝔰) = ((6/5)𝔰 + 24/25, (4/5)𝔰 − 24/25)`, `(3, 2/5)` at `𝔰 = 17/10`, tending to
  `(12/5, 0) = ρ·m^sb(Q)` as `𝔰 ↓ 6/5`, and `m′(𝔰) → (6/5, 4/5)` as `𝔰 → ∞`.
* `ShareScalePathWitness.irred_path` — on `irredPair`: productive, the law proper and
  strictly positive, `M_Q = ((2/5, 7/10), (6/7, 0))` critical and irreducible, one cyclic
  component, right Perron vector `(1, 6/7)`, size-biased shares `A (78/35, 27/35, 0)`, `B (2, 0)`,
  their convergence as `𝔰 ↓ 1`, and two-sided bounds within `1/20000` on `𝔰·m′(𝔰)` at
  `𝔰 = 1001/1000`.
* Steps on `branchOrHalt`: `ShareScalePathWitness.branchOrHalt_realRadius`,
  `ShareScalePathWitness.discountedExpectedCharge_eq`,
  `ShareScalePathWitness.smul_shareScaleReadOff`, `ShareScalePathWitness.sizeBiasedShares_eq`.

## Modeling decisions

* The charge is the unit charge `Skeleton.unitCharge`; the laws are given as data and only read.
* The values at `𝔰 = 1001/1000` are stated as exact two-sided bounds around decimal values: the
  exact discounted expected charges there are `1701000/1601` at `A` and `10207000/11207` at `B`
  (`ShareScalePathWitness.irredPair_discountedExpectedCharge`).

## Scope

* Witnesses only: each statement is about the named grammar and law.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators Topology

open Filter Matrix

namespace PricedGrammars

namespace ShareScalePathWitness

open Skeleton CriticalPair Condensation

/-- The mean matrix of a law on `S → ⟨S⟩⟨S⟩ | ε` is `[2·Q(branch)]`. -/
theorem branchOrHalt_meanMatrix_apply (Q : branchOrHalt.ProdFun) (R S : Unit) :
    branchOrHalt.meanMatrix Q R S = 2 * Q () 0 := by
  rw [Skeleton.meanMatrix_apply, Fin.sum_univ_two]
  simp
  ring

/-- The spectral radius of the mean matrix of a nonnegative law on `S → ⟨S⟩⟨S⟩ | ε` is
`2·Q(branch)`. -/
theorem branchOrHalt_realRadius {Q : branchOrHalt.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) :
    (branchOrHalt.meanMatrix Q).realRadius = 2 * Q () 0 :=
  Matrix.realRadius_eq_of_mulVec_eq (branchOrHalt.meanMatrix_nonneg hQ) (v := fun _ => 1)
    (fun _ => one_pos) (by linarith [hQ () 0]) fun i => by
      simp [mulVec, dotProduct, branchOrHalt_meanMatrix_apply]

/-- **The discounted expected charge of `S → ⟨S⟩⟨S⟩ | ε`** at unit charge and a nonnegative law:
`Γ̄^{γ_u,𝔰}_Q = (Q(branch) + Q(halt)) / (𝔰 − 2·Q(branch))` above the spectral radius. -/
theorem discountedExpectedCharge_eq {Q : branchOrHalt.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) {s : ℝ}
    (hs : 2 * Q () 0 < s) :
    branchOrHalt.discountedExpectedCharge branchOrHalt.unitCharge Q s () =
      (Q () 0 + Q () 1) / (s - 2 * Q () 0) := by
  have h := congrFun (smul_discountedExpectedCharge branchOrHalt.unitCharge hQ
    ((branchOrHalt_realRadius hQ).symm ▸ hs)) ()
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, mulVec, dotProduct,
    Finset.univ_unique, Finset.sum_singleton, branchOrHalt_meanMatrix_apply] at h
  have hd : branchOrHalt.chargePerNode branchOrHalt.unitCharge Q () = Q () 0 + Q () 1 := by
    simp [chargePerNode, unitCharge, Fin.sum_univ_two]
  rw [hd] at h
  rw [eq_div_iff (by linarith)]
  linarith

/-- **The read-off of `S → ⟨S⟩⟨S⟩ | ε`** at unit charge and a proper law: above the spectral
radius, `𝔰·m′(𝔰) = (2Q(branch)(𝔰 − 2Q(branch) + 2), 2Q(halt)(𝔰 − 2Q(branch)))`. -/
theorem smul_shareScaleReadOff {Q : branchOrHalt.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    (hsum : Q () 0 + Q () 1 = 1) {s : ℝ} (hs : 2 * Q () 0 < s) :
    s * branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge s Q () 0 =
        2 * Q () 0 * (s - 2 * Q () 0 + 2) ∧
      s * branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge s Q () 1 =
        2 * Q () 1 * (s - 2 * Q () 0) := by
  have hΓ := discountedExpectedCharge_eq hQ hs
  rw [hsum] at hΓ
  have hs' : 0 < s - 2 * Q () 0 := by linarith
  have hs0 : 0 < s := by linarith [hQ () 0]
  have hn : (branchOrHalt.n () : ℝ) = 2 := by simp [n]
  constructor <;>
  · rw [shareScaleReadOff_apply, prodChargeAtDiscounted_apply, hn]
    simp only [unitCharge, Fintype.univ_unit, Finset.sum_singleton, hΓ]
    simp
    field_simp

/-- The one rule of `S → ⟨S⟩⟨S⟩ | ε` is its one cyclic component. -/
theorem singleton_mem_cycComponents : ({()} : Finset Unit) ∈ cycComponents branchOrHalt := by
  rw [mem_cycComponents]
  refine ⟨(), fun h => h.2 ⟨0, by decide⟩, ?_⟩
  ext x
  simp only [Finset.mem_singleton, Subsingleton.elim x ()]
  simp [mem_component_self]

/-- **The size-biased shares of `S → ⟨S⟩⟨S⟩ | ε`** at a strictly positive law are `(2, 0)`. -/
theorem sizeBiasedShares_eq {Q : branchOrHalt.ProdFun} (hQ : branchOrHalt.IsPositiveLaw Q) :
    branchOrHalt.sizeBiasedShares Q {()} () 0 = 2 ∧
      branchOrHalt.sizeBiasedShares Q {()} () 1 = 0 := by
  have hQ0 : ∀ R p, 0 ≤ Q R p := fun R p => (hQ R p).le
  have hC := singleton_mem_cycComponents
  have hcr : (branchOrHalt.meanMatrix Q).componentRadius {()} = 2 * Q () 0 := by
    rw [componentRadius_eq, show (({()} : Finset Unit) : Set Unit) = Set.univ by ext; simp,
      blockOn_univ, branchOrHalt_realRadius hQ0]
  have hv : branchOrHalt.IsRightPerronVectorOn Q {()} (fun _ => 1) :=
    ⟨fun _ _ => one_pos, fun R _ => by simp [branchOrHalt_meanMatrix_apply, hcr]⟩
  have hn : (branchOrHalt.n () : ℝ) = 2 := by simp [n]
  have hq := hQ () 0
  constructor
  · rw [sizeBiasedShares, sizeBiasedLaw_eq hQ hC hv (Finset.mem_singleton_self ()), hcr, hn]
    simp
    field_simp
  · rw [sizeBiasedShares, sizeBiasedLaw_eq hQ hC hv (Finset.mem_singleton_self ()), hcr, hn]
    simp

/-- **The critical law along the path.** On `S → ⟨S⟩⟨S⟩ | ε` at unit charge and
`Q = (1/2, 1/2)`: `Γ̄^{γ_u,𝔰}_Q = 1/(𝔰 − 1)` and `𝔰·m′(𝔰) = (𝔰 + 1, 𝔰 − 1)` above `𝔰 = 1`; the
size-biased shares are `(2, 0)`, the limit of `m′(𝔰)` as `𝔰 ↓ 1`, and `m′(𝔰) → (1, 1)` as
`𝔰 → ∞`. -/
theorem critical_path :
    (∀ 𝔰 : ℝ, 1 < 𝔰 →
      branchOrHalt.discountedExpectedCharge branchOrHalt.unitCharge branchOrHaltLaw 𝔰 () =
        1 / (𝔰 - 1) ∧
      𝔰 * branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge 𝔰 branchOrHaltLaw ()
        (0 : Fin 2) = 𝔰 + 1 ∧
      𝔰 * branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge 𝔰 branchOrHaltLaw ()
        (1 : Fin 2) = 𝔰 - 1) ∧
    branchOrHalt.sizeBiasedShares branchOrHaltLaw {()} () (0 : Fin 2) = 2 ∧
    branchOrHalt.sizeBiasedShares branchOrHaltLaw {()} () (1 : Fin 2) = 0 ∧
    Tendsto (fun 𝔰 => branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge 𝔰
      branchOrHaltLaw () (0 : Fin 2)) (𝓝[>] 1) (𝓝 2) ∧
    Tendsto (fun 𝔰 => branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge 𝔰
      branchOrHaltLaw () (1 : Fin 2)) (𝓝[>] 1) (𝓝 0) ∧
    Tendsto (fun 𝔰 => branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge 𝔰
      branchOrHaltLaw () (0 : Fin 2)) atTop (𝓝 1) ∧
    Tendsto (fun 𝔰 => branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge 𝔰
      branchOrHaltLaw () (1 : Fin 2)) atTop (𝓝 1) := by
  have hQ : ∀ R p, 0 ≤ branchOrHaltLaw R p := fun R p => by norm_num [branchOrHaltLaw]
  have hsum : branchOrHaltLaw () 0 + branchOrHaltLaw () 1 = 1 := by norm_num [branchOrHaltLaw]
  have h2 : 2 * branchOrHaltLaw () 0 = 1 := by norm_num [branchOrHaltLaw]
  have hro : ∀ s : ℝ, 1 < s →
      branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge s branchOrHaltLaw () 0 = 1 + s⁻¹ ∧
      branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge s branchOrHaltLaw () 1 = 1 - s⁻¹ :=
    fun s hs => by
      obtain ⟨h0, h1⟩ := smul_shareScaleReadOff hQ hsum (h2 ▸ hs)
      have hs0 : s ≠ 0 := by linarith
      rw [h2] at h0 h1
      constructor
      · rw [eq_comm, ← mul_right_inj' hs0, h0, mul_add, mul_inv_cancel₀ hs0]
        norm_num [branchOrHaltLaw]
        ring
      · rw [eq_comm, ← mul_right_inj' hs0, h1, mul_sub, mul_inv_cancel₀ hs0]
        norm_num [branchOrHaltLaw]
  have hev1 : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s := self_mem_nhdsWithin
  have hevT : ∀ᶠ s in atTop, (1 : ℝ) < s := eventually_gt_atTop 1
  have hinv1 : Tendsto (fun s : ℝ => s⁻¹) (𝓝[>] 1) (𝓝 1) := by
    have := (continuousAt_inv₀ (one_ne_zero (α := ℝ))).tendsto
    rw [inv_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨hb0, hb1⟩ := sizeBiasedShares_eq (Q := branchOrHaltLaw) isPositiveLaw_branchOrHaltLaw
  refine ⟨fun s hs => ⟨?_, ?_, ?_⟩, hb0, hb1, ?_, ?_, ?_, ?_⟩
  · rw [discountedExpectedCharge_eq hQ (h2 ▸ hs), hsum, h2]
  · rw [(hro s hs).1, mul_add, mul_inv_cancel₀ (by linarith), mul_one]
  · rw [(hro s hs).2, mul_sub, mul_inv_cancel₀ (by linarith), mul_one]
  · have := (tendsto_const_nhds (x := (1 : ℝ))).add hinv1
    norm_num at this
    exact this.congr' (hev1.mono fun s hs => (hro s hs).1.symm)
  · have := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv1
    norm_num at this
    exact this.congr' (hev1.mono fun s hs => (hro s hs).2.symm)
  · have := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
    rw [add_zero] at this
    exact this.congr' (hevT.mono fun s hs => (hro s hs).1.symm)
  · have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
    rw [sub_zero] at this
    exact this.congr' (hevT.mono fun s hs => (hro s hs).2.symm)

/-- **The supercritical law along the path.** On `S → ⟨S⟩⟨S⟩ | ε` at unit charge and
`Q = (3/5, 2/5)` (`ρ(M_Q) = 6/5`): `𝔰·m′(𝔰) = ((6/5)𝔰 + 24/25, (4/5)𝔰 − 24/25)` above `6/5`,
`(3, 2/5)` at `𝔰 = 17/10`, tending to `(12/5, 0) = ρ·m^sb(Q)` as `𝔰 ↓ 6/5`, and
`m′(𝔰) → (6/5, 4/5)` as `𝔰 → ∞`. -/
theorem super_path :
    (∀ 𝔰 : ℝ, 6 / 5 < 𝔰 →
      𝔰 * branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge 𝔰
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) ()
        (0 : Fin 2) = 6 / 5 * 𝔰 + 24 / 25 ∧
      𝔰 * branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge 𝔰
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) ()
        (1 : Fin 2) = 4 / 5 * 𝔰 - 24 / 25) ∧
    17 / 10 * branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge (17 / 10)
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) ()
      (0 : Fin 2) = 3 ∧
    17 / 10 * branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge (17 / 10)
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) ()
      (1 : Fin 2) = 2 / 5 ∧
    (branchOrHalt.meanMatrix
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun)).realRadius *
      branchOrHalt.sizeBiasedShares
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) {()} ()
        (0 : Fin 2) = 12 / 5 ∧
    branchOrHalt.sizeBiasedShares
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) {()} ()
      (1 : Fin 2) = 0 ∧
    Tendsto (fun 𝔰 => 𝔰 * branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge 𝔰
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) () (0 : Fin 2))
      (𝓝[>] (6 / 5)) (𝓝 (12 / 5)) ∧
    Tendsto (fun 𝔰 => 𝔰 * branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge 𝔰
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) () (1 : Fin 2))
      (𝓝[>] (6 / 5)) (𝓝 0) ∧
    Tendsto (fun 𝔰 => branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge 𝔰
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) () (0 : Fin 2))
      atTop (𝓝 (6 / 5)) ∧
    Tendsto (fun 𝔰 => branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge 𝔰
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) () (1 : Fin 2))
      atTop (𝓝 (4 / 5)) := by
  set Q : branchOrHalt.ProdFun := fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5
  have hQ0 : Q () 0 = 3 / 5 := rfl
  have hQ1 : Q () 1 = 2 / 5 := rfl
  have hQpos : branchOrHalt.IsPositiveLaw Q := fun R p => by
    simp only [Q]; split_ifs <;> norm_num
  have hQ : ∀ R p, 0 ≤ Q R p := fun R p => (hQpos R p).le
  have hsum : Q () 0 + Q () 1 = 1 := by rw [hQ0, hQ1]; norm_num
  have h2 : 2 * Q () 0 = 6 / 5 := by rw [hQ0]; norm_num
  have hlin : ∀ s : ℝ, 6 / 5 < s →
      s * branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge s Q () 0 = 6 / 5 * s + 24 / 25 ∧
      s * branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge s Q () 1 = 4 / 5 * s - 24 / 25 :=
    fun s hs => by
      obtain ⟨h0, h1⟩ := smul_shareScaleReadOff hQ hsum (h2 ▸ hs)
      rw [h2] at h0
      rw [h2, hQ1] at h1
      constructor
      · rw [h0]; ring
      · rw [h1]; ring
  have hro : ∀ s : ℝ, 6 / 5 < s →
      branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge s Q () 0 = 6 / 5 + 24 / 25 * s⁻¹ ∧
      branchOrHalt.shareScaleReadOff branchOrHalt.unitCharge s Q () 1 = 4 / 5 - 24 / 25 * s⁻¹ :=
    fun s hs => by
      have hs0 : s ≠ 0 := by linarith
      obtain ⟨h0, h1⟩ := hlin s hs
      constructor
      · rw [eq_comm, ← mul_right_inj' hs0, h0]; field_simp
      · rw [eq_comm, ← mul_right_inj' hs0, h1]; field_simp
  have hev : ∀ᶠ s in 𝓝[>] (6 / 5 : ℝ), 6 / 5 < s := self_mem_nhdsWithin
  have hevT : ∀ᶠ s in atTop, (6 / 5 : ℝ) < s := eventually_gt_atTop _
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (6 / 5)) (𝓝 (6 / 5)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨hb0, hb1⟩ := sizeBiasedShares_eq hQpos
  refine ⟨hlin, (hlin _ (by norm_num)).1.trans (by norm_num),
    (hlin _ (by norm_num)).2.trans (by norm_num), ?_, hb1, ?_, ?_, ?_, ?_⟩
  · rw [branchOrHalt_realRadius hQ, hb0, h2]; norm_num
  · have := (hid.const_mul (6 / 5)).add_const (24 / 25 : ℝ)
    norm_num at this
    exact this.congr' (hev.mono fun s hs => (hlin s hs).1.symm)
  · have := (hid.const_mul (4 / 5)).sub_const (24 / 25 : ℝ)
    norm_num at this
    exact this.congr' (hev.mono fun s hs => (hlin s hs).2.symm)
  · have := (tendsto_const_nhds (x := (6 / 5 : ℝ))).add
      (tendsto_inv_atTop_zero.const_mul (24 / 25 : ℝ))
    rw [mul_zero, add_zero] at this
    exact this.congr' (hevT.mono fun s hs => (hro s hs).1.symm)
  · have := (tendsto_const_nhds (x := (4 / 5 : ℝ))).sub
      (tendsto_inv_atTop_zero.const_mul (24 / 25 : ℝ))
    rw [mul_zero, sub_zero] at this
    exact this.congr' (hevT.mono fun s hs => (hro s hs).2.symm)

/-! ### A critical irreducible law on two rules -/

/-- The skeleton `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b` (rules `0 = A`, `1 = B`). -/
@[reducible] def irredPair : Skeleton (Fin 2) where
  Production := fun R => Fin (3 - R.val)
  eFin := fun _ => inferInstance
  nonempty := fun R => by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult := fun R p S =>
    if R = 0 then (if p.val = 0 then 1 else if p.val = 1 ∧ S = 1 then 1 else 0)
    else (if p.val = 0 ∧ S = 0 then 1 else 0)
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The law `(2/5, 3/10, 3/10)` at `A`, `(6/7, 1/7)` at `B` on `irredPair`. -/
@[reducible] noncomputable def irredPairLaw : irredPair.ProdFun :=
  fun R p => if R = 0 then (if p.val = 0 then 2 / 5 else 3 / 10)
    else (if p.val = 0 then 6 / 7 else 1 / 7)

theorem irredPair_sum_zero (f : irredPair.Production 0 → ℝ) :
    ∑ p, f p = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  change ∑ p : Fin 3, f p = _
  rw [Fin.sum_univ_three]
  rfl

theorem irredPair_sum_one (f : irredPair.Production 1 → ℝ) :
    ∑ p, f p = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  change ∑ p : Fin 2, f p = _
  rw [Fin.sum_univ_two]
  rfl

theorem irredPair_meanMatrix : irredPair.meanMatrix irredPairLaw = !![2 / 5, 7 / 10; 6 / 7, 0] := by
  have e00 : irredPair.meanMatrix irredPairLaw 0 0 = 2 / 5 := by
    rw [Skeleton.meanMatrix_apply, irredPair_sum_zero]; norm_num [irredPairLaw]
  have e01 : irredPair.meanMatrix irredPairLaw 0 1 = 7 / 10 := by
    rw [Skeleton.meanMatrix_apply, irredPair_sum_zero]; norm_num [irredPairLaw]
  have e10 : irredPair.meanMatrix irredPairLaw 1 0 = 6 / 7 := by
    rw [Skeleton.meanMatrix_apply, irredPair_sum_one]; norm_num [irredPairLaw]
  have e11 : irredPair.meanMatrix irredPairLaw 1 1 = 0 := by
    rw [Skeleton.meanMatrix_apply, irredPair_sum_one]; norm_num [irredPairLaw]
  ext R S
  fin_cases R <;> fin_cases S <;> simp [e00, e01, e10, e11]

theorem irredPair_productive : irredPair.Productive := Fin.forall_fin_two.2
  ⟨IsProductive.step (G := irredPair) (⟨2, by decide⟩ : irredPair.Production 0)
      fun S h => absurd (by simp) h,
    IsProductive.step (G := irredPair) (⟨1, by decide⟩ : irredPair.Production 1)
      fun S h => absurd (by simp) h⟩

theorem irredPair_isPositiveLaw : irredPair.IsPositiveLaw irredPairLaw :=
  Fin.forall_fin_two.2 ⟨fun p => by simp only [irredPairLaw]; split_ifs <;> norm_num,
    fun p => by simp only [irredPairLaw]; split_ifs <;> norm_num⟩

theorem irredPair_isProperLaw : irredPair.IsProperLaw irredPairLaw :=
  ⟨fun R p => (irredPair_isPositiveLaw R p).le, Fin.forall_fin_two.2
    ⟨by rw [irredPair_sum_zero]; norm_num [irredPairLaw],
      by rw [irredPair_sum_one]; norm_num [irredPairLaw]⟩⟩

theorem irredPair_realRadius : (irredPair.meanMatrix irredPairLaw).realRadius = 1 :=
  Matrix.realRadius_eq_of_mulVec_eq
    (irredPair.meanMatrix_nonneg fun R p => (irredPair_isPositiveLaw R p).le)
    (v := ![1, 6 / 7]) (Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩) zero_le_one
    (Fin.forall_fin_two.2 ⟨by rw [irredPair_meanMatrix]; simp [mulVec, dotProduct]; norm_num,
      by rw [irredPair_meanMatrix]; simp [mulVec, dotProduct]⟩)

theorem irredPair_isIrreducible : (irredPair.meanMatrix irredPairLaw).IsIrreducible := by
  refine (Matrix.isIrreducible_iff_exists_pow_pos
    (irredPair.meanMatrix_nonneg fun R p => (irredPair_isPositiveLaw R p).le)).2
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
  · exact ⟨1, one_pos, by rw [pow_one, irredPair_meanMatrix]; norm_num⟩
  · exact ⟨1, one_pos, by rw [pow_one, irredPair_meanMatrix]; norm_num⟩
  · exact ⟨1, one_pos, by rw [pow_one, irredPair_meanMatrix]; norm_num⟩
  · refine ⟨2, two_pos, ?_⟩
    rw [irredPair_meanMatrix, sq, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

theorem irredPair_reach (R S : Fin 2) : Condensation.ReachByStep irredPair R S := by
  have h00 : Refs irredPair 0 0 := ⟨⟨0, by decide⟩, by decide⟩
  have h01 : Refs irredPair 0 1 := ⟨⟨0, by decide⟩, by decide⟩
  have h10 : Refs irredPair 1 0 := ⟨⟨0, by decide⟩, by decide⟩
  fin_cases R <;> fin_cases S
  · exact Relation.TransGen.single h00
  · exact Relation.TransGen.single h01
  · exact Relation.TransGen.single h10
  · exact (Relation.TransGen.single h10).trans (Relation.TransGen.single h01)

theorem irredPair_component (R : Fin 2) : component irredPair R = Finset.univ := by
  ext S
  rw [mem_component_iff]
  simp only [Finset.mem_univ, iff_true]
  exact Or.inr ⟨irredPair_reach _ _, irredPair_reach _ _⟩

theorem irredPair_cycComponents : cycComponents irredPair = {Finset.univ} := by
  ext C
  rw [mem_cycComponents, Finset.mem_singleton]
  constructor
  · rintro ⟨R, -, rfl⟩
    exact irredPair_component R
  · rintro rfl
    refine ⟨0, fun h => ?_, irredPair_component 0⟩
    have h1 := h.1
    rw [irredPair_component] at h1
    have := congrArg Finset.card h1
    simp at this

theorem irredPair_componentRadius :
    (irredPair.meanMatrix irredPairLaw).componentRadius Finset.univ = 1 := by
  rw [componentRadius_eq, Finset.coe_univ, blockOn_univ, irredPair_realRadius]

theorem irredPair_isRightPerronVectorOn :
    irredPair.IsRightPerronVectorOn irredPairLaw Finset.univ ![1, 6 / 7] := by
  refine ⟨fun R _ => ?_, fun R _ => ?_⟩
  · fin_cases R <;> norm_num
  · rw [irredPair_componentRadius, irredPair_meanMatrix]
    fin_cases R <;> simp [Fin.sum_univ_two]
    norm_num

theorem irredPair_sizeBiasedShares (R : Fin 2) (p : irredPair.Production R) :
    irredPair.sizeBiasedShares irredPairLaw Finset.univ R p =
      if R = 0 then (if p.val = 0 then 78 / 35 else if p.val = 1 then 27 / 35 else 0)
      else (if p.val = 0 then 2 else 0) := by
  have hC : Finset.univ ∈ cycComponents irredPair := by
    rw [irredPair_cycComponents]; exact Finset.mem_singleton_self _
  rw [sizeBiasedShares, sizeBiasedLaw_eq irredPair_isPositiveLaw hC
    irredPair_isRightPerronVectorOn (Finset.mem_univ R) p, irredPair_componentRadius]
  fin_cases R <;> fin_cases p <;> simp [n, Fin.sum_univ_two] <;> norm_num [irredPairLaw]

theorem irredPair_discountedExpectedCharge :
    irredPair.discountedExpectedCharge irredPair.unitCharge irredPairLaw (1001 / 1000) 0 =
        1701000 / 1601 ∧
      irredPair.discountedExpectedCharge irredPair.unitCharge irredPairLaw (1001 / 1000) 1 =
        10207000 / 11207 := by
  have hs : (irredPair.meanMatrix irredPairLaw).realRadius < 1001 / 1000 := by
    rw [irredPair_realRadius]; norm_num
  have h := smul_discountedExpectedCharge irredPair.unitCharge
    (fun R p => (irredPair_isPositiveLaw R p).le) hs
  have hd : ∀ R, irredPair.chargePerNode irredPair.unitCharge irredPairLaw R = 1 := fun R => by
    simp only [chargePerNode, unitCharge, mul_one]
    exact irredPair_isProperLaw.2 R
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd] at h0 h1
  rw [irredPair_meanMatrix] at h0 h1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  constructor <;> linarith

theorem irredPair_shareScaleReadOff_bounds :
    |1001 / 1000 * irredPair.shareScaleReadOff irredPair.unitCharge (1001 / 1000)
        irredPairLaw 0 (0 : Fin 3) - 2229802 / 1000000| ≤ 1 / 20000 ∧
    |1001 / 1000 * irredPair.shareScaleReadOff irredPair.unitCharge (1001 / 1000)
        irredPairLaw 0 (1 : Fin 3) - 772351 / 1000000| ≤ 1 / 20000 ∧
    |1001 / 1000 * irredPair.shareScaleReadOff irredPair.unitCharge (1001 / 1000)
        irredPairLaw 0 (2 : Fin 3) - 847 / 1000000| ≤ 1 / 20000 ∧
    |1001 / 1000 * irredPair.shareScaleReadOff irredPair.unitCharge (1001 / 1000)
        irredPairLaw 1 (0 : Fin 2) - 2001686 / 1000000| ≤ 1 / 20000 ∧
    |1001 / 1000 * irredPair.shareScaleReadOff irredPair.unitCharge (1001 / 1000)
        irredPairLaw 1 (1 : Fin 2) - 314 / 1000000| ≤ 1 / 20000 := by
  obtain ⟨hy0, hy1⟩ := irredPair_discountedExpectedCharge
  simp only [shareScaleReadOff_apply, prodChargeAtDiscounted_apply, Fin.sum_univ_two,
    hy0, hy1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [n, unitCharge, abs_le]

/-- **A critical irreducible law along the path.** On `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b` at
`(2/5, 3/10, 3/10)`, `(6/7, 1/7)` and unit charge: the skeleton is productive, the law proper and
strictly positive, `M_Q = ((2/5, 7/10), (6/7, 0))` is critical and irreducible, the one cyclic
component is every rule with right Perron vector `(1, 6/7)`, the size-biased shares are
`A (78/35, 27/35, 0)`, `B (2, 0)`, they are the limit of `m′(𝔰)` as `𝔰 ↓ 1`, and at `𝔰 = 1001/1000`
the unnormalised shares `𝔰·m′(𝔰)` lie within `1/20000` of `A (2.229802, 0.772351, 0.000847)`,
`B (2.001686, 0.000314)`. -/
theorem irred_path :
    irredPair.Productive ∧
    irredPair.IsProperLaw irredPairLaw ∧
    irredPair.IsPositiveLaw irredPairLaw ∧
    irredPair.meanMatrix irredPairLaw = !![2 / 5, 7 / 10; 6 / 7, 0] ∧
    (irredPair.meanMatrix irredPairLaw).realRadius = 1 ∧
    (irredPair.meanMatrix irredPairLaw).IsIrreducible ∧
    cycComponents irredPair = {Finset.univ} ∧
    irredPair.IsRightPerronVectorOn irredPairLaw Finset.univ ![1, 6 / 7] ∧
    (∀ R (p : irredPair.Production R),
      irredPair.sizeBiasedShares irredPairLaw Finset.univ R p =
        if R = 0 then (if p.val = 0 then 78 / 35 else if p.val = 1 then 27 / 35 else 0)
        else (if p.val = 0 then 2 else 0)) ∧
    ∀ R (p : irredPair.Production R),
      Tendsto (fun 𝔰 => irredPair.shareScaleReadOff irredPair.unitCharge 𝔰
        irredPairLaw R p) (𝓝[>] 1)
        (𝓝 (irredPair.sizeBiasedShares irredPairLaw Finset.univ R p)) ∧
    |1001 / 1000 * irredPair.shareScaleReadOff irredPair.unitCharge (1001 / 1000)
        irredPairLaw 0 (0 : Fin 3) - 2229802 / 1000000| ≤ 1 / 20000 ∧
    |1001 / 1000 * irredPair.shareScaleReadOff irredPair.unitCharge (1001 / 1000)
        irredPairLaw 0 (1 : Fin 3) - 772351 / 1000000| ≤ 1 / 20000 ∧
    |1001 / 1000 * irredPair.shareScaleReadOff irredPair.unitCharge (1001 / 1000)
        irredPairLaw 0 (2 : Fin 3) - 847 / 1000000| ≤ 1 / 20000 ∧
    |1001 / 1000 * irredPair.shareScaleReadOff irredPair.unitCharge (1001 / 1000)
        irredPairLaw 1 (0 : Fin 2) - 2001686 / 1000000| ≤ 1 / 20000 ∧
    |1001 / 1000 * irredPair.shareScaleReadOff irredPair.unitCharge (1001 / 1000)
        irredPairLaw 1 (1 : Fin 2) - 314 / 1000000| ≤ 1 / 20000 := by
  have hC : Finset.univ ∈ cycComponents irredPair := by
    rw [irredPair_cycComponents]; exact Finset.mem_singleton_self _
  refine ⟨irredPair_productive, irredPair_isProperLaw,
    irredPair_isPositiveLaw, irredPair_meanMatrix, irredPair_realRadius,
    irredPair_isIrreducible, irredPair_cycComponents, irredPair_isRightPerronVectorOn,
    irredPair_sizeBiasedShares, fun R p => ⟨?_, irredPair_shareScaleReadOff_bounds⟩⟩
  have h := tendsto_shareScaleReadOff_sizeBiasedShares irredPair
    irredPair.unitCharge (fun _ _ => one_pos) irredPairLaw irredPair_isProperLaw
    irredPair_isPositiveLaw Finset.univ hC
    (by rw [irredPair_componentRadius, irredPair_realRadius]) R (Finset.mem_univ R) p
  rwa [irredPair_realRadius] at h

end ShareScalePathWitness

end PricedGrammars
