/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Order.FixedPoints
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.Order.EngelCauchySchwarz

/-!
# Thomson's inequality between the solved charge and the energy of a proper law

A proper law `Q` on the skeleton has an energy `e_Q`: the least solution in `[0, ∞]^V` of
`e(R) = Σ_p (Q(p|R)²/w_p)·γ_e(p)`, where `w_p = m_p/n_R` is the normalised share and
`γ_e(p) = γ(p) + Σ_S c_p(S)·e(S)`. At a positive charge and positive unnormalised shares the energy
bounds the solved charge from above, at every proper law.

## Main definitions

* `Skeleton.energyStep`, `Skeleton.energy` — the energy system of a law at a charge and shares,
  and its least solution in `ℝ≥0∞`.

## Main results

* `Skeleton.ofReal_chargedLfp_le_of_energyStep_le` — the solved charge is at most every solution
  (indeed every pre-solution) of the energy system, at a positive charge and unnormalised shares,
  for a proper law `Q`, on every skeleton.
* `Skeleton.ofReal_chargedLfp_le_energy` — Thomson's inequality `Γ̄ ≤ e_Q` for every proper law, at
  a positive charge and unnormalised shares.

## Modeling decisions

* Shares are unnormalised and positive (`IsUnnormalizedShares`); the normalised share is
  `m_p/n_R`, so the coefficient `Q²/w_p` reads `Q²·n_R/m_p`. Normalisation `Σ w_p = 1` is not used.
* `ℝ≥0∞` carries the energy; its coefficients and charges enter by `ENNReal.ofReal`, so the
  conventions `1/0 = ∞`, `0·∞ = 0` are those of `ℝ≥0∞`.
* `Skeleton.energy` is `OrderHom.lfp` of the monotone energy map on `V → ℝ≥0∞`.
* The pricing output is `Skeleton.pricingOutput` (the charged assignment at shares).

## Scope

The value of the energy at the pricing output and the equality case are not treated here; nor is
the expectation form of the energy.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The energy system** of a law `Q` at a charge `γ` and unnormalised shares `m`:
`e ↦ (R ↦ Σ_p (Q(p|R)²·n_R/m_p)·(γ(p) + Σ_S c_p(S)·e(S)))` in `ℝ≥0∞`. -/
noncomputable def energyStep (Q γ m : G.ProdFun) (e : V → ℝ≥0∞) : V → ℝ≥0∞ := fun R =>
  ∑ p : G.Production R, ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) *
    (ENNReal.ofReal (γ R p) + ∑ S, (G.mult R p S : ℝ≥0∞) * e S)

variable {G} {Q γ m : G.ProdFun}

lemma energyStep_mono : Monotone (G.energyStep Q γ m) := fun _ _ h R => by
  unfold energyStep
  gcongr with p S
  exact h S

variable (G Q γ m) in
/-- The energy map as a monotone map of the complete lattice `V → ℝ≥0∞`. -/
noncomputable def energyHom : (V → ℝ≥0∞) →o (V → ℝ≥0∞) := ⟨G.energyStep Q γ m, energyStep_mono⟩

variable (G Q γ m) in
/-- **The energy** `e_Q` of a law: the least solution of the energy system in `[0, ∞]^V`. -/
noncomputable def energy : V → ℝ≥0∞ := OrderHom.lfp (G.energyHom Q γ m)

lemma energyStep_energy : G.energyStep Q γ m (G.energy Q γ m) = G.energy Q γ m :=
  (G.energyHom Q γ m).map_lfp

lemma energy_le_of_energyStep_le {e : V → ℝ≥0∞} (he : G.energyStep Q γ m e ≤ e) :
    G.energy Q γ m ≤ e := OrderHom.lfp_le _ he

/-! ### Thomson's inequality -/

section Thomson

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hQ : G.IsProperLaw Q)

include hγ hm hQ in
/-- One step of Thomson's inequality: if `y` lies below a pre-solution `e` of the energy system,
then so does the image of `y` under the charged operator. Here `y` is nonnegative, `γ` is a positive
charge, `m` is a vector of unnormalised shares and `Q` is a proper law. -/
lemma ofReal_chargedPhiAtShares_le {e : V → ℝ≥0∞} (he : G.energyStep Q γ m e ≤ e) {y : V → ℝ}
    (hy0 : ∀ S, 0 ≤ y S) (hy : ∀ S, ENNReal.ofReal (y S) ≤ e S) (R : V) :
    ENNReal.ofReal (G.chargedPhiAtShares γ m y R) ≤ e R := by
  by_cases htop : e R = ⊤
  · simp [htop]
  have hnpos : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  classical
  set s : Finset (G.Production R) := Finset.univ.filter fun p => 0 < Q R p with hs
  set T : G.Production R → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (γ R p) + ∑ S, (G.mult R p S : ℝ≥0∞) * e S with hT
  set a : G.Production R → ℝ≥0∞ := fun p => ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p)
    with ha
  have hRe : ∑ p, a p * T p ≤ e R := he R
  have hTfin : ∀ p ∈ s, T p ≠ ⊤ := by
    intro p hp hTp
    have hQp : 0 < Q R p := (Finset.mem_filter.1 hp).2
    have hap : a p ≠ 0 := by
      simp only [ha, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact div_pos (mul_pos (pow_pos hQp 2) hnpos) (hm R p)
    have : a p * T p ≤ e R := (Finset.single_le_sum (f := fun p => a p * T p)
      (fun _ _ => zero_le) (Finset.mem_univ p)).trans hRe
    rw [hTp, ENNReal.mul_top hap] at this
    exact htop (top_le_iff.1 this)
  set g : G.Production R → ℝ := fun p => (T p).toReal with hg
  have hTg : ∀ p ∈ s, T p = ENNReal.ofReal (g p) := fun p hp =>
    (ENNReal.ofReal_toReal (hTfin p hp)).symm
  -- the production charge under `y` is below `g`
  have hpc : ∀ p ∈ s, G.prodCharge γ y p ≤ g p := by
    intro p hp
    rw [hg]
    refine (ENNReal.ofReal_le_iff_le_toReal (hTfin p hp)).1 ?_
    have hpcnn : 0 ≤ ∑ S, (G.mult R p S : ℝ) * y S :=
      Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy0 S)
    have : ENNReal.ofReal (G.prodCharge γ y p) =
        ENNReal.ofReal (γ R p) + ∑ S, (G.mult R p S : ℝ≥0∞) * ENNReal.ofReal (y S) := by
      simp only [prodCharge]
      rw [ENNReal.ofReal_add (hγ R p).le hpcnn, ENNReal.ofReal_sum_of_nonneg
        fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy0 S)]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp
    rw [this]
    change _ ≤ ENNReal.ofReal (γ R p) + ∑ S, (G.mult R p S : ℝ≥0∞) * e S
    gcongr with S
    exact hy S
  have hgpos : ∀ p ∈ s, 0 < g p := fun p hp =>
    lt_of_lt_of_le (prodCharge_pos_of_pos_charge hγ hy0 p) (hpc p hp)
  -- Engel's inequality on the support
  have hQs : ∑ p ∈ s, Q R p = 1 := by
    rw [hs, Finset.sum_filter_of_ne, hQ.2 R]
    intro p _ hne
    exact lt_of_le_of_ne (hQ.1 R p) (Ne.symm hne)
  set mm : G.Production R → ℝ := fun p => m R p / ((G.n R : ℝ) * g p) with hmm
  have hmmpos : ∀ p ∈ s, 0 < mm p := fun p hp =>
    div_pos (hm R p) (mul_pos hnpos (hgpos p hp))
  have hengel := Finset.sq_sum_le_sum_mul_sum_div s mm (fun p => Q R p)
    (fun p hp => (hmmpos p hp).le) (fun p hp h => absurd h (hmmpos p hp).ne')
  rw [hQs] at hengel
  set r' : ℝ := ∑ p ∈ s, Q R p ^ 2 / mm p with hr'
  have hr'eq : r' = ∑ p ∈ s, Q R p ^ 2 * (G.n R : ℝ) / m R p * g p := by
    rw [hr']
    refine Finset.sum_congr rfl fun p hp => ?_
    have := (hm R p).ne'
    have := (hgpos p hp).ne'
    have := hnpos.ne'
    simp only [hmm]
    field_simp
  -- the energy bound
  have hr'le : r' ≤ (e R).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal htop).1 ?_
    refine le_trans ?_ hRe
    rw [hr'eq, ENNReal.ofReal_sum_of_nonneg fun p hp => mul_nonneg
      (div_nonneg (mul_nonneg (sq_nonneg _) hnpos.le) (hm R p).le) (hgpos p hp).le]
    calc ∑ p ∈ s, ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p * g p)
        = ∑ p ∈ s, a p * T p := Finset.sum_congr rfl fun p hp => by
          rw [hTg p hp, ENNReal.ofReal_mul (div_nonneg (mul_nonneg (sq_nonneg _) hnpos.le)
            (hm R p).le)]
      _ ≤ ∑ p, a p * T p := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  -- the operator value
  have hDpos : 0 < ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹ :=
    sum_mul_inv_prodCharge_pos hm fun p => prodCharge_pos_of_pos_charge hγ hy0 p
  have hsub : ∑ p ∈ s, m R p * (g p)⁻¹ ≤ ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹ := by
    refine le_trans (Finset.sum_le_sum fun p hp => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun p _ _ =>
        mul_nonneg (hm R p).le (inv_nonneg.2 (prodCharge_pos_of_pos_charge hγ hy0 p).le))
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (prodCharge_pos_of_pos_charge hγ hy0 p)
      (hpc p hp)) (hm R p).le
  have hsumm : ∑ p ∈ s, mm p = (∑ p ∈ s, m R p * (g p)⁻¹) / (G.n R : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [hmm]
    have := (hgpos p hp).ne'
    have := hnpos.ne'
    field_simp
  set D' := ∑ p ∈ s, m R p * (g p)⁻¹ with hD'
  have hD'pos : 0 < D' := by
    have : 0 < ∑ p ∈ s, mm p := by
      by_contra hle
      have : ∑ p ∈ s, mm p = 0 :=
        le_antisymm (not_lt.1 hle) (Finset.sum_nonneg fun p hp => (hmmpos p hp).le)
      rw [this] at hengel
      norm_num at hengel
    rw [hsumm] at this
    exact (div_pos_iff_of_pos_right hnpos).1 this
  have hone : (G.n R : ℝ) / D' ≤ r' := by
    rw [hsumm] at hengel
    rw [div_le_iff₀ hD'pos]
    rw [div_mul_eq_mul_div, le_div_iff₀ hnpos] at hengel
    nlinarith
  have hΦ : G.chargedPhiAtShares γ m y R ≤ (e R).toReal := by
    rw [chargedPhiAtShares_apply]
    refine le_trans ?_ (hone.trans hr'le)
    exact div_le_div_of_nonneg_left hnpos.le hD'pos hsub
  exact (ENNReal.ofReal_le_iff_le_toReal htop).2 hΦ

include hγ hm hQ in
/-- **Thomson's inequality, against any pre-solution.** The solved charge is at most every `e` with
`energyStep e ≤ e`, for a proper law `Q`, in `ℝ≥0∞`. Here `γ` is a positive charge and `m`
unnormalised shares. -/
theorem ofReal_chargedLfp_le_of_energyStep_le {e : V → ℝ≥0∞}
    (he : G.energyStep Q γ m e ≤ e) (R : V) :
    ENNReal.ofReal (G.chargedLfp γ m R) ≤ e R := by
  by_cases htop : e R = ⊤
  · simp [htop]
  have hk : ∀ k : ℕ, ∀ S, ENNReal.ofReal (((G.chargedPhiAtShares γ m)^[k] 0) S) ≤ e S := by
    intro k
    induction k with
    | zero => intro S; simp
    | succ k ih =>
      intro S
      rw [Function.iterate_succ_apply']
      exact ofReal_chargedPhiAtShares_le hγ hm hQ he
        (ChargedLfp.iterate_zero_nonneg (fun R p => (hγ R p).le) (fun R p => (hm R p).le) k) ih S
  rw [chargedLfp_apply]
  refine (ENNReal.ofReal_le_iff_le_toReal htop).2 (Real.iSup_le (fun k => ?_) ENNReal.toReal_nonneg)
  exact (ENNReal.ofReal_le_iff_le_toReal htop).1 (hk k R)

include hγ hm hQ in
/-- **Thomson's inequality** `Γ̄ ≤ e_Q` for every proper law `Q`, at every rule, in `ℝ≥0∞` (no
finiteness of the energy is assumed). Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem ofReal_chargedLfp_le_energy (R : V) :
    ENNReal.ofReal (G.chargedLfp γ m R) ≤ G.energy Q γ m R :=
  ofReal_chargedLfp_le_of_energyStep_le hγ hm hQ (le_of_eq G.energyStep_energy) R

end Thomson

end Skeleton

end PricedGrammars
