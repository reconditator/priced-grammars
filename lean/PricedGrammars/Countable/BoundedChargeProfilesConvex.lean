/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Convex.Basic
public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.ReadOff
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.BoundedChargeProfiles
import PricedGrammars.Countable.CertifiedShareSets
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.RuleTruncationCertificates

/-!
# The bounded-charge profiles are convex

Under a charge floor, a profile whose shares are at least a fixed fraction `a > 0` of the shares of
a bounded-charge profile is a bounded-charge profile. So the bounded-charge profiles are convex; a
mixture of a bounded-charge profile with any profile, at any positive coefficient on the first, is
one; and any profile whose log-ratio to a bounded-charge profile is bounded over the productions is
one.

The comparison runs through the iterates from infinity. At a solved charge `x` with pricing output
`P`, `Φ_m^n(⊤)(R) ≤ x(R)/P_R(height ≤ n)`: cutting every derivation at height `n` costs at most the
inverse of the probability that nothing is cut. Under a charge floor the expected size is bounded
over the rules where `x` is, so one height `n` keeps at least half the mass at every rule. Scaling
the shares by `a` multiplies the charged operator by `a⁻¹`, and `n` steps by at most `a^{−n}`.

## Main results

* `CountableSkeleton.iterate_top_le_div_heightMass` — `Φ_m^n(⊤)(R) ≤ x(R)/P_R(height ≤ n)` at a
  solved charge `x` with pricing output `P`, wherever that mass is not zero; any charge, any shares.
* `CountableSkeleton.iterate_top_le_pow_smul_of_smul_le` — for `a·m ≤ m′`, `0 < a ≤ 1`:
  `Φ_{m′}^n(⊤) ≤ a^{−n}·Φ_m^n(⊤)`; no other hypothesis.
* `CountableSkeleton.mem_boundedChargeProfiles_of_smul_le` — under a charge floor, a profile whose
  shares are at least `a > 0` times those of a bounded-charge profile is one.
* `CountableSkeleton.smul_add_smul_mem_boundedChargeProfiles`,
  `CountableSkeleton.convex_boundedChargeProfiles` — under a charge floor: mixtures with any
  profile, at a positive coefficient on the bounded-charge one; convexity.
* `CountableSkeleton.mem_boundedChargeProfiles_iff_leastSpineKilling_pos` — at charges between two
  positive bounds the bounded-charge profiles are the profiles whose spine is killed at a rate
  bounded below, so those are convex too.

## Modeling decisions

* A bounded-charge profile is a member of `CountableSkeleton.boundedChargeProfiles`: a share profile
  whose least fixed point is bounded over the rules. Shares and mixing coefficients are in `[0, ∞]`.

## Scope

* Whether the profiles whose spine is killed at a rate bounded below are convex where the charge is
  not bounded is not treated here.
* No productivity is asked: under a charge floor a bounded-charge profile forces it
  (`CountableSkeleton.exists_leastDerivationSize_le_of_mem_boundedChargeProfiles`).
* The bound the proof gives on the new least fixed point is `2·a^{−n}` times the supremum of the old
  one, with `n` a height at which half the mass is kept; it is not stated, and it is not sharp.
* The bounded-charge profiles are not closed under per-rule assembly
  (`CountableSkeleton.CopiesWitness.assembly_not_mem_boundedChargeProfiles`).
-/

@[expose] public section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- A production's charge at a vector `y` with `y·u ≤ x`, `u ≤ 1`: at most its charge at `x` over
the product of `u` over its references. -/
private theorem prod_div_prodCharge_le {x y u : V → ℝ≥0∞} (hu : ∀ S, u S ≤ 1)
    (hy : ∀ S, u S ≠ 0 → y S ≤ x S / u S) {R : V} (p : G.Production R) :
    ((G.mult R p).prod fun S k => u S ^ k) / G.prodCharge γ x p ≤ (G.prodCharge γ y p)⁻¹ := by
  classical
  set π := (G.mult R p).prod fun S k => u S ^ k with hπ
  by_cases h0 : π = 0
  · simp [h0]
  have hπ1 : π ≤ 1 := Finset.prod_le_one' fun S _ => pow_le_one' (hu S) _
  have hπS : ∀ S, G.mult R p S ≠ 0 → π ≤ u S := fun S hS => by
    have hmem : S ∈ (G.mult R p).support := Finsupp.mem_support_iff.2 hS
    rw [hπ, Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem]
    calc u S ^ G.mult R p S * ∏ T ∈ (G.mult R p).support.erase S, u T ^ G.mult R p T
        ≤ u S ^ G.mult R p S * 1 :=
          mul_le_mul_right (Finset.prod_le_one' fun T _ => pow_le_one' (hu T) _) _
      _ ≤ u S := by
          rw [mul_one]
          exact (pow_le_pow_right_of_le_one' (hu S) (Nat.one_le_iff_ne_zero.2 hS)).trans_eq
            (pow_one _)
  have hπt : π ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hπ1
  have key : G.prodCharge γ y p ≤ G.prodCharge γ x p / π := by
    rw [prodCharge_eq_tsum, prodCharge_eq_tsum, ENNReal.add_div, div_eq_mul_inv (∑' _, _),
      ← ENNReal.tsum_mul_right]
    refine add_le_add ?_ (ENNReal.tsum_le_tsum fun S => ?_)
    · rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl hπt)]
      exact mul_le_of_le_one_right zero_le hπ1
    · by_cases hS : G.mult R p S = 0
      · simp [hS]
      · have huS : u S ≠ 0 := fun h => h0 (le_antisymm (h ▸ hπS S hS) zero_le)
        rw [mul_assoc]
        refine mul_le_mul_right ((hy S huS).trans ?_) _
        rw [← div_eq_mul_inv]
        exact ENNReal.div_le_div_left (hπS S hS) _
  calc π / G.prodCharge γ x p = (G.prodCharge γ x p / π)⁻¹ :=
        (ENNReal.inv_div (Or.inl hπt) (Or.inl h0)).symm
    _ ≤ (G.prodCharge γ y p)⁻¹ := ENNReal.inv_le_inv.2 key

/-- **The iterates from infinity against the mass kept**: at a solved charge `x` of the shares `m`,
with pricing output `P`, `Φ_m^n(⊤)(R) ≤ x(R)/P_R(height ≤ n)`. -/
theorem iterate_top_le_div_heightMass {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (n : ℕ) :
    ∀ R, G.heightMass (G.pricingOutput γ m x) n R ≠ 0 →
      (⇑(G.chargedPhiAtShares γ m))^[n] ⊤ R ≤
        x R / G.heightMass (G.pricingOutput γ m x) n R := by
  have hrows : hx.pricedLaw.rows = G.pricingOutput γ m x := by
    funext R p
    exact hx.pricedLaw_productionLaw R p
  have hle1 : ∀ n R, G.heightMass (G.pricingOutput γ m x) n R ≤ 1 := fun n R => by
    rw [← hrows, heightMass_eq_iterate]
    exact (iterate_generatingMap_zero_le _ n R).trans (extinctionVector_le_one hx.pricedLaw R)
  induction n with
  | zero =>
    intro R hR
    rw [heightMass_eq_iterate] at hR
    exact absurd rfl hR
  | succ n ih =>
    intro R _
    set u := G.heightMass (G.pricingOutput γ m x) n with hu
    have hstep : G.heightMass (G.pricingOutput γ m x) (n + 1) R =
        ∑' p, G.pricingOutput γ m x R p * (G.mult R p).prod fun S k => u S ^ k := by
      have hun : u = (⇑(G.generatingMap (G.pricingOutput γ m x)))^[n] 0 :=
        funext fun S => heightMass_eq_iterate _ n S
      rw [heightMass_eq_iterate, Function.iterate_succ_apply', generatingMap_apply, ← hun]
    rw [Function.iterate_succ_apply', chargedPhiAtShares_apply, hstep,
      ← ENNReal.inv_div (Or.inl (hx.ne_top R)) (Or.inl (hx.pos R).ne')]
    refine ENNReal.inv_le_inv.2 ?_
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun p => ?_
    have h := prod_div_prodCharge_le (γ := γ) (x := x)
      (y := (⇑(G.chargedPhiAtShares γ m))^[n] ⊤) (u := u) (fun S => hle1 n S) ih p
    rw [pricingOutput_apply]
    set π := (G.mult R p).prod fun S k => u S ^ k
    calc m R p * x R / G.prodCharge γ x p * π * (x R)⁻¹
        = m R p * (π / G.prodCharge γ x p) * (x R * (x R)⁻¹) := by
          simp only [div_eq_mul_inv]
          ring
      _ = m R p * (π / G.prodCharge γ x p) := by
          rw [ENNReal.mul_inv_cancel (hx.pos R).ne' (hx.ne_top R), mul_one]
      _ ≤ m R p / G.prodCharge γ ((⇑(G.chargedPhiAtShares γ m))^[n] ⊤) p := by
          rw [div_eq_mul_inv (m R p)]
          exact mul_le_mul_right h _

/-- **Scaling the shares down**: for shares `m′` at least `a` times `m`, `0 < a ≤ 1`, the `n`-th
iterate from infinity at `m′` is at most `a^{−n}` times the one at `m`. -/
theorem iterate_top_le_pow_smul_of_smul_le {m' : ∀ R, G.Production R → ℝ≥0∞} {a : ℝ≥0∞}
    (ha0 : a ≠ 0) (ha1 : a ≤ 1) (h : ∀ R p, a * m R p ≤ m' R p) (n : ℕ) :
    (⇑(G.chargedPhiAtShares γ m'))^[n] ⊤ ≤
      (a⁻¹) ^ n • (⇑(G.chargedPhiAtShares γ m))^[n] ⊤ := by
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha1
  have hscale : ∀ y, G.chargedPhiAtShares γ m' y ≤ a⁻¹ • G.chargedPhiAtShares γ m y := by
    intro y R
    refine (chargedPhiAtShares_anti_shares γ (m := fun R p => a * m R p) h y R).trans_eq ?_
    rw [Pi.smul_apply, smul_eq_mul, chargedPhiAtShares_apply, chargedPhiAtShares_apply]
    simp_rw [mul_div_assoc]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_inv (Or.inl ha0) (Or.inl hat)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hc1 : 1 ≤ (a⁻¹) ^ n := one_le_pow₀ (ENNReal.one_le_inv.2 ha1)
    have hct : (a⁻¹) ^ n ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 ha0)
    calc G.chargedPhiAtShares γ m' ((⇑(G.chargedPhiAtShares γ m'))^[n] ⊤)
        ≤ G.chargedPhiAtShares γ m' ((a⁻¹) ^ n • (⇑(G.chargedPhiAtShares γ m))^[n] ⊤) :=
          (G.chargedPhiAtShares γ m').monotone ih
      _ ≤ a⁻¹ • G.chargedPhiAtShares γ m ((a⁻¹) ^ n • (⇑(G.chargedPhiAtShares γ m))^[n] ⊤) :=
          hscale _
      _ ≤ a⁻¹ • ((a⁻¹) ^ n • G.chargedPhiAtShares γ m ((⇑(G.chargedPhiAtShares γ m))^[n] ⊤)) :=
          fun R => mul_le_mul_right (chargedPhiAtShares_smul_le_smul γ m hc1 hct _ R) _
      _ = (a⁻¹) ^ (n + 1) • G.chargedPhiAtShares γ m ((⇑(G.chargedPhiAtShares γ m))^[n] ⊤) := by
          rw [smul_smul, pow_succ']

/-- **A profile bounded below by a fraction of a bounded-charge profile is one**, under a charge
floor: `sp′ ≥ a·sp` at every production, `a > 0`, with `sp` of bounded charge. -/
theorem mem_boundedChargeProfiles_of_smul_le (hfl : G.HasChargeFloor γ)
    (hm : m ∈ G.boundedChargeProfiles γ) {m' : ∀ R, G.Production R → ℝ≥0∞}
    (hm' : G.IsShareProfile m') {a : ℝ≥0∞} (ha0 : a ≠ 0) (h : ∀ R p, a * m R p ≤ m' R p) :
    m' ∈ G.boundedChargeProfiles γ := by
  wlog ha1 : a ≤ 1 generalizing a
  · exact this one_ne_zero (fun R p =>
      (mul_le_mul_left (not_le.1 ha1).le _).trans (h R p)) le_rfl
  refine ⟨hm', ?_⟩
  have hx := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  set B := ⨆ S, G.chargedLfp γ m S with hB
  have hBt : B ≠ ⊤ := hm.2.ne
  have hg0 : G.leastCharge γ ≠ 0 := ((G.hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne'
  obtain ⟨n, hn⟩ : ∃ n, (1 - G.leastCharge γ / B) ^ n * B / G.leastCharge γ < 2⁻¹ := by
    have hr := one_sub_leastCharge_div_lt_one hfl hBt
    have ht : Tendsto (fun n => (1 - G.leastCharge γ / B) ^ n * (B / G.leastCharge γ)) atTop
        (𝓝 (0 * (B / G.leastCharge γ))) :=
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
        (Or.inr (ENNReal.div_ne_top hBt hg0))
    rw [zero_mul] at ht
    obtain ⟨n, hn⟩ := (ht.eventually_lt_const (by simp : (0 : ℝ≥0∞) < 2⁻¹)).exists
    exact ⟨n, by rwa [mul_div_assoc]⟩
  set u := G.heightMass (G.pricingOutput γ m (G.chargedLfp γ m)) n with hu
  have hhalf : ∀ R, 2⁻¹ ≤ u R := fun R => by
    have h1 := (one_sub_heightMass_pricingOutput_le_of_mem_boundedChargeProfiles hfl hm n R).trans
      hn.le
    have h2 : (1 : ℝ≥0∞) ≤ 2⁻¹ + u R := tsub_le_iff_right.1 h1
    rw [← ENNReal.inv_two_add_inv_two] at h2
    exact (ENNReal.add_le_add_iff_left (by simp)).1 h2
  have hbound : ∀ R, G.chargedLfp γ m' R ≤ (a⁻¹) ^ n * (2 * B) := fun R => by
    have h1 := (iterate_zero_le_and_le_iterate_top γ m' (chargedPhiAtShares_chargedLfp γ m') n).2 R
    have h2 := iterate_top_le_pow_smul_of_smul_le (γ := γ) ha0 ha1 h n R
    have h3 := iterate_top_le_div_heightMass hx n R
      (ne_of_gt (lt_of_lt_of_le (by simp) (hhalf R)))
    refine (h1.trans h2).trans (mul_le_mul_right (h3.trans ?_) _)
    calc G.chargedLfp γ m R / u R ≤ B / 2⁻¹ :=
          ENNReal.div_le_div (le_iSup (G.chargedLfp γ m) R) (hhalf R)
      _ = 2 * B := by rw [div_eq_mul_inv, inv_inv, mul_comm]
  refine (iSup_le hbound).trans_lt (lt_top_iff_ne_top.2 (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 ha0)) (ENNReal.mul_ne_top (by simp) hBt)))

/-- **Mixing with any profile**: under a charge floor, `a·sp + b·sp′`, `a + b = 1`, `a > 0`, is a
bounded-charge profile when `sp` is one, whatever the profile `sp′`. -/
theorem smul_add_smul_mem_boundedChargeProfiles (hfl : G.HasChargeFloor γ)
    (hm : m ∈ G.boundedChargeProfiles γ) {m' : ∀ R, G.Production R → ℝ≥0∞}
    (hm' : G.IsShareProfile m') {a b : ℝ≥0∞} (ha0 : a ≠ 0) (hab : a + b = 1) :
    a • m + b • m' ∈ G.boundedChargeProfiles γ :=
  mem_boundedChargeProfiles_of_smul_le hfl hm
    (convex_setOf_isShareProfile hm.1 hm' zero_le zero_le hab) ha0 fun _ _ => le_self_add

/-- **The bounded-charge profiles are convex**, under a charge floor. -/
theorem convex_boundedChargeProfiles (hfl : G.HasChargeFloor γ) :
    Convex ℝ≥0∞ (G.boundedChargeProfiles γ) := by
  intro m hm m' hm' a b _ _ hab
  by_cases ha : a = 0
  · rw [ha, zero_add] at hab
    simpa [ha, hab] using hm'
  · exact smul_add_smul_mem_boundedChargeProfiles hfl hm hm'.1 ha hab

/-- **At charges between two positive bounds a profile is a bounded-charge profile exactly when its
spine is killed at a rate bounded below.** -/
theorem mem_boundedChargeProfiles_iff_leastSpineKilling_pos (hfl : G.HasChargeFloor γ)
    (hb : G.IsBoundedCharge γ) (hm : G.IsShareProfile m) :
    m ∈ G.boundedChargeProfiles γ ↔ 0 < G.leastSpineKilling γ m (G.chargedLfp γ m) := by
  have hg0 := (G.hasChargeFloor_iff_leastCharge_pos γ).mp hfl
  refine ⟨fun h => lt_of_lt_of_le (ENNReal.div_pos hg0.ne' h.2.ne)
    (leastCharge_div_le_leastSpineKilling_of_mem_boundedChargeProfiles hfl h), fun h => ⟨hm, ?_⟩⟩
  obtain ⟨C, hC⟩ := hb
  set x := G.chargedLfp γ m with hx
  set k := G.leastSpineKilling γ m x with hk
  have hpos : ∀ R, 0 < x R := chargedLfp_pos
    (hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile hm)
  have hd : ∀ R, x R ≠ ⊤ → G.chargePerNode γ (G.pricingOutput γ m x) R ≤ C := fun R hR => by
    rw [chargePerNode_apply]
    calc ∑' p, G.pricingOutput γ m x R p * γ R p
        ≤ ∑' p, G.pricingOutput γ m x R p * C := ENNReal.tsum_le_tsum fun p =>
          mul_le_mul_right (ENNReal.coe_le_coe.2 (hC R p)) _
      _ = (∑' p, G.pricingOutput γ m x R p) * C := ENNReal.tsum_mul_right
      _ = C := by
          rw [tsum_pricingOutput (hpos R) hR (congrFun (chargedPhiAtShares_chargedLfp γ m) R),
            one_mul]
  have hbound : ∀ R, x R ≤ C / k := fun R => by
    have h1 : k ≤ G.chargePerNode γ (G.pricingOutput γ m x) R / x R := iInf_le _ R
    have hxt : x R ≠ ⊤ := fun ht => by
      rw [ht, ENNReal.div_top] at h1
      exact h.not_ge h1
    rw [ENNReal.le_div_iff_mul_le (Or.inl h.ne') (Or.inr ENNReal.coe_ne_top), mul_comm]
    exact (ENNReal.mul_le_of_le_div h1).trans (hd R hxt)
  exact (iSup_le hbound).trans_lt (ENNReal.div_lt_top ENNReal.coe_ne_top h.ne')

end CountableSkeleton

end PricedGrammars
