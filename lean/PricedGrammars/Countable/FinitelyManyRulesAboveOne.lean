/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.FixedPointZeroShares

/-!
# Uniqueness of the solved charge at a share scale above one at finitely many rules

Under a charge floor the solved charge is unique at share scale at most one at every rule. It stays
unique where finitely many rules have a share scale above one. With the values at those rules held,
the values elsewhere are determined, so if a second solved charge exceeds the first by a factor at
most `a` at those rules it does so everywhere; and at the rule where the factor is attained the
charge of the productions, which is not scaled, makes it strictly smaller.

## Main results

* `CountableSkeleton.IsSolvedCharge.le_mul_of_le_mul_of_shareScale_le_one` — a factor at least one
  between two solved charges at a set of rules holds at every rule, where every other rule has share
  scale at most one, under a charge floor.
* `CountableSkeleton.IsSolvedCharge.eq_of_finite_one_lt_shareScale` — two solved charges are equal
  under a charge floor where finitely many rules have a share scale above one.
* `CountableSkeleton.IsSolvedCharge.eq_chargedLfp_of_finite_one_lt_shareScale` — every solved
  charge is then the least fixed point, where the share scales are finite.

## Modeling decisions

* **The held rules** are killed: their references are priced into the charge, and their own shares
  set to zero, so that the theorem at share scale at most one applies.

## Scope

* Finitely many rules are needed: a chain grammar has, under a charge floor, share scale `c/2 > 1`
  at every rule (`c > 2`) and more than one solved charge
  (`CountableSkeleton.SolvedChargeContinuumWitness.setOf_apply_zero_floor_eq_Icc`,
  `CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_zero_lt_gfp_zero`).

## Tags

countable skeleton, solved charge, uniqueness, share scale, charge floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

section Uniqueness

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x z : V → ℝ≥0∞} {F : Set V}

open Classical in
/-- The charge with the references to the rules of `F` priced at `z`; where a production's
references to `F` are priced at `∞` in total, nothing is added. -/
def heldCharge (γ : ∀ R, G.Production R → ℝ≥0) (F : Set V) (z : V → ℝ≥0∞) :
    ∀ R, (G.killedRegion F).Production R → ℝ≥0 := fun R p =>
  γ R p + (∑' S, if S ∈ F then (G.mult R p S : ℝ≥0∞) * z S else 0).toNNReal

open Classical in
/-- The production charge of the killed region at the held charge is the production charge at the
vector that is `z` on `F` and `y` elsewhere. Here `z` is finite at every rule. -/
theorem prodCharge_heldCharge (hz : ∀ R, z R ≠ ⊤) (y : V → ℝ≥0∞) {R : V} (p : G.Production R) :
    (G.killedRegion F).prodCharge (heldCharge γ F z) y (R := R) p =
      G.prodCharge γ (F.piecewise z y) p := by
  have hfin : (∑' S, if S ∈ F then (G.mult R p S : ℝ≥0∞) * z S else 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (prodCharge_ne_top γ hz p) ?_
    rw [prodCharge_eq_tsum]
    refine le_trans (ENNReal.tsum_le_tsum fun S => ?_) le_add_self
    split_ifs
    · exact le_rfl
    · exact zero_le
  rw [prodCharge_eq_tsum, prodCharge_eq_tsum, heldCharge, ENNReal.coe_add,
    ENNReal.coe_toNNReal hfin, add_assoc, ← ENNReal.tsum_add]
  refine congrArg _ (tsum_congr fun S => ?_)
  rw [killedRegion_mult_apply]
  by_cases hS : S ∈ F <;> simp [hS]

open Classical in
/-- The charged operator of the killed region at the held charge, with zero shares on `F`: `∞` on
`F`, and elsewhere the operator at the vector that is `z` on `F`. Here `z` is finite at every rule.
-/
theorem chargedPhiAtShares_heldCharge (hz : ∀ R, z R ≠ ⊤) (y : V → ℝ≥0∞) (R : V) :
    (G.killedRegion F).chargedPhiAtShares (heldCharge γ F z)
        (fun R p => if R ∈ F then 0 else m R p) y R =
      if R ∈ F then ⊤ else G.chargedPhiAtShares γ m (F.piecewise z y) R := by
  rw [chargedPhiAtShares_apply]
  split_ifs with hR
  · simp
  · rw [chargedPhiAtShares_apply]
    exact congrArg _ (tsum_congr fun p => by rw [prodCharge_heldCharge hz])

/-- **Scaling a vector by `a ≥ 1` scales the charged operator by at most `a`.** -/
theorem chargedPhiAtShares_mul_le {a : ℝ≥0} (ha : 1 ≤ a) (y : V → ℝ≥0∞) (R : V) :
    G.chargedPhiAtShares γ m (fun S => (a : ℝ≥0∞) * y S) R ≤ a * G.chargedPhiAtShares γ m y R := by
  have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le ha).ne'
  have ha1 : (1 : ℝ≥0∞) ≤ a := ENNReal.one_le_coe_iff.mpr ha
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  calc (∑' p, m R p / G.prodCharge γ (fun S => (a : ℝ≥0∞) * y S) p)⁻¹
      ≤ ((a : ℝ≥0∞)⁻¹ * ∑' p, m R p / G.prodCharge γ y p)⁻¹ := by
        refine ENNReal.inv_le_inv.mpr ?_
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun p => ?_
        have hle : G.prodCharge γ (fun S => (a : ℝ≥0∞) * y S) p ≤ a * G.prodCharge γ y p := by
          rw [prodCharge_eq_tsum, prodCharge_eq_tsum, mul_add, ← ENNReal.tsum_mul_left]
          refine add_le_add (le_mul_of_one_le_left zero_le ha1) (le_of_eq (tsum_congr fun S => ?_))
          ring
        calc (a : ℝ≥0∞)⁻¹ * (m R p / G.prodCharge γ y p)
            = m R p / (a * G.prodCharge γ y p) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl ha0)
                (Or.inl ENNReal.coe_ne_top)]
              ring
          _ ≤ _ := ENNReal.div_le_div_left hle _
    _ = _ := by
        rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top))
          (Or.inl (ENNReal.inv_ne_top.mpr ha0)), inv_inv]

/-- **A factor between two solved charges at a set of rules holds everywhere**: under a charge
floor, where every rule outside `F` has share scale at most one, if `z ≤ a · x` at the rules of `F`
with `a ≥ 1`, then `z ≤ a · x` at every rule. `F` may be infinite. -/
theorem IsSolvedCharge.le_mul_of_le_mul_of_shareScale_le_one (hfl : G.HasChargeFloor γ)
    (hx : G.IsSolvedCharge γ m x) (hz : G.IsSolvedCharge γ m z)
    (hF : ∀ R, R ∉ F → G.shareScale m R ≤ 1) {a : ℝ≥0} (ha : 1 ≤ a)
    (hle : ∀ R ∈ F, z R ≤ a * x R) (R : V) : z R ≤ a * x R := by
  classical
  by_cases hR : R ∈ F
  · exact hle R hR
  set γ' := heldCharge γ F z with hγ'
  set m' : ∀ R, (G.killedRegion F).Production R → ℝ≥0∞ := fun R p => if R ∈ F then 0 else m R p
    with hm'
  have hfl' : (G.killedRegion F).HasChargeFloor γ' := by
    obtain ⟨c, hc, h⟩ := hfl
    exact ⟨c, hc, fun R p => (h R p).trans le_self_add⟩
  have hms' : ∀ R, (G.killedRegion F).shareScale m' R ≤ 1 := fun R => by
    rw [shareScale_apply]
    by_cases h : R ∈ F
    · simp [hm', h]
    · simp only [hm', h, if_false]
      exact hF R h
  have hz' : (G.killedRegion F).chargedPhiAtShares γ' m' (F.piecewise (fun _ => ⊤) z) =
      F.piecewise (fun _ => ⊤) z := funext fun S => by
    have hpz : F.piecewise z (F.piecewise (fun _ => ⊤) z) = z := funext fun T => by
      by_cases hT : T ∈ F <;> simp [Set.piecewise, hT]
    rw [chargedPhiAtShares_heldCharge hz.ne_top, hpz, hz.fixed]
    rfl
  have hw : (G.killedRegion F).chargedPhiAtShares γ' m'
      (F.piecewise (fun _ => ⊤) fun S => (a : ℝ≥0∞) * x S) ≤
      F.piecewise (fun _ => ⊤) fun S => (a : ℝ≥0∞) * x S := fun S => by
    rw [chargedPhiAtShares_heldCharge hz.ne_top]
    by_cases hS : S ∈ F
    · simp [Set.piecewise, hS]
    · simp only [hS, if_false, Set.piecewise]
      have hmono : (F.piecewise z (F.piecewise (fun _ => ⊤) fun S => (a : ℝ≥0∞) * x S)) ≤
          fun S => (a : ℝ≥0∞) * x S := fun T => by
        by_cases hT : T ∈ F
        · simpa [Set.piecewise, hT] using hle T hT
        · simp [Set.piecewise, hT]
      exact ((G.chargedPhiAtShares γ m).monotone hmono S).trans
        ((chargedPhiAtShares_mul_le ha x S).trans_eq (by rw [hx.fixed]))
  have h := (eq_chargedLfp_of_isFixedPt_of_shareScale_le_one hfl' hms' hz').trans_le
    (chargedLfp_le_of_isSupersolution hw) R
  simpa [Set.piecewise, hR] using h

/-- **One solved charge where finitely many rules have a share scale above one**: under a charge
floor, at shares whose share scale is above one at finitely many rules, any two solved charges are
equal. No profile, no productivity and no bound on the share scale at those rules is asked. -/
theorem IsSolvedCharge.eq_of_finite_one_lt_shareScale (hfl : G.HasChargeFloor γ)
    (hfin : {R | 1 < G.shareScale m R}.Finite) (hx : G.IsSolvedCharge γ m x)
    (hz : G.IsSolvedCharge γ m z) : x = z := by
  suffices key : ∀ x z : V → ℝ≥0∞, G.IsSolvedCharge γ m x → G.IsSolvedCharge γ m z → z ≤ x from
    le_antisymm (key z x hz hx) (key x z hx hz)
  intro x z hx hz
  set r : V → ℝ≥0 := fun R => (z R / x R).toNNReal
  have hr : ∀ R, z R = r R * x R := fun R => by
    rw [ENNReal.coe_toNNReal (ENNReal.div_ne_top (hz.ne_top R) (hx.pos R).ne'),
      ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)]
  set a : ℝ≥0 := hfin.toFinset.sup r ⊔ 1 with ha
  have hall : ∀ R, z R ≤ a * x R := hx.le_mul_of_le_mul_of_shareScale_le_one hfl hz
    (F := {R | 1 < G.shareScale m R}) (fun R hR => not_lt.mp hR) le_sup_right fun R hR => by
      rw [hr R]
      exact mul_le_mul' (ENNReal.coe_le_coe.mpr
        ((Finset.le_sup (f := r) (hfin.mem_toFinset.mpr hR)).trans le_sup_left)) le_rfl
  rcases le_or_gt (hfin.toFinset.sup r) 1 with h1 | h1
  · intro R
    have h := hall R
    rwa [ha, sup_eq_right.mpr h1, ENNReal.coe_one, one_mul] at h
  exfalso
  have hane : hfin.toFinset.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sup_empty] at h1
    exact absurd h1 (not_lt.mpr zero_le)
  obtain ⟨R, -, hRa⟩ := Finset.exists_mem_eq_sup _ hane r
  have ha' : a = r R := by rw [ha, sup_eq_left.mpr h1.le, hRa]
  have ha1 : 1 < a := by rw [ha', ← hRa]; exact h1
  have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (zero_lt_one.trans ha1).ne'
  -- the vector `a·x` is strictly above its image at `R`
  have hzR : z R ≤ G.chargedPhiAtShares γ m (fun S => (a : ℝ≥0∞) * x S) R := by
    conv_lhs => rw [← hz.fixed]
    exact (G.chargedPhiAtShares γ m).monotone (fun S => hall S) R
  refine absurd hzR (not_le.mpr ?_)
  have hsum : ∑' p, m R p / G.prodCharge γ x p = (x R)⁻¹ := by
    conv_rhs => rw [← hx.fixed, chargedPhiAtShares_apply, inv_inv]
  have hsum' : ∑' p, m R p / (a * G.prodCharge γ x p) = (z R)⁻¹ := by
    rw [hr R, ← ha', ENNReal.mul_inv (Or.inl ha0) (Or.inl ENNReal.coe_ne_top), ← hsum,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl ha0) (Or.inl ENNReal.coe_ne_top)]
    ring
  obtain ⟨p, hp⟩ : ∃ p, m R p / G.prodCharge γ x p ≠ 0 := by
    by_contra hall0
    push Not at hall0
    exact ENNReal.inv_ne_zero.mpr (hx.ne_top R) (hsum ▸ ENNReal.tsum_eq_zero.mpr hall0)
  have hpos : ∀ (y : V → ℝ≥0∞) (q : G.Production R), G.prodCharge γ y q ≠ 0 := fun y q =>
    (lt_of_lt_of_le (ENNReal.coe_pos.mpr (hfl.hasPerRuleChargeFloor.isPositiveCharge R q))
      le_self_add).ne'
  have hXt : G.prodCharge γ x p ≠ ⊤ := prodCharge_ne_top γ hx.ne_top p
  have hmp0 : m R p ≠ 0 := fun h => hp (by rw [h, ENNReal.zero_div])
  have hmpt : m R p ≠ ⊤ := fun h => by
    have h2 : m R p / G.prodCharge γ x p = ⊤ := by rw [h, ENNReal.top_div_of_ne_top hXt]
    exact ENNReal.inv_ne_top.mpr (hx.pos R).ne' (hsum ▸ ENNReal.tsum_eq_top_of_eq_top ⟨p, h2⟩)
  have hle : ∀ q, G.prodCharge γ (fun S => (a : ℝ≥0∞) * x S) q =
      γ R q + a * ∑' S, (G.mult R q S : ℝ≥0∞) * x S := fun q => by
    rw [prodCharge_eq_tsum, ← ENNReal.tsum_mul_left]
    exact congrArg _ (tsum_congr fun S => by ring)
  have hstep : ∀ q, G.prodCharge γ (fun S => (a : ℝ≥0∞) * x S) q ≤ a * G.prodCharge γ x q :=
    fun q => by
      rw [hle, prodCharge_eq_tsum, mul_add]
      exact add_le_add (le_mul_of_one_le_left zero_le (ENNReal.one_le_coe_iff.mpr ha1.le)) le_rfl
  have hstrict : G.prodCharge γ (fun S => (a : ℝ≥0∞) * x S) p < a * G.prodCharge γ x p := by
    have hs : ∑' S, (G.mult R p S : ℝ≥0∞) * x S ≠ ⊤ := by
      refine ne_top_of_le_ne_top hXt ?_
      rw [prodCharge_eq_tsum]
      exact le_add_self
    rw [hle, prodCharge_eq_tsum, mul_add]
    refine ENNReal.add_lt_add_right (ENNReal.mul_ne_top ENNReal.coe_ne_top hs) ?_
    rw [← ENNReal.coe_mul, ENNReal.coe_lt_coe]
    exact lt_mul_of_one_lt_left (hfl.hasPerRuleChargeFloor.isPositiveCharge R p) ha1
  rw [chargedPhiAtShares_apply, ENNReal.inv_lt_iff_inv_lt, ← hsum']
  refine ENNReal.tsum_lt_tsum (i := p) ?_
    (fun q => ENNReal.div_le_div_left (hstep q) _) ?_
  · rw [hsum']
    exact ENNReal.inv_ne_top.mpr (hz.pos R).ne'
  · rw [div_eq_mul_inv, div_eq_mul_inv]
    exact (ENNReal.mul_lt_mul_iff_right hmp0 hmpt).mpr (ENNReal.inv_lt_inv.mpr hstrict)

/-- **The solved charge is the least fixed point where finitely many rules have a share scale above
one**, the share scale finite at every rule: under a charge floor every solved charge is the least
fixed point. -/
theorem IsSolvedCharge.eq_chargedLfp_of_finite_one_lt_shareScale (hfl : G.HasChargeFloor γ)
    (hfin : {R | 1 < G.shareScale m R}.Finite) (hms : ∀ R, G.shareScale m R ≠ ⊤)
    (hx : G.IsSolvedCharge γ m x) : x = G.chargedLfp γ m := by
  have hle : G.chargedLfp γ m ≤ x := chargedLfp_le_of_isSupersolution hx.fixed.le
  refine hx.eq_of_finite_one_lt_shareScale hfl hfin ⟨fun R => ?_, fun R =>
    ne_top_of_le_ne_top (hx.ne_top R) (hle R), chargedPhiAtShares_chargedLfp _ _⟩
  obtain ⟨c, hc, h⟩ := hfl
  rw [← chargedPhiAtShares_chargedLfp, chargedPhiAtShares_apply]
  refine ENNReal.inv_pos.mpr (ne_top_of_le_ne_top (b := G.shareScale m R / c)
    (ENNReal.div_ne_top (hms R) (ENNReal.coe_ne_zero.mpr hc.ne')) ?_)
  rw [shareScale_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ENNReal.div_le_div_left ?_ _
  exact (ENNReal.coe_le_coe.mpr (h R p)).trans le_self_add

end Uniqueness

end CountableSkeleton

end PricedGrammars

end

end
