/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem
import PricedGrammars.Countable.PricingMap

/-!
# The least fixed point of the charged operator on a countable skeleton

The least fixed point `Γ̄_m` of the charged operator exists in `[0, ∞]^V` at every charge and all
shares and is the least supersolution. This module bounds it by the rule floor `Φ_m(0)` below and by
the structural bound above (at unnormalised shares), finite at every productive rule; shows that at
shares of share scale at most one at the rules that are not productive, under a charge floor, or on
finitely many rules at a positive charge and unnormalised shares, a supersolution (on finitely many
rules, one positive there) is `⊤` at those rules, so that a fixed point finite and positive at every
rule exists only on a productive skeleton; and characterises its positivity at a rule by the
convergence of the rule's series, which (RF) guarantees.

## Main definitions

* `CountableSkeleton.IsSupersolution`, `CountableSkeleton.IsSubsolution` — `Φ_m(y) ≤ y`;
  `x ≤ Φ_m(x)`, in `[0, ∞]^V`.

## Main results

* `CountableSkeleton.isLeast_chargedLfp`,
  `CountableSkeleton.chargedLfp_le_of_isSupersolution` — the least fixed point is the
  least supersolution; no hypothesis.
* `CountableSkeleton.isSupersolution_structuralBound`,
  `CountableSkeleton.structuralBound_lt_top` — at unnormalised shares the structural bound is a
  supersolution, finite at every productive rule.
* `CountableSkeleton.chargedLfp_le_structuralBound_of_isProductive`,
  `CountableSkeleton.chargedLfp_bounds` — at unnormalised shares,
  `Γ̄_m(R) ≤ bnd_m(R) < ∞` at every productive rule, and on a productive skeleton
  `Φ_m(0) ≤ Γ̄_m ≤ bnd_m` with `bnd_m` finite.
* `CountableSkeleton.chargedLfp_ne_top_of_isProductive` — at unnormalised shares the least fixed
  point is finite at every productive rule; any charge.
* `CountableSkeleton.eq_top_of_isSupersolution_of_nonProductiveScale` — under a charge floor, at
  shares of share scale at most one at the rules that are not productive (none asked of the
  others), a supersolution is `⊤` at every rule that is not productive.
* `CountableSkeleton.eq_top_of_isSupersolution_of_not_isProductive` — the same at share scale at
  most one at every rule.
* `CountableSkeleton.chargedLfp_eq_top_iff_of_nonProductiveScale` — under a charge floor, at
  unnormalised shares of share scale at most one at the rules that are not productive (none asked
  of the others), the least fixed point is `⊤` exactly at the rules that are not productive.
* `CountableSkeleton.eq_top_of_isSupersolution_of_nonProductiveScale_of_finite` — on finitely many
  rules, at a positive charge and unnormalised shares of share scale at most one at the rules that
  are not productive, a supersolution positive at every rule that is not productive is `⊤` there;
  no charge floor.
* `CountableSkeleton.productive_of_isSupersolution_of_finite` — on finitely many rules, at a
  positive charge and unnormalised shares of share scale at most one at the rules that are not
  productive, a supersolution finite and positive at every rule certifies a productive skeleton.
* `CountableSkeleton.IsSolvedCharge.productive_of_hasChargeFloor`,
  `CountableSkeleton.IsSolvedCharge.productive_of_finite` — a fixed point finite and positive at
  every rule exists only on a productive skeleton: under a charge floor at shares of share scale
  at most one at every rule; or on finitely many rules at a positive charge and unnormalised shares
  of share scale at most one at every rule.
* `CountableSkeleton.chargedLfp_pos_iff`,
  `CountableSkeleton.chargedLfp_pos` — `Γ̄_m(R) > 0` iff `Σ_p m_p/γ_{Γ̄_m}(p) < ∞`, no
  hypothesis; under (RF) `Γ̄_m > 0` at every rule.
* `CountableSkeleton.hasPositiveRuleFloor_of_hasFiniteProductions` — (RF) holds on a skeleton
  with finitely many productions at every rule at a positive charge and finite shares (under a
  per-rule charge floor it is
  `CountableSkeleton.HasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile`).
* `CountableSkeleton.leastCharge_le_chargedPhiAtShares`,
  `CountableSkeleton.mul_chargedPhiAtShares_zero_div_le_pricingOutput` — the rule floor in place
  of the least charge: `γ_min ≤ Φ_m(0)(R) ≤ Φ_m(x)(R)` at shares of share scale at most one, and
  the pricing output is at least `m_p Φ_m(0)(R)/γ_x(p)` wherever `x(R) ≥ Φ_m(0)(R)`.

## Modeling decisions

* **Order-theoretic.** The least fixed point is `OrderHom.lfp` in the complete lattice
  `[0, ∞]^V`, so its existence and its leastness among supersolutions are Knaster–Tarski and
  Park's principle, with no hypothesis; a supersolution may take the value `⊤`.
* **The structural bound's junk value.** `CountableSkeleton.structuralBound` is `⊤` off the
  productive rules, so the comparison `Γ̄_m ≤ bnd_m` holds at every rule and carries content only
  at the productive ones, where `bnd_m` is finite.
* **Shares.** The bounds need positive finite shares (unnormalised shares, every profile). The
  gate reads the share scale only at the rules that are not productive, where it needs it at most
  one; nothing is asked of the shares at the productive rules. The statements at share scale at
  most one at every rule (every profile) are the form of the finite gate.
* **The rule floor replaces the least charge.** On a rule with infinitely many productions the least
  charge `γ_min` is an infimum that can be `0` with every charge positive; the rule floor
  `Φ_m(0)(R)` is at least `γ_min` at shares of share scale at most one and is the quantity the
  bounds use.

## Scope

Without a floor on infinitely many rules the gate fails: the chain of
`CountableSkeleton.NonProductiveFixedPointWitness.isSolvedCharge_fixedPoint`, with charges `2^{−n}`
and no derivation, carries finite fixed points. Without (RF) the least fixed point can vanish at a
rule; the one-rule witness is in `PricedGrammars/Witness/CountableLeastFixedPointWitness.lean`.
Uniqueness of the fixed point and the greatest fixed point are not treated here (the latter is in
`PricedGrammars/Countable/GreatestFixedPoint.lean`).

## Tags

countable skeleton, least fixed point, supersolution, Park induction, structural bound, gate,
charge floor, rule floor, positivity
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- A **supersolution** of the charged operator: a vector `y ∈ [0, ∞]^V` with `Φ_m(y) ≤ y`. -/
def IsSupersolution (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (y : V → ℝ≥0∞) : Prop :=
  G.chargedPhiAtShares γ m y ≤ y

/-- A **subsolution** of the charged operator: a vector `x ∈ [0, ∞]^V` with `x ≤ Φ_m(x)`. -/
def IsSubsolution (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) : Prop :=
  x ≤ G.chargedPhiAtShares γ m x

variable {G}

/-! ### The least supersolution -/

/-- **The least fixed point is the least supersolution.** -/
theorem isLeast_chargedLfp (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) :
    IsLeast {y | G.IsSupersolution γ m y} (G.chargedLfp γ m) :=
  (G.chargedPhiAtShares γ m).isLeast_lfp_le

/-- **Park's principle**: every supersolution lies above the least fixed point. -/
theorem chargedLfp_le_of_isSupersolution {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞} (hy : G.IsSupersolution γ m y) :
    G.chargedLfp γ m ≤ y :=
  OrderHom.lfp_le _ hy

/-- The least fixed point lies above the rule floor: `Φ_m(0) ≤ Γ̄_m`. -/
theorem chargedPhiAtShares_zero_le_chargedLfp (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) :
    G.chargedPhiAtShares γ m 0 ≤ G.chargedLfp γ m :=
  ((G.chargedPhiAtShares γ m).monotone zero_le).trans_eq
    (chargedPhiAtShares_chargedLfp γ m)

/-! ### The structural bound -/

/-- **The structural bound is a supersolution** at unnormalised shares. -/
theorem isSupersolution_structuralBound (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) :
    G.IsSupersolution γ m (G.structuralBound γ m) := by
  intro R
  by_cases h : G.IsProductive R
  · rw [structuralBound_of_isProductive γ m h]
    exact chargedPhiAtShares_apply_le_prodCharge_div γ _ (hm R _).1.ne' (hm R _).2
  · rw [structuralBound_of_not_isProductive γ m h]
    exact le_top

/-- **The structural bound is finite at every productive rule**, at unnormalised shares. -/
theorem structuralBound_lt_top (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {R : V}
    (h : G.IsProductive R) : G.structuralBound γ m R < ⊤ := by
  induction hd : G.depth R using Nat.strong_induction_on generalizing R with
  | _ d ih =>
    rw [structuralBound_of_isProductive γ m h]
    refine ENNReal.div_lt_top ?_ (hm R _).1.ne'
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.sum_ne_top.mpr fun S hS => ?_⟩
    have hS' := G.witnessProduction_spec h (Finsupp.mem_support_iff.mp hS)
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ih _ (hd ▸ hS'.2) hS'.1 rfl).ne

/-- At unnormalised shares the least fixed point lies below the structural bound at every rule
(where the bound is `⊤` off the productive rules). -/
theorem chargedLfp_le_structuralBound (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) :
    G.chargedLfp γ m ≤ G.structuralBound γ m :=
  chargedLfp_le_of_isSupersolution (isSupersolution_structuralBound γ hm)

/-- **The least fixed point is finite at every productive rule**:
`Γ̄_m(R) ≤ bnd_m(R) < ∞`, at unnormalised shares. -/
theorem chargedLfp_le_structuralBound_of_isProductive (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {R : V}
    (h : G.IsProductive R) :
    G.chargedLfp γ m R ≤ G.structuralBound γ m R ∧ G.structuralBound γ m R < ⊤ :=
  ⟨chargedLfp_le_structuralBound γ hm R, structuralBound_lt_top γ hm h⟩

/-- **The least fixed point is finite at every productive rule**, at unnormalised shares and any
charge: a production all of whose references are productive bounds the rule's value. -/
theorem chargedLfp_ne_top_of_isProductive (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {R : V}
    (hR : G.IsProductive R) : G.chargedLfp γ m R ≠ ⊤ :=
  ((chargedLfp_le_structuralBound γ hm R).trans_lt (structuralBound_lt_top γ hm hR)).ne

/-- **The bracket on a productive skeleton**: at unnormalised shares,
`Φ_m(0) ≤ Γ̄_m ≤ bnd_m` with `bnd_m` finite at every rule. -/
theorem chargedLfp_bounds (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (hG : G.Productive) :
    G.chargedPhiAtShares γ m 0 ≤ G.chargedLfp γ m ∧
      G.chargedLfp γ m ≤ G.structuralBound γ m ∧
        ∀ R, G.structuralBound γ m R < ⊤ :=
  ⟨chargedPhiAtShares_zero_le_chargedLfp γ m, chargedLfp_le_structuralBound γ hm,
    fun R => structuralBound_lt_top γ hm (hG R)⟩

/-! ### The gate -/

/-- At a non-productive rule every production references a non-productive rule. -/
theorem exists_not_isProductive_of_not_isProductive {R : V} (hR : ¬ G.IsProductive R)
    (p : G.Production R) : ∃ S, G.mult R p S ≠ 0 ∧ ¬ G.IsProductive S := by
  by_contra h
  push Not at h
  exact hR (IsProductive.step p h)

/-- The production charge is at least its charge plus `x(S)` at every rule
`S` it references. -/
theorem add_le_prodCharge (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞) {R : V}
    {p : G.Production R} {S : V} (hS : G.mult R p S ≠ 0) :
    (γ R p : ℝ≥0∞) + x S ≤ G.prodCharge γ x p := by
  refine add_le_add le_rfl ?_
  calc x S ≤ (G.mult R p S : ℝ≥0∞) * x S :=
        le_mul_of_one_le_left zero_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS)
    _ ≤ ∑ T ∈ (G.mult R p).support, (G.mult R p T : ℝ≥0∞) * x T :=
        Finset.single_le_sum (f := fun T => (G.mult R p T : ℝ≥0∞) * x T)
          (fun _ _ => zero_le) (Finsupp.mem_support_iff.mpr hS)

/-- If every production of `R` has production charge at least `a`, then at shares of share scale at
most one `Φ_m(x)(R) ≥ a`. -/
theorem le_chargedPhiAtShares_of_forall_le (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} {R : V} (hm : G.shareScale m R ≤ 1) {x : V → ℝ≥0∞}
    {a : ℝ≥0∞} (ha : ∀ p : G.Production R, a ≤ G.prodCharge γ x p) :
    a ≤ G.chargedPhiAtShares γ m x R := by
  rw [chargedPhiAtShares_apply, ← inv_inv a]
  refine ENNReal.inv_le_inv.mpr ?_
  calc ∑' p, m R p / G.prodCharge γ x p ≤ ∑' p, m R p * a⁻¹ :=
        ENNReal.tsum_le_tsum fun p => ENNReal.div_le_div_left (ha p) _
    _ = G.shareScale m R * a⁻¹ := by rw [ENNReal.tsum_mul_right, shareScale_apply]
    _ ≤ 1 * a⁻¹ := mul_le_mul_left hm _
    _ = a⁻¹ := one_mul _

/-- **Under a charge floor a supersolution is `∞` at every rule that is not productive**, at shares
of share scale at most one at the rules that are not productive; nothing is asked of the shares at
the productive rules. The infimum over the rules that are not productive gains the floor at each
evaluation. -/
theorem eq_top_of_isSupersolution_of_nonProductiveScale {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : ∀ R, ¬ G.IsProductive R → G.shareScale m R ≤ 1) {y : V → ℝ≥0∞}
    (hy : G.IsSupersolution γ m y) {R : V} (hR : ¬ G.IsProductive R) : y R = ⊤ := by
  obtain ⟨c, hc, hle⟩ := hfl
  set μ := ⨅ S : {S // ¬ G.IsProductive S}, y S
  have hstep : ∀ T, ¬ G.IsProductive T → (c : ℝ≥0∞) + μ ≤ y T := by
    intro T hT
    refine le_trans ?_ (hy T)
    refine le_chargedPhiAtShares_of_forall_le γ (hm T hT) fun p ↦ ?_
    obtain ⟨S, hS, hSp⟩ := exists_not_isProductive_of_not_isProductive hT p
    exact (add_le_add (ENNReal.coe_le_coe.mpr (hle T p)) (iInf_le _ ⟨S, hSp⟩)).trans
      (add_le_prodCharge γ y hS)
  have hμ : (c : ℝ≥0∞) + μ ≤ μ := le_iInf fun S ↦ hstep S.1 S.2
  have htop : μ = ⊤ := by
    by_contra hne
    have h0 : (c : ℝ≥0∞) ≤ 0 :=
      (ENNReal.add_le_add_iff_right hne).mp (by rwa [zero_add])
    exact (ENNReal.coe_pos.mpr hc).not_ge h0
  exact top_le_iff.mp (htop ▸ iInf_le (fun S : {S // ¬ G.IsProductive S} ↦ y S) ⟨R, hR⟩)

/-- **Under a charge floor every supersolution is `⊤` at every non-productive rule**, at shares
of share scale at most one at every rule: the non-productive infimum gains the floor at each
evaluation. -/
theorem eq_top_of_isSupersolution_of_not_isProductive {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : ∀ R, G.shareScale m R ≤ 1) {y : V → ℝ≥0∞} (hy : G.IsSupersolution γ m y) {R : V}
    (hR : ¬ G.IsProductive R) : y R = ⊤ :=
  eq_top_of_isSupersolution_of_nonProductiveScale hfl (fun R _ => hm R) hy hR

/-- **Under a charge floor the least fixed point is `∞` exactly at the rules that are not
productive**, at unnormalised shares of share scale at most one at the rules that are not
productive; any share scale at the productive rules. -/
theorem chargedLfp_eq_top_iff_of_nonProductiveScale {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, ¬ G.IsProductive R → G.shareScale m R ≤ 1) {R : V} :
    G.chargedLfp γ m R = ⊤ ↔ ¬ G.IsProductive R :=
  ⟨fun h hR ↦ chargedLfp_ne_top_of_isProductive γ hm hR h,
    fun hR ↦ eq_top_of_isSupersolution_of_nonProductiveScale hfl hms
      (chargedPhiAtShares_chargedLfp γ m).le hR⟩

/-- **The gate under a charge floor**: at shares of share scale at most one at every rule, a
fixed point finite and positive at every rule exists only on a productive skeleton. -/
theorem IsSolvedCharge.productive_of_hasChargeFloor {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m x)
    (hfl : G.HasChargeFloor γ) (hm : ∀ R, G.shareScale m R ≤ 1) : G.Productive := fun R => by
  by_contra hR
  exact h.ne_top R (eq_top_of_isSupersolution_of_not_isProductive hfl hm h.fixed.le hR)

/-- **On finitely many rules a supersolution is `∞` at every rule that is not productive**, at a
positive charge and unnormalised shares of share scale at most one at the rules that are not
productive, when it is positive there; no charge floor, nothing asked of the shares at the
productive rules. At the least value among those rules every production gains a positive charge
over it. -/
theorem eq_top_of_isSupersolution_of_nonProductiveScale_of_finite [Finite V]
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hs : ∀ R, ¬ G.IsProductive R → G.shareScale m R ≤ 1) {y : V → ℝ≥0∞}
    (hy : G.IsSupersolution γ m y) (hpos : ∀ S, ¬ G.IsProductive S → 0 < y S) {R₁ : V}
    (hR₁ : ¬ G.IsProductive R₁) : y R₁ = ⊤ := by
  classical
  have := Fintype.ofFinite V
  have hne : (Finset.univ.filter fun S ↦ ¬ G.IsProductive S).Nonempty :=
    ⟨R₁, Finset.mem_filter.mpr ⟨Finset.mem_univ R₁, hR₁⟩⟩
  obtain ⟨R, hRmem, hmin⟩ := Finset.exists_min_image _ y hne
  have hR := (Finset.mem_filter.mp hRmem).2
  by_contra hR₁t
  set μ := y R
  have hμt : μ ≠ ⊤ := ne_top_of_le_ne_top hR₁t
    (hmin R₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ R₁, hR₁⟩))
  have hμ0 : μ ≠ 0 := (hpos R hR).ne'
  have hle : ∀ p : G.Production R, (γ R p : ℝ≥0∞) + μ ≤ G.prodCharge γ y p := fun p ↦ by
    obtain ⟨S, hS, hSp⟩ := exists_not_isProductive_of_not_isProductive hR p
    exact (add_le_add le_rfl
      (hmin S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSp⟩))).trans (add_le_prodCharge γ y hS)
  obtain ⟨p₀⟩ := G.nonempty R
  have hlt : ∑' p, m R p / G.prodCharge γ y p < μ⁻¹ := by
    calc ∑' p, m R p / G.prodCharge γ y p ≤ ∑' p, m R p / ((γ R p : ℝ≥0∞) + μ) :=
          ENNReal.tsum_le_tsum fun p ↦ ENNReal.div_le_div_left (hle p) _
      _ < ∑' p, m R p / μ := by
          refine ENNReal.tsum_lt_tsum (i := p₀) ?_
            (fun p ↦ ENNReal.div_le_div_left le_add_self _) ?_
          · refine ne_top_of_le_ne_top ?_
              (ENNReal.tsum_le_tsum fun p ↦ ENNReal.div_le_div_left le_add_self _)
            simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
            exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (hs R hR))
              (ENNReal.inv_ne_top.mpr hμ0)
          · refine ENNReal.div_lt_div_left (hm R p₀).1.ne' (hm R p₀).2 ?_
            rw [add_comm]
            exact ENNReal.lt_add_right hμt (ENNReal.coe_ne_zero.mpr (hγ R p₀).ne')
      _ = G.shareScale m R * μ⁻¹ := by
          simp only [div_eq_mul_inv, ENNReal.tsum_mul_right, shareScale_apply]
      _ ≤ μ⁻¹ := by
          calc G.shareScale m R * μ⁻¹ ≤ 1 * μ⁻¹ := mul_le_mul_left (hs R hR) _
            _ = μ⁻¹ := one_mul _
  have hgt : μ < G.chargedPhiAtShares γ m y R := by
    rw [chargedPhiAtShares_apply, ← inv_inv μ]
    exact ENNReal.inv_lt_inv.mpr hlt
  exact lt_irrefl _ (hgt.trans_le (hy R))

/-- **On finitely many rules a finite positive supersolution certifies a productive skeleton**, at a
positive charge and unnormalised shares of share scale at most one at the rules that are not
productive; any share scale at the productive rules, no charge floor. -/
theorem productive_of_isSupersolution_of_finite [Finite V] {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hs : ∀ R, ¬ G.IsProductive R → G.shareScale m R ≤ 1) {y : V → ℝ≥0∞}
    (hy : G.IsSupersolution γ m y) (hfin : ∀ S, y S ≠ ⊤) (hpos : ∀ S, 0 < y S) :
    G.Productive := fun R ↦ by
  by_contra hR
  exact hfin R (eq_top_of_isSupersolution_of_nonProductiveScale_of_finite hγ hm hs hy
    (fun S _ ↦ hpos S) hR)

/-- **The gate on finitely many rules**: at a positive charge and unnormalised shares of share
scale at most one at every rule, a fixed point finite and positive at every rule exists only on
a productive skeleton; no charge floor. -/
theorem IsSolvedCharge.productive_of_finite [Finite V] {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m x)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hs : ∀ R, G.shareScale m R ≤ 1) : G.Productive :=
  productive_of_isSupersolution_of_finite hγ hm (fun R _ => hs R) h.fixed.le h.ne_top h.pos

/-! ### Positivity -/

/-- **Positivity of the least fixed point at a rule** is the convergence of the rule's series at
it: `Γ̄_m(R) > 0` iff `Σ_p m_p/γ_{Γ̄_m}(p) < ∞`. -/
theorem chargedLfp_pos_iff (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    0 < G.chargedLfp γ m R ↔
      ∑' p, m R p / G.prodCharge γ (G.chargedLfp γ m) p ≠ ⊤ := by
  conv_lhs => rw [← chargedPhiAtShares_chargedLfp γ m]
  rw [chargedPhiAtShares_apply, ENNReal.inv_pos]

/-- **Under (RF) the least fixed point is positive at every rule**: it lies above the rule floor,
which (RF) makes positive. -/
theorem chargedLfp_pos {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hRF : G.HasPositiveRuleFloor γ m) (R : V) :
    0 < G.chargedLfp γ m R :=
  ((hasPositiveRuleFloor_iff γ m).mp hRF R).trans_le
    (chargedPhiAtShares_zero_le_chargedLfp γ m R)

/-- **The positive rule floor (RF) on a skeleton with finitely many productions at every rule**: at
a positive charge and finite shares, every rule's series over its productions `Σ_p m_p/γ(p)` is a
finite sum of finite terms. -/
theorem hasPositiveRuleFloor_of_hasFiniteProductions (hG : G.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : ∀ R p, m R p ≠ ⊤) : G.HasPositiveRuleFloor γ m := by
  intro R
  have := hG R
  have := Fintype.ofFinite (G.Production R)
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun p _ =>
    ENNReal.div_ne_top (hm R p) (ENNReal.coe_ne_zero.mpr (hγ R p).ne')

/-! ### The rule floor in place of the least charge -/

/-- **The rule floor dominates the least charge**: at shares of share scale at most one,
`γ_min ≤ Φ_m(x)(R)` at every vector, and in particular `γ_min ≤ Φ_m(0)(R)`. -/
theorem leastCharge_le_chargedPhiAtShares (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} {R : V} (hm : G.shareScale m R ≤ 1) (x : V → ℝ≥0∞) :
    G.leastCharge γ ≤ G.chargedPhiAtShares γ m x R :=
  le_chargedPhiAtShares_of_forall_le γ hm fun p =>
    (leastCharge_le γ R p).trans (le_prodCharge γ x p)

/-- **The rule floor in place of the row floor**: wherever `x(R)` is at least the rule floor
`Φ_m(0)(R)` (at every supersolution, in particular at every fixed point), the pricing output of a
production of `R` is at least `m_p Φ_m(0)(R)/γ_x(p)`. -/
theorem mul_chargedPhiAtShares_zero_div_le_pricingOutput (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞} {R : V}
    (hx : G.chargedPhiAtShares γ m 0 R ≤ x R) (p : G.Production R) :
    m R p * G.chargedPhiAtShares γ m 0 R / G.prodCharge γ x p ≤ G.pricingOutput γ m x R p := by
  rw [pricingOutput_apply]
  gcongr

end CountableSkeleton

end PricedGrammars

end
