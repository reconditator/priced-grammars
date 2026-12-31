/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ShareTransferMonotonicity
import PricedGrammars.Countable.SolvedChargeComparison

/-!
# Comparison at infinity for solved charges

On a countable skeleton, at a positive charge and unnormalised shares, a solved charge is decided by
its behaviour outside finite sets of rules. If a subsolution `u`, finite at every rule, and a
supersolution `v`, positive at every rule, satisfy `a·u ≤ v` (with `a ≤ 1`) at every rule outside a
finite set, then `a·u ≤ v` at every rule. Read at two solved charges: a comparison that holds
outside finitely many rules holds at every rule. Consequences: the largest ratio of two solved
charges, capped below by one, is read at infinity; two solved charges that agree at infinity are
equal; a positive subsolution below a finite supersolution, agreeing with it at infinity, brackets
exactly one solved charge.

## Main definitions

* `AgreeAtInfinity x y` — for every `a < 1`, outside a finite set of rules `a·x ≤ y` and
  `a·y ≤ x`.

## Main results

* `CountableSkeleton.smul_add_smul_chargedPhiAtShares_zero_le` — a global comparison `a·u ≤ v`
  of a subsolution and a supersolution, `a ≤ 1`, improves to `a·u + (1 − a)·Φ_m(0) ≤ v`;
  unnormalised shares, no hypothesis on the charge.
* `CountableSkeleton.mul_le_of_eventually_mul_le` — comparison at infinity: `u` a subsolution
  finite at every rule, `v` a supersolution positive at every rule, `a ≤ 1`, every rule with a
  production of positive charge, unnormalised shares; `a·u ≤ v` outside a finite set gives
  `a·u ≤ v` at every rule.
* `CountableSkeleton.IsSolvedCharge.smul_add_smul_chargedPhiAtShares_zero_le_of_eventually` — the
  same for two solved charges at a positive charge, with the improvement by `(1 − a)·Φ_m(0)`.
* `CountableSkeleton.le_of_forall_eventually_mul_le` — if for every `a < 1` the comparison
  `a·u ≤ v` holds outside a finite set, then `u ≤ v`.
* `CountableSkeleton.IsSolvedCharge.max_one_iSup_div_eq` — for two solved charges at a positive
  charge, `max 1 (sup_R x'(R)/x(R)) = max 1 (limsup at infinity of x'/x)`.
* `CountableSkeleton.IsSolvedCharge.eq_of_agreeAtInfinity`,
  `CountableSkeleton.IsSolvedCharge.eq_of_tendsto_div` — two solved charges at a positive charge
  that agree at infinity (in particular, whose ratio tends to one along the rules) are equal.
* `CountableSkeleton.existsUnique_isSolvedCharge_between` — a positive subsolution `u` below a
  finite supersolution `v`, agreeing with it at infinity, brackets exactly one solved charge, at a
  positive charge and unnormalised shares. The existence half, with no hypothesis on the charge or
  the shares, is `CountableSkeleton.exists_isSolvedCharge_of_isSubsolution_le`.

## Modeling decisions

* "Outside a finite set of rules" is the cofinite filter `Filter.cofinite` on the rules; a
  statement `∀ᶠ R in Filter.cofinite, P R` says that `P` fails at finitely many rules only.
* Vectors live in `[0, ∞]^V` (`ℝ≥0∞`); the charged operator is `chargedPhiAtShares`, subsolutions
  and supersolutions are the library's `IsSubsolution` and `IsSupersolution`.
* The comparison asks, at every rule, for one production of positive charge; a charge positive on
  every production gives it. It is used at the rule where the ratio `v/u` is least on the finite
  set, through the strict inequality `Φ_m(C·y) < C·Φ_m(y)` for `C > 1`
  (`chargedPhiAtShares_smul_lt`).
* The largest ratio is compared after a cap below by one: the comparison only moves factors
  `a ≤ 1`, and on an empty set of rules the supremum is zero.

## Scope

* The comparison at infinity is one-sided at a time and says that the behaviour at infinity
  decides, not which behaviours at infinity occur.
* Uniqueness between a subsolution and a supersolution is stated at a positive charge and
  unnormalised shares.
* The bare form "the largest ratio is one or its lim sup at infinity" is not claimed; only the
  form capped below by one is proved.
* Nothing is said here about where solved charges exist, about the least or the greatest fixed
  point, or about the probability that a walk stops.

## Tags

countable skeleton, solved charge, subsolution, supersolution, comparison at infinity, cofinite
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

/-- Two vectors **agree at infinity** when for every factor `a < 1` the comparisons `a·x ≤ y` and
`a·y ≤ x` hold at every rule outside a finite set. -/
def AgreeAtInfinity {V : Type*} (x y : V → ℝ≥0∞) : Prop :=
  ∀ a : ℝ≥0∞, a < 1 → ∀ᶠ R in Filter.cofinite, a * x R ≤ y R ∧ a * y R ≤ x R

/-- Agreement at infinity is symmetric. -/
theorem AgreeAtInfinity.symm {V : Type*} {x y : V → ℝ≥0∞} (h : AgreeAtInfinity x y) :
    AgreeAtInfinity y x :=
  fun a ha ↦ (h a ha).mono fun _ hR ↦ ⟨hR.2, hR.1⟩

/-- Two vectors whose ratio tends to one along the rules agree at infinity, when the denominator
is positive and finite at every rule. -/
theorem agreeAtInfinity_of_tendsto_div {V : Type*} {x y : V → ℝ≥0∞} (hy0 : ∀ R, y R ≠ 0)
    (hyt : ∀ R, y R ≠ ⊤) (h : Tendsto (fun R ↦ x R / y R) Filter.cofinite (𝓝 1)) :
    AgreeAtInfinity x y := by
  intro a ha
  rcases eq_or_ne a 0 with rfl | ha0
  · exact Eventually.of_forall fun R ↦ by simp
  have hlow : ∀ᶠ R in Filter.cofinite, a < x R / y R := h.eventually (lt_mem_nhds ha)
  have hup : ∀ᶠ R in Filter.cofinite, x R / y R < a⁻¹ :=
    h.eventually (gt_mem_nhds (ENNReal.one_lt_inv.mpr ha))
  filter_upwards [hlow, hup] with R hl hu
  refine ⟨?_, ENNReal.mul_le_of_le_div hl.le⟩
  have h1 : x R ≤ a⁻¹ * y R := (ENNReal.div_le_iff (hy0 R) (hyt R)).mp hu.le
  calc a * x R ≤ a * (a⁻¹ * y R) := mul_le_mul' le_rfl h1
    _ = y R := by rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 (ha.trans ENNReal.one_lt_top).ne,
        one_mul]

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- A global comparison `a·u ≤ v` of a subsolution and a supersolution at unnormalised shares `m`,
`a ≤ 1`, improves itself by `(1 − a)·Φ_m(0)` at every rule. -/
theorem smul_add_smul_chargedPhiAtShares_zero_le (hm : G.IsUnnormalizedShares m)
    {u v : V → ℝ≥0∞} (hu : G.IsSubsolution γ m u) (hv : G.IsSupersolution γ m v) {a : ℝ≥0∞}
    (ha : a ≤ 1) (h : a • u ≤ v) : a • u + (1 - a) • G.chargedPhiAtShares γ m 0 ≤ v :=
  calc a • u + (1 - a) • G.chargedPhiAtShares γ m 0
      ≤ a • G.chargedPhiAtShares γ m u + (1 - a) • G.chargedPhiAtShares γ m 0 := by
        gcongr; exact hu
    _ ≤ G.chargedPhiAtShares γ m (a • u) := chargedPhiAtShares_smul_concave γ hm ha u
    _ ≤ G.chargedPhiAtShares γ m v := (G.chargedPhiAtShares γ m).monotone h
    _ ≤ v := hv

/-- At unnormalised shares, a factor `0 < b < 1` and a vector finite at every rule, the charged
operator at `b·y` exceeds `b` times its value at `y` strictly, at a rule with a production of
positive charge where `Φ_m(b·y)` is positive. -/
theorem mul_chargedPhiAtShares_lt_smul (hm : G.IsUnnormalizedShares m) {y : V → ℝ≥0∞}
    (hy : ∀ S, y S ≠ ⊤) {b : ℝ≥0∞} (hb0 : b ≠ 0) (hb1 : b < 1) {R : V} {q : G.Production R}
    (hγq : 0 < γ R q) (hpos : 0 < G.chargedPhiAtShares γ m (b • y) R) :
    b * G.chargedPhiAtShares γ m y R < G.chargedPhiAtShares γ m (b • y) R := by
  have hbt : b ≠ ⊤ := (hb1.trans ENNReal.one_lt_top).ne
  set C : ℝ≥0 := b⁻¹.toNNReal with hC
  have hCe : (C : ℝ≥0∞) = b⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hb0)
  have hC1 : 1 < C := by
    rw [← ENNReal.coe_lt_coe, hCe, ENNReal.coe_one]
    exact ENNReal.one_lt_inv.mpr hb1
  have hby : ∀ S, (b • y) S ≠ ⊤ := fun S ↦ ENNReal.mul_ne_top hbt (hy S)
  have key := chargedPhiAtShares_smul_lt hm hby hC1 hγq hpos
  have hCy : (C : ℝ≥0∞) • b • y = y := by
    rw [hCe, smul_smul, ENNReal.inv_mul_cancel hb0 hbt, one_smul]
  rw [hCy, hCe] at key
  rw [mul_comm]
  rwa [← ENNReal.lt_div_iff_mul_lt (Or.inl hb0) (Or.inl hbt), ENNReal.div_eq_inv_mul]

/-- **Comparison at infinity.** Let `u` be a subsolution finite at every rule and `v` a
supersolution positive at every rule, at unnormalised shares and a charge with a production of
positive charge at every rule. If `a·u ≤ v` (with `a ≤ 1`) at every rule outside a finite set,
then `a·u ≤ v` at every rule. -/
theorem mul_le_of_eventually_mul_le (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) {u v : V → ℝ≥0∞} (hu : G.IsSubsolution γ m u)
    (hut : ∀ R, u R ≠ ⊤) (hv : G.IsSupersolution γ m v) (hv0 : ∀ R, v R ≠ 0) {a : ℝ≥0∞}
    (ha : a ≤ 1) (h : ∀ᶠ R in Filter.cofinite, a * u R ≤ v R) : ∀ R, a * u R ≤ v R := by
  classical
  have hfin : {R | ¬ a * u R ≤ v R}.Finite := Filter.eventually_cofinite.mp h
  set F : Finset V := hfin.toFinset
  have hF : ∀ R, R ∉ F → a * u R ≤ v R := fun R hR ↦ by
    simpa [F, Set.Finite.mem_toFinset] using hR
  set I : ℝ≥0∞ := F.inf fun R ↦ v R / u R with hI
  set b : ℝ≥0∞ := min a I with hb
  have hbv : b • u ≤ v := by
    intro R
    by_cases hR : R ∈ F
    · exact ENNReal.mul_le_of_le_div ((min_le_right _ _).trans (Finset.inf_le hR))
    · exact (mul_le_mul' (min_le_left a I) le_rfl).trans (hF R hR)
  rcases eq_or_lt_of_le (min_le_left a I) with hba | hba
  · intro R
    have h7 : b * u R ≤ v R := hbv R
    rwa [hb, hba] at h7
  exfalso
  have hIa : I < a := by
    rcases min_lt_iff.mp hba with h' | h'
    · exact absurd h' (lt_irrefl _)
    · exact h'
  have hbI : b = I := min_eq_right hIa.le
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · rw [hI, hFe, Finset.inf_empty] at hIa
    exact not_top_lt hIa
  obtain ⟨R, -, hR⟩ := Finset.exists_mem_eq_inf F hFne fun R ↦ v R / u R
  have hb1 : b < 1 := hbI ▸ hIa.trans_le ha
  have hbR : b = v R / u R := hbI.trans hR
  have huR0 : u R ≠ 0 := by
    intro h0
    rw [h0, ENNReal.div_zero (hv0 R)] at hbR
    exact (hbR ▸ hb1).not_ge le_top
  have hb0 : b ≠ 0 := by
    rw [hbR]
    exact (ENNReal.div_pos (hv0 R) (hut R)).ne'
  have hbuR : b * u R = v R := by
    rw [hbR]
    exact ENNReal.div_mul_cancel huR0 (hut R)
  have hlow : b * u R ≤ G.chargedPhiAtShares γ m (b • u) R := by
    calc b * u R ≤ b * G.chargedPhiAtShares γ m u R := mul_le_mul' le_rfl (hu R)
      _ ≤ _ := by
        have := chargedPhiAtShares_smul_concave γ hm hb1.le u R
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        exact le_trans le_self_add this
  have hpos : 0 < G.chargedPhiAtShares γ m (b • u) R :=
    lt_of_lt_of_le (by rw [hbuR]; exact pos_iff_ne_zero.mpr (hv0 R)) hlow
  obtain ⟨q, hq⟩ := hγ R
  have hstrict := mul_chargedPhiAtShares_lt_smul hm hut hb0 hb1 hq hpos
  have : v R < v R :=
    calc v R = b * u R := hbuR.symm
      _ ≤ b * G.chargedPhiAtShares γ m u R := mul_le_mul' le_rfl (hu R)
      _ < G.chargedPhiAtShares γ m (b • u) R := hstrict
      _ ≤ G.chargedPhiAtShares γ m v R := (G.chargedPhiAtShares γ m).monotone hbv R
      _ ≤ v R := hv R
  exact lt_irrefl _ this

/-- At a positive charge every rule has a production of positive charge. -/
theorem exists_pos_of_isPositiveCharge (hγ : G.IsPositiveCharge γ) (R : V) :
    ∃ q : G.Production R, 0 < γ R q :=
  let ⟨q⟩ := G.nonempty R
  ⟨q, hγ R q⟩

/-- **Comparison at infinity for two solved charges.** At a positive charge and unnormalised
shares, if `a·x' ≤ x` (with `a ≤ 1`) at every rule outside a finite set, then
`a·x' + (1 − a)·Φ_m(0) ≤ x` at every rule. -/
theorem IsSolvedCharge.smul_add_smul_chargedPhiAtShares_zero_le_of_eventually
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x x' : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x') {a : ℝ≥0∞} (ha : a ≤ 1)
    (h : ∀ᶠ R in Filter.cofinite, a * x' R ≤ x R) :
    a • x' + (1 - a) • G.chargedPhiAtShares γ m 0 ≤ x :=
  smul_add_smul_chargedPhiAtShares_zero_le hm hx'.fixed.ge hx.fixed.le ha
    (mul_le_of_eventually_mul_le (exists_pos_of_isPositiveCharge hγ) hm hx'.fixed.ge hx'.ne_top
      hx.fixed.le (fun R ↦ (hx.pos R).ne') ha h)

/-- If for every `a < 1` the comparison `a·u ≤ v` holds outside a finite set of rules, then `u ≤ v`:
at unnormalised shares and a charge with a production of positive charge at every rule, for a
subsolution `u` finite at every rule and a supersolution `v` positive at every rule. -/
theorem le_of_forall_eventually_mul_le (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) {u v : V → ℝ≥0∞} (hu : G.IsSubsolution γ m u)
    (hut : ∀ R, u R ≠ ⊤) (hv : G.IsSupersolution γ m v) (hv0 : ∀ R, v R ≠ 0)
    (h : ∀ a : ℝ≥0∞, a < 1 → ∀ᶠ R in Filter.cofinite, a * u R ≤ v R) : u ≤ v := fun R ↦
  ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦
    mul_le_of_eventually_mul_le hγ hm hu hut hv hv0 ha.le (h a ha) R

/-- **Two solved charges that agree at infinity are equal**, at a positive charge and
unnormalised shares. -/
theorem IsSolvedCharge.eq_of_agreeAtInfinity (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x y : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hy : G.IsSolvedCharge γ m y) (h : AgreeAtInfinity x y) : x = y :=
  le_antisymm
    (le_of_forall_eventually_mul_le (exists_pos_of_isPositiveCharge hγ) hm hx.fixed.ge hx.ne_top
      hy.fixed.le (fun R ↦ (hy.pos R).ne') fun a ha ↦ (h a ha).mono fun _ hR ↦ hR.1)
    (le_of_forall_eventually_mul_le (exists_pos_of_isPositiveCharge hγ) hm hy.fixed.ge hy.ne_top
      hx.fixed.le (fun R ↦ (hx.pos R).ne') fun a ha ↦ (h a ha).mono fun _ hR ↦ hR.2)

/-- **Two solved charges whose ratio tends to one along the rules are equal**, at a positive
charge and unnormalised shares. -/
theorem IsSolvedCharge.eq_of_tendsto_div (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hx' : G.IsSolvedCharge γ m x')
    (h : Tendsto (fun R ↦ x' R / x R) Filter.cofinite (𝓝 1)) : x' = x :=
  hx'.eq_of_agreeAtInfinity hγ hm hx
    (agreeAtInfinity_of_tendsto_div (fun R ↦ (hx.pos R).ne') hx.ne_top h)

/-- **The largest ratio of two solved charges is read at infinity**: at a positive charge and
unnormalised shares, `max 1 (sup_R x'(R)/x(R))` equals `max 1` of the lim sup of `x'/x` outside
finite sets of rules. -/
theorem IsSolvedCharge.max_one_iSup_div_eq (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hx' : G.IsSolvedCharge γ m x') :
    max 1 (⨆ R, x' R / x R) = max 1 (limsup (fun R ↦ x' R / x R) Filter.cofinite) := by
  refine le_antisymm (max_le (le_max_left _ _) ?_)
    (max_le_max le_rfl (limsup_le_iSup (f := Filter.cofinite)))
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ iSup_le fun R ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hct
  · exact le_top
  have hc1 : 1 < c := (le_max_left _ _).trans_lt hc
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc1).ne'
  have hev : ∀ᶠ R in Filter.cofinite, x' R / x R < c :=
    eventually_lt_of_limsup_lt ((le_max_right _ _).trans_lt hc)
  have hcomp := mul_le_of_eventually_mul_le (exists_pos_of_isPositiveCharge hγ) hm hx'.fixed.ge
    hx'.ne_top hx.fixed.le (fun R ↦ (hx.pos R).ne') (ENNReal.inv_le_one.mpr hc1.le)
    (hev.mono fun S hS ↦ (ENNReal.inv_mul_le_iff hc0 hct).mpr
      ((ENNReal.div_le_iff (hx.pos S).ne' (hx.ne_top S)).mp hS.le)) R
  exact (ENNReal.div_le_iff (hx.pos R).ne' (hx.ne_top R)).mpr
    ((ENNReal.inv_mul_le_iff hc0 hct).mp hcomp)

/-- **Exactly one solved charge between a subsolution and a supersolution that agree at
infinity.** A subsolution `u`, positive at every rule, below a supersolution `v`, finite at every
rule, at a positive charge and unnormalised shares: if `u` and `v` agree at infinity, exactly one
solved charge `x` satisfies `u ≤ x ≤ v`. -/
theorem existsUnique_isSolvedCharge_between (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {u v : V → ℝ≥0∞} (hu : G.IsSubsolution γ m u)
    (hu0 : ∀ R, 0 < u R) (hv : G.IsSupersolution γ m v) (huv : u ≤ v) (hvt : ∀ R, v R ≠ ⊤)
    (hagree : AgreeAtInfinity u v) : ∃! x, G.IsSolvedCharge γ m x ∧ u ≤ x ∧ x ≤ v := by
  obtain ⟨x, hx, hux, hxv⟩ := exists_isSolvedCharge_of_isSubsolution_le hu hu0 hv huv hvt
  refine ⟨x, ⟨hx, hux, hxv⟩, ?_⟩
  have key : ∀ {z z' : V → ℝ≥0∞}, G.IsSolvedCharge γ m z → G.IsSolvedCharge γ m z' →
      u ≤ z → z' ≤ v → z' ≤ z := fun {z z'} hz hz' huz hz'v ↦
    le_of_forall_eventually_mul_le (exists_pos_of_isPositiveCharge hγ) hm hz'.fixed.ge
      hz'.ne_top hz.fixed.le (fun R ↦ (hz.pos R).ne') fun a ha ↦ (hagree a ha).mono
        fun R hR ↦ (mul_le_mul' le_rfl (hz'v R)).trans (hR.2.trans (huz R))
  rintro y ⟨hy, huy, hyv⟩
  exact le_antisymm (key hx hy hux hyv) (key hy hx huy hxv)

end CountableSkeleton

end PricedGrammars
