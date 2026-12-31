/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Convex.Basic
public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.ReadOff
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.BoundedChargeProfiles
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PricingMap

/-!
# The certified share sets: convexity, assembly, local absorption

At a vector `y`, the certified share set `𝔈_y` (`CountableSkeleton.certifiedShareSet`) is the set of
share profiles whose charged operator lowers `y`, `Φ_sp(y) ≤ y`; equivalently
`Σ_p sp_p/γ_y(p) ≥ 1/y(R)` at every rule, a condition linear in the shares and read rule by rule. So
`𝔈_y` is convex and closed under per-rule assembly, its members are priced below `y`, and at a
bounded `y` they are bounded-charge profiles, hence exact with a spine killed at a positive rate
under a charge floor. Under a charge floor the bounded-charge profiles are the union of the
certified share sets. The module also proves local absorption: damping any shares toward a profile
of bounded charge, with a coefficient above `1 − γ_min/sup Γ̄`, keeps the least fixed point within a
constant multiple of the profile's.

## Main results

* `CountableSkeleton.convex_setOf_isShareProfile`, `CountableSkeleton.isShareProfile_rowAssembly`
  — the share profiles are convex and closed under per-rule assembly.
* `CountableSkeleton.convex_certifiedShareSet`,
  `CountableSkeleton.rowAssembly_mem_certifiedShareSet` — `𝔈_y` is convex (mixtures of two
  members are members) and closed under per-rule assembly, at every `y`.
* `CountableSkeleton.chargedLfp_le_of_mem_certifiedShareSet` — `sp ∈ 𝔈_y` gives
  `Γ̄_sp ≤ y`, at every `y`.
* `CountableSkeleton.harmonicPart_eq_zero_of_mem_certifiedShareSet` — under a charge floor,
  `sp ∈ 𝔈_y` with `y` bounded gives zero harmonic part.
* `CountableSkeleton.leastCharge_div_le_leastSpineKilling_of_mem_certifiedShareSet` — under a
  charge floor, `sp ∈ 𝔈_y` gives a spine killed at rate at least `γ_min/sup y`.
* `CountableSkeleton.certifiedShareSet_subset_smul` — `𝔈_y ⊆ 𝔈_{t·y}` for `t ≥ 1`.
* `CountableSkeleton.boundedChargeProfiles_eq_iUnion_certifiedShareSet` — under a charge floor,
  the bounded-charge profiles are the union of `𝔈_y` over the positive `y` bounded over the
  rules.
* `CountableSkeleton.smul_add_smul_mem_certifiedShareSet_iff` — under a charge floor, for
  `sp ∈ 𝔈_y` and a share profile `sp⁰`, every damping `a·sp⁰ + (1 − a)·sp` with `0 < a < 1` is
  in `𝔈_y` iff `sp⁰ ∈ 𝔈_y`.
* `CountableSkeleton.chargedLfp_smul_add_smul_le` — local absorption: for a share
  profile `sp⁰` with `Γ̄₁ = sup Γ̄_{sp⁰} < ∞` and `1 − γ_min/Γ̄₁ < λ ≤ 1`, every
  `λ·sp⁰ + (1 − λ)·sp` has `Γ̄ ≤ (1 + t)·Γ̄_{sp⁰}`, `t = (1 − λ)/(λ − (1 − γ_min/Γ̄₁))`.
* `CountableSkeleton.convex_setOf_le_witness`, `CountableSkeleton.rowAssembly_le_witness` — for
  fixed witness productions and share floor, the witness-production condition on the shares is
  convex and closed under per-rule assembly.

## Modeling decisions

* **Mixtures with coefficients in `[0, ∞]`.** Convexity is Mathlib's `Convex ℝ≥0∞`: coefficients
  `a, b` in `[0, ∞]` with `a + b = 1`. Damping toward `sp⁰` with coefficient `λ` is the mixture
  `λ·sp⁰ + (1 − λ)·sp`, with `1 − λ` a truncated difference.
* **Per-rule assembly** takes the row of rule `R` from the member `m (a R)` of a family indexed by
  any type.
* **No hypothesis on `y` where none is needed.** Convexity, assembly, the bound `Γ̄_sp ≤ y` and
  the monotonicity in `t` hold at every `y ∈ [0, ∞]^V`; boundedness of `y` is assumed where it is
  used, and positivity of `y` only in the union.
* **Local absorption needs no floor as a hypothesis**: `1 − γ_min/Γ̄₁ < λ ≤ 1` forces
  `γ_min > 0`. The damped shares `sp` are arbitrary.
* The scale `t` in `t·y` is a nonnegative real.

## Scope

* The damping characterisation quantifies over the open interval `0 < a < 1`; at `a = 1` the
  damping is `sp⁰` itself.
* Per-rule assembly of bounded-charge profiles is not treated here; no topology on profiles is
  defined.
* Local absorption is an upper bound only.

## Tags

countable skeleton, certified share set, bounded-charge profile, convexity, per-rule assembly,
local absorption, damping
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Share profiles: mixtures and per-rule assembly -/

/-- **The share profiles form a convex set**: a mixture `a·sp + b·sp′` with `a + b = 1` of two
share profiles is a share profile. -/
theorem convex_setOf_isShareProfile : Convex ℝ≥0∞ {m : ∀ R, G.Production R → ℝ≥0∞ |
    G.IsShareProfile m} := by
  intro m hm m' hm' a b _ _ hab
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  refine ⟨fun R p => ⟨?_, ?_⟩, fun R => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne a 0 with h0 | h0
    · rw [h0, zero_add] at hab
      rw [h0, zero_mul, zero_add, hab, one_mul]
      exact (hm'.1 R p).1
    · exact (ENNReal.mul_pos h0 (hm.1 R p).1.ne').trans_le le_self_add
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ha (hm.1 R p).2,
      ENNReal.mul_ne_top hb (hm'.1 R p).2⟩
  · simp only [shareScale_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← shareScale_apply,
      ← shareScale_apply, hm.2 R, hm'.2 R, mul_one, mul_one, hab]

/-- **Share profiles are closed under per-rule assembly**: taking the row of every rule `R` from
the share profile `m (a R)` of a family gives a share profile. -/
theorem isShareProfile_rowAssembly {ι : Type*} {m : ι → ∀ R, G.Production R → ℝ≥0∞}
    (a : V → ι) (hm : ∀ i, G.IsShareProfile (m i)) :
    G.IsShareProfile fun R p => m (a R) R p :=
  ⟨fun R p => (hm (a R)).1 R p, fun R => (hm (a R)).2 R⟩

/-! ### The certified share sets -/

/-- **A certified share set is convex**: a mixture `a·sp + b·sp′` with `a + b = 1` of two members
of `𝔈_y` is a member of `𝔈_y`, at every vector `y`. -/
theorem convex_certifiedShareSet (γ : ∀ R, G.Production R → ℝ≥0) (y : V → ℝ≥0∞) :
    Convex ℝ≥0∞ (G.certifiedShareSet γ y) := by
  intro m hm m' hm' a b ha hb hab
  rw [mem_certifiedShareSet_iff] at hm hm' ⊢
  refine ⟨convex_setOf_isShareProfile hm.1 hm'.1 ha hb hab, fun R => ?_⟩
  calc (y R)⁻¹ = a * (y R)⁻¹ + b * (y R)⁻¹ := by rw [← add_mul, hab, one_mul]
    _ ≤ a * ∑' p, m R p / G.prodCharge γ y p + b * ∑' p, m' R p / G.prodCharge γ y p := by
        gcongr
        exacts [hm.2 R, hm'.2 R]
    _ = ∑' p, (a • m + b • m') R p / G.prodCharge γ y p := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
        refine tsum_congr fun p => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ENNReal.add_div, mul_div_assoc]

/-- **A certified share set is closed under per-rule assembly**: taking the row of every rule `R`
from the member `m (a R)` of `𝔈_y` gives a member of `𝔈_y`. -/
theorem rowAssembly_mem_certifiedShareSet {γ : ∀ R, G.Production R → ℝ≥0} {y : V → ℝ≥0∞}
    {ι : Type*} {m : ι → ∀ R, G.Production R → ℝ≥0∞} (a : V → ι)
    (hm : ∀ i, m i ∈ G.certifiedShareSet γ y) :
    (fun R p => m (a R) R p) ∈ G.certifiedShareSet γ y :=
  ⟨isShareProfile_rowAssembly a fun i => (hm i).1, fun R => (hm (a R)).2 R⟩

/-- **A member of a certified share set is priced below the certificate**: `sp ∈ 𝔈_y` gives
`Γ̄_sp ≤ y`. -/
theorem chargedLfp_le_of_mem_certifiedShareSet {γ : ∀ R, G.Production R → ℝ≥0}
    {y : V → ℝ≥0∞} {m : ∀ R, G.Production R → ℝ≥0∞} (hm : m ∈ G.certifiedShareSet γ y) :
    G.chargedLfp γ m ≤ y :=
  chargedLfp_le_of_isSupersolution hm.2

/-- A member of the certified share set of a vector bounded over the rules is a bounded-charge
profile. -/
theorem mem_boundedChargeProfiles_of_mem_certifiedShareSet {γ : ∀ R, G.Production R → ℝ≥0}
    {y : V → ℝ≥0∞} (hy : ⨆ R, y R ≠ ⊤) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : m ∈ G.certifiedShareSet γ y) : m ∈ G.boundedChargeProfiles γ :=
  ⟨hm.1, (iSup_mono (chargedLfp_le_of_mem_certifiedShareSet hm)).trans_lt
    (lt_top_iff_ne_top.mpr hy)⟩

/-- **A member of a certified share set at a bounded vector is exact** under a charge floor: its
harmonic part vanishes. -/
theorem harmonicPart_eq_zero_of_mem_certifiedShareSet {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {y : V → ℝ≥0∞} (hy : ⨆ R, y R ≠ ⊤)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : m ∈ G.certifiedShareSet γ y) :
    G.harmonicPart γ m (G.chargedLfp γ m) = 0 :=
  harmonicPart_eq_zero_of_mem_boundedChargeProfiles hfl
    (mem_boundedChargeProfiles_of_mem_certifiedShareSet hy hm)

/-- **The spine of a member of `𝔈_y` is killed at rate at least `γ_min/sup y`** under a charge
floor. -/
theorem leastCharge_div_le_leastSpineKilling_of_mem_certifiedShareSet
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) {y : V → ℝ≥0∞}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : m ∈ G.certifiedShareSet γ y) :
    G.leastCharge γ / (⨆ R, y R) ≤ G.leastSpineKilling γ m (G.chargedLfp γ m) := by
  rcases eq_or_ne (⨆ R, y R) ⊤ with hy | hy
  · rw [hy, ENNReal.div_top]
    exact zero_le
  exact (ENNReal.div_le_div_left
    (iSup_mono (chargedLfp_le_of_mem_certifiedShareSet hm)) _).trans
    (leastCharge_div_le_leastSpineKilling_of_mem_boundedChargeProfiles hfl
      (mem_boundedChargeProfiles_of_mem_certifiedShareSet hy hm))

/-- **The certified share sets grow with the certificate**: `𝔈_y ⊆ 𝔈_{t·y}` for `t ≥ 1`. -/
theorem certifiedShareSet_subset_smul (γ : ∀ R, G.Production R → ℝ≥0) (y : V → ℝ≥0∞)
    {t : ℝ≥0} (ht : 1 ≤ t) :
    G.certifiedShareSet γ y ⊆ G.certifiedShareSet γ ((t : ℝ≥0∞) • y) := by
  intro m hm
  refine ⟨hm.1, fun R => ?_⟩
  have ht0 : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le ht).ne'
  have hle : (fun p : G.Production R => G.prodCharge γ ((t : ℝ≥0∞) • y) p) ≤
      (t : ℝ≥0∞) • fun p : G.Production R => G.prodCharge γ y p := fun p => by
    simp only [prodCharge, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    refine add_le_add ?_ (le_of_eq (Finset.sum_congr rfl fun S _ => by ring))
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast ht)
  calc G.chargedPhiAtShares γ m ((t : ℝ≥0∞) • y) R
      ≤ ENNReal.weightedHarmonicMean (m R) ((t : ℝ≥0∞) • fun p => G.prodCharge γ y p) := by
        rw [chargedPhiAtShares_apply_eq_weightedHarmonicMean]
        exact ENNReal.monotone_weightedHarmonicMean _ hle
    _ = (t : ℝ≥0∞) * G.chargedPhiAtShares γ m y R := by
        rw [ENNReal.weightedHarmonicMean_smul_right ht0 ENNReal.coe_ne_top,
          chargedPhiAtShares_apply_eq_weightedHarmonicMean]
    _ ≤ ((t : ℝ≥0∞) • y) R := by
        rw [Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_right (hm.2 R) _

/-- **The bounded-charge profiles are the union of the certified share sets** at the bounded
positive vectors, under a charge floor. -/
theorem boundedChargeProfiles_eq_iUnion_certifiedShareSet {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) :
    G.boundedChargeProfiles γ =
      ⋃ (y : V → ℝ≥0∞) (_ : (∀ R, 0 < y R) ∧ ⨆ R, y R ≠ ⊤), G.certifiedShareSet γ y := by
  ext m
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hm
    have h := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
    exact ⟨G.chargedLfp γ m, ⟨h.pos, hm.2.ne⟩, hm.1, h.fixed.le⟩
  · rintro ⟨y, ⟨-, hy⟩, hm⟩
    exact mem_boundedChargeProfiles_of_mem_certifiedShareSet hy hm

/-- **Damping toward a profile stays certified at every coefficient exactly when the profile is
certified**: under a charge floor, for `sp ∈ 𝔈_y` and a share profile `sp⁰`, every damping
`a·sp⁰ + (1 − a)·sp` with `0 < a < 1` lies in `𝔈_y` iff `sp⁰ ∈ 𝔈_y`. -/
theorem smul_add_smul_mem_certifiedShareSet_iff {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {y : V → ℝ≥0∞} {m m₀ : ∀ R, G.Production R → ℝ≥0∞}
    (hm : m ∈ G.certifiedShareSet γ y) (hm₀ : G.IsShareProfile m₀) :
    (∀ a : ℝ≥0∞, 0 < a → a < 1 → a • m₀ + (1 - a) • m ∈ G.certifiedShareSet γ y) ↔
      m₀ ∈ G.certifiedShareSet γ y := by
  refine ⟨fun h => ?_, fun h a _ ha1 => convex_certifiedShareSet γ y h hm zero_le zero_le
    (add_tsub_cancel_of_le ha1.le)⟩
  rw [mem_certifiedShareSet_iff]
  refine ⟨hm₀, fun R => ?_⟩
  set A := ∑' p, m₀ R p / G.prodCharge γ y p
  set B := ∑' p, m R p / G.prodCharge γ y p
  have hB : B ≠ ⊤ := ne_top_of_le_ne_top
    (hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile hm.1 R)
    (ENNReal.tsum_le_tsum fun p => ENNReal.div_le_div_left (le_prodCharge γ y p) _)
  set δ : ℕ → ℝ≥0∞ := fun n => ((n + 2 : ℕ) : ℝ≥0∞)⁻¹
  have hδ1 : ∀ n, δ n < 1 := fun n => ENNReal.inv_lt_one.mpr (by exact_mod_cast (by omega))
  have hδ0 : ∀ n, 0 < δ n := fun n => ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hbound : ∀ n, (y R)⁻¹ ≤ A + δ n * B := fun n => by
    have hmem := h (1 - δ n) (tsub_pos_of_lt (hδ1 n))
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hδ0 n).ne')
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top (hδ1 n).le, mem_certifiedShareSet_iff] at hmem
    refine (hmem.2 R).trans ?_
    calc ∑' p, ((1 - δ n) • m₀ + δ n • m) R p / G.prodCharge γ y p = (1 - δ n) * A + δ n * B := by
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          refine tsum_congr fun p => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ENNReal.add_div, mul_div_assoc]
      _ ≤ A + δ n * B := by gcongr; exact mul_le_of_le_one_left zero_le tsub_le_self
  have hlim : Tendsto (fun n => A + δ n * B) atTop (𝓝 (A + 0 * B)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 2)) (Or.inr hB))
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

/-! ### Local absorption -/

/-- **Local absorption**: for a share profile `sp⁰` with `Γ̄₁ := sup Γ̄_{sp⁰} < ∞` and
`a₀ := 1 − γ_min/Γ̄₁ < λ ≤ 1`, every damping `λ·sp⁰ + (1 − λ)·sp` toward `sp⁰`, from any shares
`sp`, has `Γ̄ ≤ (1 + t)·Γ̄_{sp⁰}` with `t := (1 − λ)/(λ − a₀)`. -/
theorem chargedLfp_smul_add_smul_le {γ : ∀ R, G.Production R → ℝ≥0}
    {m₀ : ∀ R, G.Production R → ℝ≥0∞} (hm₀ : G.IsShareProfile m₀)
    (hΓ : ⨆ R, G.chargedLfp γ m₀ R ≠ ⊤) {lam : ℝ≥0∞}
    (hlam : 1 - G.leastCharge γ / (⨆ R, G.chargedLfp γ m₀ R) < lam) (hlam1 : lam ≤ 1)
    (m : ∀ R, G.Production R → ℝ≥0∞) :
    G.chargedLfp γ (lam • m₀ + (1 - lam) • m) ≤
      (1 + (1 - lam) / (lam - (1 - G.leastCharge γ / (⨆ R, G.chargedLfp γ m₀ R)))) •
        G.chargedLfp γ m₀ := by
  set x₀ := G.chargedLfp γ m₀ with hx₀
  set Γ₁ := ⨆ R, x₀ R with hΓ₁
  set g := G.leastCharge γ with hg
  set a₀ := 1 - g / Γ₁ with ha₀
  set s := 1 + (1 - lam) / (lam - a₀) with hs
  refine chargedLfp_le_of_isSupersolution fun R => ?_
  have hlam0 : lam ≠ 0 := (zero_le.trans_lt hlam).ne'
  have hlamt : lam ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hlam1
  have hgx : ∀ S, g ≤ x₀ S := fun S =>
    (leastCharge_le_chargedPhiAtShares γ (hm₀.2 S).le x₀).trans_eq
      (congrFun (chargedPhiAtShares_chargedLfp γ m₀) S)
  have hxΓ : x₀ R ≤ Γ₁ := le_iSup x₀ R
  have hXt : x₀ R ≠ ⊤ := ne_top_of_le_ne_top hΓ hxΓ
  have hgt : g ≠ ⊤ := ne_top_of_le_ne_top hXt (hgx R)
  have ha₀1 : a₀ < 1 := hlam.trans_le hlam1
  have hgΓ0 : g / Γ₁ ≠ 0 := fun h0 => by
    rw [ha₀, h0, tsub_zero] at ha₀1
    exact lt_irrefl _ ha₀1
  have hg0 : g ≠ 0 := fun h0 => hgΓ0 (by rw [h0, ENNReal.zero_div])
  have hΓ0 : Γ₁ ≠ 0 := fun h0 => hg0 (le_antisymm (h0 ▸ (hgx R).trans hxΓ) zero_le)
  have hgΓ1 : g / Γ₁ ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact (hgx R).trans hxΓ)
  have ha₀lam : a₀ ≤ lam := hlam.le
  have ha₀t : a₀ ≠ ⊤ := ne_top_of_le_ne_top hlamt ha₀lam
  have hD0 : 0 < lam - a₀ := tsub_pos_of_lt hlam
  have hDt : lam - a₀ ≠ ⊤ := ne_top_of_le_ne_top hlamt tsub_le_self
  set t := (1 - lam) / (lam - a₀) with ht
  have htt : t ≠ ⊤ := ENNReal.div_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) hD0.ne'
  have htD : t * (lam - a₀) = 1 - lam := ENNReal.div_mul_cancel hD0.ne' hDt
  have hst : s ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, htt⟩
  have hs1 : 1 ≤ s := le_self_add
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs1).ne'
  -- the shares lie above `lam • m₀`
  have step1 : G.chargedPhiAtShares γ (lam • m₀ + (1 - lam) • m) (s • x₀) R ≤
      lam⁻¹ * G.chargedPhiAtShares γ m₀ (s • x₀) R := by
    rw [chargedPhiAtShares_apply_eq_weightedHarmonicMean,
      chargedPhiAtShares_apply_eq_weightedHarmonicMean]
    calc ENNReal.weightedHarmonicMean ((lam • m₀ + (1 - lam) • m) R)
          (fun p => G.prodCharge γ (s • x₀) p)
        ≤ ENNReal.weightedHarmonicMean (lam • m₀ R) (fun p => G.prodCharge γ (s • x₀) p) :=
          ENNReal.weightedHarmonicMean_mono (fun p => by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact le_self_add) le_rfl
      _ = lam⁻¹ * ENNReal.weightedHarmonicMean (m₀ R) (fun p => G.prodCharge γ (s • x₀) p) :=
          ENNReal.weightedHarmonicMean_smul_left hlam0 hlamt
  -- concavity through the rule floor
  have hconc := chargedPhiAtShares_smul_concave γ hm₀.1 (ENNReal.inv_le_one.mpr hs1) (s • x₀)
  rw [smul_smul, ENNReal.inv_mul_cancel hs0 hst, one_smul,
    chargedPhiAtShares_chargedLfp] at hconc
  have h2 := hconc R
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  set F := G.chargedPhiAtShares γ m₀ (s • x₀) R with hF
  set Z := G.chargedPhiAtShares γ m₀ 0 R with hZ
  have hgZ : g ≤ Z := leastCharge_le_chargedPhiAtShares γ (hm₀.2 R).le 0
  have hZX : Z ≤ x₀ R := ((G.chargedPhiAtShares γ m₀).monotone (zero_le : 0 ≤ x₀) R).trans_eq
    (congrFun (chargedPhiAtShares_chargedLfp γ m₀) R)
  have hZt : Z ≠ ⊤ := ne_top_of_le_ne_top hXt hZX
  have hsF : s⁻¹ * F ≠ ⊤ := ne_top_of_le_ne_top hXt (le_self_add.trans h2)
  have hFt : F ≠ ⊤ := fun hF' => hsF (by rw [hF', ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hst)])
  have key : lam⁻¹ * F ≤ s * x₀ R := by
    have hs1' : s⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hs1
    have r2 := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hsF, ENNReal.mul_ne_top
      (ENNReal.sub_ne_top ENNReal.one_ne_top) hZt⟩) hXt).mpr h2
    rw [ENNReal.toReal_add hsF (ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) hZt),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hs1' ENNReal.one_ne_top,
      ENNReal.toReal_inv, ENNReal.toReal_one] at r2
    have rs : s.toReal = 1 + t.toReal := by
      rw [hs, ENNReal.toReal_add ENNReal.one_ne_top htt, ENNReal.toReal_one]
    have rt : t.toReal * (lam.toReal - a₀.toReal) = 1 - lam.toReal := by
      rw [← ENNReal.toReal_sub_of_le ha₀lam hlamt, ← ENNReal.toReal_mul, htD,
        ENNReal.toReal_sub_of_le hlam1 ENNReal.one_ne_top, ENNReal.toReal_one]
    have ra : a₀.toReal = 1 - g.toReal / Γ₁.toReal := by
      rw [ha₀, ENNReal.toReal_sub_of_le hgΓ1 ENNReal.one_ne_top, ENNReal.toReal_one,
        ENNReal.toReal_div]
    have rgZ := (ENNReal.toReal_le_toReal hgt hZt).mpr hgZ
    have rZX := (ENNReal.toReal_le_toReal hZt hXt).mpr hZX
    have rXΓ := (ENNReal.toReal_le_toReal hXt hΓ).mpr hxΓ
    have rg0 : 0 < g.toReal := ENNReal.toReal_pos hg0 hgt
    have rΓ0 : 0 < Γ₁.toReal := ENNReal.toReal_pos hΓ0 hΓ
    have rl0 : 0 < lam.toReal := ENNReal.toReal_pos hlam0 hlamt
    have rt0 : 0 ≤ t.toReal := ENNReal.toReal_nonneg
    have rF0 : 0 ≤ F.toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hlam0) hFt)
      (ENNReal.mul_ne_top hst hXt), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    clear_value F Z t s a₀ g Γ₁ x₀
    set f := F.toReal
    set z := Z.toReal
    set X := (x₀ R).toReal
    set gr := g.toReal
    set Γr := Γ₁.toReal
    set l := lam.toReal
    set σ := s.toReal
    set tr := t.toReal
    set ar := a₀.toReal
    have hσ0 : 0 < σ := by linarith
    -- `f + (σ − 1)·z ≤ σ·X`
    have e1 : f + (σ - 1) * z ≤ σ * X := by
      have h := mul_le_mul_of_nonneg_left r2 hσ0.le
      have h' : σ * (σ⁻¹ * f + (1 - σ⁻¹) * z) = f + (σ - 1) * z := by
        field_simp
      linarith
    -- `(σ − 1)·(gr/Γr)·X ≤ (σ − 1)·z`
    have e2 : (σ - 1) * (gr / Γr * X) ≤ (σ - 1) * z := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      calc gr / Γr * X ≤ gr / Γr * Γr := mul_le_mul_of_nonneg_left rXΓ (by positivity)
        _ = gr := div_mul_cancel₀ gr rΓ0.ne'
        _ ≤ z := rgZ
    have e3 : f ≤ l * σ * X := by
      have hga : gr / Γr = 1 - ar := by linarith
      rw [hga] at e2
      have e4 : σ - (σ - 1) * (1 - ar) = l * σ := by
        rw [rs]
        linear_combination (-1 : ℝ) * rt
      have e5 : (σ - (σ - 1) * (1 - ar)) * X = l * σ * X := by rw [e4]
      nlinarith
    rw [inv_mul_le_iff₀ rl0]
    linarith
  calc G.chargedPhiAtShares γ (lam • m₀ + (1 - lam) • m) (s • x₀) R ≤ lam⁻¹ * F := step1
    _ ≤ s * x₀ R := key
    _ = (s • x₀) R := rfl

/-! ### The witness-production condition -/

/-- **The witness-production condition is convex**: for fixed witness productions `w` and share
floor `sf`, the share profiles with `sp_{w R} ≥ sf` at every rule form a convex set. -/
theorem convex_setOf_le_witness (w : ∀ R, G.Production R) (sf : ℝ≥0∞) :
    Convex ℝ≥0∞ {m : ∀ R, G.Production R → ℝ≥0∞ | G.IsShareProfile m ∧ ∀ R, sf ≤ m R (w R)} := by
  intro m hm m' hm' a b ha hb hab
  refine ⟨convex_setOf_isShareProfile hm.1 hm'.1 ha hb hab, fun R => ?_⟩
  calc sf = a * sf + b * sf := by rw [← add_mul, hab, one_mul]
    _ ≤ a * m R (w R) + b * m' R (w R) := by gcongr; exacts [hm.2 R, hm'.2 R]

/-- **The witness-production condition is closed under per-rule assembly**: for fixed witness
productions `w` and share floor `sf`, taking the row of every rule `R` from a share profile
`m (a R)` whose share at the witness production of every rule is at least `sf` gives such a share
profile. -/
theorem rowAssembly_le_witness {w : ∀ R, G.Production R} {sf : ℝ≥0∞} {ι : Type*}
    {m : ι → ∀ R, G.Production R → ℝ≥0∞} (a : V → ι)
    (hm : ∀ i, G.IsShareProfile (m i) ∧ ∀ R, sf ≤ m i R (w R)) :
    G.IsShareProfile (fun R p => m (a R) R p) ∧ ∀ R, sf ≤ m (a R) R (w R) :=
  ⟨isShareProfile_rowAssembly a fun i => (hm i).1, fun R => (hm (a R)).2 R⟩

end CountableSkeleton

end PricedGrammars

end
