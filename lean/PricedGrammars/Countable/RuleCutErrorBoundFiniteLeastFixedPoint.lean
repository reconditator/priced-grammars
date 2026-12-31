/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCutLowerEnd
public import PricedGrammars.Countable.SolveRate
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.RuleCutErrorBoundGeneral

/-!
# The errors of the rule cut's two ends where the least fixed point may be infinite

The error bounds of `PricedGrammars.Countable.RuleCutErrorBound` read the productive skeleton only
through the finiteness of the least fixed point `Γ̄_m` at every rule. Stated with that finiteness as
the hypothesis, they hold on every countable skeleton; and where `Γ̄_m` is infinite at some rule the
floor modulus `υ = chargedFloorModulus γ m Γ̄_m` is `0`, so each bound holds for a reason of its
own: the upper bound's region `4τ ≤ υ` forces `τ = 0`, nothing is cut and the cut's least fixed
point is `Γ̄_m`; the lower bound's fraction `τ/(υ + τ)` is one where `τ > 0`, and where `τ = 0`
nothing is cut and the lower end is `Γ̄_m`. So both bounds hold with no productive skeleton.

## Main results

* The two bounds with `Γ̄_m` finite at every rule in place of a productive skeleton,
  `CountableSkeleton.chargedLfp_sub_ruleCutLowerEnd_le_of_chargedLfp_ne_top` and
  `CountableSkeleton.chargedLfp_keptShares_sub_chargedLfp_le_of_chargedLfp_ne_top`, are in
  `PricedGrammars.Countable.RuleCutErrorBoundGeneral`; this module reads them.
* `CountableSkeleton.chargedLfp_sub_ruleCutLowerEnd_le_of_isUnnormalizedShares` — under a charge
  floor, at unnormalised shares of share scale at most one at every rule, the tail stop's charge
  `g` with `c ≤ g(R)` for some `c > 0` and `g(R) ≤ γ(p)` for `p ∉ A(R)`, and `τ` finite:
  `Γ̄_m(R) − L_A(R) ≤ τ/(υ + τ)·Γ̄_m(R)`, on every countable skeleton.
* `CountableSkeleton.chargedLfp_keptShares_sub_chargedLfp_le_of_isUnnormalizedShares` — with the
  positive rule floor (RF) at unnormalised shares, `g(R) ≤ γ(p)` for `p ∉ A(R)`, where `4τ ≤ υ`:
  `Γ̄_{m^A}(R) − Γ̄_m(R) ≤ (4τ/υ)·Γ̄_m(R)`, on every countable skeleton.
* `CountableSkeleton.chargedLfp_sub_ruleCutLowerEnd_le_of_le_of_chargeFloor`,
  `CountableSkeleton.chargedLfp_keptShares_sub_le_of_le_of_chargeFloor` — the explicit forms read
  before solving, at unnormalised shares of share scale at most one, with `g(R) ≤ γ(p)` for
  `p ∉ A(R)` and one constant `c > 0` at most every charge and every `g(R)`, `B` a bound on `Γ̄_m`,
  `∞` allowed, and `T` the largest tail share: `Γ̄_m(R) − L_A(R) ≤ (T·B/c)/(c/B)·Γ̄_m(R)`, and where
  `4·(T·B/c) ≤ c/B`, `Γ̄_{m^A}(R) − Γ̄_m(R) ≤ 4·(T·B/c)/(c/B)·Γ̄_m(R)`.
* `CountableSkeleton.keptShares_eq_of_iSup_tailShare_eq_zero` — at unnormalised shares with
  `Γ̄_m` positive, `τ = 0` means that nothing is cut.

## Modeling decisions

* The notation and the arithmetic in `[0, ∞]` are those of
  `PricedGrammars.Countable.RuleCutErrorBoundGeneral`.

## Scope

* Where `Γ̄_m` is infinite at some rule the bounds carry no information beyond `τ = 0` or the
  trivial bound `Γ̄_m(R) − L_A(R) ≤ Γ̄_m(R)`: `υ = 0` there. The explicit forms at `B = ∞` say as
  little: where a production is dropped the bound on the lower end is `∞`, and the hypothesis of
  the bound on the cut fails.

## Tags

countable skeleton, rule cut, lower end, error bound, floor modulus, least fixed point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- The floor modulus at the least fixed point is `0` where the least fixed point is infinite at
some rule. -/
theorem chargedFloorModulus_chargedLfp_eq_zero_of_eq_top {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {S₀ : V} (hS₀ : G.chargedLfp γ m S₀ = ⊤) :
    G.chargedFloorModulus γ m (G.chargedLfp γ m) = 0 := by
  refine le_antisymm ?_ zero_le
  have := chargedFloorModulus_le_div (γ := γ) (m := m) (G.chargedLfp γ m) S₀
  rwa [hS₀, ENNReal.div_top] at this

/-- **A tail ratio of zero cuts nothing**: at unnormalised shares with the least fixed point
positive at every rule, if `sup_R t_A(R)·Γ̄_m(R)/g(R) = 0` then every production is kept and the
kept shares are the shares. -/
theorem keptShares_eq_of_iSup_tailShare_eq_zero {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hpos : ∀ S, 0 < G.chargedLfp γ m S) {g : V → ℝ≥0} {A : ∀ R, Set (G.Production R)}
    (hτ : ⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S = 0) :
    (∀ S, A S = Set.univ) ∧ G.keptShares m A = m := by
  have hA : ∀ S, A S = Set.univ := fun S => by
    refine Set.eq_univ_of_forall fun p => ?_
    by_contra hp
    have h0 := (ENNReal.iSup_eq_zero.1 hτ) S
    rw [ENNReal.div_eq_zero_iff, mul_eq_zero] at h0
    rcases h0 with (ht | hΓ) | htop
    · rw [tailShare, ENNReal.tsum_eq_zero] at ht
      have := ht p
      rw [Set.indicator_of_mem (show p ∈ (A S)ᶜ from hp)] at this
      exact (hm S p).1.ne' this
    · exact (hpos S).ne' hΓ
    · exact ENNReal.coe_ne_top htop
  refine ⟨hA, ?_⟩
  funext S p
  rw [keptShares_apply, hA S]
  exact Set.indicator_of_mem (Set.mem_univ p) _

/-- **The error of the lower end in the tail's share, the tail stop's charge at most the dropped
charges only, on every countable skeleton**: under a charge floor, at unnormalised shares of share
scale at most one at every rule, with the tail stop's charge `g` bounded below by some `c > 0` and
`g(R) ≤ γ(p)` for every production `p` outside the kept set `A(R)`, with `υ = chargedFloorModulus γ
m Γ̄_m` and `τ = sup_R t_A(R)·Γ̄_m(R)/g(R)` finite, `Γ̄_m(R) − L_A(R) ≤ τ/(υ + τ)·Γ̄_m(R)` at every
rule. Where `Γ̄_m` is infinite at some rule, `υ = 0`: the bound is `Γ̄_m(R)` if `τ > 0`, and if `τ =
0` nothing is cut. -/
theorem chargedLfp_sub_ruleCutLowerEnd_le_of_isUnnormalizedShares
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (hms : ∀ R, G.shareScale m R ≤ 1) (hfl : G.HasChargeFloor γ)
    {c : ℝ≥0} (hc : 0 < c) {g : V → ℝ≥0} (hcg : ∀ R, c ≤ g R) (A : ∀ R, Set (G.Production R))
    (hg : ∀ R p, p ∉ A R → g R ≤ γ R p)
    (hτ : ⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S ≠ ⊤) (R : V) :
    G.chargedLfp γ m R - G.ruleCutLowerEnd γ m A g R ≤
      (⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S) /
        (G.chargedFloorModulus γ m (G.chargedLfp γ m) +
          ⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S) * G.chargedLfp γ m R := by
  by_cases hfin : ∀ S, G.chargedLfp γ m S ≠ ⊤
  · exact chargedLfp_sub_ruleCutLowerEnd_le_of_chargedLfp_ne_top hfin hm hms hfl hc hcg A hg hτ R
  push Not at hfin
  obtain ⟨S₀, hS₀⟩ := hfin
  rw [chargedFloorModulus_chargedLfp_eq_zero_of_eq_top hS₀, zero_add]
  set τ := ⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S with hτdef
  rcases eq_or_ne τ 0 with h0 | h0
  · obtain ⟨cγ, hcγ, hγ⟩ := hfl
    have hRF : G.HasPositiveRuleFloor γ m := HasPerRuleChargeFloor.hasPositiveRuleFloor
      (fun R => ⟨cγ, hcγ, hγ R⟩) fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hms R)
    have hA := (keptShares_eq_of_iSup_tailShare_eq_zero hm (chargedLfp_pos hRF) h0).1
    have hAu : A = fun _ => Set.univ := funext hA
    have hL : G.ruleCutLowerEnd γ m A g = G.chargedLfp γ m := by
      rw [ruleCutLowerEnd, hAu, chargedLfp, chargedLfp]
      congr 1
      exact OrderHom.ext _ _ (funext fun x => withTailStop_chargedPhiAtShares_univ γ m g x)
    rw [hL, tsub_self]
    exact zero_le
  · rw [ENNReal.div_self h0 hτ, one_mul]
    exact tsub_le_self

/-- **The error of the rule cut at the kept shares in the tail's share, the tail stop's charge at
most the dropped charges only, on every countable skeleton**: with the positive rule floor (RF), at
unnormalised shares, with the tail stop's charge `g` and `g(R) ≤ γ(p)` for every production `p`
outside the kept set `A(R)`, with `υ = chargedFloorModulus γ m Γ̄_m` and `τ = sup_R
t_A(R)·Γ̄_m(R)/g(R)`: where `4τ ≤ υ`, `Γ̄_{m^A}(R) − Γ̄_m(R) ≤ (4τ/υ)·Γ̄_m(R)` at every rule. Where
`Γ̄_m` is infinite at some rule, `υ = 0`, so `τ = 0` and nothing is cut. -/
theorem chargedLfp_keptShares_sub_chargedLfp_le_of_isUnnormalizedShares
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) {g : V → ℝ≥0}
    (A : ∀ R, Set (G.Production R)) (hg : ∀ R p, p ∉ A R → g R ≤ γ R p)
    (h4 : 4 * ⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S ≤
      G.chargedFloorModulus γ m (G.chargedLfp γ m)) (R : V) :
    G.chargedLfp γ (G.keptShares m A) R - G.chargedLfp γ m R ≤
      4 * (⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S) /
        G.chargedFloorModulus γ m (G.chargedLfp γ m) * G.chargedLfp γ m R := by
  by_cases hfin : ∀ S, G.chargedLfp γ m S ≠ ⊤
  · exact chargedLfp_keptShares_sub_chargedLfp_le_of_chargedLfp_ne_top hfin hm hRF A hg h4 R
  push Not at hfin
  obtain ⟨S₀, hS₀⟩ := hfin
  rw [chargedFloorModulus_chargedLfp_eq_zero_of_eq_top hS₀, nonpos_iff_eq_zero,
    mul_eq_zero] at h4
  have hτ : (⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S) = 0 :=
    h4.resolve_left (by norm_num)
  rw [(keptShares_eq_of_iSup_tailShare_eq_zero hm (chargedLfp_pos hRF) hτ).2, tsub_self]
  exact zero_le

/-- **The explicit error bound of the lower end, the tail stop's charge at most the dropped charges
only**: at unnormalised shares of share scale at most one at every rule, with a constant `c > 0` at
most the charge of every production and at most the tail stop's charge `g(R)` at every rule, and
`g(R) ≤ γ(p)` for every production `p` outside the kept set `A(R)`, with `B` a bound on `Γ̄_m` and
`T` the largest tail share, `Γ̄_m(R) − L_A(R) ≤ (T·B/c)/(c/B)·Γ̄_m(R)`, read before solving. No
productive skeleton is assumed: a finite `B` forces one, and at `B = ∞` the bound is `∞` unless
nothing is dropped. -/
theorem chargedLfp_sub_ruleCutLowerEnd_le_of_le_of_chargeFloor
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (hms : ∀ R, G.shareScale m R ≤ 1) {c : ℝ≥0} (hc : 0 < c)
    (hcγ : ∀ R p, c ≤ γ R p) {g : V → ℝ≥0} (hcg : ∀ R, c ≤ g R) (A : ∀ R, Set (G.Production R))
    (hg : ∀ R p, p ∉ A R → g R ≤ γ R p) {B : ℝ≥0∞} (hB : ∀ S, G.chargedLfp γ m S ≤ B) (R : V) :
    G.chargedLfp γ m R - G.ruleCutLowerEnd γ m A g R ≤
      (⨆ S, G.tailShare m A S) * B / c / (c / B) * G.chargedLfp γ m R := by
  have hτ : ⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S ≤ (⨆ S, G.tailShare m A S) * B / c :=
    iSup_le fun S => ENNReal.div_le_div (mul_le_mul' (le_iSup (G.tailShare m A) S) (hB S))
      (ENNReal.coe_le_coe.mpr (hcg S))
  have hυ : (c : ℝ≥0∞) / B ≤ G.chargedFloorModulus γ m (G.chargedLfp γ m) :=
    le_trans (ENNReal.div_le_div (le_iInf fun R => le_iInf fun p => ENNReal.coe_le_coe.mpr
      (hcγ R p)) (iSup_le hB)) (leastCharge_div_iSup_le_chargedFloorModulus hms _)
  set τ := ⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S
  by_cases hτt : τ = ⊤
  · have hRF : G.HasPositiveRuleFloor γ m := HasPerRuleChargeFloor.hasPositiveRuleFloor
      (fun R => ⟨c, hc, hcγ R⟩) fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hms R)
    have hB0 : B ≠ 0 := (((chargedLfp_pos hRF R).trans_le (hB R))).ne'
    rw [hτt, top_le_iff] at hτ
    rw [hτ, ENNReal.top_div_of_ne_top (ENNReal.div_ne_top ENNReal.coe_ne_top hB0),
      ENNReal.top_mul (chargedLfp_pos hRF R).ne']
    exact le_top
  refine (chargedLfp_sub_ruleCutLowerEnd_le_of_isUnnormalizedShares hm hms ⟨c, hc, hcγ⟩ hc hcg A hg
    hτt R).trans (mul_le_mul_left ?_ _)
  exact (ENNReal.div_le_div_left le_self_add τ).trans (ENNReal.div_le_div hτ hυ)

/-- **The explicit error bound of the rule cut at the kept shares, the tail stop's charge at most
the dropped charges only**: at unnormalised shares of share scale at most one at every rule, with a
constant `c > 0` at most the charge of every production and at most the tail stop's charge `g(R)` at
every rule, and `g(R) ≤ γ(p)` for every production `p` outside the kept set `A(R)`, with `B` a bound
on `Γ̄_m` and `T` the largest tail share, where `4·(T·B/c) ≤ c/B`, `Γ̄_{m^A}(R) − Γ̄_m(R) ≤
4·(T·B/c)/(c/B)·Γ̄_m(R)`, read before solving. -/
theorem chargedLfp_keptShares_sub_le_of_le_of_chargeFloor
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (hms : ∀ R, G.shareScale m R ≤ 1) {c : ℝ≥0} (hc : 0 < c)
    (hcγ : ∀ R p, c ≤ γ R p) {g : V → ℝ≥0} (hcg : ∀ R, c ≤ g R) (A : ∀ R, Set (G.Production R))
    (hg : ∀ R p, p ∉ A R → g R ≤ γ R p) {B : ℝ≥0∞} (hB : ∀ S, G.chargedLfp γ m S ≤ B)
    (h4 : 4 * ((⨆ S, G.tailShare m A S) * B / c) ≤ c / B) (R : V) :
    G.chargedLfp γ (G.keptShares m A) R - G.chargedLfp γ m R ≤
      4 * ((⨆ S, G.tailShare m A S) * B / c) / (c / B) * G.chargedLfp γ m R := by
  have hτ : ⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S ≤ (⨆ S, G.tailShare m A S) * B / c :=
    iSup_le fun S => ENNReal.div_le_div (mul_le_mul' (le_iSup (G.tailShare m A) S) (hB S))
      (ENNReal.coe_le_coe.mpr (hcg S))
  have hυ : (c : ℝ≥0∞) / B ≤ G.chargedFloorModulus γ m (G.chargedLfp γ m) :=
    le_trans (ENNReal.div_le_div (le_iInf fun R => le_iInf fun p => ENNReal.coe_le_coe.mpr
      (hcγ R p)) (iSup_le hB)) (leastCharge_div_iSup_le_chargedFloorModulus hms _)
  have hRF : G.HasPositiveRuleFloor γ m := HasPerRuleChargeFloor.hasPositiveRuleFloor
    (fun R => ⟨c, hc, hcγ R⟩) fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hms R)
  refine (chargedLfp_keptShares_sub_chargedLfp_le_of_isUnnormalizedShares hm hRF A hg
    (((mul_le_mul_right hτ 4).trans h4).trans hυ) R).trans (mul_le_mul_left ?_ _)
  exact ENNReal.div_le_div (mul_le_mul_right hτ 4) hυ

end CountableSkeleton

end PricedGrammars

end
