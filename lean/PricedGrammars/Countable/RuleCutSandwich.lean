/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Moments
public import PricedGrammars.Countable.RuleCutLowerEnd
import Mathlib.Algebra.CharP.Defs
import PricedGrammars.Classical.Analysis.ENNRealScheffe
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.LeastFixedPoint

/-!
# The rescaled rule cut between the lower end and the kept shares

At one kept set `A`, the least fixed point at the kept shares rescaled to share scale one,
`m^A_p/s_A(R)`, lies between the lower end of the rule cut and the least fixed point at the kept
shares: `L_{A,g} ≤ Γ̄_{m^A/s_A} ≤ Γ̄_{m^A}`. The left inequality holds at shares of share scale at
least one at every rule with the tail stop's charge at most the charge of every kept production, the
right one wherever every kept share scale is at most one; at share scale below one the left one can
fail. Both ends converge to `Γ̄_m` along an increasing family of kept sets exhausting every rule's
productions under a charge floor at a share profile, so the rescaled rule cut converges to `Γ̄_m` at
every rule on every countable skeleton, productive or not, with no uniformity in the rule and no
further constant. At a rule where `Γ̄_m` is finite its pricing outputs converge production by
production and row by row in total variation, its mean matrices entrywise and its charge per node.

## Main results

* `CountableSkeleton.withTailStop_chargedPhiAtShares_le_rescaled`,
  `CountableSkeleton.ruleCutLowerEnd_le_chargedLfp_rescaled` — at shares of share scale at least one
  at every rule, with `g(R)` at most the charge of every kept production, the operator with a tail
  stop lies below the operator at the rescaled kept shares, and `L_{A,g} ≤ Γ̄_{m^A/s_A}`.
* `CountableSkeleton.chargedLfp_rescaled_le_keptShares` — `Γ̄_{m^A/s_A} ≤ Γ̄_{m^A}` wherever every
  kept share scale is at most one; no other hypothesis.
* `CountableSkeleton.ruleCutLowerEnd_le_rescaled_le_keptShares` — the sandwich at share scale one at
  every rule, with the tail stop's charge at most the charge of every kept production.
* `CountableSkeleton.exists_rescaled_lt_ruleCutLowerEnd` — a witness at share scale `1/2`: one rule
  with two terminal productions, where the lower end is `2` and the rescaled rule cut is `1`.
* `CountableSkeleton.tendsto_chargedLfp_rescaled_of_isShareProfile_of_hasChargeFloor` — under a
  charge floor at a share profile, along an increasing family of kept sets exhausting every rule's
  productions, the rescaled rule cut converges to `Γ̄_m` at every rule (`⊤` at a rule that is not
  productive).
* `CountableSkeleton.tendsto_pricingOutput_rescaled_of_hasChargeFloor`,
  `CountableSkeleton.tendsto_tsum_pricingOutput_rescaled_of_hasChargeFloor`,
  `CountableSkeleton.tendsto_chargePerNode_rescaled_of_hasChargeFloor` — under the same hypotheses,
  at a rule `R` with `Γ̄_m(R)` finite, the pricing outputs of the rescaled rule cut converge to the
  pricing output at `Γ̄_m` production by production and in total variation, and their charge per
  node converges.
* `CountableSkeleton.tendsto_meanMatrix_rescaled_of_hasChargeFloor` — the same for the mean matrix
  entry `(R, S)`, at `Γ̄_m(R)` finite, `Γ̄_m(S)` free to be `⊤`.

## Modeling decisions

* **Rescaling is a division of shares.** The rescaled kept shares are written inline as
  `m^A_p/s_A(R)`; where `s_A(R)` is `0` or `⊤` they vanish and the rule prices at `⊤`. Shares are
  pricing coordinates; no probability row is altered.
* **The squeeze replaces a floor modulus.** The convergence holds the rescaled rule cut between the
  lower end with the tail stop charged at the charge floor and the rule cut at the kept shares,
  which both converge to `Γ̄_m`; it asks
  for no uniform convergence of the kept share scales and no constant `c` with `c·Γ̄_m ≤ Φ_m(0)`.
* **Total variation in `[0, ∞]`.** The absolute difference of two row entries is written
  `(a − b) + (b − a)` with truncated subtraction.

## Scope

The sandwich is stated at one kept set; its left inequality needs share scale at least one at every
rule (the witness shows it fails at share scale `1/2`) and its right one kept share scales at most
one. The convergence of the rescaled rule cut and of its outputs is proved under a charge floor at a
share profile; under a per-rule charge floor without a charge floor, or under the positive rule
floor (RF) alone, it is not proved here. At a rule where `Γ̄_m` is `⊤` (one that is not productive)
the convergence of the outputs is not stated. No rate of convergence is given here.

## Tags

countable skeleton, rule cut, kept shares, rescaled shares, lower end, sandwich, least fixed point,
pricing output, total variation, mean matrix, charge per node
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The sandwich at one kept set -/

/-- **The operator with a tail stop is at most the operator at the rescaled kept shares** at shares
of share scale at least one at every rule, wherever the tail stop's charge is at most the charge of
every kept production: `Φ^low(x) ≤ Φ^{m^A/s_A}(x)` at every vector. -/
theorem withTailStop_chargedPhiAtShares_le_rescaled {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {A : ∀ R, Set (G.Production R)} {g : V → ℝ≥0}
    (hms : ∀ R, 1 ≤ G.shareScale m R) (hg : ∀ R p, p ∈ A R → g R ≤ γ R p) (x : V → ℝ≥0∞) :
    G.withTailStop.chargedPhiAtShares (G.tailStopCharge γ g) (G.tailStopShares m A) x ≤
      G.chargedPhiAtShares γ
        (fun R p => G.keptShares m A R p / G.shareScale (G.keptShares m A) R) x := by
  intro R
  rw [withTailStop_chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  refine ENNReal.inv_le_inv.mpr ?_
  set s := G.shareScale (G.keptShares m A) R with hsdef
  set t := G.tailShare m A R with htdef
  set S := ∑' p, G.keptShares m A R p / G.prodCharge γ x p with hSdef
  have hS' : ∑' p, G.keptShares m A R p / s / G.prodCharge γ x p = S / s := by
    simp only [hSdef, div_eq_mul_inv]
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun p => by ring
  rw [hS']
  have hst : 1 ≤ s + t := (hms R).trans (shareScale_keptShares_add_tailShare m A R).ge
  rcases eq_or_ne s 0 with hs0 | hs0
  · have hk : ∀ p, G.keptShares m A R p = 0 := by
      rw [hsdef, shareScale_apply] at hs0
      exact ENNReal.tsum_eq_zero.1 hs0
    have hS0 : S = 0 := by simp [hSdef, hk]
    simp [hS0]
  rcases eq_or_ne s ⊤ with hstop | hstop
  · simp [hstop]
  rcases le_or_gt 1 s with h1 | h1
  · calc S / s ≤ S := ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' h1)
      _ ≤ S + t / g R := le_self_add
  rcases eq_or_ne (g R : ℝ≥0∞) 0 with hg0 | hg0
  · have ht0 : t ≠ 0 := by
      rintro ht0
      rw [ht0, add_zero] at hst
      exact absurd h1 (not_lt.mpr hst)
    rw [hg0, ENNReal.div_zero ht0]
    exact le_add_left le_top
  have hSle : S ≤ (g R : ℝ≥0∞)⁻¹ * s := by
    rw [hSdef, hsdef, shareScale_apply, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases hp : p ∈ A R
    · rw [div_eq_mul_inv, mul_comm]
      gcongr
      exact (ENNReal.coe_le_coe.mpr (hg R p hp)).trans (le_prodCharge γ x p)
    · simp [keptShares_apply, hp]
  calc S / s = s * (S / s) + (1 - s) * (S / s) := by
        rw [← add_mul, add_tsub_cancel_of_le h1.le, one_mul]
    _ = S + (1 - s) * (S / s) := by rw [ENNReal.mul_div_cancel hs0 hstop]
    _ ≤ S + t * (g R : ℝ≥0∞)⁻¹ := by
        gcongr
        · exact tsub_le_iff_left.2 hst
        · exact ENNReal.div_le_of_le_mul hSle
    _ = S + t / g R := by rw [div_eq_mul_inv]

/-- **The lower end is at most the rescaled rule cut** at shares of share scale at least one at
every rule, wherever the tail stop's charge is at most the charge of every kept production: `L_A ≤
Γ̄_{m^A/s_A}`. -/
theorem ruleCutLowerEnd_le_chargedLfp_rescaled {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {A : ∀ R, Set (G.Production R)} {g : V → ℝ≥0}
    (hms : ∀ R, 1 ≤ G.shareScale m R) (hg : ∀ R p, p ∈ A R → g R ≤ γ R p) :
    G.ruleCutLowerEnd γ m A g ≤
      G.chargedLfp γ (fun R p => G.keptShares m A R p / G.shareScale (G.keptShares m A) R) :=
  OrderHom.lfp.monotone fun x => withTailStop_chargedPhiAtShares_le_rescaled hms hg x

/-- **The rescaled rule cut lies below the rule cut at the kept shares** wherever every kept share
scale is at most one: `Γ̄_{m^A/s_A} ≤ Γ̄_{m^A}`; no other hypothesis. -/
theorem chargedLfp_rescaled_le_keptShares (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R))
    (hs : ∀ R, G.shareScale (G.keptShares m A) R ≤ 1) :
    G.chargedLfp γ (fun R p => G.keptShares m A R p / G.shareScale (G.keptShares m A) R) ≤
      G.chargedLfp γ (G.keptShares m A) :=
  chargedLfp_anti_shares γ fun R p => by
    calc G.keptShares m A R p = G.keptShares m A R p / 1 := (div_one _).symm
      _ ≤ G.keptShares m A R p / G.shareScale (G.keptShares m A) R :=
          ENNReal.div_le_div_left (hs R) _

/-- **The sandwich at one kept set**: at shares of share scale one at every rule, with the tail
stop's charge at most the charge of every kept production, the lower end, the rescaled rule cut and
the rule cut at the kept shares are in increasing order: `L_A ≤ Γ̄_{m^A/s_A} ≤ Γ̄_{m^A}`. -/
theorem ruleCutLowerEnd_le_rescaled_le_keptShares {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm1 : ∀ R, G.shareScale m R = 1)
    {A : ∀ R, Set (G.Production R)} {g : V → ℝ≥0} (hg : ∀ R p, p ∈ A R → g R ≤ γ R p) :
    G.ruleCutLowerEnd γ m A g ≤
        G.chargedLfp γ (fun R p => G.keptShares m A R p / G.shareScale (G.keptShares m A) R) ∧
      G.chargedLfp γ (fun R p => G.keptShares m A R p / G.shareScale (G.keptShares m A) R) ≤
        G.chargedLfp γ (G.keptShares m A) :=
  ⟨ruleCutLowerEnd_le_chargedLfp_rescaled (fun R => (hm1 R).ge) hg,
    chargedLfp_rescaled_le_keptShares γ m A fun R =>
      (shareScale_keptShares_le m A R).trans (hm1 R).le⟩

/-- **Below share scale one the lower end can exceed the rescaled rule cut**: one rule with two
terminal productions `a`, `b` of charge one at shares `1/4` each (share scale `1/2`), the kept set
`{a}` and the tail stop's charge one at the rule: the lower end is `2` and the rescaled rule cut is
`1`. -/
theorem exists_rescaled_lt_ruleCutLowerEnd :
    ∃ (G : CountableSkeleton.{0, 0} Unit) (γ : ∀ R, G.Production R → ℝ≥0)
      (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) (g : Unit → ℝ≥0),
      (∀ R, G.shareScale m R = 2⁻¹) ∧ (∀ R p, g R ≤ γ R p) ∧
      G.ruleCutLowerEnd γ m A g () = 2 ∧
      G.chargedLfp γ
        (fun R p => G.keptShares m A R p / G.shareScale (G.keptShares m A) R) () = 1 := by
  let H : CountableSkeleton Unit :=
    { Production := fun _ => Bool
      countable := fun _ => inferInstance
      nonempty := fun _ => inferInstance
      mult := fun _ _ => 0 }
  have hconst : ∀ (K : CountableSkeleton Unit) (γ : ∀ R, K.Production R → ℝ≥0)
      (m : ∀ R, K.Production R → ℝ≥0∞),
      (∀ x, K.chargedPhiAtShares γ m x = K.chargedPhiAtShares γ m 0) →
        K.chargedLfp γ m = K.chargedPhiAtShares γ m 0 := fun K γ m h =>
    le_antisymm (chargedLfp_le_of_isSupersolution (h _).le)
      (chargedPhiAtShares_zero_le_chargedLfp γ m)
  have hpc : ∀ (γ : ∀ R, H.Production R → ℝ≥0) (x : Unit → ℝ≥0∞) (p : H.Production ()),
      H.prodCharge γ x p = γ () p := fun γ x p => by simp [prodCharge, H]
  have hb : ∀ f : H.Production () → ℝ≥0∞, ∑ p, f p = f true + f false := fun f =>
    Fintype.sum_bool f
  have h4 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  refine ⟨H, fun _ _ => 1, fun _ _ => 4⁻¹, fun _ => {true}, fun _ => 1, fun _ => ?_,
    fun _ _ => le_rfl, ?_, ?_⟩
  · rw [shareScale_apply, tsum_fintype, hb]
    exact h4
  · have hL := hconst H.withTailStop (H.tailStopCharge (fun _ _ => 1) fun _ => 1)
      (H.tailStopShares (fun _ _ => 4⁻¹) fun _ => {true}) fun x => by
        funext R
        simp only [withTailStop_chargedPhiAtShares_apply, hpc]
    rw [ruleCutLowerEnd, hL, withTailStop_chargedPhiAtShares_apply]
    simp only [hpc, tailShare, keptShares_apply, tsum_fintype]
    simp only [hb, Set.indicator_apply]
    simp [h4]
  · have hk : H.shareScale (H.keptShares (fun _ _ => 4⁻¹) fun _ => {true}) () = 4⁻¹ := by
      rw [shareScale_apply, tsum_fintype]
      simp [keptShares_apply, Set.indicator_apply]
    rw [hconst H _ _ fun x => by funext R; simp only [chargedPhiAtShares_apply, hpc],
      chargedPhiAtShares_apply, hk]
    simp only [hpc, tsum_fintype]
    simp only [hb, keptShares_apply, Set.indicator_apply]
    simp [ENNReal.div_self (show (4 : ℝ≥0∞)⁻¹ ≠ 0 by simp) (show (4 : ℝ≥0∞)⁻¹ ≠ ⊤ by simp)]

/-! ### Convergence of the rescaled rule cut on every countable skeleton -/

/-- **The rescaled rule cut converges to the least fixed point on every countable skeleton**:
under a charge floor at a share profile, along an increasing family of kept sets exhausting every
rule's productions, the least fixed points at the kept shares divided by their share scale
converge to `Γ̄_m` at every rule, `⊤` included at a rule that is not productive; the skeleton need
not be productive. -/
theorem tendsto_chargedLfp_rescaled_of_isShareProfile_of_hasChargeFloor
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m)
    (hfl : G.HasChargeFloor γ) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) (R : V) :
    Tendsto (fun N => G.chargedLfp γ
        (fun R p => G.keptShares m (A N) R p / G.shareScale (G.keptShares m (A N)) R) R) atTop
      (𝓝 (G.chargedLfp γ m R)) := by
  obtain ⟨c, hc, hcγ⟩ := hfl
  have hms : ∀ R, G.shareScale m R ≠ ⊤ := fun R => by rw [hm.2 R]; exact ENNReal.one_ne_top
  have hlow := (monotone_tendsto_ruleCutLowerEnd hms (g := fun _ => c) (fun _ => hc) hcγ hA
    hex).2.2 R
  have hup := tendsto_chargedLfp_keptShares_of_hasChargeFloor hm.1 ⟨c, hc, hcγ⟩
    (fun R => (hm.2 R).le) hA hex R
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun N => ?_) (fun N => ?_)
  · exact (ruleCutLowerEnd_le_rescaled_le_keptShares hm.2 fun R p _ => hcγ R p).1 R
  · exact (ruleCutLowerEnd_le_rescaled_le_keptShares (g := fun _ => c) hm.2
      fun R p _ => hcγ R p).2 R

/-- **The rows of the rescaled rule cut converge on every countable skeleton**, production by
production, at a rule whose least fixed point is finite: under a charge floor at a share profile,
along an increasing family of kept sets exhausting every rule's productions, the pricing output at
the rescaled kept shares and their least fixed point converges to the pricing output at `Γ̄_m`. -/
theorem tendsto_pricingOutput_rescaled_of_hasChargeFloor {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) (hfl : G.HasChargeFloor γ)
    {A : ℕ → ∀ R, Set (G.Production R)} (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R)
    (hex : ∀ R p, ∃ N, p ∈ A N R) (R : V) (p : G.Production R) (hR : G.chargedLfp γ m R ≠ ⊤) :
    Tendsto (fun N =>
        G.pricingOutput γ (fun R p => G.keptShares m (A N) R p /
            G.shareScale (G.keptShares m (A N)) R)
          (G.chargedLfp γ (fun R p => G.keptShares m (A N) R p /
            G.shareScale (G.keptShares m (A N)) R)) R p) atTop
      (𝓝 (G.pricingOutput γ m (G.chargedLfp γ m) R p)) := by
  have hshares := tendsto_rescaled_keptShares hm.1 hA hex R p
  rw [hm.2 R, div_one] at hshares
  exact tendsto_pricingOutput_of_ne_top (hfl.hasPerRuleChargeFloor.isPositiveCharge R p) hshares
    (hm.1 R p).2 (fun S => tendsto_chargedLfp_rescaled_of_isShareProfile_of_hasChargeFloor hm hfl
      hA hex S) hR

/-- **The rows of the rescaled rule cut converge in total variation on every countable skeleton**,
at a rule whose least fixed point is finite, under a charge floor at a share profile, along an
increasing family of kept sets exhausting every rule's productions: `Σ_p |P^N(p|R) − P(p|R)| → 0`,
the absolute difference written `(a − b) + (b − a)`. -/
theorem tendsto_tsum_pricingOutput_rescaled_of_hasChargeFloor
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsShareProfile m) (hfl : G.HasChargeFloor γ) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) (R : V)
    (hR : G.chargedLfp γ m R ≠ ⊤) :
    Tendsto (fun N => ∑' p,
        ((G.pricingOutput γ (fun R p => G.keptShares m (A N) R p /
            G.shareScale (G.keptShares m (A N)) R)
          (G.chargedLfp γ (fun R p => G.keptShares m (A N) R p /
            G.shareScale (G.keptShares m (A N)) R)) R p -
          G.pricingOutput γ m (G.chargedLfp γ m) R p) +
        (G.pricingOutput γ m (G.chargedLfp γ m) R p -
          G.pricingOutput γ (fun R p => G.keptShares m (A N) R p /
            G.shareScale (G.keptShares m (A N)) R)
          (G.chargedLfp γ (fun R p => G.keptShares m (A N) R p /
            G.shareScale (G.keptShares m (A N)) R)) R p))) atTop (𝓝 0) := by
  have hRF : G.HasPositiveRuleFloor γ m :=
    hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile hm
  have hΓpos := chargedLfp_pos hRF R
  have hΓfin : G.chargedLfp γ m R ≠ ⊤ := hR
  have hsum : ∑' p, G.pricingOutput γ m (G.chargedLfp γ m) R p = 1 :=
    tsum_pricingOutput hΓpos hΓfin (congrFun (chargedPhiAtShares_chargedLfp γ m) R)
  have hZ := tendsto_chargedLfp_rescaled_of_isShareProfile_of_hasChargeFloor hm hfl hA hex R
  refine ENNReal.tendsto_tsum_tsub_add_tsub_of_tendsto (by rw [hsum]; exact ENNReal.one_ne_top) ?_
    fun p => tendsto_pricingOutput_rescaled_of_hasChargeFloor hm hfl hA hex R p hR
  filter_upwards [(tendsto_order.1 hZ).1 0 hΓpos,
    (tendsto_order.1 hZ).2 _ (ENNReal.lt_add_right hΓfin one_ne_zero)] with N hpos hfin
  rw [hsum]
  exact tsum_pricingOutput hpos (ne_top_of_lt hfin)
    (congrFun (chargedPhiAtShares_chargedLfp γ _) R)

/-- **The mean matrix of the rescaled rule cut converges entrywise on every countable skeleton**, at
an entry `(R, S)` whose row rule `R` has a finite least fixed point, under a charge floor at a share
profile, along an increasing family of kept sets exhausting every rule's productions; the least
fixed point at `S` may be `⊤`. -/
theorem tendsto_meanMatrix_rescaled_of_hasChargeFloor {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m)
    (hfl : G.HasChargeFloor γ) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) (R S : V)
    (hR : G.chargedLfp γ m R ≠ ⊤) :
    Tendsto (fun N => G.meanMatrix (G.pricingOutput γ (fun R p => G.keptShares m (A N) R p /
            G.shareScale (G.keptShares m (A N)) R)
          (G.chargedLfp γ (fun R p => G.keptShares m (A N) R p /
            G.shareScale (G.keptShares m (A N)) R))) R S) atTop
      (𝓝 (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) R S)) := by
  have hRF : G.HasPositiveRuleFloor γ m :=
    hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile hm
  set Γ := G.chargedLfp γ m with hΓdef
  set ms := fun N => fun R p => G.keptShares m (A N) R p / G.shareScale (G.keptShares m (A N)) R
    with hmsdef
  set Z := fun N => G.chargedLfp γ (ms N) with hZdef
  have hZR := tendsto_chargedLfp_rescaled_of_isShareProfile_of_hasChargeFloor hm hfl hA hex R
  have hZS := tendsto_chargedLfp_rescaled_of_isShareProfile_of_hasChargeFloor hm hfl hA hex S
  have hΓS : 0 < Γ S := chargedLfp_pos hRF S
  set b := min 1 (Γ S / 2) with hbdef
  have hb0 : b ≠ 0 := (lt_min one_pos (ENNReal.half_pos hΓS.ne')).ne'
  have hbtop : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have hbΓ : b < Γ S := by
    by_cases hS : Γ S = ⊤
    · rw [hS]; exact lt_top_iff_ne_top.mpr hbtop
    · exact (min_le_right _ _).trans_lt (ENNReal.half_lt_self hΓS.ne' hS)
  set C := 2 * ((Γ R + 1) / b) with hC
  have hCfin : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨hR, ENNReal.one_ne_top⟩) hb0)
  simp only [meanMatrix_apply]
  refine ENNReal.tendsto_tsum_of_dominated_convergence (b := fun p => C * m R p) ?_ ?_ ?_
  · rw [ENNReal.tsum_mul_left, ← shareScale_apply, hm.2 R, mul_one]
    exact hCfin
  · have hs : ∀ᶠ N in atTop, (1 / 2 : ℝ≥0∞) < G.shareScale (G.keptShares m (A N)) R :=
      (tendsto_order.1 (tendsto_shareScale_keptShares m hA hex R)).1 _ (by
        rw [hm.2 R]; norm_num)
    filter_upwards [hs, (tendsto_order.1 hZR).2 _ (ENNReal.lt_add_right (hR) one_ne_zero),
      (tendsto_order.1 hZS).1 _ hbΓ]
      with N hsN hZRN hZSN
    intro p
    set g := G.prodCharge γ (Z N) p with hg
    have hg0 : g ≠ 0 := (prodCharge_pos (Z N) (hfl.hasPerRuleChargeFloor.isPositiveCharge R p)).ne'
    have hshare : ms N R p ≤ 2 * m R p := by
      calc ms N R p ≤ m R p / (1 / 2) :=
            ENNReal.div_le_div (keptShares_le m _ R p) hsN.le
        _ = 2 * m R p := by rw [one_div, div_eq_mul_inv, inv_inv, mul_comm]
    have hkey : G.pricingOutput γ (ms N) (Z N) R p * G.mult R p S ≤ ms N R p * Z N R / b := by
      by_cases hgt : g = ⊤
      · rw [pricingOutput_apply, ← hg, hgt, ENNReal.div_top, zero_mul]
        exact zero_le
      have hc : (G.mult R p S : ℝ≥0∞) ≤ g / b := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hb0) (Or.inl hbtop), hg, prodCharge_eq_tsum]
        exact (mul_le_mul_right hZSN.le _).trans (le_add_left (ENNReal.le_tsum S))
      calc G.pricingOutput γ (ms N) (Z N) R p * G.mult R p S
          ≤ ms N R p * Z N R / g * (g / b) := by
            rw [pricingOutput_apply, ← hg]
            gcongr
        _ = ms N R p * Z N R / b := by
            simp only [div_eq_mul_inv]
            rw [mul_assoc (ms N R p * Z N R), ← mul_assoc g⁻¹, ENNReal.inv_mul_cancel hg0 hgt,
              one_mul]
    calc G.pricingOutput γ (ms N) (Z N) R p * G.mult R p S ≤ ms N R p * Z N R / b := hkey
      _ ≤ 2 * m R p * (Γ R + 1) / b := by
          gcongr
      _ = C * m R p := by
          rw [hC]
          simp only [div_eq_mul_inv]
          ring
  · intro p
    exact ENNReal.Tendsto.mul_const
      (tendsto_pricingOutput_rescaled_of_hasChargeFloor hm hfl hA hex R p hR)
      (Or.inr (ENNReal.natCast_ne_top _))

/-- **The charge per node of the rescaled rule cut converges on every countable skeleton**, at a
rule whose least fixed point is finite, under a charge floor at a share profile, along an increasing
family of kept sets exhausting every rule's productions. -/
theorem tendsto_chargePerNode_rescaled_of_hasChargeFloor {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m)
    (hfl : G.HasChargeFloor γ) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) (R : V)
    (hR : G.chargedLfp γ m R ≠ ⊤) :
    Tendsto (fun N => G.chargePerNode γ (G.pricingOutput γ (fun R p => G.keptShares m (A N) R p /
            G.shareScale (G.keptShares m (A N)) R)
          (G.chargedLfp γ (fun R p => G.keptShares m (A N) R p /
            G.shareScale (G.keptShares m (A N)) R))) R) atTop
      (𝓝 (G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m)) R)) := by
  have hΓfin : G.chargedLfp γ m R ≠ ⊤ := hR
  set ms := fun N => fun R p => G.keptShares m (A N) R p / G.shareScale (G.keptShares m (A N)) R
    with hmsdef
  set Z := fun N => G.chargedLfp γ (ms N) with hZdef
  have hZR := tendsto_chargedLfp_rescaled_of_isShareProfile_of_hasChargeFloor hm hfl hA hex R
  set C := 2 * (G.chargedLfp γ m R + 1) with hC
  have hCfin : C ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.mpr ⟨hΓfin, ENNReal.one_ne_top⟩)
  simp only [chargePerNode]
  refine ENNReal.tendsto_tsum_of_dominated_convergence (b := fun p => C * m R p) ?_ ?_ ?_
  · rw [ENNReal.tsum_mul_left, ← shareScale_apply, hm.2 R, mul_one]
    exact hCfin
  · have hs : ∀ᶠ N in atTop, (1 / 2 : ℝ≥0∞) < G.shareScale (G.keptShares m (A N)) R :=
      (tendsto_order.1 (tendsto_shareScale_keptShares m hA hex R)).1 _ (by
        rw [hm.2 R]; norm_num)
    filter_upwards [hs, (tendsto_order.1 hZR).2 _ (ENNReal.lt_add_right hΓfin one_ne_zero)]
      with N hsN hZRN
    intro p
    have hshare : ms N R p ≤ 2 * m R p := by
      calc ms N R p ≤ m R p / (1 / 2) :=
            ENNReal.div_le_div (keptShares_le m _ R p) hsN.le
        _ = 2 * m R p := by rw [one_div, div_eq_mul_inv, inv_inv, mul_comm]
    -- the row entry times the charge is at most `m^N_p·Z(R)`
    have hkey : G.pricingOutput γ (ms N) (Z N) R p * γ R p ≤ ms N R p * Z N R := by
      rw [pricingOutput_apply]
      set g := G.prodCharge γ (Z N) p with hg
      have hγg : (γ R p : ℝ≥0∞) ≤ g := le_prodCharge γ _ p
      calc ms N R p * Z N R / g * γ R p ≤ ms N R p * Z N R / g * g := by gcongr
        _ ≤ ms N R p * Z N R := by
            rcases eq_or_ne g 0 with h0 | h0
            · simp [h0]
            rcases eq_or_ne g ⊤ with ht | ht
            · simp [ht]
            rw [ENNReal.div_mul_cancel h0 ht]
    calc G.pricingOutput γ (ms N) (Z N) R p * γ R p ≤ ms N R p * Z N R := hkey
      _ ≤ 2 * m R p * (G.chargedLfp γ m R + 1) := by gcongr
      _ = C * m R p := by rw [hC]; ring
  · intro p
    exact ENNReal.Tendsto.mul_const
      (tendsto_pricingOutput_rescaled_of_hasChargeFloor hm hfl hA hex R p hR)
      (Or.inr ENNReal.coe_ne_top)

/-! ### The pricing outputs of the rescaled rule cut on every countable skeleton -/

end CountableSkeleton

end PricedGrammars
