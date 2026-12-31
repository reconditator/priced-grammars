/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteRuleShareScale
public import PricedGrammars.Countable.WallLimitSet
import PricedGrammars.Classical.Topology.ClusterPoint
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.LeastShareScaleByClass

/-!
# With finitely many productions at every rule, every limit point of the read-off is a row: share
scale `ρ_glob`, deficit `1 − ρ`

Let the rows be finite, the charge have a floor and a ceiling, and the global rate `ρ = ρ_glob(R)`
be finite. At each `𝔰 > ρ` the read-off `sp^𝔰/𝔰` at `R` sums to one
(`CountableSkeleton.tsum_shareScaleReadOff`, the discounted expected charge being positive and
finite there), and a finite sum is continuous: every limit point `L` of the read-off as `𝔰 ↓ ρ`
(every point of the dial limit set `CountableSkeleton.dialLimitSet`) sums to one. The
unnormalised shares `𝔰·sp^𝔰/𝔰` then have `ρ·L` as a limit point, of share scale `ρ`, short of one
by `1 − ρ` at `ρ ≤ 1`; no row mass is lost.

## Main results

* `CountableSkeleton.tsum_eq_one_of_mem_dialLimitSet` — finitely many productions at every rule,
  a charge floor and ceiling, `ρ_glob(R) < ∞`: every `L` in the dial limit set has `Σ_p L_p = 1`,
  `ρ·L` is a limit point of `𝔰 • sp^𝔰/𝔰`, `Σ_p ρ·L_p = ρ`, and `Σ_p ρ·L_p + (1 − ρ) = 1` at `ρ ≤ 1`.

## Modeling decisions

* The read-off is `CountableSkeleton.shareScaleReadOff` (normalised to sum one); limit points are
  cluster points along `𝓝[>] ρ_glob(R)`, so laws without a dial limit are covered.

## Scope

* Finitely many productions at every rule is assumed: on a rule with infinitely many productions a
  limit point is not addressed here.

## Tags

countable skeleton, wall, read-off, share scale, deficit, finitely many productions
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped NNReal ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Every limit point of the read-off where every rule has finitely many productions is a row; its
unnormalised form has share scale `ρ_glob`.** Where every rule has finitely many productions, at a
charge with a floor and a ceiling, with `ρ = ρ_glob(R) < ∞`, every limit point `L` of the read-off
at `R` as `𝔰 ↓ ρ` has `Σ_p L_p = 1`; `ρ·L` is a limit point of the unnormalised shares `𝔰·sp^𝔰/𝔰`,
with `Σ_p ρ·L_p = ρ`, and `Σ_p ρ·L_p + (1 − ρ) = 1` when `ρ ≤ 1`. -/
theorem tsum_eq_one_of_mem_dialLimitSet (hrow : G.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ)
    (Q : G.ProperLaw) {R : V} (hρ : G.globalRate Q.rows R ≠ ⊤) :
    ∀ L ∈ G.dialLimitSet γ Q R, ∑' p, L p = 1 ∧
      MapClusterPt (G.globalRate Q.rows R • L) (𝓝[>] (G.globalRate Q.rows R))
        (fun s => s • G.shareScaleReadOff γ s Q R) ∧
      ∑' p, G.globalRate Q.rows R * L p = G.globalRate Q.rows R ∧
      (G.globalRate Q.rows R ≤ 1 →
        ∑' p, G.globalRate Q.rows R * L p + (1 - G.globalRate Q.rows R) = 1) := by
  intro L hL
  have : Finite (G.Production R) := hrow R
  have : Fintype (G.Production R) := Fintype.ofFinite _
  have e : ∀ f : G.Production R → ℝ≥0∞, ∑' p, f p = ∑ p, f p := fun f => tsum_fintype f
  have heq : ∀ᶠ s in 𝓝[>] (G.globalRate Q.rows R), ∑ p, G.shareScaleReadOff γ s Q R p = 1 := by
    filter_upwards [Ioo_mem_nhdsGT (ENNReal.lt_add_right hρ one_ne_zero)] with s hs
    have hs0 : s ≠ 0 := (pos_of_gt hs.1).ne'
    have hst : s ≠ ⊤ := ne_top_of_lt hs.2
    rw [← e]
    exact tsum_shareScaleReadOff γ Q hs0 hst
      (discountedExpectedCharge_pos hfl.hasPerRuleChargeFloor.isPositiveCharge Q hst R).ne'
      ((discountedExpectedCharge_ne_top_iff hrow Q hfl hb hs0 hst R).2 (Or.inl hs.1))
  have hsumc : Continuous fun f : G.Production R → ℝ≥0∞ => ∑ p, f p :=
    continuous_finsetSum _ fun p _ => continuous_apply p
  have h1 : ∑ p, L p = 1 := (hL.continuousAt_comp hsumc.continuousAt).eq_of_tendsto
    (tendsto_const_nhds.congr' (heq.mono fun _ h => h.symm))
  have hL1 : ∀ p, L p ≠ ⊤ := fun p => ne_top_of_le_ne_top ENNReal.one_ne_top
    (h1 ▸ Finset.single_le_sum (fun q _ => bot_le) (Finset.mem_univ p))
  have hj := hL.prodMk_of_tendsto (v := id)
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (G.globalRate Q.rows R)) _)
  have hg : ContinuousAt (fun x : (G.Production R → ℝ≥0∞) × ℝ≥0∞ => x.2 • x.1)
      (L, G.globalRate Q.rows R) := by
    refine tendsto_pi_nhds.2 fun p => ?_
    exact ENNReal.Tendsto.mul (continuous_snd.tendsto _) (Or.inr (hL1 p))
      (((continuous_apply p).comp continuous_fst).tendsto _) (Or.inr hρ)
  refine ⟨by rw [e, h1], hj.continuousAt_comp hg, ?_, fun hle => ?_⟩
  · rw [ENNReal.tsum_mul_left, e, h1, mul_one]
  · rw [ENNReal.tsum_mul_left, e, h1, mul_one, add_tsub_cancel_of_le hle]

end CountableSkeleton

end PricedGrammars
