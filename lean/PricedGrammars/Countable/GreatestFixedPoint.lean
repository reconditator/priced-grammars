/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem
import PricedGrammars.Classical.Order.CountableProductFixedPoint
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PricingMap

/-!
# The least and the greatest fixed point of the charged operator: the shorted and the open network

Every fixed point of the charged operator `Φ_m` in `[0, ∞]^V` lies between the iterate from `0` and
the iterate from `⊤` at every step. The iterates from `⊤` decrease to the greatest fixed point
`OrderHom.gfp Φ_m`, at every charge and all shares, and at unnormalised shares it lies below the
structural bound; the iterates from `0` increase to the least fixed point under the positive rule
floor (RF) or on finitely many rules. In the network reading the iterate from `0` is the network
shorted below depth `n` and the iterate from `⊤` the network cut open there. Under (RF) on a
productive skeleton at unnormalised shares the solved charge is unique exactly when the two limits
agree at every rule.

## Main results

* `CountableSkeleton.iterate_zero_le_and_le_iterate_top` — every fixed point `x` has
  `Φ_m^n(0) ≤ x ≤ Φ_m^n(⊤)` at every `n`; no hypothesis.
* `CountableSkeleton.antitone_iterate_top`, `CountableSkeleton.gfp_eq_iInf_iterate_top`,
  `CountableSkeleton.tendsto_iterate_top_gfp` — the iterates from `⊤` decrease to the greatest
  fixed point; no hypothesis.
* `CountableSkeleton.iterate_top_le_structuralBound`,
  `CountableSkeleton.gfp_le_structuralBound` — at unnormalised shares `Φ_m^k(⊤)(R) ≤ bnd_m(R)` at
  the productive rules of productive depth at most `k`, and the greatest fixed point lies below
  the structural bound.
* `CountableSkeleton.tendsto_iterate_zero_chargedLfp` — under (RF) the iterates from `0`
  increase to the least fixed point.
* `CountableSkeleton.isSolvedCharge_chargedLfp`, `CountableSkeleton.isSolvedCharge_gfp`
  — on a productive skeleton, under (RF) at unnormalised shares, the least and the greatest fixed
  points are solved charges.
* `CountableSkeleton.existsUnique_isSolvedCharge_iff` — on a productive skeleton, under (RF) at
  unnormalised shares, the solved charge is unique iff `⨆ n, Φ_m^n(0)(R) = ⨅ n, Φ_m^n(⊤)(R)` at
  every rule.

## Modeling decisions

* **The greatest fixed point is Mathlib's.** It is `OrderHom.gfp` of the charged operator on the
  complete lattice `[0, ∞]^V`; no new name is introduced for it.
* **Continuity from above is free.** The charged operator commutes with decreasing limits with no
  hypothesis (`CountableSkeleton.chargedPhiAtShares_iInf`), so Kleene's theorem from above
  applies at every charge and all shares; from below it needs (RF) or finitely many rules
  (`PricedGrammars/Countable/PricingMap.lean`).
* **Fewer hypotheses than the network statement.** The sandwich and the limit from `⊤` hold on every
  skeleton at every nonnegative function in place of the charge and all shares; the bound by
  `bnd_m` needs positive finite shares; the uniqueness criterion needs a productive skeleton, (RF)
  and unnormalised shares, and no positivity of that function.

## Scope

Whether the two limits agree is not decided here: under a charge floor, on a productive skeleton at
unnormalised shares of share scale at most one, they do, which is not proved in this module
(`CountableSkeleton.gfp_eq_chargedLfp_of_hasChargeFloor`); the witnesses where they differ have
infinitely many rules and are in
`PricedGrammars/Witness/CountableSolvedChargeContinuumWitness.lean`. The network reading of the
iterates as an unfolded network shorted or cut open at depth `n` is the interpretation of the
iterates from `0` and from `⊤`; the unfolded network is not formalised as an object.

## Tags

countable skeleton, greatest fixed point, least fixed point, Kleene iteration, sandwich,
structural bound, uniqueness, shorted network, open network
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The sandwich -/

/-- **The sandwich**: every fixed point of the charged operator lies between the iterate from `0`
and the iterate from `⊤` at every step. -/
theorem iterate_zero_le_and_le_iterate_top (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞} (hx : G.chargedPhiAtShares γ m x = x)
    (n : ℕ) :
    (G.chargedPhiAtShares γ m)^[n] 0 ≤ x ∧ x ≤ (G.chargedPhiAtShares γ m)^[n] ⊤ := by
  have hmono := (G.chargedPhiAtShares γ m).monotone.iterate n
  have hfix := Function.iterate_fixed hx n
  exact ⟨(hmono zero_le).trans_eq hfix, hfix.symm.trans_le (hmono le_top)⟩

/-! ### From above: the greatest fixed point -/

/-- The iterates of the charged operator from `⊤` decrease. -/
theorem antitone_iterate_top (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) :
    Antitone fun n => (G.chargedPhiAtShares γ m)^[n] ⊤ :=
  (G.chargedPhiAtShares γ m).monotone.antitone_iterate_of_map_le le_top

/-- **The greatest fixed point is the infimum of the iterates from `⊤`**, at every charge and
all shares. -/
theorem gfp_eq_iInf_iterate_top (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) :
    (G.chargedPhiAtShares γ m).gfp = ⨅ n, (G.chargedPhiAtShares γ m)^[n] ⊤ :=
  OrderHom.gfp_eq_iInf_iterate _ fun _ hx => chargedPhiAtShares_iInf γ m hx

/-- **The iterates from `⊤` converge to the greatest fixed point** at every rule. -/
theorem tendsto_iterate_top_gfp (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    Tendsto (fun n => (G.chargedPhiAtShares γ m)^[n] ⊤ R) atTop
      (𝓝 ((G.chargedPhiAtShares γ m).gfp R)) := by
  rw [gfp_eq_iInf_iterate_top, iInf_apply]
  exact tendsto_atTop_iInf fun _ _ hnk => antitone_iterate_top γ m hnk R

/-- The production charge is monotone in the values at the rules it
references. -/
theorem prodCharge_le_prodCharge (γ : ∀ R, G.Production R → ℝ≥0) {x y : V → ℝ≥0∞} {R : V}
    {p : G.Production R} (h : ∀ S, G.mult R p S ≠ 0 → x S ≤ y S) :
    G.prodCharge γ x p ≤ G.prodCharge γ y p := by
  unfold prodCharge
  gcongr with S hS
  exact h S (Finsupp.mem_support_iff.mp hS)

/-- **The iterate from `⊤` lies below the structural bound** at every productive rule of
productive depth at most `k`, at unnormalised shares. -/
theorem iterate_top_le_structuralBound (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {k : ℕ} :
    ∀ {R : V}, G.IsProductive R → G.depth R ≤ k →
      (G.chargedPhiAtShares γ m)^[k] ⊤ R ≤ G.structuralBound γ m R := by
  induction k with
  | zero => exact fun h hk => absurd (G.depth_pos h) (by omega)
  | succ k ih =>
    intro R h hk
    rw [Function.iterate_succ_apply', structuralBound_of_isProductive γ m h]
    refine (chargedPhiAtShares_apply_le_prodCharge_div γ _ (p := G.witnessProduction h)
      (hm R _).1.ne' (hm R _).2).trans ?_
    refine ENNReal.div_le_div_right (prodCharge_le_prodCharge γ fun S hS => ?_) _
    have hS' := G.witnessProduction_spec h hS
    exact ih hS'.1 (by omega)

/-- **The greatest fixed point lies below the structural bound**, at unnormalised shares (the
bound being `⊤` off the productive rules). -/
theorem gfp_le_structuralBound (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) :
    (G.chargedPhiAtShares γ m).gfp ≤ G.structuralBound γ m := by
  intro R
  by_cases h : G.IsProductive R
  · refine le_trans ?_ (iterate_top_le_structuralBound γ hm h le_rfl)
    exact (iterate_zero_le_and_le_iterate_top γ m (OrderHom.map_gfp _) _).2 R
  · rw [structuralBound_of_not_isProductive γ m h]
    exact le_top

/-! ### From below: the least fixed point -/

/-- **Under the positive rule floor (RF) the iterates from `0` converge to the least fixed point**
at every rule. -/
theorem tendsto_iterate_zero_chargedLfp {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hRF : G.HasPositiveRuleFloor γ m) (R : V) :
    Tendsto (fun n => (G.chargedPhiAtShares γ m)^[n] 0 R) atTop
      (𝓝 (G.chargedLfp γ m R)) := by
  rw [chargedLfp_eq_iSup_iterate hRF, iSup_apply]
  exact tendsto_atTop_iSup fun _ _ hnk => monotone_iterate_zero γ m hnk R

/-! ### Uniqueness: the two limits -/

/-- **The least fixed point is a solved charge** on a productive skeleton, under (RF) at
unnormalised shares: finite below the structural bound, positive above the rule floor. -/
theorem isSolvedCharge_chargedLfp {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hG : G.Productive) (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) :
    G.IsSolvedCharge γ m (G.chargedLfp γ m) where
  pos := chargedLfp_pos hRF
  ne_top R := ((chargedLfp_le_structuralBound_of_isProductive γ hm (hG R)).1.trans_lt
    (structuralBound_lt_top γ hm (hG R))).ne
  fixed := chargedPhiAtShares_chargedLfp γ m

/-- **The greatest fixed point is a solved charge** on a productive skeleton, under the positive
rule floor (RF) at unnormalised shares. -/
theorem isSolvedCharge_gfp {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hG : G.Productive) (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) :
    G.IsSolvedCharge γ m (G.chargedPhiAtShares γ m).gfp where
  pos R := (chargedLfp_pos hRF R).trans_le ((G.chargedPhiAtShares γ m).lfp_le_gfp R)
  ne_top R := ((gfp_le_structuralBound γ hm R).trans_lt (structuralBound_lt_top γ hm (hG R))).ne
  fixed := OrderHom.map_gfp _

/-- **Uniqueness is the agreement of the shorted and the open limit**: on a productive skeleton,
under the positive rule floor (RF) at unnormalised shares, the fixed point finite and positive at
every rule is unique iff `⨆ n, Φ_m^n(0)(R) = ⨅ n, Φ_m^n(⊤)(R)` at every rule. -/
theorem existsUnique_isSolvedCharge_iff {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hG : G.Productive) (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) :
    (∃! x, G.IsSolvedCharge γ m x) ↔
      ∀ R, ⨆ n, (G.chargedPhiAtShares γ m)^[n] 0 R = ⨅ n, (G.chargedPhiAtShares γ m)^[n] ⊤ R := by
  have hlim : (∀ R, ⨆ n, (G.chargedPhiAtShares γ m)^[n] 0 R =
      ⨅ n, (G.chargedPhiAtShares γ m)^[n] ⊤ R) ↔
      G.chargedLfp γ m = (G.chargedPhiAtShares γ m).gfp := by
    rw [chargedLfp_eq_iSup_iterate hRF, gfp_eq_iInf_iterate_top, funext_iff]
    simp only [iSup_apply, iInf_apply]
  rw [hlim]
  constructor
  · rintro ⟨x, -, hx⟩
    exact (hx _ (isSolvedCharge_chargedLfp hG hm hRF)).trans
      (hx _ (isSolvedCharge_gfp hG hm hRF)).symm
  · intro heq
    refine ⟨_, isSolvedCharge_chargedLfp hG hm hRF, fun y hy => le_antisymm ?_ ?_⟩
    · exact heq ▸ (G.chargedPhiAtShares γ m).le_gfp hy.fixed.ge
    · exact chargedLfp_le_of_isSupersolution hy.fixed.le

end CountableSkeleton

end PricedGrammars

end
