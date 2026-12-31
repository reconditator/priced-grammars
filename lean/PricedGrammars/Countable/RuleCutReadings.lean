/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LeastFixedPoint
public import PricedGrammars.Countable.RuleCut
import PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence

/-!
# The rule cut: a rule with nothing kept, the limit of the cut, the comparison at infinity

Three readings of the rule cut. A rule at which the cut keeps nothing is priced at `∞`. Along an
increasing family that exhausts the productions the least fixed points of the cut decrease to a
fixed point of the grammar's pricing map, between the least and the greatest one. And a subsolution
and a supersolution are compared from their values outside finitely many rules at the cut's shares
too.

## Main results

* `CountableSkeleton.chargedPhiAtShares_keptShares_eq_top_of_eq_empty` — a rule with nothing kept is
  priced at `∞`, at every vector; so is the least fixed point there.
* `CountableSkeleton.chargedLfp_le_iInf_chargedLfp_keptShares_le_gfp` — the limit of the cut is a
  fixed point between the least and the greatest.
* `CountableSkeleton.mul_le_of_eventually_mul_le_keptShares` — the comparison at infinity at the
  kept shares of a cut that keeps a production of positive charge at every rule.

## Modeling decisions

* The rule cut is `CountableSkeleton.keptShares`: the shares on the kept productions, zero off them.

## Scope

* Which fixed point the cut tends to is not decided by the grammar alone: it depends on the family
  (`PricedGrammars.Witness.CountableRuleCutFamilyWitness`).

## Tags

countable skeleton, rule cut, kept shares, fixed point
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **A rule with nothing kept is priced at `∞`**: the pricing map of the cut has the value `∞`
there at every vector, and so does its least fixed point; no hypothesis on the charge or the
shares. -/
theorem chargedPhiAtShares_keptShares_eq_top_of_eq_empty (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {A : ∀ R, Set (G.Production R)} {R : V} (hA : A R = ∅) :
    (∀ x, G.chargedPhiAtShares γ (G.keptShares m A) x R = ⊤) ∧
      G.chargedLfp γ (G.keptShares m A) R = ⊤ := by
  have h : ∀ x, G.chargedPhiAtShares γ (G.keptShares m A) x R = ⊤ := fun x => by
    rw [chargedPhiAtShares_apply]
    simp [keptShares_apply, hA]
  exact ⟨h, by rw [← chargedPhiAtShares_chargedLfp, h]⟩

/-- With every production kept the kept shares are the shares. -/
theorem keptShares_univ_eq (m : ∀ R, G.Production R → ℝ≥0∞) :
    G.keptShares m (fun _ => Set.univ) = m := by
  funext R p
  simp [keptShares_apply]

/-- **The limit of the cut is a fixed point between the least and the greatest**: along a family of
kept sets increasing and exhausting every rule's productions, the infimum of the cuts' least fixed
points is a fixed point of the grammar's pricing map; no hypothesis on the charge or the shares. -/
theorem chargedLfp_le_iInf_chargedLfp_keptShares_le_gfp (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) :
    G.chargedPhiAtShares γ m (⨅ N, G.chargedLfp γ (G.keptShares m (A N))) =
        ⨅ N, G.chargedLfp γ (G.keptShares m (A N)) ∧
      G.chargedLfp γ m ≤ ⨅ N, G.chargedLfp γ (G.keptShares m (A N)) ∧
      ⨅ N, G.chargedLfp γ (G.keptShares m (A N)) ≤ (G.chargedPhiAtShares γ m).gfp := by
  have h := chargedPhiAtShares_iInf_chargedLfp_keptShares γ m hA hex
  exact ⟨h, le_iInf (antitone_chargedLfp_keptShares γ m hA).2, OrderHom.le_gfp _ h.ge⟩

/-- **The comparison at infinity on the rule cut**: at unnormalised shares, where the cut keeps a
production of positive charge at every rule, let `y` be a finite subsolution and `y'` a
supersolution, positive at every rule, of the rule cut's operator. If `a ≤ 1` and `a·y ≤ y'` outside
a finite set of rules, then `a·y ≤ y'` at every rule. -/
theorem mul_le_of_eventually_mul_le_keptShares {A : ∀ R, Set (G.Production R)}
    (hγ : ∀ R, ∃ q ∈ A R, 0 < γ R q) (hm : G.IsUnnormalizedShares m) {y y' : V → ℝ≥0∞}
    (hy : G.IsSubsolution γ (G.keptShares m A) y) (hyt : ∀ R, y R ≠ ⊤)
    (hy' : G.IsSupersolution γ (G.keptShares m A) y') (hy'0 : ∀ R, y' R ≠ 0) {a : ℝ≥0∞}
    (ha : a ≤ 1) (hev : ∀ᶠ R in Filter.cofinite, a * y R ≤ y' R) (R : V) : a * y R ≤ y' R :=
  mul_le_of_eventually_mul_le_of_share
    (fun R => by
      obtain ⟨q, hqA, hq⟩ := hγ R
      refine ⟨q, hq, ?_⟩
      rw [keptShares_apply, Set.indicator_of_mem hqA]
      exact hm R q) hy hyt hy' hy'0 ha hev R

end CountableSkeleton

end PricedGrammars
