/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCutLowerEnd
public import PricedGrammars.Countable.SetRestriction
public import PricedGrammars.Countable.SolverObjects
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.ExitPointValueWindow
import PricedGrammars.Countable.FiniteRuleUniqueness
import PricedGrammars.Countable.FrozenWindowScheme
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.GreatestFixedPointAgreement
import PricedGrammars.Countable.PhantomShare
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ProductiveRestrictionHarmonicPart
import PricedGrammars.Countable.RuleCutJointBracket
import PricedGrammars.Countable.RuleTruncation

/-!
# Under the rule floor, rule truncations read the greatest fixed point

Hold every rule outside a set `F` at `⊤` (the layer operator of `CountableSkeleton.layerPhiAtShares`
with the value `⊤`). When only finitely many rules lie outside `F`, under the rule floor (RF) and at
shares of share scale at most one, the layer has one fixed point in `[0, ∞]^V`: its greatest fixed
point is its least.

The greatest fixed point `x^⊤_m` of the charged operator `Φ_m` lies below the least fixed point of
every such layer under (RF), as long as the share scale is at most one at the rules where `x^⊤_m` is
`⊤`. There the layer is `⊤` too; where `x^⊤_m` is finite, the largest ratio of `x^⊤_m` to the
layer's fixed point over the finitely many released rules is at most one. For an indexing of the
rules with finite levels, the rule truncations, and the upper system of the joint bracket of the
rule cut and the rule truncation, therefore decrease to `x^⊤_m` at every rule, with no charge floor.
On a productive skeleton at unnormalised shares `x^⊤_m` is finite at every rule, and no bound on the
share scale is asked.

## Main definitions

* `CountableSkeleton.closedRestriction` — the skeleton on a set `P` of rules whose productions
  are the productions of nonzero share with every reference in `P`.

## Main results

* `CountableSkeleton.chargedPhiAtShares_closedRestriction` — at a vector that is `⊤` off `P`, the
  charged operator of the skeleton at a rule of `P` is that of the restriction; any charge, shares.
* `CountableSkeleton.gfp_layerPhiAtShares_top_eq_lfp` — finitely many rules outside `F`, (RF),
  share scale at most one: the layer at `F` with the value `⊤` has its
  greatest fixed point equal to its least.
* `CountableSkeleton.gfp_eq_top_of_not_isProductive` — `x^⊤_m` is `⊤` at every rule that is not
  productive, at every charge and all shares.
* `CountableSkeleton.lfp_layerPhiAtShares_top_eq_top_of_gfp_eq_top`,
  `CountableSkeleton.gfp_le_lfp_layerPhiAtShares_top` — finitely many rules outside `F`, (RF), share
  scale at most one at the rules where `x^⊤_m` is `⊤`: there the least fixed point of that layer is
  `⊤`, and at every rule it lies above `x^⊤_m`.
* `CountableSkeleton.iInf_lfp_layerPhiAtShares_top_eq_gfp`,
  `CountableSkeleton.tendsto_lfp_layerPhiAtShares_top_gfp` — for an indexing `e` with finite
  levels `{R | e R ≤ N}`, under the same two hypotheses: the rule truncations decrease to the
  greatest fixed point at every rule.
* `CountableSkeleton.chargedPhiAtShares_iInf_lfp_layerPhiAtShares_keptShares` — along an
  increasing family of kept sets exhausting every rule's productions, the infimum of the upper
  system of the joint bracket is a fixed point of `Φ_m`; no other hypothesis.
* `CountableSkeleton.iInf_lfp_layerPhiAtShares_keptShares_eq_gfp`,
  `CountableSkeleton.tendsto_lfp_layerPhiAtShares_keptShares_gfp` — under the hypotheses of the
  truncation, the upper system of the joint bracket decreases to the greatest fixed point at every
  rule as both indices grow.
* `CountableSkeleton.ruleCut_ruleTruncation_joint_bracket_gfp` — with the lower system of the joint
  bracket (a tail stop's charge positive and at most every charge of its rule), under (RF) and at
  share scale at most one at every rule: `lo ≤ Γ̄_m ≤ x^⊤_m ≤ hi`, `lo → Γ̄_m`, `hi → x^⊤_m`, and
  the two ends have a common limit at a rule exactly when `Γ̄_m = x^⊤_m` there (where `x^⊤_m` is
  finite: `hi − lo → 0` exactly then); no charge floor, no productive skeleton.
* `CountableSkeleton.existsUnique_isSolvedCharge_iff_joint_bracket_closes` — on a productive
  skeleton at unnormalised shares, under the same hypotheses: there is exactly one solved charge
  iff `hi − lo → 0` at every rule.

## Modeling decisions

* **The restriction keeps shares as given.** A production of the restriction is a production of
  the skeleton with nonzero share all of whose references lie in `P` (the case of
  `CountableSkeleton.setRestriction` with those productions kept); its share, charge and references
  are the skeleton's. A production of share zero contributes nothing to the charged
  operator, and one referencing a rule held at `⊤` contributes `m / ⊤ = 0`, so dropping both
  leaves the operator unchanged on `P`. Nonemptiness of every rule's productions is a hypothesis of
  the definition.
* **Finite levels.** The indexing `e : V → ℕ` is asked to have finite levels: `{R | e R ≤ N}` is
  finite for every `N` (an injective indexing has them). The stage at `N` then has finitely many
  rules, and only there is the uniqueness of its fixed point used.
* **Where the hypotheses enter.** (RF) makes the stage's least fixed point positive, and the charge
  positive at every production of nonzero share. The statements on the rule truncations and on the
  upper system read the share scale at the rules where `x^⊤_m` is `⊤` only; the uniqueness of the
  stage's fixed point and the two-sided bracket read it at every rule.

## Scope

* The rule floor is needed, and so is share scale at most one at the rules where `x^⊤_m` is `⊤`: on
  two one-rule skeletons, one without (RF) and one at share scale two, the truncations' limit lies
  strictly below the greatest fixed point
  (`PricedGrammars/Witness/CountableTruncationGreatestFixedPointWitness.lean`). Finite levels of the
  indexing are needed too, and on a productive skeleton with a share zero the bound on the share
  scale is (`PricedGrammars/Witness/CountableUpperSystemLimitWitness.lean`).
* The two-sided bracket's characterisation of the unique solved charge asks for share scale at most
  one, which the iterate form `CountableSkeleton.existsUnique_isSolvedCharge_iff` does not; it is
  needed, and so is a productive skeleton
  (`PricedGrammars/Witness/CountableJointBracketHypothesesWitness.lean`).
* Nothing is said about the rescaled cut, the grow grammars or the cut that keeps every rule.
  No rate of convergence is stated.

## Tags

countable skeleton, rule truncation, joint bracket, greatest fixed point, rule floor, finite stage
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The skeleton on a set `P` of rules closed under the productions of nonzero share**: its
rules are those of `P`, its productions at a rule the productions of nonzero share all of whose
references lie in `P`, with the same references. Every rule of `P` is asked to have one. -/
def closedRestriction (m : ∀ R, G.Production R → ℝ≥0∞) (P : Set V)
    (hP : ∀ R ∈ P, ∃ p : G.Production R, m R p ≠ 0 ∧ ∀ S, G.mult R p S ≠ 0 → S ∈ P) :
    CountableSkeleton P :=
  G.setRestriction P (fun _ ↦ {p | m _ p ≠ 0 ∧ ∀ S, G.mult _ p S ≠ 0 → S ∈ P}) hP

variable {G}

variable {m : ∀ R, G.Production R → ℝ≥0∞} {P : Set V}
  {hP : ∀ R ∈ P, ∃ p : G.Production R, m R p ≠ 0 ∧ ∀ S, G.mult R p S ≠ 0 → S ∈ P}

/-- **The charged operator of the restriction**: at a vector that is `⊤` at every rule outside
`P`, the charged operator of the skeleton at a rule of `P` is that of the restriction at the
restricted charge, shares and vector; any charge and shares. -/
theorem chargedPhiAtShares_closedRestriction (γ : ∀ R, G.Production R → ℝ≥0) {x : V → ℝ≥0∞}
    (hx : ∀ S, S ∉ P → x S = ⊤) (R : P) :
    (G.closedRestriction m P hP).chargedPhiAtShares (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1)
      (fun S ↦ x S.1) R = G.chargedPhiAtShares γ m x R.1 := by
  refine chargedPhiAtShares_setRestriction (fun _ _ _ hp ↦ hp.2) γ m R fun p hp ↦ ?_
  by_cases h0 : m R.1 p = 0
  · simp [h0]
  obtain ⟨S, hS, hSn⟩ : ∃ S, G.mult R.1 p S ≠ 0 ∧ S ∉ P := by
    by_contra h
    push Not at h
    exact hp ⟨h0, h⟩
  have htop : G.prodCharge γ x p = ⊤ := (isPhantom_iff (γ := γ) x p).2 ⟨S, hS, hx S hSn⟩
  simp [htop]

/-- **A stage with finitely many rules has one fixed point in `[0, ∞]^V`**: with finitely many rules
outside `F`, under the positive rule floor (RF), at shares of share scale at most one at every rule,
the layer operator at `F` with the value `⊤` has its greatest fixed point equal to its least. On the
rules where the least fixed point is finite the stage is a productive skeleton with finitely many
rules, whose fixed points agree. No positive charge is asked: (RF) gives one at every production of
nonzero share, and at a production of share zero the charge is not read. -/
theorem gfp_layerPhiAtShares_top_eq_lfp {γ : ∀ R, G.Production R → ℝ≥0}
    (hRF : G.HasPositiveRuleFloor γ m)
    (hms : ∀ R, G.shareScale m R ≤ 1) {F : Set V} (hF : Fᶜ.Finite) :
    OrderHom.gfp (G.layerPhiAtShares γ m F (fun _ => ⊤)) =
      OrderHom.lfp (G.layerPhiAtShares γ m F (fun _ => ⊤)) := by
  classical
  set L := G.layerPhiAtShares γ m F (fun _ => ⊤) with hL
  set x := OrderHom.lfp L with hxdef
  set z := OrderHom.gfp L with hzdef
  have hxfix : L x = x := OrderHom.map_lfp L
  have hzfix : L z = z := OrderHom.map_gfp L
  have hxz : x ≤ z := OrderHom.lfp_le_fixed L hzfix
  have htopF : ∀ y, L y = y → ∀ S ∈ F, y S = ⊤ := fun y hy S hS => by
    rw [← hy, hL, layerPhiAtShares_apply, Set.piecewise_eq_of_mem _ _ _ hS]
  have hphi : ∀ y, L y = y → ∀ S, S ∉ F → G.chargedPhiAtShares γ m y S = y S := by
    intro y hy S hS
    have hpw : F.piecewise (fun _ => ⊤) y = y := funext fun T => by
      by_cases hT : T ∈ F
      · rw [Set.piecewise_eq_of_mem _ _ _ hT, htopF y hy T hT]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hT]
    have h := congrFun hy S
    rw [hL, layerPhiAtShares_apply, Set.piecewise_eq_of_notMem _ _ _ hS, hpw] at h
    exact h
  set P := {S | x S ≠ ⊤} with hPdef
  have hPF : ∀ S ∈ P, S ∉ F := fun S hS hSF => hS (htopF x hxfix S hSF)
  have hxP : ∀ S, S ∉ P → x S = ⊤ := fun S hS => not_not.1 hS
  have hzP : ∀ S, S ∉ P → z S = ⊤ := fun S hS =>
    top_le_iff.1 ((hxP S hS).symm.trans_le (hxz S))
  have hP : ∀ R ∈ P, ∃ p : G.Production R, m R p ≠ 0 ∧ ∀ S, G.mult R p S ≠ 0 → S ∈ P := by
    intro R hR
    have h : G.chargedPhiAtShares γ m x R ≠ ⊤ := by
      rw [hphi x hxfix R (hPF R hR)]
      exact hR
    rw [chargedPhiAtShares_apply, Ne, ENNReal.inv_eq_top, ENNReal.tsum_eq_zero] at h
    push Not at h
    obtain ⟨p, hp⟩ := h
    refine ⟨p, fun h0 => hp (by simp [h0]), fun S hS => by_contra fun hSP => hp ?_⟩
    have htop : G.prodCharge γ x p = ⊤ := (isPhantom_iff (γ := γ) x p).2 ⟨S, hS, hxP S hSP⟩
    simp [htop]
  have : Finite P := (hF.subset hPF).to_subtype
  set H := G.closedRestriction m P hP with hH
  have hγH : H.IsPositiveCharge fun R p ↦ γ R.1 p.1 := fun R p => pos_iff_ne_zero.2 fun h => by
    have h0 : (γ R.1 p.1 : ℝ≥0∞) = 0 := ENNReal.coe_eq_zero.2 h
    exact ENNReal.ne_top_of_tsum_ne_top (hRF R.1) p.1 (by rw [h0, ENNReal.div_zero p.2.1])
  have hmsH : ∀ R, H.shareScale (fun R p ↦ m R.1 p.1) R ≤ 1 := fun R =>
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (m R.1)).trans (hms R.1)
  have hmH : H.IsUnnormalizedShares fun R p ↦ m R.1 p.1 := fun R p =>
    ⟨pos_iff_ne_zero.2 p.2.1, ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.le_tsum p.1).trans (hms R.1))⟩
  have hRFH : H.HasPositiveRuleFloor (fun R p ↦ γ R.1 p.1) fun R p ↦ m R.1 p.1 := fun R =>
    ne_top_of_le_ne_top (hRF R.1)
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun p => m R.1 p / γ R.1 p)
  have hfixH : ∀ y, L y = y → (∀ S, S ∉ P → y S = ⊤) →
      H.chargedPhiAtShares (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1) (fun S ↦ y S.1) =
        fun S ↦ y S.1 := fun y hy hyP => funext fun R =>
    (chargedPhiAtShares_closedRestriction γ hyP R).trans (hphi y hy R.1 (hPF R.1 R.2))
  have hxH := hfixH x hxfix hxP
  have hzH := hfixH z hzfix hzP
  have hxpos : ∀ S, 0 < x S := fun S => (chargedLfp_pos hRF S).trans_le
    (chargedLfp_le_lfp_layerPhiAtShares_top γ m F S)
  have hHprod : H.Productive := by
    intro R
    by_contra hR
    have h1 := chargedLfp_eq_top_of_not_isProductive_of_finite hγH hmH hmsH hRFH hR
    have h2 := OrderHom.lfp_le_fixed _ hxH R
    exact R.2 (top_le_iff.1 (h1.symm.trans_le h2))
  have hxS : H.IsSolvedCharge (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1) (fun S ↦ x S.1) :=
    ⟨fun R => hxpos R.1, fun R => R.2, hxH⟩
  have hzS : H.IsSolvedCharge (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1) (fun S ↦ z S.1) :=
    ⟨fun R => (hxpos R.1).trans_le (hxz R.1), fun R =>
      ((OrderHom.le_gfp _ hzH.ge R).trans_lt (gfp_lt_top hHprod hmH R)).ne, hzH⟩
  have heq := hxS.eq_of_finite hzS hγH hmsH
  refine le_antisymm (fun S => ?_) hxz
  by_cases hS : S ∈ P
  · exact (congrFun heq ⟨S, hS⟩).ge
  · rw [hxP S hS]
    exact le_top

/-- **At a rule that is not productive the greatest fixed point is `⊤`**, at every charge and all
shares: every production of such a rule references a rule that is not productive. -/
theorem gfp_eq_top_of_not_isProductive (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {R : V} (hR : ¬ G.IsProductive R) :
    (G.chargedPhiAtShares γ m).gfp R = ⊤ := by
  classical
  have h : (fun S => if G.IsProductive S then (0 : ℝ≥0∞) else ⊤) ≤
      (G.chargedPhiAtShares γ m).gfp := OrderHom.le_gfp _ fun S => by
    by_cases hS : G.IsProductive S
    · simp [hS]
    · refine le_of_le_of_eq le_top (Eq.symm ?_)
      rw [chargedPhiAtShares_apply, ENNReal.inv_eq_top, ENNReal.tsum_eq_zero]
      intro p
      obtain ⟨T, hT, hTp⟩ : ∃ T, G.mult S p T ≠ 0 ∧ ¬ G.IsProductive T := by
        by_contra hno
        push Not at hno
        exact hS (.step p hno)
      rw [(isPhantom_iff (γ := γ) _ p).2 ⟨T, hT, by simp [hTp]⟩, ENNReal.div_top]
  have := h R
  simpa [hR] using this

/-- **Where the greatest fixed point is infinite, so is every stage with finitely many rules**: with
finitely many rules outside `F`, under the positive rule floor (RF), at shares of share scale at
most one at every rule where `x^⊤_m` is `⊤`, the least fixed point of the layer at `F` with the
value `⊤` is `⊤` at each of those rules. Were it finite at one, take the least of its values there:
every production of nonzero share at that rule references a rule where `x^⊤_m` is `⊤`, so the rule
is priced above that value. -/
theorem lfp_layerPhiAtShares_top_eq_top_of_gfp_eq_top {γ : ∀ R, G.Production R → ℝ≥0}
    (hRF : G.HasPositiveRuleFloor γ m)
    (hms : ∀ R, (G.chargedPhiAtShares γ m).gfp R = ⊤ → G.shareScale m R ≤ 1) {F : Set V}
    (hF : Fᶜ.Finite) {R : V} (hR : (G.chargedPhiAtShares γ m).gfp R = ⊤) :
    OrderHom.lfp (G.layerPhiAtShares γ m F (fun _ => ⊤)) R = ⊤ := by
  classical
  set z := (G.chargedPhiAtShares γ m).gfp with hz
  set L := OrderHom.lfp (G.layerPhiAtShares γ m F (fun _ => ⊤)) with hLdef
  have hzfix : G.chargedPhiAtShares γ m z = z := OrderHom.map_gfp _
  have hL : G.layerPhiAtShares γ m F (fun _ => ⊤) L = L := OrderHom.map_lfp _
  by_contra hRt
  set U := {S | z S = ⊤ ∧ L S ≠ ⊤} with hU
  have hUF : ∀ S ∈ U, S ∉ F := fun S hS hSF => hS.2 (layerPhiAtShares_eq_self_apply_of_mem hL hSF)
  obtain ⟨S, hS, hmin⟩ := Set.exists_min_image U L (hF.subset hUF) ⟨R, hR, hRt⟩
  have h0 : L S ≠ 0 := ((chargedLfp_pos hRF S).trans_le
    (chargedLfp_le_lfp_layerPhiAtShares_top γ m F S)).ne'
  have hfix : G.chargedPhiAtShares γ m L S = L S :=
    layerPhiAtShares_eq_self_apply_of_notMem hL (hUF S hS)
  -- a production of nonzero share references a rule where `x^⊤_m` is `⊤`, and is charged
  have hprod : ∀ p : G.Production S, m S p ≠ 0 → (γ S p : ℝ≥0∞) + L S ≤ G.prodCharge γ L p := by
    intro p hp
    have hzS : ∑' q, m S q / G.prodCharge γ z q = 0 := by
      have h := (congrFun hzfix S).trans hS.1
      rwa [chargedPhiAtShares_apply, ENNReal.inv_eq_top] at h
    have hzp : G.prodCharge γ z p = ⊤ :=
      (ENNReal.div_eq_zero_iff.1 (ENNReal.tsum_eq_zero.1 hzS p)).resolve_left hp
    obtain ⟨T, hT, hTz⟩ := (isPhantom_iff (γ := γ) z p).1 hzp
    have hle : L S ≤ L T := by
      by_cases hTt : L T = ⊤
      · rw [hTt]
        exact le_top
      · exact hmin T ⟨hTz, hTt⟩
    rw [prodCharge_eq_tsum]
    refine add_le_add le_rfl (hle.trans (le_trans ?_ (ENNReal.le_tsum T)))
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hT)
  have hcharge : ∀ p : G.Production S, m S p ≠ 0 → (γ S p : ℝ≥0∞) ≠ 0 := fun p hp h =>
    ENNReal.ne_top_of_tsum_ne_top (hRF S) p (by rw [h, ENNReal.div_zero hp])
  have hfin : ∀ p : G.Production S, m S p ≠ ⊤ := fun p h =>
    ENNReal.ne_top_of_tsum_ne_top (hRF S) p (by rw [h, ENNReal.top_div_coe])
  have hval : ∑' p, m S p / G.prodCharge γ L p = (L S)⁻¹ := by
    rw [← hfix, chargedPhiAtShares_apply, inv_inv]
  obtain ⟨p₀, hp₀⟩ : ∃ p : G.Production S, m S p ≠ 0 := by
    by_contra h
    push Not at h
    exact ENNReal.inv_ne_zero.2 hS.2 (hval.symm.trans (by simp [h]))
  have hsum : ∑' p, m S p / L S ≤ (L S)⁻¹ := by
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right]
    exact mul_le_of_le_one_left zero_le (hms S hS.1)
  have hle : ∀ p, m S p / G.prodCharge γ L p ≤ m S p / L S := fun p => by
    by_cases hp : m S p = 0
    · simp [hp]
    · exact ENNReal.div_le_div_left (le_add_self.trans (hprod p hp)) _
  have hlt : m S p₀ / G.prodCharge γ L p₀ < m S p₀ / L S := by
    refine (ENNReal.div_le_div_left (hprod p₀ hp₀) _).trans_lt ?_
    refine ENNReal.div_lt_div_left hp₀ (hfin p₀) ?_
    rw [add_comm]
    exact ENNReal.lt_add_right hS.2 (hcharge p₀ hp₀)
  have hstrict := ENNReal.tsum_lt_tsum (ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 h0)
    ((ENNReal.tsum_le_tsum hle).trans hsum)) hle hlt
  exact absurd (hstrict.trans_le hsum) (by rw [hval]; exact lt_irrefl _)

/-- **The greatest fixed point lies below every stage with finitely many rules**: with finitely many
rules outside `F`, under the positive rule floor (RF), at shares of share scale at most one at every
rule where `x^⊤_m` is `⊤`, the greatest fixed point lies below the least fixed point of the layer at
`F` with the value `⊤`. Where `x^⊤_m` is finite nothing is asked of the shares, and no positive
charge is asked. -/
theorem gfp_le_lfp_layerPhiAtShares_top {γ : ∀ R, G.Production R → ℝ≥0}
    (hRF : G.HasPositiveRuleFloor γ m)
    (hms : ∀ R, (G.chargedPhiAtShares γ m).gfp R = ⊤ → G.shareScale m R ≤ 1) {F : Set V}
    (hF : Fᶜ.Finite) :
    (G.chargedPhiAtShares γ m).gfp ≤ OrderHom.lfp (G.layerPhiAtShares γ m F (fun _ => ⊤)) := by
  classical
  set z := (G.chargedPhiAtShares γ m).gfp with hz
  set L := OrderHom.lfp (G.layerPhiAtShares γ m F (fun _ => ⊤)) with hLdef
  have hzfix : G.chargedPhiAtShares γ m z = z := OrderHom.map_gfp _
  have hL : G.layerPhiAtShares γ m F (fun _ => ⊤) L = L := OrderHom.map_lfp _
  set Z := F ∪ {R | z R = ⊤} with hZ
  have hLZ : ∀ R ∈ Z, L R = ⊤ := by
    rintro R (hR | hR)
    · exact layerPhiAtShares_eq_self_apply_of_mem hL hR
    · exact lfp_layerPhiAtShares_top_eq_top_of_gfp_eq_top hRF hms hF hR
  have hpw : Z.piecewise (fun _ => ⊤) L = L := funext fun R => by
    by_cases hR : R ∈ Z
    · rw [Set.piecewise_eq_of_mem _ _ _ hR, hLZ R hR]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hR]
  have hLZfix : G.layerPhiAtShares γ m Z (fun _ => ⊤) L = L := by
    rw [layerPhiAtShares_apply]
    refine Eq.trans ?_ hpw
    funext R
    by_cases hR : R ∈ Z
    · simp [Set.piecewise, hR]
    · have h := layerPhiAtShares_eq_self_apply_of_notMem hL fun h => hR (Or.inl h)
      simp only [Set.piecewise, hR, ↓reduceIte]
      refine Eq.trans (congrFun (congrArg _ ?_) R) h
      exact (funext fun S => by simp only [Set.piecewise]).trans hpw
  exact le_of_layerPhiAtShares_eq_self_of_hasPositiveRuleFloor hRF
    (hF.subset (Set.compl_subset_compl.2 Set.subset_union_left))
    (fun R _ => (congrFun hzfix R).ge) (fun R hR h => hR (Or.inr h)) (fun _ _ => le_top) hLZfix

/-- **The infimum of the rule truncations is the greatest fixed point**: for an indexing `e` of the
rules with finite levels, under the positive rule floor (RF), at shares of share scale at most one
at every rule where `x^⊤_m` is `⊤`, the infimum over `N` of the least fixed points of the
truncations at `N` is `x^⊤_m`; no charge floor, no positive charge and no productive skeleton. -/
theorem iInf_lfp_layerPhiAtShares_top_eq_gfp {γ : ∀ R, G.Production R → ℝ≥0}
    (hRF : G.HasPositiveRuleFloor γ m)
    (hms : ∀ R, (G.chargedPhiAtShares γ m).gfp R = ⊤ → G.shareScale m R ≤ 1) {e : V → ℕ}
    (he : ∀ N, {R | e R ≤ N}.Finite) :
    ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} (fun _ => ⊤)) =
      (G.chargedPhiAtShares γ m).gfp :=
  le_antisymm (iInf_lfp_layerPhiAtShares_top_le_gfp γ m e) (le_iInf fun N =>
    gfp_le_lfp_layerPhiAtShares_top hRF hms (by simpa [Set.compl_ofPred, not_lt] using he N))

/-- **The rule truncations converge to the greatest fixed point at every rule**: for an indexing `e`
of the rules with finite levels, under the positive rule floor (RF), at shares of share scale at
most one at every rule where `x^⊤_m` is `⊤`, the least fixed points of the truncations converge to
`x^⊤_m(R)` at every rule `R`. -/
theorem tendsto_lfp_layerPhiAtShares_top_gfp {γ : ∀ R, G.Production R → ℝ≥0}
    (hRF : G.HasPositiveRuleFloor γ m)
    (hms : ∀ R, (G.chargedPhiAtShares γ m).gfp R = ⊤ → G.shareScale m R ≤ 1) {e : V → ℕ}
    (he : ∀ N, {R | e R ≤ N}.Finite) (R : V) :
    Tendsto (fun N => OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} (fun _ => ⊤)) R) atTop
      (𝓝 ((G.chargedPhiAtShares γ m).gfp R)) := by
  rw [← iInf_lfp_layerPhiAtShares_top_eq_gfp hRF hms he, iInf_apply]
  exact tendsto_atTop_iInf fun _ _ h => antitone_lfp_layerPhiAtShares_top γ m e h R

/-- **The limit of the upper system of the joint bracket is a fixed point**: along an increasing
family of kept sets `A_N` exhausting every rule's productions, for any indexing `e` of the rules,
the infimum over `(N, n)` of the least fixed points of the layer at the kept shares of `A_N` with
the rules of index above `n` held at `⊤` is fixed by `Φ_m`; no other hypothesis. -/
theorem chargedPhiAtShares_iInf_lfp_layerPhiAtShares_keptShares
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    {A : ℕ → ∀ R, Set (G.Production R)} (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R)
    (hex : ∀ R p, ∃ N, p ∈ A N R) (e : V → ℕ) :
    G.chargedPhiAtShares γ m (⨅ k : ℕ × ℕ, OrderHom.lfp (G.layerPhiAtShares γ
        (G.keptShares m (A k.1)) {R | k.2 < e R} (fun _ => ⊤))) =
      ⨅ k : ℕ × ℕ, OrderHom.lfp (G.layerPhiAtShares γ
        (G.keptShares m (A k.1)) {R | k.2 < e R} (fun _ => ⊤)) := by
  set hi : ℕ × ℕ → V → ℝ≥0∞ := fun k => OrderHom.lfp (G.layerPhiAtShares γ
    (G.keptShares m (A k.1)) {R | k.2 < e R} (fun _ => ⊤)) with hhidef
  have hanti : Antitone hi := (antitone_lfp_layerPhiAtShares_keptShares γ m hA e).2
  set Y : ℕ → V → ℝ≥0∞ := fun k => hi (k, k) with hYdef
  have hYanti : Antitone Y := fun a b h => hanti (show (a, a) ≤ (b, b) from ⟨h, h⟩)
  set T := ⨅ k, Y k with hTdef
  have hdiag : ⨅ k, hi k = T := le_antisymm (le_iInf fun k => iInf_le hi (k, k))
    (le_iInf fun k => (iInf_le Y (max k.1 k.2)).trans
      (hanti (show k ≤ (max k.1 k.2, max k.1 k.2) from ⟨le_max_left _ _, le_max_right _ _⟩)))
  rw [hdiag]
  set w : ℕ → V → ℝ≥0∞ := fun k => {R | k < e R}.piecewise (fun _ => ⊤) (Y k) with hwdef
  have hwY : ∀ k S, e S ≤ k → w k S = Y k S := fun k S hS => by
    simp only [hwdef]
    exact Set.piecewise_eq_of_notMem _ _ _ (not_lt.mpr hS)
  have hYw : ∀ k, Y k ≤ w k := fun k S => by
    by_cases hS : k < e S
    · simp only [hwdef, Set.piecewise_eq_of_mem _ _ _ (show S ∈ {R | k < e R} from hS)]
      exact le_top
    · rw [hwY k S (not_lt.mp hS)]
  have hwanti : Antitone w := fun a b hab S => by
    by_cases hS : b < e S
    · have hS' : a < e S := lt_of_le_of_lt hab hS
      simp only [hwdef, Set.piecewise_eq_of_mem _ _ _ (show S ∈ {R | b < e R} from hS),
        Set.piecewise_eq_of_mem _ _ _ (show S ∈ {R | a < e R} from hS')]
      exact le_rfl
    · rw [hwY b S (not_lt.mp hS)]
      exact (hYanti hab S).trans (hYw a S)
  have hinf : ⨅ k, w k = T := by
    refine le_antisymm (le_iInf fun k S => ?_) (iInf_mono hYw)
    calc (⨅ j, w j) S ≤ w (max k (e S)) S := (iInf_le w (max k (e S))) S
      _ = Y (max k (e S)) S := hwY _ S (le_max_right _ _)
      _ ≤ Y k S := hYanti (le_max_left _ _) S
  have hfixR : ∀ k S, e S ≤ k →
      Y k S = G.chargedPhiAtShares γ (G.keptShares m (A k)) (w k) S := fun k S hS => by
    have h : G.layerPhiAtShares γ (G.keptShares m (A k)) {R | k < e R} (fun _ => ⊤) (Y k) =
        Y k := OrderHom.map_lfp _
    have h2 := congrFun h S
    simp only [layerPhiAtShares_apply] at h2
    have hnot : S ∉ {R | k < e R} := not_lt.mpr hS
    simp only [Set.piecewise, hnot, ↓reduceIte] at h2
    rw [← h2]
    refine congrFun (congrArg _ (funext fun i => ?_)) S
    simp only [hwdef, Set.piecewise]
  refine le_antisymm (fun S => ?_) fun S => ?_
  · change _ ≤ (⨅ k, Y k) S
    rw [iInf_apply]
    refine le_iInf fun k => ?_
    set k' := max k (e S)
    calc G.chargedPhiAtShares γ m T S ≤ G.chargedPhiAtShares γ m (w k') S :=
          (G.chargedPhiAtShares γ m).monotone ((iInf_le Y k').trans (hYw k')) S
      _ ≤ G.chargedPhiAtShares γ (G.keptShares m (A k')) (w k') S :=
          chargedPhiAtShares_anti_shares γ (keptShares_le m _) _ S
      _ = Y k' S := (hfixR k' S (le_max_right _ _)).symm
      _ ≤ Y k S := hYanti (le_max_left _ _) S
  · have hterm : ∀ p : G.Production S, m S p / G.prodCharge γ T p ≤
        ⨆ k, G.keptShares m (A k) S p / G.prodCharge γ (w k) p := by
      intro p
      obtain ⟨Np, hNp⟩ := hex S p
      rw [← hinf, prodCharge_iInf γ hwanti p, div_eq_mul_inv, ENNReal.inv_iInf,
        ENNReal.mul_iSup]
      refine iSup_le fun k => le_iSup_of_le (max k Np) ?_
      rw [keptShares_apply, Set.indicator_of_mem (hA Np _ (le_max_right k Np) S hNp),
        div_eq_mul_inv]
      gcongr
      exact prodCharge_mono γ (hwanti (le_max_left k Np)) p
    have hmono : ∀ p : G.Production S,
        Monotone fun k => G.keptShares m (A k) S p / G.prodCharge γ (w k) p :=
      fun p _ _ hab => ENNReal.div_le_div (keptShares_mono m (hA _ _ hab) S p)
        (prodCharge_mono γ (hwanti hab) p)
    have hsum : ∑' p, m S p / G.prodCharge γ T p ≤ (T S)⁻¹ := by
      calc ∑' p, m S p / G.prodCharge γ T p
          ≤ ∑' p, ⨆ k, G.keptShares m (A k) S p / G.prodCharge γ (w k) p :=
            ENNReal.tsum_le_tsum hterm
        _ = ⨆ k, ∑' p, G.keptShares m (A k) S p / G.prodCharge γ (w k) p :=
            ENNReal.tsum_iSup_of_monotone hmono
        _ ≤ (T S)⁻¹ := iSup_le fun k => by
            set k' := max k (e S)
            calc ∑' p, G.keptShares m (A k) S p / G.prodCharge γ (w k) p
                ≤ ∑' p, G.keptShares m (A k') S p / G.prodCharge γ (w k') p :=
                  ENNReal.tsum_le_tsum fun p => hmono p (le_max_left k (e S))
              _ = (Y k' S)⁻¹ := by
                  rw [hfixR k' S (le_max_right _ _), chargedPhiAtShares_apply, inv_inv]
              _ ≤ (T S)⁻¹ := ENNReal.inv_le_inv.mpr ((iInf_le Y k') S)
    rw [chargedPhiAtShares_apply]
    exact ENNReal.le_inv_iff_le_inv.mp hsum

/-- **The infimum of the upper system of the joint bracket is the greatest fixed point**: along an
increasing family of kept sets `A_N` exhausting every rule's productions, for an indexing `e` of the
rules with finite levels, under the positive rule floor (RF), at shares of share scale at most one
at every rule where `x^⊤_m` is `⊤`, the infimum over `(N, n)` of the least fixed points of the layer
at the kept shares of `A_N` with the rules of index above `n` held at `⊤` is `x^⊤_m`. -/
theorem iInf_lfp_layerPhiAtShares_keptShares_eq_gfp {γ : ∀ R, G.Production R → ℝ≥0}
    (hRF : G.HasPositiveRuleFloor γ m)
    (hms : ∀ R, (G.chargedPhiAtShares γ m).gfp R = ⊤ → G.shareScale m R ≤ 1)
    {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) {e : V → ℕ}
    (he : ∀ N, {R | e R ≤ N}.Finite) :
    ⨅ k : ℕ × ℕ, OrderHom.lfp (G.layerPhiAtShares γ
        (G.keptShares m (A k.1)) {R | k.2 < e R} (fun _ => ⊤)) =
      (G.chargedPhiAtShares γ m).gfp := by
  refine le_antisymm (OrderHom.le_gfp _
    (chargedPhiAtShares_iInf_lfp_layerPhiAtShares_keptShares γ m hA hex e).ge)
    (le_iInf fun k => ?_)
  have hF : {R | k.2 < e R}ᶜ.Finite := by simpa [Set.compl_ofPred, not_lt] using he k.2
  refine (gfp_le_lfp_layerPhiAtShares_top hRF hms hF).trans (OrderHom.lfp.monotone fun x S => ?_)
  rw [layerPhiAtShares_apply, layerPhiAtShares_apply]
  simp only [Set.piecewise]
  split_ifs
  · exact le_rfl
  · exact chargedPhiAtShares_anti_shares γ (keptShares_le m (A k.1)) _ S

/-- **The upper system of the joint bracket converges to the greatest fixed point at every rule**:
along an increasing family of kept sets exhausting every rule's productions, for an indexing of the
rules with finite levels, under the positive rule floor (RF), at shares of share scale at most one
at every rule where `x^⊤_m` is `⊤`, the least fixed points of the upper system converge to
`x^⊤_m(R)` at every rule `R` as both indices grow. -/
theorem tendsto_lfp_layerPhiAtShares_keptShares_gfp {γ : ∀ R, G.Production R → ℝ≥0}
    (hRF : G.HasPositiveRuleFloor γ m)
    (hms : ∀ R, (G.chargedPhiAtShares γ m).gfp R = ⊤ → G.shareScale m R ≤ 1)
    {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) {e : V → ℕ}
    (he : ∀ N, {R | e R ≤ N}.Finite) (R : V) :
    Tendsto (fun k : ℕ × ℕ => OrderHom.lfp (G.layerPhiAtShares γ (G.keptShares m (A k.1))
      {R | k.2 < e R} (fun _ => ⊤)) R) atTop (𝓝 ((G.chargedPhiAtShares γ m).gfp R)) := by
  rw [← iInf_lfp_layerPhiAtShares_keptShares_eq_gfp hRF hms hA hex he, iInf_apply]
  exact tendsto_atTop_iInf fun _ _ h => (antitone_lfp_layerPhiAtShares_keptShares γ m hA e).2 h R

/-- **The two-sided bracket closes exactly where the least and the greatest fixed point agree**:
under the positive rule floor (RF), at shares of share scale at most one at every rule, with the
tail stop's charge `g` positive and at most every charge of its rule (`0 < g(R) ≤ γ(p)` for every
production `p` of `R`), along an increasing family of kept sets `A_N` exhausting every rule's
productions and for an indexing `e` of the rules with finite levels: the lower system `lo(N, n)` and
the upper system `hi(N, n)` of the joint bracket satisfy `lo(N, n) ≤ Γ̄_m ≤ x^⊤_m ≤ hi(N, n)`; at
every rule `lo` converges to `Γ̄_m` and `hi` to `x^⊤_m` as both indices grow; the two ends have a
common limit at a rule exactly when `Γ̄_m = x^⊤_m` there; and where `x^⊤_m` is finite, `hi − lo`
tends to `0` there exactly then. No charge floor and no productive skeleton. -/
theorem ruleCut_ruleTruncation_joint_bracket_gfp {γ : ∀ R, G.Production R → ℝ≥0}
    (hRF : G.HasPositiveRuleFloor γ m)
    (hms : ∀ R, G.shareScale m R ≤ 1) {g : V → ℝ≥0} (hg0 : ∀ R, 0 < g R)
    (hg : ∀ R p, g R ≤ γ R p) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) {e : V → ℕ}
    (he : ∀ N, {R | e R ≤ N}.Finite) :
    let loOp : ℕ → ℕ → (V → ℝ≥0∞) →o (V → ℝ≥0∞) := fun N n =>
      G.withTailStop.layerPhiAtShares (G.tailStopCharge γ g) (G.tailStopShares m (A N))
        {R | n < e R} (fun R => (g R : ℝ≥0∞))
    let hiOp : ℕ → ℕ → (V → ℝ≥0∞) →o (V → ℝ≥0∞) := fun N n =>
      G.layerPhiAtShares γ (G.keptShares m (A N)) {R | n < e R} (fun _ => ⊤)
    let lo : ℕ × ℕ → V → ℝ≥0∞ := fun k => OrderHom.lfp (loOp k.1 k.2)
    let hi : ℕ × ℕ → V → ℝ≥0∞ := fun k => OrderHom.lfp (hiOp k.1 k.2)
    (∀ k, lo k ≤ G.chargedLfp γ m ∧ G.chargedLfp γ m ≤ (G.chargedPhiAtShares γ m).gfp ∧
        (G.chargedPhiAtShares γ m).gfp ≤ hi k) ∧
      ∀ R, Tendsto (fun k => lo k R) atTop (𝓝 (G.chargedLfp γ m R)) ∧
        Tendsto (fun k => hi k R) atTop (𝓝 ((G.chargedPhiAtShares γ m).gfp R)) ∧
        ((∃ c, Tendsto (fun k => lo k R) atTop (𝓝 c) ∧ Tendsto (fun k => hi k R) atTop (𝓝 c)) ↔
          G.chargedLfp γ m R = (G.chargedPhiAtShares γ m).gfp R) ∧
        ((G.chargedPhiAtShares γ m).gfp R ≠ ⊤ →
          (Tendsto (fun k => hi k R - lo k R) atTop (𝓝 0) ↔
            G.chargedLfp γ m R = (G.chargedPhiAtShares γ m).gfp R)) := by
  intro loOp hiOp lo hi
  obtain ⟨hlo, -, hlotend⟩ := monotone_tendsto_lfp_layerPhiAtShares_withTailStop hms hg0 hg hA hex e
  have hhitend : ∀ R, Tendsto (fun k => hi k R) atTop (𝓝 ((G.chargedPhiAtShares γ m).gfp R)) :=
    tendsto_lfp_layerPhiAtShares_keptShares_gfp hRF (fun R _ => hms R) hA hex he
  have hle : G.chargedLfp γ m ≤ (G.chargedPhiAtShares γ m).gfp :=
    OrderHom.lfp_le_fixed _ (OrderHom.map_gfp _)
  refine ⟨fun k => ⟨(hlo k.1 k.2 0).2.1.trans (hlo k.1 k.2 0).2.2, hle,
    (iInf_lfp_layerPhiAtShares_keptShares_eq_gfp hRF (fun R _ => hms R) hA hex he).symm.trans_le
      (iInf_le hi k)⟩, fun R => ⟨hlotend R, hhitend R, ⟨fun ⟨c, hc1, hc2⟩ => ?_, fun h => ?_⟩,
      fun hfin => ?_⟩⟩
  · rw [tendsto_nhds_unique (hlotend R) hc1, tendsto_nhds_unique (hhitend R) hc2]
  · exact ⟨_, hlotend R, h ▸ hhitend R⟩
  · have hsub := ENNReal.Tendsto.sub (hhitend R) (hlotend R) (Or.inl hfin)
    constructor
    · intro h0
      have h := tendsto_nhds_unique hsub h0
      exact le_antisymm (hle R) (tsub_eq_zero_iff_le.mp h)
    · intro h
      rwa [h, tsub_self] at hsub

/-- **On a productive skeleton the bracket closes at every rule exactly when the solved charge is
unique**: on a productive skeleton, under the positive rule floor (RF), at unnormalised shares of
share scale at most one at every rule, at a charge with a positive lower bound `g R` over the
productions of each rule `R`, with a tail stop of charge `g R`, an increasing family of kept sets
exhausting every rule's productions and an indexing with finite levels, there is exactly one solved
charge iff at every rule the gap `hi − lo` between the two ends of the joint bracket tends to `0` as
both indices grow. -/
theorem existsUnique_isSolvedCharge_iff_joint_bracket_closes {γ : ∀ R, G.Production R → ℝ≥0}
    (hG : G.Productive) (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) (hms : ∀ R, G.shareScale m R ≤ 1) {g : V → ℝ≥0}
    (hg0 : ∀ R, 0 < g R) (hg : ∀ R p, g R ≤ γ R p) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) {e : V → ℕ}
    (he : ∀ N, {R | e R ≤ N}.Finite) :
    (∃! x, G.IsSolvedCharge γ m x) ↔ ∀ R, Tendsto (fun k : ℕ × ℕ =>
      OrderHom.lfp (G.layerPhiAtShares γ (G.keptShares m (A k.1)) {R | k.2 < e R} (fun _ => ⊤)) R -
      OrderHom.lfp (G.withTailStop.layerPhiAtShares (G.tailStopCharge γ g)
        (G.tailStopShares m (A k.1)) {R | k.2 < e R} (fun R => (g R : ℝ≥0∞))) R) atTop (𝓝 0) := by
  have hb := (ruleCut_ruleTruncation_joint_bracket_gfp hRF hms hg0 hg hA hex he).2
  have hiff : (∃! x, G.IsSolvedCharge γ m x) ↔
      G.chargedLfp γ m = (G.chargedPhiAtShares γ m).gfp := by
    constructor
    · rintro ⟨x, -, hx⟩
      rw [hx _ (isSolvedCharge_chargedLfp hG hm hRF), hx _ (isSolvedCharge_gfp hG hm hRF)]
    · intro h
      refine ⟨_, isSolvedCharge_chargedLfp hG hm hRF, fun y hy => ?_⟩
      have hy' := chargedLfp_le_and_le_gfp hy.fixed
      exact le_antisymm (hy'.2.trans h.ge) hy'.1
  rw [hiff, funext_iff]
  exact forall_congr' fun R => ((hb R).2.2.2 (gfp_lt_top hG hm R).ne).symm

end CountableSkeleton

end PricedGrammars

end
