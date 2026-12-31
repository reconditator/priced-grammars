/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Derivations
public import PricedGrammars.Countable.RuleCutLowerEnd
public import PricedGrammars.Countable.SolverObjects
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Order.CountableProductFixedPoint
import PricedGrammars.Countable.FixedPointZeroShares
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PhantomShare
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ProductiveRestriction
import PricedGrammars.Countable.RuleCutJointBracket
import PricedGrammars.Countable.RuleTruncationGreatestFixedPoint

/-!
# The iterates of the upper system from `∞`

The upper system of the joint bracket is the charged operator at the kept shares of a rule cut with
every rule of index above `n` held at `⊤`. Started from `⊤`, its iterates decrease.
This module says where they go, at which rules they are finite after `j` steps, and when their
limit is the least fixed point of the system.

The limit is always the greatest fixed point of the layer. The `j`-th iterate is finite at a rule
exactly when the rule has a derivation of height at most `j` that applies only kept productions of
nonzero share at rules of index at most `n`. The greatest and the least fixed point agree under a
charge floor, whatever set of rules is held, and under the rule floor (RF) when finitely many rules
are released; both ask for share scale at most one at every rule, and zero shares are allowed. Under
a charge floor, at such shares, the iterates of the charged operator itself from `0`, from `⊤` and
from the structural bound converge to `Γ̄_m`, and so do both ends of the joint bracket.

## Main definitions

* `CountableSkeleton.Derivation.UsesOnly` — every node of the derivation applies a production with
  a given property.

## Main results

* `CountableSkeleton.tendsto_iterate_top_layerPhiAtShares_gfp` — the iterates from `⊤` of the layer
  at any held set and held values converge to its greatest fixed point; any charge and shares.
* `CountableSkeleton.iterate_top_layerPhiAtShares_keptShares_ne_top_iff` — where the `j`-th iterate
  of the upper system from `⊤` is finite; any charge and shares.
* `CountableSkeleton.gfp_layerPhiAtShares_top_eq_lfp_of_hasChargeFloor` — under a charge floor, at
  shares of share scale at most one, the layer at any set held at `⊤` has one fixed point. The same
  under (RF) when finitely many rules are not held is
  `CountableSkeleton.gfp_layerPhiAtShares_top_eq_lfp`.
* `CountableSkeleton.tendsto_iterate_top_layerPhiAtShares_keptShares_lfp` — under either set of
  hypotheses the iterates of the upper system from `⊤` converge to its least fixed point.
* `CountableSkeleton.lfp_layerPhiAtShares_keptShares_ne_top_iff` — there, the rules at which that
  least fixed point is finite.
* `CountableSkeleton.ruleCut_ruleTruncation_joint_bracket_of_hasChargeFloor` — the joint bracket
  closes on `Γ̄_m` under a charge floor, at shares of share scale at most one.
* `CountableSkeleton.iterate_brackets_of_hasChargeFloor` — there, the iterates of the
  charged operator from `0`, from `⊤` and from the structural bound converge to `Γ̄_m`.

## Modeling decisions

* **Zero shares.** A production of share zero contributes nothing to the charged operator. The rules
  at which the least fixed point of the layer is finite are closed under some production of nonzero
  share, so `CountableSkeleton.closedRestriction` keeps those rules and the productions of nonzero
  share; there the shares are positive, and the agreement of the two fixed points at positive shares
  (`CountableSkeleton.gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one`) applies.
* **Zero charges.** (RF) forces a positive charge at every production of nonzero share, and the
  charge of a production of share zero is not read, so no positive charge is asked beside (RF).
* **The limits.** That the charged operator has one fixed point under a charge floor at such shares,
  and that the upper system, the rule cut and the rule truncation converge to it, is
  `PricedGrammars/Countable/FixedPointZeroShares.lean`.
* **The structural bound at a zero share.** At a rule whose witness production has share zero the
  bound is `⊤` under a positive charge, so the bound stays a supersolution there.
* **Finiteness as a derivation.** A rule's value is finite after `j` steps because a finite
  derivation of height at most `j` meets no held rule; `Derivation.UsesOnly` names the
  productions such a derivation may apply. `Derivation.StaysIn` restricts the rules only.

## Scope

* No rate is given for the iterates.
* That share scale at most one, one of the two floors, and finitely many released rules under (RF)
  are each needed is shown in `PricedGrammars/Witness/CountableUpperSystemIteratesWitness.lean`.

## Tags

countable skeleton, rule cut, rule truncation, joint bracket, greatest fixed point, least fixed
point, iterates, derivation height, charge floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The iterates from `⊤` converge to the greatest fixed point -/

/-- The layer operator commutes with decreasing limits, at every charge, shares, held set and held
values. -/
theorem layerPhiAtShares_iInf (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (F : Set V) (u : V → ℝ≥0∞) {x : ℕ → V → ℝ≥0∞} (hx : Antitone x) :
    G.layerPhiAtShares γ m F u (⨅ n, x n) = ⨅ n, G.layerPhiAtShares γ m F u (x n) := by
  classical
  have hpw : F.piecewise u (⨅ n, x n) = ⨅ n, F.piecewise u (x n) := by
    funext S
    by_cases hS : S ∈ F <;> simp [Set.piecewise, hS, iInf_apply]
  have hanti : Antitone fun n => F.piecewise u (x n) := fun a b hab S => by
    by_cases hS : S ∈ F
    · simp [Set.piecewise, hS]
    · simpa [Set.piecewise, hS] using hx hab S
  funext R
  simp only [iInf_apply, layerPhiAtShares_apply]
  rw [hpw, chargedPhiAtShares_iInf γ m hanti]
  by_cases hR : R ∈ F <;> simp [Set.piecewise, hR, iInf_apply]

/-- **The layer's iterates from `⊤` converge to its greatest fixed point** at every rule, at every
charge, shares, held set and held values. -/
theorem tendsto_iterate_top_layerPhiAtShares_gfp (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (F : Set V) (u : V → ℝ≥0∞) (R : V) :
    Tendsto (fun j => (G.layerPhiAtShares γ m F u)^[j] ⊤ R) atTop
      (𝓝 (OrderHom.gfp (G.layerPhiAtShares γ m F u) R)) := by
  rw [OrderHom.gfp_eq_iInf_iterate _ fun _ hx => layerPhiAtShares_iInf γ m F u hx, iInf_apply]
  exact tendsto_atTop_iInf fun _ _ hnk =>
    (G.layerPhiAtShares γ m F u).monotone.antitone_iterate_of_map_le le_top hnk R

/-- Where the least and the greatest fixed point of a layer differ at a rule, its iterates from `⊤`
do not converge to the least one there. -/
theorem not_tendsto_iterate_top_layerPhiAtShares_lfp (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (F : Set V) (u : V → ℝ≥0∞) {R : V}
    (h : OrderHom.lfp (G.layerPhiAtShares γ m F u) R ≠
      OrderHom.gfp (G.layerPhiAtShares γ m F u) R) :
    ¬ Tendsto (fun j => (G.layerPhiAtShares γ m F u)^[j] ⊤ R) atTop
      (𝓝 (OrderHom.lfp (G.layerPhiAtShares γ m F u) R)) := fun ht =>
  h (tendsto_nhds_unique ht (tendsto_iterate_top_layerPhiAtShares_gfp γ m F u R))

/-! ### When the greatest fixed point of the layer is the least -/

/-- **Under a charge floor a layer at `⊤` has one fixed point, whatever set is held**: at shares of
share scale at most one at every rule, zero shares allowed. -/
theorem gfp_layerPhiAtShares_top_eq_lfp_of_hasChargeFloor {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) (F : Set V) :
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
  set H := G.closedRestriction m P hP with hH
  have hflH : H.HasChargeFloor fun R p ↦ γ R.1 p.1 := by
    obtain ⟨c, hc, hle⟩ := hfl
    exact ⟨c, hc, fun R p => hle R.1 p.1⟩
  have hmsH : ∀ R, H.shareScale (fun R p ↦ m R.1 p.1) R ≤ 1 := fun R =>
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (m R.1)).trans (hms R.1)
  have hmH : H.IsUnnormalizedShares fun R p ↦ m R.1 p.1 := fun R p =>
    ⟨pos_iff_ne_zero.2 p.2.1, ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.le_tsum p.1).trans (hms R.1))⟩
  have hfixH : ∀ y, L y = y → (∀ S, S ∉ P → y S = ⊤) →
      H.chargedPhiAtShares (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1) (fun S ↦ y S.1) =
        fun S ↦ y S.1 := fun y hy hyP => funext fun R =>
    (chargedPhiAtShares_closedRestriction γ hyP R).trans (hphi y hy R.1 (hPF R.1 R.2))
  have hone := gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one hmH hflH hmsH
  have hle : (fun S : P ↦ z S.1) ≤ fun S : P ↦ x S.1 :=
    ((OrderHom.le_gfp _ (hfixH z hzfix hzP).ge).trans hone.le).trans
      (OrderHom.lfp_le_fixed _ (hfixH x hxfix hxP))
  refine le_antisymm (fun S => ?_) hxz
  by_cases hS : S ∈ P
  · exact hle ⟨S, hS⟩
  · rw [hxP S hS]
    exact le_top

/-! ### Where the iterates are finite -/

/-- A derivation all of whose applied productions satisfy `Q`. -/
def Derivation.UsesOnly (Q : ∀ R, G.Production R → Prop) : ∀ {R : V}, G.Derivation R → Prop
  | _, .node p ch => Q _ p ∧ ∀ S i, Derivation.UsesOnly Q (ch S i)

/-- The charged operator is finite at a rule exactly when some production of nonzero share has all
its references at finite values. -/
theorem chargedPhiAtShares_ne_top_iff (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) (R : V) :
    G.chargedPhiAtShares γ m x R ≠ ⊤ ↔
      ∃ p : G.Production R, m R p ≠ 0 ∧ ∀ S, G.mult R p S ≠ 0 → x S ≠ ⊤ := by
  rw [chargedPhiAtShares_apply, Ne, ENNReal.inv_eq_top, ENNReal.tsum_eq_zero, not_forall]
  refine exists_congr fun p => ?_
  rw [ENNReal.div_eq_zero_iff, not_or]
  refine and_congr_right fun _ => ?_
  have h := isPhantom_iff (γ := γ) x p
  change (G.prodCharge γ x p = ⊤ ↔ _) at h
  rw [h]
  push Not
  rfl

/-- **At which rules the iterates from `⊤` are finite.** With the rules of `F` held at `⊤`, at every
charge and shares, the `j`-th iterate from `⊤` is finite at `R` exactly when `R` has a derivation of
height at most `j` applying only productions of nonzero share at rules off `F`. -/
theorem iterate_top_layerPhiAtShares_ne_top_iff (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (F : Set V) (j : ℕ) (R : V) :
    (G.layerPhiAtShares γ m F (fun _ => ⊤))^[j] ⊤ R ≠ ⊤ ↔
      ∃ τ : G.Derivation R, τ.height ≤ j ∧ τ.UsesOnly fun S p => S ∉ F ∧ m S p ≠ 0 := by
  classical
  induction j generalizing R with
  | zero =>
    refine ⟨fun h => absurd rfl h, fun ⟨τ, hτ, _⟩ => ?_⟩
    have := τ.one_le_height
    omega
  | succ j ih =>
    rw [Function.iterate_succ_apply', layerPhiAtShares_apply]
    by_cases hR : R ∈ F
    · refine ⟨fun h => absurd (Set.piecewise_eq_of_mem _ _ _ hR) h, fun ⟨τ, _, hu⟩ => ?_⟩
      cases τ with
      | node p ch =>
        rw [Derivation.UsesOnly] at hu
        exact absurd hR hu.1.1
    · rw [Set.piecewise_eq_of_notMem _ _ _ hR, chargedPhiAtShares_ne_top_iff]
      constructor
      · rintro ⟨p, hp, hS⟩
        have hch : ∀ S, G.mult R p S ≠ 0 → ∃ τ : G.Derivation S, τ.height ≤ j ∧
            τ.UsesOnly fun S p => S ∉ F ∧ m S p ≠ 0 := fun S h => by
          have h1 := hS S h
          by_cases hSF : S ∈ F
          · exact absurd (Set.piecewise_eq_of_mem _ _ _ hSF) h1
          · rw [Set.piecewise_eq_of_notMem _ _ _ hSF] at h1
            exact (ih S).1 h1
        choose τ hτ hu using hch
        refine ⟨.node p fun S i => τ S (Nat.pos_iff_ne_zero.1 (Fin.pos i)), ?_, ?_⟩
        · rw [Derivation.height_node]
          exact Nat.succ_le_succ (Finset.sup_le fun S _ => Finset.sup_le fun i _ => hτ S _)
        · rw [Derivation.UsesOnly]
          exact ⟨⟨hR, hp⟩, fun S i => hu S _⟩
      · rintro ⟨τ, hτ, hu⟩
        cases τ with
        | node p ch =>
          rw [Derivation.UsesOnly] at hu
          refine ⟨p, hu.1.2, fun S hS => ?_⟩
          let i : Fin (G.mult R p S) := ⟨0, Nat.pos_of_ne_zero hS⟩
          have hlt := Derivation.height_child_lt p ch S i
          have hfin := (ih S).2 ⟨ch S i, by omega, hu.2 S i⟩
          have hSF : S ∉ F := by
            have h2 := hu.2 S i
            generalize ch S i = σ at h2
            cases σ with
            | node q ch' =>
              rw [Derivation.UsesOnly] at h2
              exact h2.1.1
          rwa [Set.piecewise_eq_of_notMem _ _ _ hSF]

/-- **Where the greatest fixed point is finite**: at every charge and shares, exactly at the rules
with a derivation, of any height, applying only productions of nonzero share at rules off `F`. -/
theorem gfp_layerPhiAtShares_top_ne_top_iff (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (F : Set V) (R : V) :
    OrderHom.gfp (G.layerPhiAtShares γ m F (fun _ => ⊤)) R ≠ ⊤ ↔
      ∃ τ : G.Derivation R, τ.UsesOnly fun S p => S ∉ F ∧ m S p ≠ 0 := by
  rw [OrderHom.gfp_eq_iInf_iterate _ fun _ hx => layerPhiAtShares_iInf γ m F _ hx, iInf_apply, Ne,
    iInf_eq_top, not_forall]
  exact ⟨fun ⟨j, hj⟩ => let ⟨τ, _, hu⟩ := (iterate_top_layerPhiAtShares_ne_top_iff γ m F j R).1 hj
      ⟨τ, hu⟩,
    fun ⟨τ, hu⟩ => ⟨τ.height, (iterate_top_layerPhiAtShares_ne_top_iff γ m F _ R).2
      ⟨τ, le_rfl, hu⟩⟩⟩

/-! ### The upper system -/

/-- The productions that a derivation read by the upper system at `(A, e, n)` may apply: kept, of
nonzero share, at a rule of index at most `n`. -/
theorem notMem_and_keptShares_ne_zero_iff (m : ∀ R, G.Production R → ℝ≥0∞)
    (A : ∀ R, Set (G.Production R)) (e : V → ℕ) (n : ℕ) (S : V) (p : G.Production S) :
    (S ∉ {R | n < e R} ∧ G.keptShares m A S p ≠ 0) ↔ e S ≤ n ∧ p ∈ A S ∧ m S p ≠ 0 := by
  classical
  simp [keptShares_apply, Set.indicator_apply]

/-- **At which rules the upper system's iterates from `⊤` are finite.** At every charge, shares,
kept sets `A`, indexing `e` and `n`: the `j`-th iterate from `⊤` of the rule cut at `A` with the
rules of index above `n` held at `⊤` is finite at `R` exactly when `R` has a derivation of height at
most `j` applying only kept productions of nonzero share at rules of index at most `n`. -/
theorem iterate_top_layerPhiAtShares_keptShares_ne_top_iff (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) (e : V → ℕ) (n j : ℕ)
    (R : V) :
    (G.layerPhiAtShares γ (G.keptShares m A) {R | n < e R} (fun _ => ⊤))^[j] ⊤ R ≠ ⊤ ↔
      ∃ τ : G.Derivation R, τ.height ≤ j ∧
        τ.UsesOnly fun S p => e S ≤ n ∧ p ∈ A S ∧ m S p ≠ 0 := by
  rw [iterate_top_layerPhiAtShares_ne_top_iff]
  simp only [notMem_and_keptShares_ne_zero_iff]

/-- **The upper system has one fixed point** at shares of share scale at most one at every rule,
under a charge floor, at any indexing, or under the positive rule floor (RF) where finitely many
rules have index at most `n`. -/
theorem gfp_layerPhiAtShares_keptShares_eq_lfp {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hms : ∀ R, G.shareScale m R ≤ 1)
    (A : ∀ R, Set (G.Production R)) {e : V → ℕ} {n : ℕ}
    (h : G.HasChargeFloor γ ∨ (G.HasPositiveRuleFloor γ m ∧ {R | e R ≤ n}.Finite)) :
    OrderHom.gfp (G.layerPhiAtShares γ (G.keptShares m A) {R | n < e R} (fun _ => ⊤)) =
      OrderHom.lfp (G.layerPhiAtShares γ (G.keptShares m A) {R | n < e R} (fun _ => ⊤)) := by
  have hmsA : ∀ R, G.shareScale (G.keptShares m A) R ≤ 1 := fun R =>
    (shareScale_keptShares_le m A R).trans (hms R)
  rcases h with hfl | ⟨hRF, hfin⟩
  · exact gfp_layerPhiAtShares_top_eq_lfp_of_hasChargeFloor hfl hmsA _
  · refine gfp_layerPhiAtShares_top_eq_lfp (fun R =>
      ne_top_of_le_ne_top (hRF R) (ENNReal.tsum_le_tsum fun p =>
        ENNReal.div_le_div_right (keptShares_le m A R p) _)) hmsA ?_
    simpa [Set.compl_def, not_lt] using hfin

/-- **The upper system's iterates from `⊤` converge to its least fixed point** at every rule, at
shares of share scale at most one at every rule, zero shares allowed: under a charge floor, at any
indexing, or under the positive rule floor (RF) where finitely many rules have index at most `n`. -/
theorem tendsto_iterate_top_layerPhiAtShares_keptShares_lfp {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hms : ∀ R, G.shareScale m R ≤ 1)
    (A : ∀ R, Set (G.Production R)) {e : V → ℕ} {n : ℕ}
    (h : G.HasChargeFloor γ ∨ (G.HasPositiveRuleFloor γ m ∧ {R | e R ≤ n}.Finite)) (R : V) :
    Tendsto (fun j =>
        (G.layerPhiAtShares γ (G.keptShares m A) {R | n < e R} (fun _ => ⊤))^[j] ⊤ R) atTop
      (𝓝 (OrderHom.lfp
        (G.layerPhiAtShares γ (G.keptShares m A) {R | n < e R} (fun _ => ⊤)) R)) := by
  rw [← gfp_layerPhiAtShares_keptShares_eq_lfp hms A h]
  exact tendsto_iterate_top_layerPhiAtShares_gfp _ _ _ _ R

/-- **At which rules the upper system's least fixed point is finite**, at shares of share scale at
most one at every rule, under a charge floor, or under the positive rule floor (RF) where finitely
many rules have index at most `n`: exactly at the rules with a derivation, of any height, applying
only kept productions of nonzero share at rules of index at most `n`. -/
theorem lfp_layerPhiAtShares_keptShares_ne_top_iff {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hms : ∀ R, G.shareScale m R ≤ 1)
    (A : ∀ R, Set (G.Production R)) {e : V → ℕ} {n : ℕ}
    (h : G.HasChargeFloor γ ∨ (G.HasPositiveRuleFloor γ m ∧ {R | e R ≤ n}.Finite)) (R : V) :
    OrderHom.lfp (G.layerPhiAtShares γ (G.keptShares m A) {R | n < e R} (fun _ => ⊤)) R ≠ ⊤ ↔
      ∃ τ : G.Derivation R, τ.UsesOnly fun S p => e S ≤ n ∧ p ∈ A S ∧ m S p ≠ 0 := by
  rw [← gfp_layerPhiAtShares_keptShares_eq_lfp hms A h, gfp_layerPhiAtShares_top_ne_top_iff]
  simp only [notMem_and_keptShares_ne_zero_iff]

/-! ### No rule held -/

/-- Holding no rule leaves the charged operator. -/
theorem layerPhiAtShares_empty_top (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) :
    G.layerPhiAtShares γ m ∅ (fun _ => ⊤) = G.chargedPhiAtShares γ m := by
  ext x R
  simp [layerPhiAtShares_apply]

/-! ### The iterates of the charged operator -/

/-- **The structural bound is a supersolution at a positive charge and finite shares, zero shares
allowed**: at a rule whose witness production has share zero the bound is `⊤`. -/
theorem isSupersolution_structuralBound_of_isPositiveCharge {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hγ : G.IsPositiveCharge γ) (hm : ∀ R p, m R p ≠ ⊤) :
    G.IsSupersolution γ m (G.structuralBound γ m) := by
  intro R
  by_cases h : G.IsProductive R
  · rw [structuralBound_of_isProductive γ m h]
    by_cases h0 : m R (G.witnessProduction h) = 0
    · rw [h0, ENNReal.div_zero fun hz => ?_]
      · exact le_top
      · exact (hγ R (G.witnessProduction h)).ne' (by simpa using (add_eq_zero.1 hz).1)
    · exact chargedPhiAtShares_apply_le_prodCharge_div γ _ h0 (hm R _)
  · rw [structuralBound_of_not_isProductive γ m h]
    exact le_top

/-- **The iterates of the charged operator from `0`, from `⊤` and from the structural bound converge
to `Γ̄_m` under a charge floor, zero shares allowed**: at shares of share scale at most one at every
rule, on every countable skeleton. Those from `0` increase, the others decrease, and `Γ̄_m` lies
between them. -/
theorem iterate_brackets_of_hasChargeFloor {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    (Monotone fun n => (G.chargedPhiAtShares γ m)^[n] 0) ∧
      (Antitone fun n => (G.chargedPhiAtShares γ m)^[n] ⊤) ∧
      (Antitone fun n => (G.chargedPhiAtShares γ m)^[n] (G.structuralBound γ m)) ∧
      (∀ n, (G.chargedPhiAtShares γ m)^[n] 0 ≤ G.chargedLfp γ m ∧
        G.chargedLfp γ m ≤ (G.chargedPhiAtShares γ m)^[n] (G.structuralBound γ m) ∧
        (G.chargedPhiAtShares γ m)^[n] (G.structuralBound γ m) ≤
          (G.chargedPhiAtShares γ m)^[n] ⊤) ∧
      ∀ R, Tendsto (fun n => (G.chargedPhiAtShares γ m)^[n] 0 R) atTop (𝓝 (G.chargedLfp γ m R)) ∧
        Tendsto (fun n => (G.chargedPhiAtShares γ m)^[n] ⊤ R) atTop (𝓝 (G.chargedLfp γ m R)) ∧
        Tendsto (fun n => (G.chargedPhiAtShares γ m)^[n] (G.structuralBound γ m) R) atTop
          (𝓝 (G.chargedLfp γ m R)) := by
  have hRF : G.HasPositiveRuleFloor γ m := hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor
    fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hms R)
  have hγ : G.IsPositiveCharge γ := fun R p => by
    obtain ⟨c, hc, hle⟩ := hfl
    exact hc.trans_le (hle R p)
  have hsup : G.IsSupersolution γ m (G.structuralBound γ m) :=
    isSupersolution_structuralBound_of_isPositiveCharge hγ fun R p =>
      ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum p).trans (hms R))
  have hle : ∀ n, G.chargedLfp γ m ≤ (G.chargedPhiAtShares γ m)^[n] (G.structuralBound γ m) :=
    fun n => (Function.iterate_fixed (chargedPhiAtShares_chargedLfp γ m) n).symm.trans_le
      ((G.chargedPhiAtShares γ m).monotone.iterate n (chargedLfp_le_of_isSupersolution hsup))
  have htop : ∀ n, (G.chargedPhiAtShares γ m)^[n] (G.structuralBound γ m) ≤
      (G.chargedPhiAtShares γ m)^[n] ⊤ :=
    fun n => (G.chargedPhiAtShares γ m).monotone.iterate n le_top
  have hlim : ∀ R, Tendsto (fun n => (G.chargedPhiAtShares γ m)^[n] ⊤ R) atTop
      (𝓝 (G.chargedLfp γ m R)) := fun R => by
    rw [← eq_chargedLfp_of_isFixedPt_of_shareScale_le_one hfl hms (OrderHom.map_gfp _)]
    exact tendsto_iterate_top_gfp γ m R
  refine ⟨monotone_iterate_zero γ m, antitone_iterate_top γ m,
    (G.chargedPhiAtShares γ m).monotone.antitone_iterate_of_map_le hsup,
    fun n => ⟨(iterate_zero_le_and_le_iterate_top γ m (chargedPhiAtShares_chargedLfp γ m) n).1,
      hle n, htop n⟩, fun R => ⟨tendsto_iterate_zero_chargedLfp hRF R, hlim R, ?_⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim R) (fun n => hle n R)
    fun n => htop n R

/-! ### The joint bracket -/

/-- **The joint bracket of the rule cut and the rule truncation on every countable skeleton**: under
a charge floor, at shares of share scale at most one at every rule, zero shares allowed, with the
tail stop's charge `g` positive and at most every charge of its rule (`0 < g(R) ≤ γ(p)` for every
production `p` of `R`), along an increasing family of kept sets `A_N` exhausting every rule's
productions and for any indexing `e` of the rules: the lower system `lo(N, n)` and the upper system
`hi(N, n)` satisfy `Φ_lo^j(0) ≤ lo(N, n) ≤ Γ̄_m ≤ hi(N, n) ≤ Φ_hi^j(⊤)` at every `(N, n, j)`; `lo`
increases and `hi` decreases on `ℕ × ℕ`; and both converge to `Γ̄_m` at every rule as both indices
grow, in particular along every pair of index sequences tending to infinity. The skeleton need not
be productive. -/
theorem ruleCut_ruleTruncation_joint_bracket_of_hasChargeFloor
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hfl : G.HasChargeFloor γ) (hms : ∀ R, G.shareScale m R ≤ 1)
    {g : V → ℝ≥0} (hg0 : ∀ R, 0 < g R) (hg : ∀ R p, g R ≤ γ R p)
    {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) (e : V → ℕ) :
    let loOp : ℕ → ℕ → (V → ℝ≥0∞) →o (V → ℝ≥0∞) := fun N n =>
      G.withTailStop.layerPhiAtShares (G.tailStopCharge γ g) (G.tailStopShares m (A N))
        {R | n < e R} (fun R => (g R : ℝ≥0∞))
    let hiOp : ℕ → ℕ → (V → ℝ≥0∞) →o (V → ℝ≥0∞) := fun N n =>
      G.layerPhiAtShares γ (G.keptShares m (A N)) {R | n < e R} (fun _ => ⊤)
    let lo : ℕ × ℕ → V → ℝ≥0∞ := fun k => OrderHom.lfp (loOp k.1 k.2)
    let hi : ℕ × ℕ → V → ℝ≥0∞ := fun k => OrderHom.lfp (hiOp k.1 k.2)
    (∀ N n j, (loOp N n)^[j] 0 ≤ lo (N, n) ∧ lo (N, n) ≤ G.chargedLfp γ m ∧
        G.chargedLfp γ m ≤ hi (N, n) ∧ hi (N, n) ≤ (hiOp N n)^[j] ⊤) ∧
      Monotone lo ∧ Antitone hi ∧
      ∀ R, Tendsto (fun k => lo k R) atTop (𝓝 (G.chargedLfp γ m R)) ∧
        Tendsto (fun k => hi k R) atTop (𝓝 (G.chargedLfp γ m R)) ∧
        ∀ N n : ℕ → ℕ, Tendsto N atTop atTop → Tendsto n atTop atTop →
          Tendsto (fun i => lo (N i, n i) R) atTop (𝓝 (G.chargedLfp γ m R)) ∧
            Tendsto (fun i => hi (N i, n i) R) atTop (𝓝 (G.chargedLfp γ m R)) := by
  intro loOp hiOp lo hi
  obtain ⟨hlo, hlomono, hlotend⟩ :=
    monotone_tendsto_lfp_layerPhiAtShares_withTailStop hms hg0 hg hA hex e
  obtain ⟨hhi, hhianti⟩ := antitone_lfp_layerPhiAtShares_keptShares γ m hA e
  have hhitend : ∀ R, Tendsto (fun k => hi k R) atTop (𝓝 (G.chargedLfp γ m R)) :=
    tendsto_lfp_layerPhiAtShares_keptShares_of_shareScale_le_one hfl hms hA hex e
  refine ⟨fun N n j => ⟨(hlo N n j).1, (hlo N n j).2.1.trans (hlo N n j).2.2, (hhi N n).1,
    ((hhi N n).2 ⊤ le_top).2 j⟩, hlomono, hhianti, fun R => ⟨hlotend R, hhitend R,
    fun N n hN hn => ?_⟩⟩
  have hNn : Tendsto (fun i => (N i, n i)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact hN.prodMk hn
  exact ⟨(hlotend R).comp hNn, (hhitend R).comp hNn⟩

end CountableSkeleton

end PricedGrammars
