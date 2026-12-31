/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SolverObjects
import PricedGrammars.Countable.FixedPointUniqueOffProductive
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PhantomShare
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.RuleCutJointBracket
import PricedGrammars.Countable.RuleCutSandwich
import PricedGrammars.Countable.RuleTruncationGreatestFixedPoint

/-!
# Under a charge floor there is one fixed point, zero shares allowed

Under a charge floor, at any shares of share scale at most one at every rule, some or all of them
zero, the charged operator `Φ_m` has exactly one fixed point in `[0, ∞]^V`, on every countable
skeleton. The rules where the least fixed point is finite, with their productions of nonzero share
whose references are all such rules, form a skeleton at positive finite shares; any fixed point is
`⊤` where the least is, so it is a fixed point there too, and there the fixed point is unique. The
iterates from `0` and from `⊤` therefore meet, and the upper system of the joint bracket of the rule
cut and the rule truncation, whose limit is always a fixed point, decreases to the least fixed
point: so do the cut without renormalising and the rule truncation, which are its two ends.

## Main results

* `CountableSkeleton.eq_chargedLfp_of_isFixedPt_of_shareScale_le_one` — every fixed point in
  `[0, ∞]^V` is the least one.
* `CountableSkeleton.iSup_iterate_zero_eq_iInf_iterate_top_of_shareScale_le_one` — the supremum of
  the iterates from `0` is the infimum of the iterates from `⊤`.
* `CountableSkeleton.tendsto_lfp_layerPhiAtShares_keptShares_of_shareScale_le_one`,
  `CountableSkeleton.tendsto_chargedLfp_keptShares_of_shareScale_le_one`,
  `CountableSkeleton.tendsto_lfp_layerPhiAtShares_top_of_shareScale_le_one` — the upper system of
  the joint bracket, the cut without renormalising and the rule truncation converge at every rule to
  the least fixed point, the first two along an increasing family of kept sets that holds every
  production, the first and the last for every indexing of the rules.
* `CountableSkeleton.tendsto_chargedLfp_rescaled_of_isClosedShareProfile` — so does the renormalised
  cut, at shares that sum to one at every rule.

## Modeling decisions

* The shares are any function to `[0, ∞]` with share scale at most one at every rule
  (`CountableSkeleton.shareScale`); a rule all of whose shares are zero has the value `⊤` at every
  vector. A charge floor is `CountableSkeleton.HasChargeFloor`.

## Scope

* The charge floor is needed
  (`CountableSkeleton.FixedPointUniquenessWitness.manyLoops_chargeFloor_needed`), and share scale at
  most one is (`CountableSkeleton.SolvedChargeContinuumWitness.setOf_apply_zero_floor_eq_Icc`).
* The structural bound is not read here: it is stated at positive shares.
-/

@[expose] public section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **One fixed point under a charge floor**, zero shares allowed: at shares of share scale at most
one at every rule, every fixed point of the charged operator in `[0, ∞]^V` is the least. -/
theorem eq_chargedLfp_of_isFixedPt_of_shareScale_le_one (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) {x : V → ℝ≥0∞} (hx : G.chargedPhiAtShares γ m x = x) :
    x = G.chargedLfp γ m := by
  classical
  set L := G.chargedLfp γ m with hL
  have hLfix : G.chargedPhiAtShares γ m L = L := chargedPhiAtShares_chargedLfp γ m
  have hLx : L ≤ x := chargedLfp_le_of_isSupersolution hx.le
  set P := {S | L S ≠ ⊤} with hPdef
  have hLP : ∀ S, S ∉ P → L S = ⊤ := fun S hS => not_not.1 hS
  have hxP : ∀ S, S ∉ P → x S = ⊤ := fun S hS => top_le_iff.1 ((hLP S hS).symm.trans_le (hLx S))
  have hP : ∀ R ∈ P, ∃ p : G.Production R, m R p ≠ 0 ∧ ∀ S, G.mult R p S ≠ 0 → S ∈ P := by
    intro R hR
    have h : G.chargedPhiAtShares γ m L R ≠ ⊤ := by
      rw [hLfix]
      exact hR
    rw [chargedPhiAtShares_apply, Ne, ENNReal.inv_eq_top, ENNReal.tsum_eq_zero] at h
    push Not at h
    obtain ⟨p, hp⟩ := h
    refine ⟨p, fun h0 => hp (by simp [h0]), fun S hS => by_contra fun hSP => hp ?_⟩
    have htop : G.prodCharge γ L p = ⊤ := (isPhantom_iff (γ := γ) L p).2 ⟨S, hS, hLP S hSP⟩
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
  have hfixH : ∀ y, G.chargedPhiAtShares γ m y = y → (∀ S, S ∉ P → y S = ⊤) →
      H.chargedPhiAtShares (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1) (fun S ↦ y S.1) =
        fun S ↦ y S.1 := fun y hy hyP => funext fun R =>
    (chargedPhiAtShares_closedRestriction γ hyP R).trans (congrFun hy R.1)
  have h1 := eq_chargedLfp_of_isFixedPt_of_hasChargeFloor hmH hflH hmsH (hfixH x hx hxP)
  have h2 := eq_chargedLfp_of_isFixedPt_of_hasChargeFloor hmH hflH hmsH (hfixH L hLfix hLP)
  funext R
  by_cases hR : R ∈ P
  · exact congrFun (h1.trans h2.symm) ⟨R, hR⟩
  · rw [hxP R hR, hLP R hR]

/-- **The shorted and the open resistance agree in the limit**: the supremum of the iterates of the
charged operator from `0` is the infimum of its iterates from `⊤`, under a charge floor, zero shares
allowed, at share scale at most one at every rule. -/
theorem iSup_iterate_zero_eq_iInf_iterate_top_of_shareScale_le_one (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    ⨆ n : ℕ, (⇑(G.chargedPhiAtShares γ m))^[n] 0 =
      ⨅ n : ℕ, (⇑(G.chargedPhiAtShares γ m))^[n] ⊤ := by
  have hRF : G.HasPositiveRuleFloor γ m := hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor
    fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hms R)
  rw [← chargedLfp_eq_iSup_iterate hRF, ← gfp_eq_iInf_iterate_top γ m]
  exact (eq_chargedLfp_of_isFixedPt_of_shareScale_le_one hfl hms (OrderHom.map_gfp _)).symm

/-- **The upper system of the joint bracket decreases to the least fixed point** under a charge
floor, zero shares allowed, at share scale at most one at every rule, along an increasing family of
kept sets that holds every production and for every indexing of the rules (that the system decreases
is proved in `CountableSkeleton.antitone_lfp_layerPhiAtShares_keptShares`). -/
theorem tendsto_lfp_layerPhiAtShares_keptShares_of_shareScale_le_one (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) (e : V → ℕ) (R : V) :
    Tendsto (fun k : ℕ × ℕ => OrderHom.lfp (G.layerPhiAtShares γ (G.keptShares m (A k.1))
      {R | k.2 < e R} fun _ => ⊤) R) atTop (𝓝 (G.chargedLfp γ m R)) := by
  rw [← eq_chargedLfp_of_isFixedPt_of_shareScale_le_one hfl hms
    (chargedPhiAtShares_iInf_lfp_layerPhiAtShares_keptShares γ m hA hex e), iInf_apply]
  exact tendsto_atTop_iInf fun _ _ h => (antitone_lfp_layerPhiAtShares_keptShares γ m hA e).2 h R

/-- With no rule held, the layer's least fixed point is the charged operator's. -/
private theorem lfp_layerPhiAtShares_of_forall_notMem {Z : Set V} {u : V → ℝ≥0∞}
    (hZ : ∀ R, R ∉ Z) : OrderHom.lfp (G.layerPhiAtShares γ m Z u) = G.chargedLfp γ m := by
  classical
  obtain rfl : Z = ∅ := Set.eq_empty_of_forall_notMem hZ
  refine congrArg OrderHom.lfp (OrderHom.ext _ _ (funext fun x => funext fun R => ?_))
  rw [layerPhiAtShares_apply]
  simp

/-- **The cut without renormalising converges to the least fixed point** under a charge floor, zero
shares allowed, at share scale at most one at every rule, along an increasing family of kept sets
that holds every production. -/
theorem tendsto_chargedLfp_keptShares_of_shareScale_le_one (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) (R : V) :
    Tendsto (fun N => G.chargedLfp γ (G.keptShares m (A N)) R) atTop
      (𝓝 (G.chargedLfp γ m R)) := by
  have h := (tendsto_lfp_layerPhiAtShares_keptShares_of_shareScale_le_one hfl hms hA hex
    (fun _ => 0) R).comp
    tendsto_atTop_diagonal
  exact (tendsto_congr fun N => congrFun (lfp_layerPhiAtShares_of_forall_notMem
    fun _ hR => Nat.not_lt_zero _ hR) R).1 h

/-- **The rule truncation converges to the least fixed point** under a charge floor, zero shares
allowed, at share scale at most one at every rule, for every indexing of the rules. -/
theorem tendsto_lfp_layerPhiAtShares_top_of_shareScale_le_one (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) (e : V → ℕ) (R : V) :
    Tendsto (fun N => OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} fun _ => ⊤) R) atTop
      (𝓝 (G.chargedLfp γ m R)) := by
  have h := (tendsto_lfp_layerPhiAtShares_keptShares_of_shareScale_le_one hfl hms
    (A := fun _ _ => Set.univ) (fun _ _ _ _ => subset_rfl) (fun _ _ => ⟨0, trivial⟩) e R).comp
   
    tendsto_atTop_diagonal
  have hkept : G.keptShares m (fun _ => Set.univ) = m := by
    funext S p
    simp [keptShares_apply]
  simpa only [hkept, Function.comp_def] using h

/-- **The renormalised cut converges to the least fixed point** under a charge floor at a closed
share profile, zero shares allowed, along an increasing family of kept sets that holds every
production. A rule none of whose kept shares is positive has the value `∞` at that stage. -/
theorem tendsto_chargedLfp_rescaled_of_isClosedShareProfile (hfl : G.HasChargeFloor γ)
    (hm : G.IsClosedShareProfile m) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) (R : V) :
    Tendsto (fun N => G.chargedLfp γ
        (fun R p => G.keptShares m (A N) R p / G.shareScale (G.keptShares m (A N)) R) R) atTop
      (𝓝 (G.chargedLfp γ m R)) := by
  have hup := tendsto_chargedLfp_keptShares_of_shareScale_le_one hfl (fun R => (hm R).le) hA hex R
  obtain ⟨c, hc, hcγ⟩ := hfl
  have hms : ∀ R, G.shareScale m R ≠ ⊤ := fun R => by rw [hm R]; exact ENNReal.one_ne_top
  have hlow := (monotone_tendsto_ruleCutLowerEnd hms (g := fun _ => c) (fun _ => hc) hcγ hA
    hex).2.2 R
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup
    (fun N => (ruleCutLowerEnd_le_rescaled_le_keptShares hm (g := fun _ => c)
      fun R p _ => hcγ R p).1 R)
    fun N => (ruleCutLowerEnd_le_rescaled_le_keptShares hm (g := fun _ => c)
      fun R p _ => hcγ R p).2 R

end CountableSkeleton

end PricedGrammars
