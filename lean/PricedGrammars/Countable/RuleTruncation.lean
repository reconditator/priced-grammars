/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SolverObjects
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ProductiveRestriction

/-!
# The rule truncation

For an indexing `e : V → ℕ` of the rules, the rule truncation at level `N` holds every rule of
index beyond `N` at `+∞`: it is the layer operator `CountableSkeleton.layerPhiAtShares` at the
rules `{R | N < e R}` with the priced-in value `⊤`, so every production referencing such a rule
drops out of the harmonic sums. Its least fixed points decrease in `N` and lie above the least
fixed point `Γ̄_m`, at every charge and shares. Their decreasing limit is a fixed point of `Φ_m`,
at most the greatest one, again with no hypothesis; under a charge floor at unnormalised shares of
share scale at most one it is `Γ̄_m`, on every countable skeleton.

## Main results

* `CountableSkeleton.layerPhiAtShares_top_mono` — holding more rules at `⊤` raises the layer
  operator; no hypothesis.
* `CountableSkeleton.chargedPhiAtShares_le_layerPhiAtShares_top` — the layer operator at `⊤`
  dominates the charged operator; no hypothesis.
* `CountableSkeleton.antitone_lfp_layerPhiAtShares_top`,
  `CountableSkeleton.chargedLfp_le_lfp_layerPhiAtShares_top` — the least fixed points of
  the rule truncations decrease in `N` and lie above `Γ̄_m`; no hypothesis.
* `CountableSkeleton.chargedPhiAtShares_iInf_lfp_layerPhiAtShares_top_of_antitone`,
  `CountableSkeleton.chargedPhiAtShares_iInf_lfp_layerPhiAtShares_top`,
  `CountableSkeleton.iInf_lfp_layerPhiAtShares_top_le_gfp` — their limit is a fixed point of
  `Φ_m`, at most the greatest fixed point; no hypothesis (the first form along any decreasing
  family of truncated sets that every rule eventually leaves).
* `CountableSkeleton.tendsto_lfp_layerPhiAtShares_top_of_hasChargeFloor` — under a charge floor at
  unnormalised shares of share scale at most one, they converge to `Γ̄_m` at every rule, on a
  skeleton that need not be productive;
  `CountableSkeleton.tendsto_lfp_layerPhiAtShares_top_of_isShareProfile` collects the three facts
  at a share profile.

## Modeling decisions

* **Any indexing.** The truncation reads any `e : V → ℕ`, injective or not; every rule has a
  finite index, so every rule leaves the truncated set from some level on.
* **The truncation is a layer at `⊤`.** A rule held at `⊤` makes the production charge of every
  production referencing it `⊤`, whose term `m_p/⊤ = 0` leaves the harmonic sum.

## Scope

Without a charge floor the limit is a fixed point between `Γ̄_m` and the greatest fixed point; it is
the greatest one under the hypotheses of `CountableSkeleton.iInf_lfp_layerPhiAtShares_top_eq_gfp`.
No rate of convergence is stated, and the computability of `Γ̄_m` is not treated.

## Tags

countable skeleton, rule truncation, layer, least fixed point, decreasing limit, charge floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Holding more rules at `⊤` raises the layer operator**: `V_sol ⊆ W_sol` gives
`layer(V_sol, ⊤) ≤ layer(W_sol, ⊤)` at every vector; no hypothesis. -/
theorem layerPhiAtShares_top_mono (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {Vsol Wsol : Set V} (h : Vsol ⊆ Wsol) (x : V → ℝ≥0∞) :
    G.layerPhiAtShares γ m Vsol (fun _ => ⊤) x ≤ G.layerPhiAtShares γ m Wsol (fun _ => ⊤) x := by
  classical
  intro R
  rw [layerPhiAtShares_apply, layerPhiAtShares_apply]
  by_cases hW : R ∈ Wsol
  · rw [Set.piecewise_eq_of_mem _ _ _ hW]
    exact le_top
  · rw [Set.piecewise_eq_of_notMem _ _ _ hW,
      Set.piecewise_eq_of_notMem _ _ _ fun hV => hW (h hV)]
    refine (G.chargedPhiAtShares γ m).monotone (fun S => ?_) R
    by_cases hS : S ∈ Wsol
    · rw [Set.piecewise_eq_of_mem _ _ _ hS]
      exact le_top
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS,
        Set.piecewise_eq_of_notMem _ _ _ fun hV => hS (h hV)]

/-- **The layer operator at `⊤` dominates the charged operator** at every vector; no hypothesis. -/
theorem chargedPhiAtShares_le_layerPhiAtShares_top (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (Vsol : Set V) (x : V → ℝ≥0∞) :
    G.chargedPhiAtShares γ m x ≤ G.layerPhiAtShares γ m Vsol (fun _ => ⊤) x := by
  classical
  intro R
  rw [layerPhiAtShares_apply]
  by_cases hR : R ∈ Vsol
  · rw [Set.piecewise_eq_of_mem _ _ _ hR]
    exact le_top
  · rw [Set.piecewise_eq_of_notMem _ _ _ hR]
    refine (G.chargedPhiAtShares γ m).monotone (fun S => ?_) R
    by_cases hS : S ∈ Vsol
    · rw [Set.piecewise_eq_of_mem _ _ _ hS]
      exact le_top
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS]

/-- **The rule truncations decrease**: for an indexing `e`, the least fixed point of the layer at
`{R | N < e R}` with the value `⊤` decreases in `N`; no hypothesis. -/
theorem antitone_lfp_layerPhiAtShares_top (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (e : V → ℕ) :
    Antitone fun N => OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} (fun _ => ⊤)) :=
  fun _ _ hNN' => OrderHom.lfp.monotone fun x =>
    layerPhiAtShares_top_mono γ m (fun _ hR => lt_of_le_of_lt hNN' hR) x

/-- **Every rule truncation lies above the least fixed point**; no hypothesis. -/
theorem chargedLfp_le_lfp_layerPhiAtShares_top (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (Vsol : Set V) :
    G.chargedLfp γ m ≤ OrderHom.lfp (G.layerPhiAtShares γ m Vsol (fun _ => ⊤)) :=
  OrderHom.lfp.monotone fun x => chargedPhiAtShares_le_layerPhiAtShares_top γ m Vsol x

/-- **The limit of the truncations along a shrinking family is a fixed point**: for sets `V_N`
decreasing in `N` with every rule outside `V_N` for some `N`, `⨅ N` of the least fixed points of
the layers at `V_N` with the value `⊤` is fixed by `Φ_m`; no other hypothesis. -/
theorem chargedPhiAtShares_iInf_lfp_layerPhiAtShares_top_of_antitone
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) {Vs : ℕ → Set V}
    (hVs : Antitone Vs) (hex : ∀ R, ∃ N, R ∉ Vs N) :
    G.chargedPhiAtShares γ m (⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m (Vs N) (fun _ => ⊤))) =
      ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m (Vs N) (fun _ => ⊤)) := by
  classical
  set T := fun N => OrderHom.lfp (G.layerPhiAtShares γ m (Vs N) (fun _ => ⊤)) with hT
  have hanti : Antitone T := fun _ _ hNN' => OrderHom.lfp.monotone fun x =>
    layerPhiAtShares_top_mono γ m (hVs hNN') x
  choose e he using hex
  have hnot : ∀ N S, e S ≤ N → S ∉ Vs N := fun N S h hS => he S (hVs h hS)
  -- the vector the charged operator reads at level `N`
  have hfix0 : ∀ N, T N = (Vs N).piecewise (fun _ => ⊤)
      (G.chargedPhiAtShares γ m ((Vs N).piecewise (fun _ => ⊤) (T N))) := fun N =>
    (OrderHom.map_lfp (G.layerPhiAtShares γ m (Vs N) (fun _ => ⊤))).symm
  set w := fun N => (Vs N).piecewise (fun _ => ⊤) (T N) with hw
  have hTw : ∀ N, T N ≤ w N := fun N S => by
    simp only [hw]
    by_cases hS : S ∈ Vs N
    · rw [Set.piecewise_eq_of_mem _ _ _ hS]
      exact le_top
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
  have hwanti : Antitone w := fun N N' hNN' S => by
    by_cases hS : S ∈ Vs N'
    · have hS' : S ∈ Vs N := hVs hNN' hS
      simp only [hw]
      rw [Set.piecewise_eq_of_mem _ _ _ hS, Set.piecewise_eq_of_mem _ _ _ hS']
    · calc w N' S = T N' S := by
            simp only [hw]
            rw [Set.piecewise_eq_of_notMem _ _ _ hS]
        _ ≤ T N S := hanti hNN' S
        _ ≤ w N S := hTw N S
  have hwT : ∀ N S, e S ≤ N → w N S = T N S := fun N S hS => by
    simp only [hw]
    rw [Set.piecewise_eq_of_notMem _ _ _ (hnot N S hS)]
  -- at a rule outside `V_N`, the truncation at `N` is the charged operator at `w N`
  have hfix : ∀ N R, e R ≤ N → G.chargedPhiAtShares γ m (w N) R = T N R := fun N R hR => by
    have h := congrFun (hfix0 N) R
    rw [Set.piecewise_eq_of_notMem _ _ _ (hnot N R hR)] at h
    exact h.symm
  have hinf : ⨅ N, w N = ⨅ N, T N := by
    refine le_antisymm (le_iInf fun N S => ?_) (iInf_mono hTw)
    calc (⨅ k, w k) S ≤ w (max N (e S)) S := (iInf_le w (max N (e S))) S
      _ = T (max N (e S)) S := hwT _ S (le_max_right _ _)
      _ ≤ T N S := hanti (le_max_left _ _) S
  rw [← hinf, chargedPhiAtShares_iInf γ m hwanti, hinf]
  funext R
  rw [iInf_apply, iInf_apply]
  refine le_antisymm (le_iInf fun N => ?_) (le_iInf fun N => ?_)
  · calc ⨅ k, G.chargedPhiAtShares γ m (w k) R
        ≤ G.chargedPhiAtShares γ m (w (max N (e R))) R := iInf_le _ _
      _ = T (max N (e R)) R := hfix _ R (le_max_right _ _)
      _ ≤ T N R := hanti (le_max_left _ _) R
  · calc ⨅ k, T k R ≤ T (max N (e R)) R := iInf_le _ _
      _ = G.chargedPhiAtShares γ m (w (max N (e R))) R := (hfix _ R (le_max_right _ _)).symm
      _ ≤ G.chargedPhiAtShares γ m (w N) R :=
          (G.chargedPhiAtShares γ m).monotone (hwanti (le_max_left _ _)) R

/-- **The limit of the rule truncations is a fixed point** of the charged operator: for an indexing
`e`, `⨅ N` of the least fixed points of the truncations at `N` is fixed by `Φ_m`; no hypothesis. -/
theorem chargedPhiAtShares_iInf_lfp_layerPhiAtShares_top (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (e : V → ℕ) :
    G.chargedPhiAtShares γ m
        (⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} (fun _ => ⊤))) =
      ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} (fun _ => ⊤)) :=
  chargedPhiAtShares_iInf_lfp_layerPhiAtShares_top_of_antitone γ m
    (fun _ _ hNN' _ hR => lt_of_le_of_lt hNN' hR) fun R => ⟨e R, lt_irrefl (e R)⟩

/-- **The limit of the rule truncations lies below the greatest fixed point**; no hypothesis. -/
theorem iInf_lfp_layerPhiAtShares_top_le_gfp (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (e : V → ℕ) :
    ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} (fun _ => ⊤)) ≤
      (G.chargedPhiAtShares γ m).gfp :=
  (G.chargedPhiAtShares γ m).le_gfp (chargedPhiAtShares_iInf_lfp_layerPhiAtShares_top γ m e).ge

/-- **The rule truncations converge to the least fixed point on every countable skeleton**: under a
charge floor, at unnormalised shares of share scale at most one at every rule, for every indexing
`e` of the rules, the least fixed points of the truncations at `N` converge to `Γ̄_m` at every rule;
the skeleton need not be productive. -/
theorem tendsto_lfp_layerPhiAtShares_top_of_hasChargeFloor {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) (e : V → ℕ) (R : V) :
    Tendsto (fun N => OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} (fun _ => ⊤)) R) atTop
      (𝓝 (G.chargedLfp γ m R)) := by
  set L := ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} (fun _ => ⊤)) with hL
  have hlow : G.chargedLfp γ m ≤ L :=
    le_iInf fun N => chargedLfp_le_lfp_layerPhiAtShares_top γ m _
  have hup : L ≤ G.chargedLfp γ m := (iInf_lfp_layerPhiAtShares_top_le_gfp γ m e).trans
    (gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one hm hfl hms).le
  rw [← le_antisymm hup hlow, hL, iInf_apply]
  exact tendsto_atTop_iInf fun _ _ hNN' => antitone_lfp_layerPhiAtShares_top γ m e hNN' R

/-- **The rule truncation at a share profile**: under a charge floor, at a share profile, for every
indexing `e` of the rules, the least fixed points of the truncations decrease in `N`, lie above
`Γ̄_m`, and converge to `Γ̄_m` at every rule. -/
theorem tendsto_lfp_layerPhiAtShares_top_of_isShareProfile
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) (e : V → ℕ) :
    Antitone (fun N => OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} (fun _ => ⊤))) ∧
      (∀ N, G.chargedLfp γ m ≤
        OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} (fun _ => ⊤))) ∧
      ∀ R, Tendsto (fun N => OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} (fun _ => ⊤)) R)
        atTop (𝓝 (G.chargedLfp γ m R)) :=
  ⟨antitone_lfp_layerPhiAtShares_top γ m e,
    fun _ => chargedLfp_le_lfp_layerPhiAtShares_top γ m _,
    tendsto_lfp_layerPhiAtShares_top_of_hasChargeFloor hm.1 hfl (fun R => (hm.2 R).le) e⟩

end CountableSkeleton

end PricedGrammars

end
