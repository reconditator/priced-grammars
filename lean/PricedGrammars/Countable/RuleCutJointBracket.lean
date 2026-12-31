/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCutLowerEnd
public import PricedGrammars.Countable.SolverObjects
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Order.LeastFixedPointIterates
import PricedGrammars.Countable.HeldValueLimit
import PricedGrammars.Countable.RuleTruncation

/-!
# The joint bracket of the rule cut and the rule truncation

Two finite-looking systems bracket the least fixed point `Γ̄_m` from both sides at once: an
increasing family of kept sets `A_N` cuts every rule's productions, and an indexing `e : V → ℕ`
of the rules holds every rule of index above `n` at a fixed value. The lower system is the operator
with a tail stop of `CountableSkeleton.ruleCutLowerEnd` (the dropped productions of a rule priced
together at the tail stop's charge `g`) with the late rules held at `g`; the upper system is the
charged operator at
the kept shares with the late rules held at `⊤`, the rule truncation of
`CountableSkeleton.layerPhiAtShares`. Both are least fixed points of the layer operator, a
computation on the charged operator; nothing is installed. This module holds the two halves of the
bracket, proved apart, and the convergence of the lower one. That the upper one converges to `Γ̄_m`
under a charge floor is in `PricedGrammars/Countable/FixedPointZeroShares.lean`, and the joint
bracket there in `PricedGrammars/Countable/UpperSystemIterates.lean`.

## Main results

* `CountableSkeleton.monotone_tendsto_lfp_layerPhiAtShares_withTailStop` — the lower half, at a tail
  stop's charge positive and at most every charge of its rule (`0 < g(R) ≤ γ(p)` for every
  production of `R`), shares of share scale at most one at every rule, an increasing exhausting
  family of kept sets and any indexing: at every `(N, n, j)`, `Φ_lo^j(0) ≤ lo(N, n) ≤ L_{A_N} ≤
  Γ̄_m`; `lo` increases on `ℕ × ℕ` and converges to `Γ̄_m` at every rule. No productivity and no
  charge floor.
* `CountableSkeleton.antitone_lfp_layerPhiAtShares_keptShares` — the upper half, at every charge
  and shares along an increasing family of kept sets: `Γ̄_m ≤ hi(N, n)`, `hi` decreases on
  `ℕ × ℕ`, and at every supersolution `s` of the upper system the iterates `Φ_hi^j(s)` decrease in
  `j` and stay above `hi(N, n)`.
* `CountableSkeleton.lfp_layerPhiAtShares_top_eq_top_of_shareScale_eq_zero` — a rule whose kept
  shares are all zero has upper end `⊤`.

## Modeling decisions

* **The held values.** The lower system holds a late rule at its tail stop's charge `g(R)`: at
  shares of share scale at most one, with `g(R)` at most the charges of `R`, the operator with a
  tail stop is at least `g(R)` at every vector, so holding at `g` stays below the lower end, and
  releasing a rule raises the least fixed point. The upper system holds a late rule at `⊤`, as the
  rule truncation does.
* **The indices.** `lo` and `hi` are indexed by `ℕ × ℕ` with its product order; "both indices
  grow" is the filter `atTop` on `ℕ × ℕ`. The indexing `e` is any map to `ℕ`, injective or not.
* **The upper iterates.** `⊤` is a supersolution of every layer, so `Φ_hi^j(⊤)` is an upper end at
  every `j`; any other supersolution gives one as well.

## Scope

* The lower half needs a tail stop's charge positive and at most every charge of its rule, and share
  scale at most one, and no more. The upper half's convergence is not in this module.
* The upper end is `⊤` at a rule with no kept share: there the bracket holds and bounds nothing.
  At which rules the iterates `Φ_hi^j(⊤)` are finite at a given count, and when they converge
  to `hi(N, n)` as `j` grows, is in `PricedGrammars/Countable/UpperSystemIterates.lean`.
* No rate of convergence is stated in this module.

## Tags

countable skeleton, rule cut, rule truncation, joint bracket, lower end, layer,
least fixed point, greatest fixed point, charge floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The lower system: the lower end with the late rules held at the tail stop's charge -/

/-- **The lower half of the joint bracket**, at a tail stop's charge positive and at most every
charge of its rule: on every countable skeleton, at shares of share scale at most one at every rule,
with `0 < g(R) ≤ γ(p)` for every production `p` of every rule `R`, along an increasing family of
kept sets `A_N` exhausting every rule's productions, and for any indexing `e` of the rules, let
`lo(N, n)` be the least fixed point of the operator with a tail stop at `A_N` and the tail stop's
charge `g`, with the rules of index above `n` held at `g`. Then at every `(N, n)` and every
iteration count `j`, `Φ_lo^j(0) ≤ lo(N, n) ≤ L_{A_N} ≤ Γ̄_m`; `lo` increases on `ℕ × ℕ`; and `lo`
converges to `Γ̄_m` at every rule as both indices grow. -/
theorem monotone_tendsto_lfp_layerPhiAtShares_withTailStop {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hms : ∀ R, G.shareScale m R ≤ 1)
    {g : V → ℝ≥0} (hg0 : ∀ R, 0 < g R) (hg : ∀ R p, g R ≤ γ R p)
    {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) (e : V → ℕ) :
    let loOp : ℕ → ℕ → (V → ℝ≥0∞) →o (V → ℝ≥0∞) := fun N n =>
      G.withTailStop.layerPhiAtShares (G.tailStopCharge γ g) (G.tailStopShares m (A N))
        {R | n < e R} (fun R => (g R : ℝ≥0∞))
    let lo : ℕ × ℕ → V → ℝ≥0∞ := fun k => OrderHom.lfp (loOp k.1 k.2)
    (∀ N n j, (loOp N n)^[j] 0 ≤ lo (N, n) ∧ lo (N, n) ≤ G.ruleCutLowerEnd γ m (A N) g ∧
        G.ruleCutLowerEnd γ m (A N) g ≤ G.chargedLfp γ m) ∧
      Monotone lo ∧ ∀ R, Tendsto (fun k => lo k R) atTop (𝓝 (G.chargedLfp γ m R)) := by
  classical
  intro loOp lo
  have hheld : ∀ N x, (fun R => (g R : ℝ≥0∞)) ≤
      G.withTailStop.chargedPhiAtShares (G.tailStopCharge γ g) (G.tailStopShares m (A N)) x :=
    fun N x R => le_withTailStop_chargedPhiAtShares (hms R) (hg R) x
  have hLe : ∀ N, G.ruleCutLowerEnd γ m (A N) g ≤ G.chargedLfp γ m := fun N =>
    ruleCutLowerEnd_le_chargedLfp fun R p _ => hg R p
  have hloL : ∀ N n, lo (N, n) ≤ G.ruleCutLowerEnd γ m (A N) g := fun N n =>
    lfp_layerPhiAtShares_le_chargedLfp (hheld N) _
  have hmono : Monotone lo := by
    rintro ⟨N, n⟩ ⟨N', n'⟩ ⟨hN, hn⟩
    calc lo (N, n) ≤ lo (N', n) := OrderHom.lfp.monotone fun x =>
          layerPhiAtShares_le_layerPhiAtShares (fun y => withTailStop_chargedPhiAtShares_mono
            (hA N N' hN) le_rfl (fun R p _ => hg R p) y) _ _ x
      _ ≤ lo (N', n') := lfp_layerPhiAtShares_anti_set (hheld N')
          fun R (hR : n' < e R) => (lt_of_le_of_lt hn hR : n < e R)
  refine ⟨fun N n j => ⟨?_, hloL N n, hLe N⟩, hmono, fun R => ?_⟩
  · exact OrderHom.iterate_bot_le_lfp (loOp N n) j
  have hle : ∀ k, lo k ≤ G.chargedLfp γ m := fun k => (hloL k.1 k.2).trans (hLe k.1)
  -- the diagonal and its supremum
  set d : ℕ → V → ℝ≥0∞ := fun k => lo (k, k) with hddef
  have hdmono : Monotone d := fun a b h => hmono (show (a, a) ≤ (b, b) from ⟨h, h⟩)
  set D := ⨆ k, d k with hDdef
  have hdconv : ∀ S, Tendsto (fun k => d k S) atTop (𝓝 (D S)) := fun S => by
    rw [hDdef, iSup_apply]
    exact tendsto_atTop_iSup fun _ _ h => hdmono h S
  have hgd : ∀ k S, (g S : ℝ≥0∞) ≤ d k S := fun k => le_lfp_layerPhiAtShares (hheld k) _
  set w : ℕ → V → ℝ≥0∞ := fun k => {R | k < e R}.piecewise (fun R => (g R : ℝ≥0∞)) (d k)
    with hwdef
  have hwd : ∀ k S, e S ≤ k → w k S = d k S := fun k S hS => by
    simp only [hwdef]
    exact Set.piecewise_eq_of_notMem _ _ _ (not_lt.mpr hS)
  have hwconv : ∀ S, Tendsto (fun k => w k S) atTop (𝓝 (D S)) := fun S =>
    (hdconv S).congr' ((eventually_ge_atTop (e S)).mono fun k hk => (hwd k S hk).symm)
  have hwle : ∀ k, w k ≤ d k := fun k S => by
    by_cases hS : S ∈ {R | k < e R}
    · simp only [hwdef, Set.piecewise_eq_of_mem _ _ _ hS]
      exact hgd k S
    · rw [hwd k S (not_lt.mp hS)]
  -- at a released rule the diagonal is the operator with a tail stop at `w k`
  have hfixR : ∀ k S, e S ≤ k → (d k S)⁻¹ = ∑' p, (G.keptShares m (A k) S p /
      G.prodCharge γ (w k) p + (A k S)ᶜ.indicator (m S) p / g S) := fun k S hS => by
    rw [← inv_withTailStop_chargedPhiAtShares_apply]
    congr 1
    have h : loOp k k (d k) = d k := OrderHom.map_lfp (loOp k k)
    have h2 := congrFun h S
    simp only [loOp, layerPhiAtShares_apply] at h2
    have hnot : S ∉ {R | k < e R} := not_lt.mpr hS
    simp only [Set.piecewise, hnot, ↓reduceIte] at h2
    rw [← h2]
    refine congrFun (congrArg _ (funext fun i => ?_)) S
    simp only [hwdef, Set.piecewise]
  have hmsfin : ∀ R, G.shareScale m R ≠ ⊤ := fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hms R)
  have hRF : G.HasPositiveRuleFloor γ m :=
    HasPerRuleChargeFloor.hasPositiveRuleFloor (fun R => ⟨g R, hg0 R, hg R⟩) hmsfin
  -- the supremum of the diagonal is a fixed point of `Φ_m`
  have hfix : G.chargedPhiAtShares γ m D = D := by
    funext S
    have hinv : Tendsto (fun k => (d k S)⁻¹) atTop (𝓝 (D S)⁻¹) := tendsto_inv_iff.2 (hdconv S)
    have hgS : ((g S : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (hg0 S).ne'
    have hser : Tendsto (fun k => ∑' p, (G.keptShares m (A k) S p / G.prodCharge γ (w k) p +
        (A k S)ᶜ.indicator (m S) p / g S)) atTop (𝓝 (∑' p, m S p / G.prodCharge γ D p)) := by
      refine ENNReal.tendsto_tsum_of_dominated_convergence
        (b := fun p => m S p / γ S p + m S p / g S) ?_ ?_ ?_
      · rw [ENNReal.tsum_add]
        refine ENNReal.add_ne_top.2 ⟨hRF S, ?_⟩
        simp only [div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right]
        exact ENNReal.mul_ne_top (hmsfin S) (ENNReal.inv_ne_top.2 hgS)
      · refine Eventually.of_forall fun k p => add_le_add ?_ ?_
        · exact ENNReal.div_le_div (keptShares_le _ _ _ _) (le_prodCharge γ _ p)
        · exact ENNReal.div_le_div_right (Set.indicator_le_self _ _ _) _
      · intro p
        obtain ⟨Np, hNp⟩ := hex S p
        have hmp : m S p ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top (hmsfin S) p
        have hlim : Tendsto (fun k => m S p / G.prodCharge γ (w k) p) atTop
            (𝓝 (m S p / G.prodCharge γ D p)) := by
          simp only [div_eq_mul_inv]
          exact ENNReal.Tendsto.const_mul (tendsto_inv_iff.2 (tendsto_prodCharge γ hwconv p))
            (Or.inr hmp)
        refine hlim.congr' ((eventually_ge_atTop Np).mono fun k hk => ?_)
        have hpk : p ∈ A k S := hA Np k hk S hNp
        simp [keptShares_apply, hpk]
    have hser' : Tendsto (fun k => (d k S)⁻¹) atTop (𝓝 (∑' p, m S p / G.prodCharge γ D p)) :=
      hser.congr' ((eventually_ge_atTop (e S)).mono fun k hk => (hfixR k S hk).symm)
    have h := tendsto_nhds_unique hinv hser'
    rw [chargedPhiAtShares_apply, ← h, inv_inv]
  have hDle : D ≤ G.chargedLfp γ m := iSup_le fun k => hle (k, k)
  have hDge : G.chargedLfp γ m ≤ D := chargedLfp_le_of_isSupersolution hfix.le
  -- the supremum over `ℕ × ℕ` is that of the diagonal
  have hsup : ⨆ k : ℕ × ℕ, lo k R = G.chargedLfp γ m R := by
    refine le_antisymm (iSup_le fun k => hle k R) ?_
    rw [← le_antisymm hDle hDge, hDdef, iSup_apply]
    exact iSup_le fun k => le_iSup (fun k : ℕ × ℕ => lo k R) (k, k)
  rw [← hsup]
  exact tendsto_atTop_iSup fun _ _ h => hmono h R

/-! ### The upper system: the rule cut with the late rules held at `⊤` -/

/-- **The upper half of the joint bracket, at every charge and shares**: along an increasing
family of kept sets `A_N`, for any indexing `e` of the rules, let `hi(N, n)` be the least fixed
point of the layer operator at the kept shares of `A_N` with the rules of index above `n` held at
`⊤`. Then `Γ̄_m ≤ hi(N, n)`; at every supersolution `s` of that layer (`⊤` among them) the iterates
`Φ_hi^j(s)` decrease in `j` and stay above `hi(N, n)`; and `hi` decreases on `ℕ × ℕ`. No other
hypothesis. -/
theorem antitone_lfp_layerPhiAtShares_keptShares (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (e : V → ℕ) :
    let hiOp : ℕ → ℕ → (V → ℝ≥0∞) →o (V → ℝ≥0∞) := fun N n =>
      G.layerPhiAtShares γ (G.keptShares m (A N)) {R | n < e R} (fun _ => ⊤)
    let hi : ℕ × ℕ → V → ℝ≥0∞ := fun k => OrderHom.lfp (hiOp k.1 k.2)
    (∀ N n, G.chargedLfp γ m ≤ hi (N, n) ∧ ∀ s, hiOp N n s ≤ s →
        Antitone (fun j => (hiOp N n)^[j] s) ∧ ∀ j, hi (N, n) ≤ (hiOp N n)^[j] s) ∧
      Antitone hi := by
  intro hiOp hi
  refine ⟨fun N n => ⟨?_, fun s hs => ⟨Monotone.antitone_iterate_of_map_le (hiOp N n).monotone hs,
    fun j => ?_⟩⟩, ?_⟩
  · exact (chargedLfp_anti_shares γ (keptShares_le m _)).trans
      (chargedLfp_le_lfp_layerPhiAtShares_top γ _ _)
  · calc hi (N, n) = (hiOp N n)^[j] (hi (N, n)) :=
          (Function.iterate_fixed (OrderHom.map_lfp (hiOp N n)) j).symm
      _ ≤ (hiOp N n)^[j] s := Monotone.iterate (hiOp N n).monotone j (OrderHom.lfp_le _ hs)
  · rintro ⟨N, n⟩ ⟨N', n'⟩ ⟨hN, hn⟩
    calc hi (N', n') ≤ hi (N, n') := OrderHom.lfp.monotone fun x =>
          layerPhiAtShares_le_layerPhiAtShares (fun y =>
            chargedPhiAtShares_anti_shares γ (keptShares_mono m (hA N N' hN)) y) _ _ x
      _ ≤ hi (N, n) := OrderHom.lfp.monotone fun x => layerPhiAtShares_top_mono γ _
          (fun R (hR : n' < e R) => (lt_of_le_of_lt hn hR : n < e R)) x

/-- **A rule with no kept share is held at `⊤` by every layer at `⊤`**: if the shares `m` have
share scale zero at the rule `R`, the least fixed point of the layer operator at any set of rules
with the value `⊤` is `⊤` at `R`. At such a rule the upper end of the joint bracket is `⊤`: the
bracket holds there and bounds nothing. -/
theorem lfp_layerPhiAtShares_top_eq_top_of_shareScale_eq_zero (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (F : Set V) {R : V} (hR : G.shareScale m R = 0) :
    OrderHom.lfp (G.layerPhiAtShares γ m F (fun _ => ⊤)) R = ⊤ := by
  classical
  rw [← OrderHom.map_lfp, layerPhiAtShares_apply]
  by_cases hRF : R ∈ F
  · rw [Set.piecewise_eq_of_mem _ _ _ hRF]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hRF, chargedPhiAtShares_apply, ENNReal.inv_eq_top]
    rw [shareScale_apply, ENNReal.tsum_eq_zero] at hR
    exact ENNReal.tsum_eq_zero.mpr fun p => by simp [hR p]

end CountableSkeleton

end PricedGrammars
