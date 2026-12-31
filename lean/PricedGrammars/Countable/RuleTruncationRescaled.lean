/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCut
public import PricedGrammars.Countable.SetRestriction
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.FixedPointZeroShares

/-!
# The rescaled rule truncation

For an indexing `e : V → ℕ` of the rules, a rule is productive within the first `N` rules when it
has index at most `N` and a production all of whose references are productive within the first `N`
rules; the first `N` rules are those of index at most `N`. The kept productions of the rule
truncation at level `N` are, at every rule, the productions all of whose references are productive
within the first `N` rules; they increase with `N` and, on a productive skeleton, exhaust every
rule's productions. The truncation restriction is the skeleton on the rules productive within the
first `N` rules with their kept productions, at the kept shares divided by their share scale. Its
least fixed point is, rule by rule, the least fixed point of the whole skeleton at the rescaled kept
shares of the rule truncation — with no hypothesis on the charge or the shares — so the rescaled
rule truncation is the rescaled cut at the kept productions of the rule truncation, read on the
rules it keeps. On a productive skeleton under a charge floor, at shares that sum to one at every
rule, zero shares allowed, it converges to the least fixed point at every rule.

## Main definitions

* `CountableSkeleton.truncationKept` — the kept productions of the rule truncation at level `N`.
* `CountableSkeleton.truncationRestriction` — the skeleton on the rules productive within the
  first `N` rules, each with its kept productions.

## Main results

* `CountableSkeleton.truncationKept_mono`, `CountableSkeleton.exists_mem_truncationKept` — the
  kept productions increase with `N`; on a productive skeleton they exhaust every rule's
  productions.
* `CountableSkeleton.chargedPhiAtShares_truncationRestriction`,
  `CountableSkeleton.chargedLfp_truncationRestriction` — the charged operator and the least fixed
  point of the truncation restriction at the rescaled kept shares are those of the skeleton at the
  rescaled kept shares of the rule truncation, at every rule productive within the first `N`
  rules; no hypothesis.
* `CountableSkeleton.isShareProfile_truncationRestriction`,
  `CountableSkeleton.productive_truncationRestriction` — from unnormalised shares of finite share
  scale the rescaled kept shares are a share profile of the truncation restriction, which is
  productive.
* `CountableSkeleton.tendsto_chargedLfp_rescaled_truncationKept`,
  `CountableSkeleton.tendsto_chargedLfp_truncationRestriction` — on a productive skeleton under a
  charge floor, at shares that sum to one at every rule, zero shares allowed, every rule is
  productive within the first `N` rules from some `N` on, and the least fixed points of the
  truncation restrictions (equivalently, of the rescaled cut at the kept productions of the rule
  truncation) tend to the least fixed point at every rule.
* `CountableSkeleton.chargedLfp_rescaled_truncationKept_eq_top` — at a rule of index at most `N`
  that is not productive within the first `N` rules no production is kept and the rescaled cut's
  least fixed point is `⊤`; no hypothesis.

## Modeling decisions

* **Productive within the first `N` rules** is the predicate
  `CountableSkeleton.IsProductiveWithin` of `PricedGrammars.Countable.Skeleton`; the facts read
  here (`CountableSkeleton.IsProductiveWithin.mono`,
  `CountableSkeleton.IsProductiveWithin.isProductive`,
  `CountableSkeleton.IsProductive.exists_isProductiveWithin`) are stated beside the truncation.
* **Any indexing.** `e` need not be injective; a rule of index above `N` is never productive within
  the first `N` rules, but it keeps every production whose references are, its terminal ones
  included, so the rescaled cut can be finite there.
* **Rescaling is a division of shares.** On the truncation restriction a kept production carries
  its share divided by the kept share scale of its rule in the skeleton; nothing else is rescaled.
  A share divided by a zero or infinite share scale is read by the conventions of `ℝ≥0∞`, which
  the identification of the least fixed points does not need to exclude.
* **The rules of the restriction are a subtype** (`CountableSkeleton.setRestriction`). A vector on
  the restriction is a vector on the skeleton read by composition with the inclusion; the
  identification is stated at each rule of the subtype, and the limit along the levels `N` at which
  the rule is kept (a set of levels that contains every level from some level on).

## Scope

* No statement here is about the law priced on the restriction, its rows or its mean matrix.
* The value of the rescaled cut at a rule of index above `N` is not computed.
* The convergence needs the charge floor: with a floor at every rule only, the rescaled rule
  truncation of a pass/stop chain indexed by level misses the least fixed point
  (`CountableSkeleton.SolvedChargeContinuumWitness.not_tendsto_chargedLfp_rescaled_truncationKept`).
  No rate is stated.

## Tags

countable skeleton, rule truncation, rule cut, kept productions, share scale, least fixed point
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The kept productions of the rule truncation** at level `N`: at every rule, the productions
all of whose references are productive within the first `N` rules. -/
def truncationKept (e : V → ℕ) (N : ℕ) : ∀ R, Set (G.Production R) :=
  fun R => {p | ∀ S, G.mult R p S ≠ 0 → G.IsProductiveWithin e N S}

variable {G} in
/-- A rule productive within the first `N` rules has a kept production. -/
theorem IsProductiveWithin.truncationKept_nonempty {e : V → ℕ} {N : ℕ} {R : V}
    (hR : G.IsProductiveWithin e N R) : (G.truncationKept e N R).Nonempty := by
  cases hR with
  | step _ p h => exact ⟨p, h⟩

/-- **The truncation restriction** at level `N`: the rules productive within the first `N` rules,
each with its kept productions, and the same references. -/
def truncationRestriction (e : V → ℕ) (N : ℕ) :
    CountableSkeleton {R : V // G.IsProductiveWithin e N R} :=
  G.setRestriction {R | G.IsProductiveWithin e N R} (G.truncationKept e N) fun _ hR ↦
    hR.truncationKept_nonempty

variable {G} {e : V → ℕ}

/-- The reference multiset of a production of the truncation restriction is the one it has in the
skeleton. -/
@[simp]
theorem truncationRestriction_mult_apply {N : ℕ} (R : {R : V // G.IsProductiveWithin e N R})
    (p : (G.truncationRestriction e N).Production R) (S : {R : V // G.IsProductiveWithin e N R}) :
    (G.truncationRestriction e N).mult R p S = G.mult R.1 p.1 S.1 := rfl

/-- A rule productive within the first `N` rules is productive within the first `N'` rules for
every `N' ≥ N`. -/
theorem IsProductiveWithin.mono {N N' : ℕ} (hNN' : N ≤ N') {R : V}
    (h : G.IsProductiveWithin e N R) : G.IsProductiveWithin e N' R := by
  induction h with
  | step hR p _ ih => exact .step (hR.trans hNN') p ih

/-- A rule productive within the first `N` rules is productive. -/
theorem IsProductiveWithin.isProductive {N : ℕ} {R : V} (h : G.IsProductiveWithin e N R) :
    G.IsProductive R := by
  induction h with
  | step _ p _ ih => exact .step p ih

/-- **Every productive rule is productive within the first `N` rules for some `N`**: a production
has finitely many references. -/
theorem IsProductive.exists_isProductiveWithin {R : V} (h : G.IsProductive R) :
    ∃ N, G.IsProductiveWithin e N R := by
  induction h with
  | @step R p _ ih =>
    choose f hf using ih
    refine ⟨max (e R) ((G.mult R p).support.attach.sup fun S =>
      f S.1 (Finsupp.mem_support_iff.mp S.2)), .step (le_max_left _ _) p fun S hS => ?_⟩
    refine (hf S hS).mono (le_max_of_le_right ?_)
    exact Finset.le_sup (f := fun S : (G.mult R p).support =>
      f S.1 (Finsupp.mem_support_iff.mp S.2))
      (Finset.mem_attach _ ⟨S, Finsupp.mem_support_iff.mpr hS⟩)

/-- The kept productions of the rule truncation increase with `N`. -/
theorem truncationKept_mono (N N' : ℕ) (hNN' : N ≤ N') (R : V) :
    G.truncationKept e N R ⊆ G.truncationKept e N' R :=
  fun _ hp S hS => (hp S hS).mono hNN'

/-- **On a productive skeleton the kept productions of the rule truncation exhaust every rule's
productions.** -/
theorem exists_mem_truncationKept (hG : G.Productive) (R : V) (p : G.Production R) :
    ∃ N, p ∈ G.truncationKept e N R := by
  choose f hf using fun S => (hG S).exists_isProductiveWithin (e := e)
  refine ⟨(G.mult R p).support.sup f, fun S hS => (hf S).mono ?_⟩
  exact Finset.le_sup (Finsupp.mem_support_iff.mpr hS)

/-- The production charge of a production of the truncation restriction is its production charge
in the skeleton. -/
theorem prodCharge_truncationRestriction {N : ℕ} (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞)
    {R : {R : V // G.IsProductiveWithin e N R}} (p : (G.truncationRestriction e N).Production R) :
    (G.truncationRestriction e N).prodCharge (fun R p ↦ γ R.1 p.1) (fun S ↦ x S.1) p =
      G.prodCharge γ x p.1 :=
  prodCharge_setRestriction (P := {R | G.IsProductiveWithin e N R}) (fun _ _ _ hp ↦ hp) γ x p

/-- **The charged operator of the truncation restriction** is, at every rule productive within the
first `N` rules and at every vector, the charged operator of the skeleton at the rescaled kept
shares of the rule truncation; no hypothesis. -/
theorem chargedPhiAtShares_truncationRestriction {N : ℕ} (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) (R : {R : V // G.IsProductiveWithin e N R}) :
    (G.truncationRestriction e N).chargedPhiAtShares (fun R p ↦ γ R.1 p.1)
        (fun R p ↦ m R.1 p.1 / G.shareScale (G.keptShares m (G.truncationKept e N)) R.1)
        (fun S ↦ x S.1) R =
      G.chargedPhiAtShares γ (fun R p ↦ G.keptShares m (G.truncationKept e N) R p /
        G.shareScale (G.keptShares m (G.truncationKept e N)) R) x R.1 := by
  have h := chargedPhiAtShares_setRestriction (P := {R | G.IsProductiveWithin e N R})
    (A := G.truncationKept e N) (hA := fun _ hR ↦ hR.truncationKept_nonempty)
    (fun _ _ _ hp ↦ hp) γ (fun R p ↦ G.keptShares m (G.truncationKept e N) R p /
      G.shareScale (G.keptShares m (G.truncationKept e N)) R) (x := x) R
    fun p hp ↦ by simp [keptShares_apply, hp]
  refine Eq.trans ?_ h
  exact congrArg (fun μ ↦ (G.truncationRestriction e N).chargedPhiAtShares (fun R p ↦ γ R.1 p.1) μ
    (fun S ↦ x S.1) R) (funext fun R ↦ funext fun p ↦ by simp [keptShares_apply, p.2])

/-- **The least fixed point of the truncation restriction is the rescaled cut's**: at every rule
productive within the first `N` rules, the least fixed point of the truncation restriction at the
rescaled kept shares is the least fixed point of the skeleton at the rescaled kept shares of the
rule truncation; no hypothesis. -/
theorem chargedLfp_truncationRestriction {N : ℕ} (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (R : {R : V // G.IsProductiveWithin e N R}) :
    (G.truncationRestriction e N).chargedLfp (fun R p ↦ γ R.1 p.1)
        (fun R p ↦ m R.1 p.1 / G.shareScale (G.keptShares m (G.truncationKept e N)) R.1) R =
      G.chargedLfp γ (fun R p ↦ G.keptShares m (G.truncationKept e N) R p /
        G.shareScale (G.keptShares m (G.truncationKept e N)) R) R.1 := by
  have h0 : ∀ (x : V → ℝ≥0∞) (R : V), ∀ p ∉ G.truncationKept e N R,
      G.keptShares m (G.truncationKept e N) R p /
        G.shareScale (G.keptShares m (G.truncationKept e N)) R / G.prodCharge γ x p = 0 :=
    fun x R p hp ↦ by simp [keptShares_apply, hp]
  have h := congrFun (chargedLfp_setRestriction (P := {R | G.IsProductiveWithin e N R})
    (A := G.truncationKept e N) (hA := fun _ hR ↦ hR.truncationKept_nonempty)
    (fun _ _ _ hp ↦ hp) γ (fun R p ↦
      G.keptShares m (G.truncationKept e N) R p /
        G.shareScale (G.keptShares m (G.truncationKept e N)) R)
    (fun R _ ↦ h0 _ R) fun x _ R _ ↦ h0 x R) R
  refine Eq.trans ?_ h
  exact congrArg (fun μ ↦ (G.truncationRestriction e N).chargedLfp (fun R p ↦ γ R.1 p.1) μ R)
    (funext fun R ↦ funext fun p ↦ by simp [keptShares_apply, p.2])

/-- **The truncation restriction is at share scale one**: from unnormalised shares of finite share
scale, the rescaled kept shares on the truncation restriction are a share profile. -/
theorem isShareProfile_truncationRestriction {N : ℕ} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (hms : ∀ R, G.shareScale m R ≠ ⊤) :
    (G.truncationRestriction e N).IsShareProfile
      (fun R p ↦ m R.1 p.1 / G.shareScale (G.keptShares m (G.truncationKept e N)) R.1) := by
  have hs : ∀ R : {R : V // G.IsProductiveWithin e N R},
      G.shareScale (G.keptShares m (G.truncationKept e N)) R.1 =
        ∑' p : (G.truncationKept e N R.1), m R.1 p := fun R ↦ by
    rw [tsum_subtype]
    rfl
  have hne0 : ∀ R : {R : V // G.IsProductiveWithin e N R},
      G.shareScale (G.keptShares m (G.truncationKept e N)) R.1 ≠ 0 := fun R ↦ by
    obtain ⟨p⟩ := (G.truncationRestriction e N).nonempty R
    rw [hs]
    exact ((hm R.1 p.1).1.trans_le (ENNReal.le_tsum (f := fun p : (G.truncationKept e N R.1) ↦
      m R.1 p) p)).ne'
  have hnetop : ∀ R : {R : V // G.IsProductiveWithin e N R},
      G.shareScale (G.keptShares m (G.truncationKept e N)) R.1 ≠ ⊤ := fun R ↦
    ne_top_of_le_ne_top (hms R.1) (shareScale_keptShares_le m _ R.1)
  refine ⟨fun R p ↦ ⟨ENNReal.div_pos (hm R.1 p.1).1.ne' (hnetop R),
    ENNReal.div_ne_top (hm R.1 p.1).2 (hne0 R)⟩, fun R ↦ ?_⟩
  change ∑' p : (G.truncationKept e N R.1), m R.1 p.1 / _ = 1
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← hs, ENNReal.mul_inv_cancel (hne0 R) (hnetop R)]

/-- **The truncation restriction is productive.** -/
theorem productive_truncationRestriction (N : ℕ) : (G.truncationRestriction e N).Productive := by
  suffices ∀ R, G.IsProductiveWithin e N R → ∀ h : G.IsProductiveWithin e N R,
      (G.truncationRestriction e N).IsProductive ⟨R, h⟩ from fun R ↦ this R.1 R.2 R.2
  intro R hR
  induction hR with
  | step _ p hp ih =>
    intro _
    exact .step ⟨p, hp⟩ fun S hS ↦ ih S.1 hS S.2

/-- **An empty kept row prices at `⊤`**: at a rule of index at most `N` that is not productive
within the first `N` rules, no production is kept, and the least fixed point at the rescaled kept
shares of the rule truncation is `⊤`; no hypothesis. -/
theorem chargedLfp_rescaled_truncationKept_eq_top {N : ℕ} (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {R : V} (hR : e R ≤ N) (h : ¬ G.IsProductiveWithin e N R) :
    G.chargedLfp γ (fun R p ↦ G.keptShares m (G.truncationKept e N) R p /
      G.shareScale (G.keptShares m (G.truncationKept e N)) R) R = ⊤ := by
  have hempty : ∀ p, p ∉ G.truncationKept e N R := fun p hp ↦ h (.step hR p hp)
  set mr : ∀ R, G.Production R → ℝ≥0∞ := fun R p ↦ G.keptShares m (G.truncationKept e N) R p /
    G.shareScale (G.keptShares m (G.truncationKept e N)) R
  have hz : G.chargedPhiAtShares γ mr (G.chargedLfp γ mr) = G.chargedLfp γ mr :=
    OrderHom.map_lfp _
  rw [← congrFun hz R, chargedPhiAtShares_apply]
  simp [mr, keptShares_apply, hempty]

/-- **The rescaled cut at the kept productions of the rule truncation converges to the solved
charge** at every rule, on a productive skeleton under a charge floor at shares that sum to one at
every rule, zero shares allowed. -/
theorem tendsto_chargedLfp_rescaled_truncationKept {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hG : G.Productive) (hm : G.IsClosedShareProfile m)
    (hfl : G.HasChargeFloor γ) (R : V) :
    Tendsto (fun N => G.chargedLfp γ (fun R p => G.keptShares m (G.truncationKept e N) R p /
        G.shareScale (G.keptShares m (G.truncationKept e N)) R) R) atTop
      (𝓝 (G.chargedLfp γ m R)) :=
  tendsto_chargedLfp_rescaled_of_isClosedShareProfile hfl hm truncationKept_mono
    (exists_mem_truncationKept hG) R

/-- **The rescaled rule truncation converges to the least fixed point**: on a productive skeleton
under a charge floor at shares that sum to one at every rule, zero shares allowed, every rule is
productive within the first `N` rules from some `N` on, and along those `N` the least fixed point of
the truncation restriction at the rescaled kept shares tends to the least fixed point at the rule.
-/
theorem tendsto_chargedLfp_truncationRestriction {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hG : G.Productive) (hm : G.IsClosedShareProfile m)
    (hfl : G.HasChargeFloor γ) (R : V) :
    (∀ᶠ N in atTop, G.IsProductiveWithin e N R) ∧
      Tendsto (fun N : {N : ℕ // G.IsProductiveWithin e N R} =>
        (G.truncationRestriction e N.1).chargedLfp (fun R p ↦ γ R.1 p.1)
          (fun R p ↦ m R.1 p.1 / G.shareScale (G.keptShares m (G.truncationKept e N.1)) R.1)
          ⟨R, N.2⟩) atTop (𝓝 (G.chargedLfp γ m R)) := by
  obtain ⟨N₀, hN₀⟩ := (hG R).exists_isProductiveWithin (e := e)
  refine ⟨eventually_atTop.2 ⟨N₀, fun N hN => hN₀.mono hN⟩, ?_⟩
  have : Nonempty {N : ℕ // G.IsProductiveWithin e N R} := ⟨⟨N₀, hN₀⟩⟩
  have hval : Tendsto (fun N : {N : ℕ // G.IsProductiveWithin e N R} => N.1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨⟨max b N₀, hN₀.mono (le_max_right _ _)⟩,
      fun a ha => (le_max_left b N₀).trans ha⟩
  refine ((tendsto_chargedLfp_rescaled_truncationKept (e := e) hG hm hfl R).comp hval).congr
    fun N => ?_
  exact (chargedLfp_truncationRestriction (N := N.1) γ m ⟨R, N.2⟩).symm

end CountableSkeleton

end PricedGrammars
