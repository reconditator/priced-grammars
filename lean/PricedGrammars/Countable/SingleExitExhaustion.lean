/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.SolverObjects
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.ConductanceSeriesBracket
import PricedGrammars.Countable.ExitPointValueWindow
import PricedGrammars.Countable.FrozenWindowScheme
import PricedGrammars.Countable.HeldValueLimit
import PricedGrammars.Countable.RuleTruncation
import PricedGrammars.Countable.RuleTruncationCertificates

/-!
# Exhaustion by finite windows left through one rule, and the values of the solved charges

A countable skeleton is exhausted by finite windows `W 0 ⊆ W 1 ⊆ …`, each left through one exit
point `g k`: every production of nonzero share of a rule of `W k` references only rules of `W k` and
`g k`, and `g k` lies in `W (k + 1)` but not in `W k`. A start rule `R₀ ∈ W 0` reaches every rule
through productions of nonzero share. On such a skeleton, under the positive rule floor, the values
of the solved charges at `R₀` fill the whole interval from any solved charge up to the
rule-truncation limit `z = ⨅ N, lfp(layer({R | N < e R}, ⊤))`; consequently a unique solved charge
is the rule-truncation limit at every rule, and on a computable presentation with computable charges
and shares a solved charge with a non-computable value is never the only one.

## Main definitions

* `CountableSkeleton.IsSingleExitExhaustion` — the class: finite windows exhausting the rules,
  each left through one exit point along the productions of nonzero share, and a start rule in the
  first window reaching every rule through productions of nonzero share.

## Main results

* `CountableSkeleton.chargedPhiAtShares_apply_lt_of_lt` — between two vectors `v ≤ w` the charged
  operator rises strictly at a rule when a rule referenced by one of its productions of nonzero
  share rises strictly, where `v` is finite at that production's references and is not sent to zero
  at the rule; no hypothesis on the charge or the shares.
* `CountableSkeleton.apply_lt_apply_of_reflTransGen` — the strict rise travels back along
  productions of nonzero share: on a window left only through one exit point, a vector fixed on
  the window, positive and finite there and finite at the exit point, below a supersolution on the
  window and strictly below it at the exit point, is strictly below it at every rule of the window
  that reaches the exit point; no hypothesis on the charge or the shares.
* `CountableSkeleton.lfp_layerPhiAtShares_update_top_eq` — under the positive rule floor, on a
  finite window left through one exit point, a vector fixed by the charged operator and finite on
  the window is the window solution with its own value held at the exit point.
* `CountableSkeleton.IsSingleExitExhaustion.exists_isSolvedCharge_apply_eq` — under the positive
  rule floor, on the class, for a solved charge `x` and every `a` with `x(R₀) ≤ a < z(R₀)` there
  is a solved charge with value `a` at `R₀`; `z` is the infimum of the rule truncations for any
  indexing of the rules by `ℕ` (the rule-truncation limit when the levels are finite).
* `CountableSkeleton.IsSingleExitExhaustion.iInf_lfp_layerPhiAtShares_top_eq_of_unique` — under
  the positive rule floor, on the class, a solved charge that is the only one equals the
  rule-truncation limit at every rule.
* `CountableSkeleton.ComputablePresentation.exists_isSolvedCharge_ne_of_isSingleExitExhaustion` —
  on a computable presentation with computable charges and shares, under the positive rule floor,
  on the class, a solved charge with a non-computable value at some rule is not the only solved
  charge.
* `CountableSkeleton.isSingleExitExhaustion_of_skipFree` — the skip-free enumerations are in the
  class: rules indexed by `ℕ`, each production of nonzero share of the rule of index `k`
  referencing rules of index at most `k + 1`, the rule of index `0` reaching every rule; any
  number of productions per rule, finitely or infinitely many, each with any number of
  references.

## Modeling decisions

* The class is a predicate on the data of the exhaustion (the windows `W`, the exit points `g`, the
  start `R₀`) and on the shares: only productions of nonzero share are read, in the exit condition
  and in the reach. The reach through productions of nonzero share is
  `Relation.ReflTransGen (fun R S ↦ ∃ p, m R p ≠ 0 ∧ G.mult R p S ≠ 0)`.
* The window solution with the value `b` held at the exit point is the least fixed point of
  `CountableSkeleton.layerPhiAtShares γ m (W k)ᶜ (Function.update (fun _ ↦ ⊤) (g k) b)`: the
  rules outside the window are held at `⊤` and the exit point at `b`.
* The rule-truncation limit is stated for an arbitrary indexing `e` of the rules with finitely many
  rules at each level, as in `CountableSkeleton.IsSolvedCharge.le_iInf_lfp_layerPhiAtShares_top`.
* The positive rule floor `CountableSkeleton.HasPositiveRuleFloor` is the one hypothesis on the
  charge and the shares, apart from their computability in the computable corollary; no share-scale
  condition is used.

## Scope

* Skeletons with finitely many rules are not treated here.
* Skeletons for which every exhaustion by finite windows has two or more exit points infinitely
  often are not treated here.
* The upper end: whether some solved charge takes the value `z(R₀)` itself is not decided here.
* The computable corollary concludes that another solved charge exists; that some solved charge has
  another value at the rule of the non-computable value is in
  `PricedGrammars.Countable.SingleExitSecondSolvedCharge`.

## Tags

countable skeleton, exhaustion, window, exit point, single exit, skip-free, solved charge, rule
truncation, positive rule floor, uniqueness, computable presentation
-/

@[expose] public section

noncomputable section

open Filter Topology Set

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **The class of skeletons exhausted by finite windows each left through one rule**: finite sets
of rules `W 0 ⊆ W 1 ⊆ …` whose union is every rule; an exit point `g k` outside `W k` and inside
`W (k + 1)`; every production of nonzero share of a rule of `W k` references only rules of `W k`
and the exit point `g k`; and a start rule `R₀ ∈ W 0` reaching every rule through productions of
nonzero share. -/
structure IsSingleExitExhaustion (G : CountableSkeleton V) (m : ∀ R, G.Production R → ℝ≥0∞)
    (W : ℕ → Set V) (g : ℕ → V) (R₀ : V) : Prop where
  /-- Every window is finite. -/
  finite : ∀ k, (W k).Finite
  /-- The windows increase. -/
  mono : Monotone W
  /-- Every rule lies in some window. -/
  exhaust : ∀ R, ∃ k, R ∈ W k
  /-- The exit point of a window lies outside it. -/
  exitPoint_notMem : ∀ k, g k ∉ W k
  /-- The exit point of a window lies in the next window. -/
  exitPoint_mem_succ : ∀ k, g k ∈ W (k + 1)
  /-- A window is left only through its exit point, along productions of nonzero share. -/
  single_exit : ∀ k R, R ∈ W k → ∀ p, m R p ≠ 0 → ∀ S, G.mult R p S ≠ 0 → S ∈ W k ∨ S = g k
  /-- The start rule lies in the first window. -/
  start_mem : R₀ ∈ W 0
  /-- The start rule reaches every rule through productions of nonzero share. -/
  reach : ∀ R, Relation.ReflTransGen (fun R S ↦ ∃ p, m R p ≠ 0 ∧ G.mult R p S ≠ 0) R₀ R

/-- **The charged operator rises strictly along a reference**: if `v ≤ w`, the charged operator
does not send `v` to zero at `R`, a production `p` of nonzero share of `R` references `S` with
`v S < w S`, and `v` is finite at the references of `p`, then `Φ_m(v)(R) < Φ_m(w)(R)`; no
hypothesis on the charge or the shares. -/
theorem chargedPhiAtShares_apply_lt_of_lt {v w : V → ℝ≥0∞} (hvw : v ≤ w) {R : V}
    (hv0 : G.chargedPhiAtShares γ m v R ≠ 0) {p : G.Production R} (hp : m R p ≠ 0) {S : V}
    (hS : G.mult R p S ≠ 0) (hlt : v S < w S)
    (hvt : ∀ S' ∈ (G.mult R p).support, v S' ≠ ⊤) :
    G.chargedPhiAtShares γ m v R < G.chargedPhiAtShares γ m w R := by
  classical
  rw [chargedPhiAtShares_apply] at hv0 ⊢
  rw [chargedPhiAtShares_apply]
  have hsum : ∑' q, m R q / G.prodCharge γ v q ≠ ⊤ := ENNReal.inv_ne_zero.mp hv0
  have hdt : G.prodCharge γ v p ≠ ⊤ := by
    unfold prodCharge
    exact ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.sum_ne_top.2 fun S' hS' ↦
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hvt S' hS')⟩
  have hdlt : G.prodCharge γ v p < G.prodCharge γ w p := by
    unfold prodCharge
    refine ENNReal.add_lt_add_left ENNReal.coe_ne_top ?_
    have hSm : S ∈ (G.mult R p).support := Finsupp.mem_support_iff.2 hS
    rw [← Finset.add_sum_erase _ _ hSm, ← Finset.add_sum_erase _ _ hSm]
    have hrest : ∑ S' ∈ (G.mult R p).support.erase S, (G.mult R p S' : ℝ≥0∞) * v S' ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun S' hS' ↦
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hvt S' (Finset.mem_of_mem_erase hS'))
    calc (G.mult R p S : ℝ≥0∞) * v S + ∑ S' ∈ (G.mult R p).support.erase S,
          (G.mult R p S' : ℝ≥0∞) * v S'
        < (G.mult R p S : ℝ≥0∞) * w S + ∑ S' ∈ (G.mult R p).support.erase S,
          (G.mult R p S' : ℝ≥0∞) * v S' :=
          ENNReal.add_lt_add_right hrest
            ((ENNReal.mul_lt_mul_iff_right (by exact_mod_cast hS) (ENNReal.natCast_ne_top _)).2
              hlt)
      _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun S' _ ↦ mul_le_mul' le_rfl (hvw S'))
  have hmt : m R p ≠ ⊤ := fun h ↦ hsum (ENNReal.tsum_eq_top_of_eq_top
    ⟨p, by rw [h]; exact ENNReal.top_div_of_ne_top hdt⟩)
  have hle : ∀ q, m R q / G.prodCharge γ w q ≤ m R q / G.prodCharge γ v q := fun q ↦
    ENNReal.div_le_div_left (prodCharge_mono γ hvw q) _
  exact ENNReal.inv_lt_inv.2 (ENNReal.tsum_lt_tsum (ne_top_of_le_ne_top hsum
    (ENNReal.tsum_le_tsum hle)) hle (ENNReal.div_lt_div_left hp hmt hdlt))

/-- **The strict rise travels back along the reach**: on a window `Zᶜ` left only through the exit
point `g` along productions of nonzero share, let `v` be fixed by the charged operator, positive and
finite on the window and finite at `g`, and `w ≥ v` a supersolution on the window with
`v g < w g`. Then `v R₀ < w R₀` at every rule `R₀` of the window that reaches `g` through
productions of nonzero share; no hypothesis on the charge or the shares. -/
theorem apply_lt_apply_of_reflTransGen {Z : Set V} {g : V}
    (hexitPoint : ∀ R, R ∉ Z → ∀ p, m R p ≠ 0 → ∀ S ∈ (G.mult R p).support, S ∈ Z → S = g)
    {v w : V → ℝ≥0∞} (hv : ∀ R, R ∉ Z → G.chargedPhiAtShares γ m v R = v R)
    (hv0 : ∀ R, R ∉ Z → v R ≠ 0) (hvt : ∀ R, R ∉ Z → v R ≠ ⊤) (hvg : v g ≠ ⊤)
    (hw : ∀ R, R ∉ Z → G.chargedPhiAtShares γ m w R ≤ w R) (hvw : v ≤ w) (hlt : v g < w g)
    {R₀ : V} (hR₀ : R₀ ∉ Z)
    (hreach : Relation.ReflTransGen (fun R S ↦ ∃ p, m R p ≠ 0 ∧ G.mult R p S ≠ 0) R₀ g) :
    v R₀ < w R₀ := by
  suffices key : ∀ R, Relation.ReflTransGen (fun R S ↦ ∃ p, m R p ≠ 0 ∧ G.mult R p S ≠ 0) R g →
      R ∉ Z ∨ R = g → v R < w R from key R₀ hreach (Or.inl hR₀)
  intro R hRg
  induction hRg using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ ↦ hlt
  | @head R S hRS _ ih =>
  obtain ⟨p, hp, hS⟩ := hRS
  rintro (hR | rfl)
  · have hSlt : v S < w S := by
      by_cases hSZ : S ∈ Z
      · exact ih (Or.inr (hexitPoint R hR p hp S (Finsupp.mem_support_iff.2 hS) hSZ))
      · exact ih (Or.inl hSZ)
    have hrefs : ∀ S' ∈ (G.mult R p).support, v S' ≠ ⊤ := fun S' hS' ↦ by
      by_cases hSZ : S' ∈ Z
      · rw [hexitPoint R hR p hp S' hS' hSZ]
        exact hvg
      · exact hvt S' hSZ
    calc v R = G.chargedPhiAtShares γ m v R := (hv R hR).symm
      _ < G.chargedPhiAtShares γ m w R := chargedPhiAtShares_apply_lt_of_lt hvw
          (by rw [hv R hR]; exact hv0 R hR) hp hS hSlt hrefs
      _ ≤ w R := hw R hR
  · exact hlt

/-- **A fixed vector is the window solution with its own value held at the exit point**: under the
positive rule floor, on a finite window `Zᶜ` left only through the exit point `g` along productions
of nonzero share, a vector `y` fixed by the charged operator and finite on the window agrees on the
window with the least fixed point of the window map holding `y g` at `g` and `⊤` elsewhere on `Z`.
-/
theorem lfp_layerPhiAtShares_update_top_eq [DecidableEq V] (hRF : G.HasPositiveRuleFloor γ m)
    {Z : Set V} (hZ : Zᶜ.Finite) {g : V}
    (hexitPoint : ∀ R, R ∉ Z → ∀ p, m R p ≠ 0 → ∀ S ∈ (G.mult R p).support, S ∈ Z → S = g)
    {y : V → ℝ≥0∞} (hy : ∀ R, R ∉ Z → G.chargedPhiAtShares γ m y R = y R)
    (hyt : ∀ R, R ∉ Z → y R ≠ ⊤) (R : V) (hR : R ∉ Z) :
    OrderHom.lfp (G.layerPhiAtShares γ m Z (Function.update (fun _ ↦ ⊤) g (y g))) R = y R := by
  classical
  set u : V → ℝ≥0∞ := Function.update (fun _ ↦ ⊤) g (y g) with hu
  set y' : V → ℝ≥0∞ := Z.piecewise u y with hy'
  have hrefs : ∀ R, R ∉ Z → ∀ p, m R p ≠ 0 → ∀ S ∈ (G.mult R p).support, y' S = y S := by
    intro R hR p hp S hS
    by_cases hSZ : S ∈ Z
    · rw [hy', Set.piecewise_eq_of_mem _ _ _ hSZ, hexitPoint R hR p hp S hS hSZ, hu,
        Function.update_self]
    · rw [hy', Set.piecewise_eq_of_notMem _ _ _ hSZ]
  have hpw : Z.piecewise u y' = y' := by
    funext S
    by_cases hS : S ∈ Z
    · rw [Set.piecewise_eq_of_mem _ _ _ hS, hy', Set.piecewise_eq_of_mem _ _ _ hS]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
  have hfix : G.layerPhiAtShares γ m Z u y' = y' := by
    funext S
    rw [layerPhiAtShares_apply, hpw]
    by_cases hS : S ∈ Z
    · rw [Set.piecewise_eq_of_mem _ _ _ hS, hy', Set.piecewise_eq_of_mem _ _ _ hS]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
      conv_rhs => rw [hy', Set.piecewise_eq_of_notMem _ _ _ hS]
      refine le_antisymm ?_ ?_
      · refine (chargedPhiAtShares_apply_le_of_le_on_refs γ m fun p hp S' hS' ↦ ?_).trans
          (hy S hS).le
        rw [hrefs S hS p hp S' hS']
      · refine (hy S hS).ge.trans (chargedPhiAtShares_apply_le_of_le_on_refs γ m
          fun p hp S' hS' ↦ ?_)
        rw [hrefs S hS p hp S' hS']
  have hy't : ∀ R, R ∉ Z → y' R ≠ ⊤ := fun R hR ↦ by
    rw [hy', Set.piecewise_eq_of_notMem _ _ _ hR]
    exact hyt R hR
  have hle : OrderHom.lfp (G.layerPhiAtShares γ m Z u) ≤ y' := OrderHom.lfp_le _ hfix.le
  have heq := eq_of_layerPhiAtShares_eq_self_of_hasPositiveRuleFloor hRF hZ
    (OrderHom.map_lfp (G.layerPhiAtShares γ m Z u)) hfix
    (fun R hR ↦ ne_top_of_le_ne_top (hy't R hR) (hle R)) hy't
  rw [heq, hy', Set.piecewise_eq_of_notMem _ _ _ hR]

/-- Holding more rules at `⊤` does not lower the least fixed point of the window map. -/
theorem lfp_layerPhiAtShares_top_mono_set (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {Z Z' : Set V} (h : Z' ⊆ Z) :
    OrderHom.lfp (G.layerPhiAtShares γ m Z' fun _ ↦ ⊤) ≤
      OrderHom.lfp (G.layerPhiAtShares γ m Z fun _ ↦ ⊤) := by
  classical
  set L := OrderHom.lfp (G.layerPhiAtShares γ m Z fun _ ↦ ⊤)
  have hL : G.layerPhiAtShares γ m Z (fun _ ↦ ⊤) L = L := OrderHom.map_lfp _
  have hLZ : Z.piecewise (fun _ ↦ ⊤) L = L := by
    funext S
    by_cases hS : S ∈ Z
    · rw [Set.piecewise_eq_of_mem _ _ _ hS, layerPhiAtShares_eq_self_apply_of_mem hL hS]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
  have hLZ' : Z'.piecewise (fun _ ↦ ⊤) L = L := by
    funext S
    by_cases hS : S ∈ Z'
    · rw [Set.piecewise_eq_of_mem _ _ _ hS, layerPhiAtShares_eq_self_apply_of_mem hL (h hS)]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
  refine OrderHom.lfp_le _ fun R ↦ ?_
  rw [layerPhiAtShares_apply, hLZ']
  by_cases hR : R ∈ Z'
  · rw [Set.piecewise_eq_of_mem _ _ _ hR, layerPhiAtShares_eq_self_apply_of_mem hL (h hR)]
  rw [Set.piecewise_eq_of_notMem _ _ _ hR]
  by_cases hRZ : R ∈ Z
  · rw [layerPhiAtShares_eq_self_apply_of_mem hL hRZ]
    exact le_top
  · exact (layerPhiAtShares_eq_self_apply_of_notMem hL hRZ).le

namespace IsSingleExitExhaustion

variable {W : ℕ → Set V} {g : ℕ → V} {R₀ : V}

/-- The window `W k` of a single-exit exhaustion is left only through `g k` along productions of
nonzero share, in the form read by the window lemmas. -/
theorem eq_exitPoint (hW : G.IsSingleExitExhaustion m W g R₀) (k : ℕ) :
    ∀ R, R ∉ (W k)ᶜ → ∀ p, m R p ≠ 0 → ∀ S ∈ (G.mult R p).support, S ∈ (W k)ᶜ → S = g k :=
  fun R hR p hp S hS hSZ ↦
    (hW.single_exit k R (not_not.mp hR) p hp S (Finsupp.mem_support_iff.1 hS)).resolve_left hSZ

/-- **The values of the solved charges at the start fill up to the rule-truncation limit**: under
the positive rule floor, on a skeleton exhausted by finite windows each left through one rule,
with the start `R₀` reaching every rule through productions of nonzero share, for a solved charge
`x` and every `a` with `x(R₀) ≤ a < z(R₀)` there is a solved charge with value `a` at `R₀`; `z` is
the infimum over `N` of the rule truncations holding the rules of index above `N` at `⊤`, for every
indexing `e` of the rules by `ℕ`. By shooting on the value held at the exit point in each window and
gluing the window solutions. -/
theorem exists_isSolvedCharge_apply_eq (hW : G.IsSingleExitExhaustion m W g R₀)
    (hRF : G.HasPositiveRuleFloor γ m) {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    {e : V → ℕ} {a : ℝ≥0∞} (hxa : x R₀ ≤ a)
    (haz : a < (⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} fun _ ↦ ⊤)) R₀) :
    ∃ y, G.IsSolvedCharge γ m y ∧ y R₀ = a := by
  classical
  set s : ℕ → ℝ≥0∞ → V → ℝ≥0∞ := fun k b ↦
    OrderHom.lfp (G.layerPhiAtShares γ m (W k)ᶜ (Function.update (fun _ ↦ ⊤) (g k) b))
  have hZ : ∀ k, ((W k)ᶜ)ᶜ.Finite := fun k ↦ by simpa using hW.finite k
  have hR₀ : ∀ k, R₀ ∈ W k := fun k ↦ hW.mono (Nat.zero_le k) hW.start_mem
  have hfix : ∀ k b, G.layerPhiAtShares γ m (W k)ᶜ
      (Function.update (fun _ ↦ ⊤) (g k) b) (s k b) = s k b := fun k b ↦ OrderHom.map_lfp _
  have hxW : ∀ k, ∀ R, R ∉ (W k)ᶜ → G.chargedPhiAtShares γ m x R ≤ x R := fun _ R _ ↦
    (congrFun hx.fixed R).le
  have hfin : ∀ k b, b ≠ ⊤ → ∀ R, R ∈ W k → s k b R ≠ ⊤ := fun k b hb R hR ↦
    lfp_layerPhiAtShares_update_top_apply_ne_top (hW.eq_exitPoint k) (hxW k) (fun R _ ↦ hx.ne_top R)
      (hx.pos (g k)).ne' (hx.ne_top (g k)) hb R (not_not.mpr hR)
  have hgv : ∀ k b, s k b (g k) = b := fun k b ↦ by
    rw [layerPhiAtShares_eq_self_apply_of_mem (hfix k b) (hW.exitPoint_notMem k),
      Function.update_self]
  have hfixW : ∀ k b, ∀ R, R ∈ W k → G.chargedPhiAtShares γ m (s k b) R = s k b R :=
    fun k b R hR ↦ layerPhiAtShares_eq_self_apply_of_notMem (hfix k b) (not_not.mpr hR)
  have hmono : ∀ k, Monotone (s k) := fun k b b' hbb' ↦
    OrderHom.lfp.monotone fun v ↦ layerPhiAtShares_mono_heldValue γ m _ (fun S ↦ by
      by_cases hS : S = g k
      · subst hS
        simpa using hbb'
      · simp [Function.update_of_ne hS]) v
  have hstrict : ∀ k b b', b < b' → s k b R₀ < s k b' R₀ := fun k b b' hbb' ↦
    apply_lt_apply_of_reflTransGen (hW.eq_exitPoint k)
      (fun R hR ↦ hfixW k b R (not_not.mp hR))
      (fun R hR ↦ by
        rw [← hfixW k b R (not_not.mp hR)]
        exact (chargedPhiAtShares_pos_of_hasPositiveRuleFloor hRF _ R).ne')
      (fun R hR ↦ hfin k b (hbb'.trans_le le_top).ne R (not_not.mp hR))
      (by rw [hgv]; exact (hbb'.trans_le le_top).ne)
      (fun R hR ↦ (hfixW k b' R (not_not.mp hR)).le) (hmono k hbb'.le)
      (by rw [hgv, hgv]; exact hbb') (not_not.mpr (hR₀ k)) (hW.reach (g k))
  have hsx : ∀ k, s k (x (g k)) R₀ = x R₀ := fun k ↦
    lfp_layerPhiAtShares_update_top_eq hRF (hZ k) (hW.eq_exitPoint k) (fun R _ ↦ congrFun hx.fixed
        R)
      (fun R _ ↦ hx.ne_top R) R₀ (not_not.mpr (hR₀ k))
  have hup : ∀ k, ∃ n : ℕ, a < s k n R₀ := fun k ↦ by
    obtain ⟨N, hN⟩ := ((hW.finite k).image e).bddAbove
    have hsub : {R | N < e R} ⊆ (W k)ᶜ := fun R hR hRW ↦
      absurd (hN (Set.mem_image_of_mem e hRW)) (not_le.mpr hR)
    have h1 : a < OrderHom.lfp (G.layerPhiAtShares γ m (W k)ᶜ fun _ ↦ ⊤) R₀ :=
      haz.trans_le ((iInf_le (fun N ↦ OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R}
        fun _ ↦ ⊤)) N R₀).trans (lfp_layerPhiAtShares_top_mono_set γ m hsub R₀))
    rw [← iSup_lfp_layerPhiAtShares_natCast hRF, iSup_apply] at h1
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp h1
    refine ⟨n, hn.trans_le (OrderHom.lfp.monotone (fun v ↦ layerPhiAtShares_mono_heldValue γ m _
      (fun S ↦ ?_) v) R₀)⟩
    by_cases hS : S = g k
    · subst hS
      simp
    · simp [Function.update_of_ne hS]
  have hb : ∀ k, ∃ b, b ≠ ⊤ ∧ s k b R₀ = a := fun k ↦ by
    obtain ⟨n, hn⟩ := hup k
    have hxn : x (g k) ≤ n := by
      by_contra hcon
      exact absurd ((hmono k (not_le.mp hcon).le R₀).trans_eq (hsx k)) (not_le.mpr
        (hxa.trans_lt hn))
    have hcont := continuousOn_lfp_layerPhiAtShares_update_top_apply hRF (hZ k) (hW.eq_exitPoint k)
      (hxW k) (fun R _ ↦ hx.ne_top R) (hx.pos (g k)).ne' (hx.ne_top (g k)) R₀
    obtain ⟨b, hbI, hba⟩ := intermediate_value_Icc hxn (hcont.mono fun b hb ↦
      ⟨(hx.pos (g k)).trans_le hb.1, hb.2.trans_lt (ENNReal.natCast_lt_top n)⟩)
      ⟨(hsx k).le.trans hxa, hn.le⟩
    exact ⟨b, ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hbI.2, hba⟩
  choose b hbt hba using hb
  set yk : ℕ → V → ℝ≥0∞ := fun k ↦ s k (b k) with hyk
  have hcons : ∀ k, ∀ R, R ∈ W k → yk (k + 1) R = yk k R := fun k R hR ↦ by
    have hsub : W k ⊆ W (k + 1) := hW.mono (Nat.le_succ k)
    have hres : ∀ R, R ∈ W k → s k (yk (k + 1) (g k)) R = yk (k + 1) R := fun R hR ↦
      lfp_layerPhiAtShares_update_top_eq hRF (hZ k) (hW.eq_exitPoint k)
        (fun R hR ↦ hfixW (k + 1) (b (k + 1)) R (hsub (not_not.mp hR)))
        (fun R hR ↦ hfin (k + 1) _ (hbt (k + 1)) R (hsub (not_not.mp hR))) R (not_not.mpr hR)
    have hh : yk (k + 1) (g k) = b k := by
      have h1 : s k (yk (k + 1) (g k)) R₀ = s k (b k) R₀ := by
        rw [hres R₀ (hR₀ k)]
        exact (hba (k + 1)).trans (hba k).symm
      rcases lt_trichotomy (yk (k + 1) (g k)) (b k) with hlt | heq | hgt
      · exact absurd h1 (hstrict k _ _ hlt).ne
      · exact heq
      · exact absurd h1 (hstrict k _ _ hgt).ne'
    rw [← hres R hR, hh]
  have hagree : ∀ k j, k ≤ j → ∀ R, R ∈ W k → yk j R = yk k R := by
    intro k j hkj R hR
    induction j, hkj using Nat.le_induction with
    | base => rfl
    | succ j hkj ih => rw [hcons j R (hW.mono hkj hR), ih]
  set y : V → ℝ≥0∞ := fun R ↦ yk (Nat.find (hW.exhaust R)) R
  have hy : ∀ k, ∀ R, R ∈ W k → y R = yk k R := fun k R hR ↦ by
    have hk0 := Nat.find_spec (hW.exhaust R)
    have hmin : Nat.find (hW.exhaust R) ≤ k := Nat.find_min' _ hR
    exact (hagree _ k hmin R hk0).symm
  refine ⟨y, ⟨fun R ↦ ?_, fun R ↦ ?_, funext fun R ↦ ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := hW.exhaust R
    rw [hy k R hk]
    change 0 < s k (b k) R
    rw [← hfixW k (b k) R hk]
    exact chargedPhiAtShares_pos_of_hasPositiveRuleFloor hRF _ R
  · obtain ⟨k, hk⟩ := hW.exhaust R
    rw [hy k R hk]
    exact hfin k (b k) (hbt k) R hk
  · obtain ⟨k, hk⟩ := hW.exhaust R
    have hk1 : R ∈ W (k + 1) := hW.mono (Nat.le_succ k) hk
    have hrefs : ∀ p, m R p ≠ 0 → ∀ S ∈ (G.mult R p).support, y S = yk (k + 1) S :=
      fun p hp S hS ↦ hy (k + 1) S
        ((hW.single_exit k R hk p hp S (Finsupp.mem_support_iff.1 hS)).elim
          (fun h ↦ hW.mono (Nat.le_succ k) h) fun h ↦ h ▸ hW.exitPoint_mem_succ k)
    rw [hy (k + 1) R hk1]
    change _ = s (k + 1) (b (k + 1)) R
    rw [← hfixW (k + 1) (b (k + 1)) R hk1]
    exact le_antisymm (chargedPhiAtShares_apply_le_of_le_on_refs γ m fun p hp S hS ↦
      (hrefs p hp S hS).le) (chargedPhiAtShares_apply_le_of_le_on_refs γ m fun p hp S hS ↦
      (hrefs p hp S hS).ge)
  · rw [hy 0 R₀ hW.start_mem]
    exact hba 0

/-- **A unique solved charge is the rule-truncation limit**: under the positive rule floor, on a
skeleton exhausted by finite windows each left through one rule, with the start reaching every
rule through productions of nonzero share, a solved charge that is the only solved charge equals
the rule-truncation limit at every rule, for every indexing with finitely many rules at each
level. -/
theorem iInf_lfp_layerPhiAtShares_top_eq_of_unique (hW : G.IsSingleExitExhaustion m W g R₀)
    (hRF : G.HasPositiveRuleFloor γ m) {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (huniq : ∀ y, G.IsSolvedCharge γ m y → y = x) {e : V → ℕ}
    (he : ∀ N, {R | e R ≤ N}.Finite) :
    ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} fun _ ↦ ⊤) = x := by
  set z := ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} fun _ ↦ ⊤)
  have hxz : x ≤ z := hx.le_iInf_lfp_layerPhiAtShares_top hRF he
  have hz : G.chargedPhiAtShares γ m z = z := chargedPhiAtShares_iInf_lfp_layerPhiAtShares_top γ m e
  funext T
  by_contra hne
  have hlt : x T < z T := lt_of_le_of_ne (hxz T) (Ne.symm hne)
  have hR₀ : x R₀ < z R₀ := apply_lt_apply_of_reflTransGen (Z := ∅) (g := T)
    (fun _ _ _ _ _ _ hS ↦ absurd hS (Set.notMem_empty _)) (fun R _ ↦ congrFun hx.fixed R)
    (fun R _ ↦ (hx.pos R).ne') (fun R _ ↦ hx.ne_top R) (hx.ne_top T)
    (fun R _ ↦ (congrFun hz R).le) hxz hlt (Set.notMem_empty R₀) (hW.reach T)
  obtain ⟨a, hxa, haz⟩ := exists_between hR₀
  obtain ⟨y, hy, hya⟩ := hW.exists_isSolvedCharge_apply_eq hRF hx hxa.le haz
  rw [huniq y hy] at hya
  exact hxa.ne hya

end IsSingleExitExhaustion

/-- **A non-computable value is never the only solved charge on the class**: on a computable
presentation of a family of countable skeletons with computable charges and shares, at a member
under the positive rule floor exhausted by finite windows each left through one rule, with the
start reaching every rule through productions of nonzero share, a solved charge whose value at
some rule is not computable is not the only solved charge. -/
theorem ComputablePresentation.exists_isSolvedCharge_ne_of_isSingleExitExhaustion {α : Type*}
    {V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
    {γ : ∀ a, ∀ R, (G a).Production R → ℝ≥0} {m : ∀ a, ∀ R, (G a).Production R → ℝ≥0∞}
    (P : ComputablePresentation G) (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    (hm : P.IsComputableRow m) (a : α) (hRF : (G a).HasPositiveRuleFloor (γ a) (m a))
    {W : ℕ → Set V} {g : ℕ → V} {R₀ : V} (hW : (G a).IsSingleExitExhaustion (m a) W g R₀)
    {x : V → ℝ≥0∞} (hx : (G a).IsSolvedCharge (γ a) (m a) x) (R : V)
    (hnc : ¬ ENNReal.IsComputable fun _ : Unit ↦ x R) :
    ∃ y, (G a).IsSolvedCharge (γ a) (m a) y ∧ y ≠ x := by
  by_contra h
  push Not at h
  have he : ∀ N, {S : V | Encodable.encode S ≤ N}.Finite := fun N ↦
    (Set.finite_Iic N).preimage Encodable.encode_injective.injOn
  have hz := hW.iInf_lfp_layerPhiAtShares_top_eq_of_unique hRF hx h he
  obtain ⟨y, hy, hyR⟩ := P.exists_isSolvedCharge_ne_of_iInf_lfp_layerPhiAtShares_top_ne_top hγ hm
    a hRF he (fun S ↦ by rw [hz]; exact hx.ne_top S) hx R hnc
  exact hyR (by rw [h y hy])

/-- **The skip-free enumerations are in the class**: if the rules are indexed by `ℕ` through
`idx`, every production of nonzero share of a rule of index `k` references only rules of index at
most `k + 1`, and the rule of index `0` reaches every rule through productions of nonzero share,
then the windows of the rules of index at most `k`, left through the rule of index `k + 1`,
exhaust the skeleton. The number of productions of a rule (finite or infinite) and the number of
references of a production are free. -/
theorem isSingleExitExhaustion_of_skipFree (idx : V ≃ ℕ)
    (hskip : ∀ R p, m R p ≠ 0 → ∀ S, G.mult R p S ≠ 0 → idx S ≤ idx R + 1)
    (hreach : ∀ R, Relation.ReflTransGen (fun R S ↦ ∃ p, m R p ≠ 0 ∧ G.mult R p S ≠ 0)
      (idx.symm 0) R) :
    G.IsSingleExitExhaustion m (fun k ↦ {R | idx R ≤ k}) (fun k ↦ idx.symm (k + 1))
      (idx.symm 0) where
  finite k := (Set.finite_Iic k).preimage idx.injective.injOn
  mono _ _ hkk' _ hR := le_trans hR hkk'
  exhaust R := ⟨idx R, show idx R ≤ idx R from le_rfl⟩
  exitPoint_notMem k := by simp
  exitPoint_mem_succ k := by simp
  single_exit k R hR p hp S hS := by
    have h := hskip R p hp S hS
    have hR' : idx R ≤ k := hR
    by_cases hSk : idx S ≤ k
    · exact Or.inl hSk
    · exact Or.inr (idx.eq_symm_apply.mpr (by omega))
  start_mem := by simp
  reach := hreach

end CountableSkeleton

end PricedGrammars
