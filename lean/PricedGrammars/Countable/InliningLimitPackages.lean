/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ExactDepthLimit
public import PricedGrammars.Countable.FragmentSkeleton
public import PricedGrammars.Countable.InfiniteDerivationImage
import PricedGrammars.Countable.FragmentStepOrder

/-!
# The limit of inlining: the piece at a marked node, the exact depth limit's charge, the cap at a
strictly positive law, and the row total of one inlining step

Four facts about the limit of inlining on a countable skeleton, each one theorem. At every node of
the tree of pieces of a derivation cut at a set `V₀` of core rules, the node reads the piece below
a node `u` of the derivation (the killed region's tree below `u`) and carries the infinite-piece
mark exactly when that piece is infinite. The exact depth limit charged by a positive charge at the
copies and a positive charge at the fresh start has a positive charge on every production. At a
strictly positive law, every cap at least the height of some finite derivation from `s` has
positive mass of the derivations of height at most the cap. And one inlining step leaves the row
total of its rule unchanged exactly when the hole's row has total one, where the inlined fragment
has positive mass and the row total is finite.

## Main results

* `PricedGrammars.CountableSkeleton.pieceImage_piece_of_eq_some` — the piece read at a node of the
  tree of pieces, and the infinite-piece mark exactly at the infinite pieces; any set `V₀`.
* `PricedGrammars.CountableSkeleton.LabeledCopy.isPositiveCharge_exactDepthLimitCharge` — a
  positive charge and a positive fresh-start charge give the exact depth limit a positive charge.
* `PricedGrammars.CountableSkeleton.heightMass_ne_zero_of_isPositiveLaw` — at a strictly positive
  law, `Q_s(height ≤ K) ≠ 0` once `K` is at least the height of a finite derivation from `s`.
* `PricedGrammars.CountableSkeleton.FragmentSystem.tsum_inlineAt_eq_iff` — the row total after
  one inlining step equals the one before iff the hole's row total is one, at a fragment of
  nonzero mass and a finite row total.

## Modeling decisions

* Values lie in `[0, ∞]`; the row facts hold for any row function `Q`, not only a law.
* The exact depth limit's charge is `LabeledCopy.exactDepthLimitCharge`: the charge `γ` at every
  copy, `γ₀` at the fresh start.

## Scope

* The row-total equivalence needs the inlined fragment's mass nonzero and the row total finite; at a
  zero mass or an infinite total it is not claimed.
* The cap statement is at a strictly positive law; at other laws nothing is claimed.

## Tags

inlining, core rule set, piece, exact depth limit, fragment system, countable skeleton
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace BlockSpace

section Piece

variable {V : Type*} {G : CountableSkeleton V}

/-- **The piece at a node of the tree of pieces, and the infinite-piece mark**: every node of the
tree of pieces `pieceImage` from `s` reads the piece below a node `u` of the derivation of the
node's rule (the killed region's tree below `u`), and carries the infinite-piece mark `none` iff
that piece is infinite. -/
theorem pieceImage_piece_of_eq_some [Countable V] {V₀ : Set V} {s : V₀} {ω : Sample G.Production}
    {a : Address V₀} {y : Σ R : V₀, Option (G.Block V₀ R)}
    (h : G.pieceImage V₀ s ω a = some y) :
    ∃ u, IsNode G.mult s.1 ω u ∧ typeAt s.1 u = y.1.1 ∧
      pieceSample V₀ G.mult Subtype.val (coreLabel s) s ω a (typeAt s a) =
        tree (killedChildren V₀ G.mult) (typeAt s.1 u) (shift u ω) ∧
      (y.2 = none ↔ shift u ω ∉ Extinct (G.killedRegion V₀).mult (typeAt s.1 u)) := by
  have hn : IsNode (fun R : V₀ => G.pieceBlockMult V₀ R.1) s
      (mapSample (fun R : V₀ => G.pieceBlock V₀ R.1)
        (pieceSample V₀ G.mult Subtype.val (coreLabel s) s ω)) a := by
    rw [← isSome_tree]
    unfold pieceImage at h
    rw [h]
    rfl
  rw [pieceImage, tree_of_isNode hn, Option.some.injEq] at h
  subst h
  obtain ⟨u, hu, ht, hp, -⟩ := exists_piece_of_isNode_pieceSample s a s ω
    (isNode_of_isNode_mapSample (fun R t => pieceBlockMult_pieceBlock_le s R t) hn)
  refine ⟨u, hu, ht, hp, ?_⟩
  change G.pieceBlock V₀ (typeAt s a).1
    (pieceSample V₀ G.mult Subtype.val (coreLabel s) s ω a (typeAt s a)) = none ↔ _
  rw [hp, ← ht, mem_extinct_iff_pieceBlock_ne_none, not_not]
  exact Iff.rfl

/-- **A cap at least a finite derivation's height has positive mass at a strictly positive
law**: if every production has positive probability and a finite derivation `τ` from `s` has
height at most `K`, then `Q_s(height ≤ K) ≠ 0`. -/
theorem heightMass_ne_zero_of_isPositiveLaw {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {s : V}
    (τ : G.Derivation s) {K : ℕ} (hK : τ.height ≤ K) : G.heightMass Q.rows K s ≠ 0 := by
  classical
  intro h0
  have hle : (if τ.height ≤ K then G.derivMass Q.rows τ else 0) ≤ G.heightMass Q.rows K s :=
    ENNReal.le_tsum (f := fun τ : G.Derivation s =>
      if τ.height ≤ K then G.derivMass Q.rows τ else 0) τ
  rw [if_pos hK, h0, nonpos_iff_eq_zero] at hle
  exact derivMass_ne_zero (fun R p => (hQ R p).ne') τ hle

end Piece

namespace LabeledCopy

variable {V : Type*} {G : CountableSkeleton V}

/-- **The exact depth limit has a positive charge**: the charge `γ` at the copies and `γ₀` at the
fresh start is positive on every production of the exact depth limit when `γ` is positive and
`γ₀ > 0`. Here the mass that the law `Q` gives to the derivations from `s` of height at most `K` is
not zero. -/
theorem isPositiveCharge_exactDepthLimitCharge {Q : G.ProperLaw} {s : V} {K : ℕ}
    {hK : G.heightMass Q.rows K s ≠ 0} {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) {γ₀ : ℝ≥0} (hγ₀ : 0 < γ₀) :
    (exactDepthLimit Q s K hK).IsPositiveCharge (exactDepthLimitCharge Q s K γ γ₀ hK) := by
  rintro ⟨x, hx⟩ e
  cases x with
  | none => exact hγ₀
  | some x => exact hγ _ _

end LabeledCopy

namespace FragmentSystem

variable {V : Type*} {G : CountableSkeleton V}

/-- **One inlining step keeps the row total exactly when the hole's row has total one**: at a
fragment `F` of nonzero mass in a fragment set of finite total, the total of the row after inlining
the hole `i` of `F` (the other fragments and the grafts of `F` along the hole's row) equals the
total before iff the hole's row has total one. -/
theorem tsum_inlineAt_eq_iff {Q : ∀ R, G.Production R → ℝ≥0∞} {W : Set V}
    (K : G.FragmentSystem W) {R : W} (F : K.FragmentSet R) (i : F.1.Hole) (hm : F.1.mass Q ≠ 0)
    (hT : ∑' F' : K.FragmentSet R, F'.1.mass Q ≠ ⊤) :
    (∑' F' : {F' : K.FragmentSet R // F' ≠ F}, F'.1.1.mass Q +
        ∑' H : K.FragmentSet ⟨F.1.holeRule i, F.holeRule_mem i⟩, (F.1.graftAt i H.1).mass Q =
      ∑' F' : K.FragmentSet R, F'.1.mass Q) ↔
    ∑' H : K.FragmentSet ⟨F.1.holeRule i, F.holeRule_mem i⟩, H.1.mass Q = 1 := by
  have hid := tsum_mass_inlineAt_indexed Q K F i
  have hmt : F.1.mass Q ≠ ⊤ :=
    ne_top_of_le_ne_top hT (ENNReal.le_tsum (f := fun F' : K.FragmentSet R => F'.1.mass Q) F)
  constructor
  · intro h
    rw [h] at hid
    have h1 : F.1.mass Q * 1 = F.1.mass Q * ∑' H : K.FragmentSet ⟨F.1.holeRule i, F.holeRule_mem i⟩,
        H.1.mass Q := by
      rw [mul_one]
      exact (ENNReal.add_right_inj hT).1 hid
    exact ((ENNReal.mul_right_inj hm hmt).1 h1).symm
  · intro h
    rw [h, mul_one] at hid
    exact (ENNReal.add_left_inj hmt).1 hid

end FragmentSystem

end CountableSkeleton

end PricedGrammars
