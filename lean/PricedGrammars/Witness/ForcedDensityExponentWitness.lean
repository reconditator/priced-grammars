/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.StageDrawRepeats
public import PricedGrammars.Witness.ForcedDensityWitness
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Sweep.Laps.LapsEntryCutLaw
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# A witness: an unbounded density ratio with the exponent kept

On `S → ⟨S⟩⟨A⟩ | b`, `A → c⟨A⟩ | a`, at minimum one and width one on `A`, the forced law of Laps has
an unbounded density ratio against its base, a proper, strictly positive, subcritical law
(`ForcedDensityWitness`). Its powered sums are nevertheless the base's at every positive order:
putting one more stay in front of every `A`-piece of a derivation from `S` is a bijection onto the
derivations the forced law charges, and it carries the base mass of a derivation to the forced mass
of its image. So the two laws have one critical order.

## Main definitions

* `ForcedDensityWitness.spineOf` — the derivation from `S` with a given list of `A`-pieces.
* `ForcedDensityWitness.stayOn` — an `A`-piece with one more stay in front.

## Main results

* `ForcedDensityWitness.entryMass_map_stayOn` — the forced mass of the derivation whose pieces have
  one more stay is the base mass of the derivation, for a proper `P` with `P(c⟨A⟩ | A) > 0`.
* `ForcedDensityWitness.lawCriticalOrder_forcedLaw_eq` — for a proper, strictly positive,
  subcritical `P`: the powered sums of the forced law and of the base law agree at every order
  `β > 0`, and the two laws have the same critical order.

## Modeling decisions

* The derivations from `S` are lists of derivations from `A` (`spineOf_injective`,
  `spineOf_surjective`); every sum over derivations is read on lists.
* At an order `β ≤ 0` both powered sums are infinite: there are infinitely many derivations and a
  mass at most one has a power at least one (a zero mass has the power `⊤`, or `1` at order `0`).

## Scope

This is a single witness grammar at a single setting. It shows that a bounded density ratio is not
needed for the exponent to be kept; it says nothing about other grammars, settings or widths.

## Tags

forced law, decorated skeleton, powered sum, critical order, witness
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace ForcedDensityWitness

open Skeleton Condensation Laps

variable {P : skeleton.ProdFun}

/-! ### Derivations from `S` as lists of pieces -/

/-- A type with one element of index below one: every element is the first. -/
theorem fin_eq_zero {n : ℕ} (hn : n = 1) (i : Fin n) : i = ⟨0, by omega⟩ :=
  Fin.ext (by have := i.isLt; omega)

/-- The derivation `S → ⟨S⟩⟨A⟩` of the witness grammar with the piece `t` at `A` and the derivation
`u` at `S`. -/
def consS (t : skeleton.Derivation 1) (u : skeleton.Derivation 0) : skeleton.Derivation 0 :=
  .node (0 : Fin 2) fun S _ =>
    if h : S = 0 then h ▸ u else (Fin.eq_one_of_ne_zero S h) ▸ t

/-- The derivation from `S` of the witness grammar whose `A`-pieces are the members of a list. -/
def spineOf : List (skeleton.Derivation 1) → skeleton.Derivation 0
  | [] => .node (1 : Fin 2) fun _ i => absurd i.2 (by simp)
  | t :: l => consS t (spineOf l)

/-- The piece `A → c⟨A⟩` followed by `t`: one more stay in front, in the witness grammar. -/
def stayOn (t : skeleton.Derivation 1) : skeleton.Derivation 1 :=
  .node (0 : Fin 2) fun S i => if h : S = 1 then h ▸ t else absurd i.2 (by simp [h])

/-- The likelihood of a derivation with one more piece in the witness grammar. -/
theorem prob_consS (t : skeleton.Derivation 1) (u : skeleton.Derivation 0) :
    (consS t u).prob P = P 0 0 * (u.prob P * t.prob P) := by
  rw [consS, Derivation.prob_node, Fintype.prod_sigma, Fin.prod_univ_two]
  simp

/-- The entry mass of a derivation with one more piece. Here `P` is a proper law on the witness
grammar. -/
theorem entryMass_consS (hPp : skeleton.IsProperLaw P) (t : skeleton.Derivation 1)
    (u : skeleton.Derivation 0) :
    entryMass P (consS t u) = P 0 0 * (entryMass P u * entryMass P t) := by
  rw [consS, entryMass_zero_node hPp, Fintype.prod_sigma, Fin.prod_univ_two]
  simp

/-- The entry mass of a piece with one more stay is the likelihood of the piece. Here `P` is a
proper law on the witness grammar with `P 1 0 > 0`, the probability of its stay at `A`. -/
theorem entryMass_stayOn (hPp : skeleton.IsProperLaw P) (hP0 : 0 < P 1 0)
    (t : skeleton.Derivation 1) : entryMass P (stayOn t) = t.prob P := by
  rw [stayOn, entryMass_one_node hPp hP0, if_pos rfl, one_mul, Fintype.prod_sigma,
    Fin.prod_univ_two]
  simp

/-- A piece of nonzero entry mass has a stay in front. Here `P` is a proper law on the witness
grammar with `P 1 0 > 0`, the probability of its stay at `A`. -/
theorem exists_eq_stayOn (hPp : skeleton.IsProperLaw P) (hP0 : 0 < P 1 0)
    (t : skeleton.Derivation 1) (h : entryMass P t ≠ 0) : ∃ u, t = stayOn u := by
  cases t with
  | node p ch =>
    rw [entryMass_one_node hPp hP0] at h
    obtain rfl : p = 0 := by
      by_contra hp
      exact h (by rw [if_neg hp, zero_mul])
    refine ⟨ch 1 ⟨0, by simp⟩, ?_⟩
    unfold stayOn
    congr 1
    funext S i
    by_cases hS : S = 1
    · subst hS
      rw [dif_pos rfl]
      exact congrArg (ch 1) (fin_eq_zero (by simp) i)
    · exact absurd i.2 (by simp [hS])

/-- **The forced mass after one more stay in every piece is the base mass.** Here `P` is proper and
the probability `P 1 0` of the first production of rule `1` is strictly positive. -/
theorem entryMass_map_stayOn (hPp : skeleton.IsProperLaw P) (hP0 : 0 < P 1 0) :
    ∀ l : List (skeleton.Derivation 1),
      entryMass P (spineOf (l.map stayOn)) = (spineOf l).prob P
  | [] => by
    rw [List.map_nil, spineOf, entryMass_zero_node hPp, Derivation.prob_node]
    refine congrArg _ (Finset.prod_congr rfl fun o _ => absurd o.2.2 (by simp))
  | t :: l => by
    rw [List.map_cons, spineOf, spineOf, entryMass_consS hPp, prob_consS,
      entryMass_map_stayOn hPp hP0 l, entryMass_stayOn hPp hP0]

/-- A list of pieces whose derivation has nonzero entry mass has a stay in front of every piece.
Here `P` is a proper law on the witness grammar with `P 1 0 > 0`, the probability of its stay at
`A`. -/
theorem exists_map_stayOn_eq (hPp : skeleton.IsProperLaw P) (hP0 : 0 < P 1 0) :
    ∀ l : List (skeleton.Derivation 1), entryMass P (spineOf l) ≠ 0 →
        ∃ l' : List (skeleton.Derivation 1), l'.map stayOn = l
  | [], _ => ⟨[], rfl⟩
  | t :: l, h => by
    rw [spineOf, entryMass_consS hPp] at h
    obtain ⟨l', hl'⟩ := exists_map_stayOn_eq hPp hP0 l
      (left_ne_zero_of_mul (right_ne_zero_of_mul h))
    obtain ⟨u, hu⟩ := exists_eq_stayOn hPp hP0 t (right_ne_zero_of_mul (right_ne_zero_of_mul h))
    exact ⟨u :: l', by rw [List.map_cons, hl', hu]⟩

/-- One more stay in front is injective on the witness grammar. -/
theorem stayOn_injective : Function.Injective stayOn := by
  intro t u h
  unfold stayOn at h
  have h1 := eq_of_heq (Derivation.node.inj h).2
  simpa using congrFun (congrFun h1 1) ⟨0, by simp⟩

/-- A derivation from `S` of the witness grammar determines its first piece and the rest. -/
theorem consS_inj {t t' : skeleton.Derivation 1} {u u' : skeleton.Derivation 0}
    (h : consS t u = consS t' u') : t = t' ∧ u = u' := by
  unfold consS at h
  have h1 := eq_of_heq (Derivation.node.inj h).2
  exact ⟨by simpa using congrFun (congrFun h1 1) ⟨0, by simp⟩,
    by simpa using congrFun (congrFun h1 0) ⟨0, by simp⟩⟩

/-- The list of pieces is determined by the derivation in the witness grammar. -/
theorem spineOf_injective : Function.Injective spineOf := by
  intro l
  induction l with
  | nil =>
    rintro (_ | ⟨t, l'⟩) h
    · rfl
    · exact absurd (Derivation.node.inj h).1 (by decide)
  | cons t l ih =>
    rintro (_ | ⟨t', l'⟩) h
    · exact absurd (Derivation.node.inj h).1 (by decide)
    · obtain ⟨h1, h2⟩ := consS_inj h
      rw [h1, ih h2]

/-- Every derivation from `S` of the witness grammar is the derivation of its list of pieces. -/
theorem spineOf_surjective : Function.Surjective spineOf := by
  suffices h : ∀ {R : Fin 2} (τ : skeleton.Derivation R) (hR : R = 0),
      ∃ l, spineOf l = hR ▸ τ from fun τ => h τ rfl
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro hR
    subst hR
    obtain rfl | rfl : p = (0 : Fin 2) ∨ p = (1 : Fin 2) := by
      have : p.val < 2 := p.isLt
      rcases (by omega : p.val = 0 ∨ p.val = 1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    · obtain ⟨l, hl⟩ := ih 0 ⟨0, by simp⟩ rfl
      refine ⟨ch 1 ⟨0, by simp⟩ :: l, ?_⟩
      rw [spineOf, hl]
      unfold consS
      congr 1
      funext S i
      by_cases hS : S = 0
      · subst hS
        rw [dif_pos rfl]
        exact congrArg (ch 0) (fin_eq_zero (by simp) i).symm
      · obtain rfl := Fin.eq_one_of_ne_zero S hS
        rw [dif_neg hS]
        exact congrArg (ch 1) (fin_eq_zero (by simp) i).symm
    · refine ⟨[], ?_⟩
      rw [spineOf]
      congr 1
      funext S i
      exact absurd i.2 (by simp)

/-! ### The powered sums and the critical order -/

/-- **The forced law has the base's powered sums and critical order.** For a proper, strictly
positive, subcritical `P` on the witness grammar, at the witness setting: `Σ_τ μ{τ}^β = Σ_τ P{τ}^β`
at every order `β > 0`, and the two laws have the same critical order, although the density ratio of
the forced law `μ` against `P` is unbounded (`forcedLaw_densityRatio`). -/
theorem lawCriticalOrder_forcedLaw_eq (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P)
    (hPpos : skeleton.IsPositiveLaw P) (hPsub : skeleton.IsSubcriticalLaw P) :
    (∀ β : ℝ, 0 < β → ∑' τ, setting.forcedLaw P hPp 0 {τ} ^ β =
      ∑' τ, skeleton.derivationMeasure P hPp 0 {τ} ^ β) ∧
    StageClock.lawCriticalOrder (setting.forcedLaw P hPp 0) =
      StageClock.lawCriticalOrder (skeleton.derivationMeasure P hPp 0) := by
  have hq : 0 < P 1 0 := hPpos 1 0
  have hforced : ∀ τ : skeleton.Derivation 0,
      setting.forcedLaw P hPp 0 {τ} = ENNReal.ofReal (entryMass P τ) := fun τ =>
    (DecoratedSkeleton.ofReal_sum_entryFactor_mul_decorationMass hPp hPsub
      (not_isAcyclicComponent 0) τ).symm
  have hbase : ∀ τ : skeleton.Derivation 0,
      skeleton.derivationMeasure P hPp 0 {τ} = ENNReal.ofReal (τ.prob P) := fun τ =>
    RootConditioning.derivationMeasure_singleton _ hPp hPsub τ
  have hmem : ∀ τ : skeleton.Derivation 0, ∃ l, spineOf l = τ := spineOf_surjective
  have hsum : ∀ β : ℝ, 0 < β → ∑' τ, setting.forcedLaw P hPp 0 {τ} ^ β =
      ∑' τ, skeleton.derivationMeasure P hPp 0 {τ} ^ β := by
    intro β hβ
    let e := Equiv.ofBijective spineOf ⟨spineOf_injective, spineOf_surjective⟩
    rw [← e.tsum_eq, ← e.tsum_eq fun τ => skeleton.derivationMeasure P hPp 0 {τ} ^ β]
    rw [← (stayOn_injective.list_map).tsum_eq (f := fun l =>
      setting.forcedLaw P hPp 0 {e l} ^ β) ?_]
    · refine tsum_congr fun l => ?_
      change setting.forcedLaw P hPp 0 {spineOf (l.map stayOn)} ^ β =
        skeleton.derivationMeasure P hPp 0 {spineOf l} ^ β
      rw [hforced, hbase, entryMass_map_stayOn hPp hq]
    · intro l hl
      refine exists_map_stayOn_eq hPp hq l fun h0 => hl ?_
      change setting.forcedLaw P hPp 0 {spineOf l} ^ β = 0
      rw [hforced, h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hβ]
  have hinf : Infinite (skeleton.Derivation 0) :=
    Infinite.of_injective spine fun j k h => by
      rw [← entryCount_spine j, h, entryCount_spine]
  have htop : ∀ (μ : Measure (skeleton.Derivation 0)) [IsProbabilityMeasure μ] (β : ℝ), β ≤ 0 →
      ∑' τ, μ {τ} ^ β = ⊤ := by
    intro μ _ β hβ
    refine top_unique ?_
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := skeleton.Derivation 0) one_ne_zero]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    exact ENNReal.one_le_rpow_of_le_one prob_le_one hβ
  have hprob : IsProbabilityMeasure (setting.forcedLaw P hPp 0) :=
    DecoratedSkeleton.isProbabilityMeasure_forcedLaw hPp 0
      (DecoratedSkeleton.isSubcriticalLaw_rows hPp hPsub)
  have hprob' : IsProbabilityMeasure (skeleton.derivationMeasure P hPp 0) :=
    isProbabilityMeasure_derivationMeasure hPp hPsub 0
  refine ⟨hsum, ?_⟩
  rw [StageClock.lawCriticalOrder_eq, StageClock.lawCriticalOrder_eq]
  congr 2
  ext β
  rcases le_or_gt β 0 with hβ | hβ
  · simp only [Set.mem_ofPred_eq, htop _ β hβ]
  · simp only [Set.mem_ofPred_eq, hsum β hβ]

end ForcedDensityWitness

end PricedGrammars
