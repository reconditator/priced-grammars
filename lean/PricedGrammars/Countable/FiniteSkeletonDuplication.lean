/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Duplication
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.StructureChange.CarriedTriple
import PricedGrammars.ChargedOperator.ChargedLfp -- shake: keep (example)
import PricedGrammars.Countable.DuplicationCarried
import PricedGrammars.Countable.FiniteSkeletonReach -- shake: keep (example)
import PricedGrammars.StructureChange.BisimulationMergeTransport -- shake: keep (example)

/-!
# A finite duplication as a countable duplication

Duplicate a rule `A` of a finite skeleton into a finite nonempty set `F` of copies, with any
copy-aware assignment of the occurrences of `A`. The duplicate's countable skeleton IS the countable
duplication of the countable skeleton of `G` at the copy counts of the assignment. At a rule `A`
other than the start, the charge pulled back along the forgetting arrow and the tied share lift of
the finite library read, through the embedding's maps on the data, as the charge and the shares of
`G` composed with forgetting the copies — the data the countable duplication is priced at. So the
countable least fixed point of the finite duplicate is that of `G` composed with forgetting the
copies.

## Main results

* `Skeleton.duplicate_toCountableSkeleton` — the countable skeleton of the finite duplicate is
  the countable duplicate at the copy counts.
* `Skeleton.toCountableCharge_pullProdFun_duplicationMerge`,
  `Skeleton.toCountableShares_tiedShareLift_duplicationMerge` — the pulled charge and the tied share
  lift of the finite duplication are the countable charge and shares of `G` composed with
  forgetting, at `A` other than the start.
* `Skeleton.chargedLfp_duplicate_toCountableSkeleton` — the countable least fixed point of the
  finite duplicate at those data is that of `G` composed with forgetting; every charge, all shares,
  at `A` other than the start.

## Modeling decisions

* **The two duplicates share their productions**: a production of a rule `R'` of either is a
  production of `G` at the rule `R'` forgets to, so the skeletons are equal (not only isomorphic)
  and a charge of one is a charge of the other.
* **The finite data are the merge's**: the charge is `pullProdFun` and the shares `tiedShareLift`
  along `Skeleton.duplicationMerge`, read through `Skeleton.toCountableCharge` and
  `Skeleton.toCountableShares`.

## Scope

* The finite `Skeleton.duplicate_pricing_carried` speaks of EVERY real fixed point, with no
  productivity hypothesis; the countable `CountableSkeleton.duplicate_pricing_carried` of
  the least fixed point in `[0, ∞]`. Both proofs stand. Only the least fixed point is read from the
  countable side, in an `example`, and only at a productive skeleton, a positive
  charge and unnormalised shares.
* The finite `Skeleton.not_mem_reachSet_of_unreferenced` is read from the countable one, in an
  `example`.

## Tags

countable skeleton, finite skeleton, duplication, copy counts, forgetting copies, pricing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

open SplitGrammar

variable {V : Type*} [Fintype V] [DecidableEq V] {F : Type*} [Fintype F] [DecidableEq F]

/-- **The finite duplication is the countable duplication**: the countable skeleton of
the duplicate is the duplication of the countable skeleton of `G` at the copy counts of the
assignment. -/
theorem duplicate_toCountableSkeleton (G : Skeleton V) (A : V)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    :
    (duplicate G A F featOut featSelf).toCountableSkeleton =
      (G.toCountableSkeleton).duplicate A F (G.duplicateCopyCounts A featOut featSelf) := by
  change CountableSkeleton.mk _ _ _ _ = CountableSkeleton.mk _ _ _ _
  congr 1
  funext R' p
  exact duplicate_toCountableSkeleton_mult G A featOut featSelf R' p

/-- **The pulled charge of a duplication, read in `ℝ≥0`**, is the countable charge of `G` composed
with forgetting the copies. Here `A` is not the start `s`. -/
theorem toCountableCharge_pullProdFun_duplicationMerge [Nonempty F] (G : Skeleton V)
    {s : V} (A : V) (hs : s ≠ A)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (γ : G.ProdFun) :
    (duplicate G A F featOut featSelf).toCountableCharge
        ((G.duplicationMerge A F featOut featSelf hs).pullProdFun γ) =
      fun R' p => G.toCountableCharge γ (forgetCopies A F R') p :=
  rfl

/-- **The tied share lift of a duplication, read in `[0, ∞]`**, is the countable shares of `G`
composed with forgetting the copies: a copy carries `A`'s production count, so `m_p / n_A` is kept.
Here `A` is not the start `s`. -/
theorem toCountableShares_tiedShareLift_duplicationMerge [Nonempty F] (G : Skeleton V)
    {s : V} (A : V) (hs : s ≠ A)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (m : G.ProdFun) :
    (duplicate G A F featOut featSelf).toCountableShares
        ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m) =
      fun R' p => G.toCountableShares m (forgetCopies A F R') p := by
  funext R' p
  have hn : ((G.n (forgetCopies A F R') : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.n_ne_zero _)
  have hc : Nat.card {q : (duplicate G A F featOut featSelf).Production R' //
      (G.duplicationMerge A F featOut featSelf hs).emap R' q =
        (G.duplicationMerge A F featOut featSelf hs).emap R' p} = 1 :=
    Nat.card_eq_one_iff_exists.mpr ⟨⟨p, rfl⟩, fun q => Subtype.ext q.2⟩
  change ENNReal.ofReal ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m R' p) /
      ((G.n (forgetCopies A F R') : ℕ) : ℝ≥0∞) =
    ENNReal.ofReal (m (forgetCopies A F R') p) / ((G.n (forgetCopies A F R') : ℕ) : ℝ≥0∞)
  rw [GrammarCoarsening.Coarsening.tiedShareLift_apply, hc, Nat.cast_one, mul_one]
  change ENNReal.ofReal (m (forgetCopies A F R') p * ((G.n (forgetCopies A F R') : ℕ) : ℝ) /
      ((G.n (forgetCopies A F R') : ℕ) : ℝ)) / _ = _
  rw [mul_div_assoc, div_self hn, mul_one]

/-- **The least fixed point of a finite duplicate, read on the countable side**, is the least fixed
point of the countable skeleton of `G` composed with forgetting the copies, at the pulled charge and
the tied share lift; every charge, all shares, at a rule `A` other than the start `s`. -/
theorem chargedLfp_duplicate_toCountableSkeleton [Nonempty F] (G : Skeleton V)
    {s : V} (A : V) (hs : s ≠ A)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (γ m : G.ProdFun) :
    ((duplicate G A F featOut featSelf).toCountableSkeleton).chargedLfp
        ((duplicate G A F featOut featSelf).toCountableCharge
          ((G.duplicationMerge A F featOut featSelf hs).pullProdFun γ))
        ((duplicate G A F featOut featSelf).toCountableShares
          ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m)) =
      (G.toCountableSkeleton).chargedLfp (G.toCountableCharge γ)
          (G.toCountableShares m) ∘ forgetCopies A F := by
  rw [toCountableCharge_pullProdFun_duplicationMerge G A hs,
    toCountableShares_tiedShareLift_duplicationMerge G A hs]
  have hb : ((duplicate G A F featOut featSelf).toCountableSkeleton).mult =
      ((G.toCountableSkeleton).duplicate A F (G.duplicateCopyCounts A featOut featSelf)).mult :=
    funext fun R' => funext fun p =>
      duplicate_toCountableSkeleton_mult G A featOut featSelf R' p
  exact (congrArg (fun b => (CountableSkeleton.mk
      (fun R' : SplitRule V A F => G.Production (forgetCopies A F R')) (fun _ => inferInstance)
      ((duplicate G A F featOut featSelf).toCountableSkeleton).nonempty b).chargedLfp
        (fun R' p => G.toCountableCharge γ (forgetCopies A F R') p)
        (fun R' p => G.toCountableShares m (forgetCopies A F R') p)) hb).trans
    (CountableSkeleton.duplicate_pricing_carried
      (isCopyAssignment_duplicateCopyCounts G A featOut featSelf) hs _ _).2.1

/-! ### Two finite statements read through the bridge -/

/-- The finite pruning of an unreferenced rule (`Skeleton.not_mem_reachSet_of_unreferenced`),
from the countable one through the reach bridge. -/
example (G : Skeleton V) {s R : V} (hne : R ≠ s)
    (h : ∀ (T : V) (q : G.Production T), G.mult T q R = 0) : R ∉ G.reachSet s := by
  have := CountableSkeleton.not_mem_reachSet_of_unreferenced (G := G.toCountableSkeleton) hne
    fun T q => h T q
  rwa [reachSet_toCountableSkeleton, Finset.mem_coe] at this

/-- The finite least fixed point of a duplicate is that of `G` tied along forgetting the copies
(`GrammarCoarsening.Coarsening.chargedLfp_eq_tiedState` at the duplication), at
a productive skeleton, a positive charge and unnormalised shares, from the countable
duplication. -/
example [Nonempty F] (G : Skeleton V) (hP : G.Productive) {s : V} (A : V)
    (hs : s ≠ A) (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (G.duplicate A F featOut featSelf).chargedLfp
        ((G.duplicationMerge A F featOut featSelf hs).pullProdFun γ)
        ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m) =
      (G.duplicationMerge A F featOut featSelf hs).tiedState
        (G.chargedLfp γ m) := by
  set μ := G.duplicationMerge A F featOut featSelf hs
  have hDP := (μ.productive_iff (G.duplicationMerge_isBisimulation A F featOut featSelf hs)).2 hP
  have hγ' : (duplicate G A F featOut featSelf).IsPositiveCharge (μ.pullProdFun γ) :=
    fun R' p => hγ _ p
  have hm' : (duplicate G A F featOut featSelf).IsUnnormalizedShares (μ.tiedShareLift m) := by
    intro R' p
    have hc : Nat.card {q : (duplicate G A F featOut featSelf).Production R' //
        μ.emap R' q = μ.emap R' p} = 1 :=
      Nat.card_eq_one_iff_exists.mpr ⟨⟨p, rfl⟩, fun q => Subtype.ext q.2⟩
    have hn : (0 : ℝ) < (G.n (forgetCopies A F R') : ℕ) :=
      Nat.cast_pos.mpr (G.n_pos _)
    rw [GrammarCoarsening.Coarsening.tiedShareLift_apply, hc, Nat.cast_one, mul_one]
    exact div_pos (mul_pos (hm _ p) hn) hn
  funext R'
  have h1 := congrFun (chargedLfp_toCountableSkeleton hDP hγ' hm') R'
  have h2 := congrFun (chargedLfp_toCountableSkeleton hP hγ hm) (forgetCopies A F R')
  have h3 := congrFun (chargedLfp_duplicate_toCountableSkeleton G A hs featOut
    featSelf γ m) R'
  rw [GrammarCoarsening.Coarsening.tiedState_apply]
  refine (ENNReal.ofReal_eq_ofReal_iff
    (ChargedLfp.chargedLfp_nonneg (fun R p => (hγ' R p).le)
      (fun R p => (hm' R p).le) R')
    (ChargedLfp.chargedLfp_nonneg (fun R p => (hγ R p).le)
      (fun R p => (hm R p).le) _)).mp ?_
  rw [← h1, h3, Function.comp_apply, h2]
  rfl

end Skeleton

end PricedGrammars
