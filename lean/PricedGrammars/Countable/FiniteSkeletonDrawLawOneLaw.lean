/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeletonDrawLawMass
import PricedGrammars.Countable.FiniteSkeletonMasses
import PricedGrammars.Countable.SkeletonRuleIsoPricing
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.StructureChange.NamedLawInstancesConditional

/-!
# The drawing layer of a finite skeleton is the countable one

The rooted labelled copy of a finite skeleton, its live part, the forgetting map, the named law on
the live part and the draw law are each defined twice, once on finite and once on countable
skeletons. Here the two versions of the last three are one: an isomorphism of the live parts,
sending every copy to itself and every kept production to its image, commutes with forgetting, and
carries the finite named law to the countable one; and the two draw laws are one law.

## Main results

* `LabeledCopy.toCountableCopyIso` — the isomorphism of the two rooted labelled copies whose
  reference bijections match the two numberings of repeated references.
* `LabeledCopy.forget_mapDerivation_toCountableCopyIso` — forgetting commutes with it.
* `LabeledCopy.toCountableLiveIso` — its restriction to the two live parts.
* `LabeledCopy.forget_liveEmbed_mapDerivation_toCountableLiveIso` — forgetting on the live part
  commutes with it.
* `LabeledCopy.ofReal_liveRows_eq_narrowLaw_rows` — the named laws agree.
* `LabeledCopy.drawLaw_eq_toMeasure_map_drawLawN` — the draw laws agree, as laws.

## Modeling decisions

* **The references are matched.** Each side numbers the references of a replicated production to one
  copy by a choice of its own, so the isomorphism that keeps the numbers does not commute with
  forgetting in general; the one here sends the reference of an occurrence on one side to that of
  the same occurrence on the other. On rules and productions it is the isomorphism
  `LabeledCopy.toCountableNarrowPartIso`.
* **Real tables.** A real weight is read in `[0, ∞]`, `0` where it is not positive.

## Scope

The named laws agree for every real table whose live part is formed and whose countable tree total
at the root is finite. The draw laws are joined where the finite one is a law: at a weight table
whose named law is proper and subcritical.

## Tags

labelled copy, forgetting, draw law, named law, live part, finite skeleton, countable skeleton
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace PricedGrammars

/-- **The tree total passes to the countable skeleton**: at a nonnegative table on a finite
skeleton, the countable tree total of the table read in `[0, ∞]` is the finite tree total. -/
theorem Skeleton.extinctionVector_toCountableSkeleton_eq_treeTotal {V : Type*} [Fintype V]
    {G : Skeleton V} {ω : G.ProdFun} (hω : ∀ R p, 0 ≤ ω R p) (R : V) :
    (G.toCountableSkeleton).extinctionVector (fun R p => ENNReal.ofReal (ω R p)) R =
      NamedLaw.treeTotal ω R := by
  rw [← CountableSkeleton.tsum_derivMass, ← (G.toCountableDerivation R).tsum_eq,
    NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hω]
  exact tsum_congr fun τ => Skeleton.derivMass_toCountable hω τ

namespace LabeledCopy

open Skeleton ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (Φ : V → Type)
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (s : V)

/-- The occurrences of `S` in `p` that carry the value `k`, against the references of the
replicated production on the countable skeleton whose copy is `⟨S, k⟩`. -/
def occurrenceRefEquiv {R : V} (p : G.Production R) (c : ValueTuple G Φ p) (S : V) (k : Φ S) :
    {i : Fin (G.mult R p S) // c ⟨S, i⟩ = k} ≃
      {z // CountableSkeleton.LabeledCopy.refTarget (G.toCountableSkeleton) Φ
        ⟨p, toCountableValueTupleEquiv Φ p c⟩ z = some ⟨S, k⟩} where
  toFun i := ⟨⟨⟨S, Finsupp.mem_support_iff.mpr
      (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.1.2))⟩, i.1⟩, by
    obtain ⟨i, rfl⟩ := i
    rfl⟩
  invFun z := ⟨Fin.cast (by
      obtain ⟨⟨⟨T, hT⟩, i⟩, h⟩ := z
      cases h
      rfl) z.1.2, by
    obtain ⟨⟨⟨T, hT⟩, i⟩, h⟩ := z
    cases h
    rfl⟩
  left_inv i := by
    obtain ⟨i, rfl⟩ := i
    rfl
  right_inv z := by
    obtain ⟨⟨⟨T, hT⟩, i⟩, h⟩ := z
    cases h
    rfl

/-- **The matched references**: the references of a production of the finite rooted labelled copy to
a copy against those of its image, the reference of an occurrence of the base production going to
the reference of the same occurrence. -/
def copyRefEquiv : ∀ (x : Option (Σ R : V, Φ R)) (e : (rootedCopy G Φ s).Production x)
    (y : Option (Σ R : V, Φ R)), Fin ((rootedCopy G Φ s).mult x e y) ≃
      Fin ((CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).mult x
        (toCountableProduction Φ s x e) y)
  | none, e, y => finCongr (mult_toCountableProduction none e y).symm
  | some x, e, none => finCongr (mult_toCountableProduction (some x) e none).symm
  | some ⟨_, _⟩, ⟨p, c⟩, some ⟨S, k⟩ =>
      (occIndex c S k).symm.trans ((occurrenceRefEquiv Φ p c S k).trans
        (CountableSkeleton.LabeledCopy.fiberEquiv (G := G.toCountableSkeleton)
          ⟨p, toCountableValueTupleEquiv Φ p c⟩ (some ⟨S, k⟩)))

/-- **The two rooted labelled copies of a finite skeleton are one**, with matched references: every
copy goes to itself, every production to its image, every reference to the reference of the same
occurrence. -/
def toCountableCopyIso : CountableSkeleton.SkeletonRuleIso
    ((rootedCopy G Φ s).toCountableSkeleton)
    (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s) :=
  CountableSkeleton.SkeletonRuleIso.ofSameRules
    (fun x => toRootedCopyProductionEquiv Φ s x) (copyRefEquiv Φ s)

variable {Φ s}

/-- Carrying a node through the isomorphism of the two copies: the image of its production, with
the carried child at every matched reference. -/
theorem mapDerivation_toCountableCopyIso_node {x : Option (Σ R : V, Φ R)}
    (e : (rootedCopy G Φ s).Production x)
    (ch : ∀ S, Fin ((rootedCopy G Φ s).mult x e S) → (rootedCopy G Φ s).Derivation S) :
    (toCountableCopyIso Φ s).mapDerivation ((Derivation.node e ch).toCountable) =
      CountableSkeleton.Derivation.node (toCountableProduction Φ s x e) fun S j =>
        (toCountableCopyIso Φ s).mapDerivation
          ((ch S ((copyRefEquiv Φ s x e S).symm j)).toCountable) :=
  CountableSkeleton.SkeletonRuleIso.mapDerivation_ofSameRules_node _ _ _ _

/-- A derivation of the finite rooted labelled copy from a copy, forgotten there and read on the
countable skeleton, is its reading in the countable copy, forgotten there. -/
theorem forget_mapDerivation_some {x : Option (Σ R : V, Φ R)}
    (τ : (rootedCopy G Φ s).Derivation x) :
    match x, τ with
    | none, _ => True
    | some y, τ => CountableSkeleton.LabeledCopy.forget s
          ((toCountableCopyIso Φ s).mapDerivation (τ.toCountable)) =
        (eraseValues ((replicateGraph G Φ).addStartForget (startTarget Φ s) τ y rfl)).toCountable
    := by
  induction τ with
  | @node x e ch ih =>
    cases x with
    | none => trivial
    | some y =>
      obtain ⟨R, a⟩ := y
      obtain ⟨p, c⟩ := e
      refine (congrArg (CountableSkeleton.LabeledCopy.forget s)
        (mapDerivation_toCountableCopyIso_node _ ch)).trans ?_
      change CountableSkeleton.Derivation.node (G := G.toCountableSkeleton) p _ =
        CountableSkeleton.Derivation.node (G := G.toCountableSkeleton) p _
      refine congrArg (CountableSkeleton.Derivation.node (G := G.toCountableSkeleton) p) ?_
      funext S i
      have hS : S ∈ ((G.toCountableSkeleton).mult R p).support :=
        Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))
      refine (dif_pos hS).trans ?_
      have h := ih (some ⟨S, c ⟨S, i⟩⟩) (occIndex c S _ ⟨i, rfl⟩)
      refine Eq.trans ?_ h
      refine congrArg (fun j => CountableSkeleton.LabeledCopy.forget s
        ((toCountableCopyIso Φ s).mapDerivation ((ch (some ⟨S, c ⟨S, i⟩⟩) j).toCountable))) ?_
      refine congrArg (occIndex c S (c ⟨S, i⟩)) ?_
      exact (Equiv.symm_apply_eq _).2 rfl

/-- **The two forgetting maps are one**: a derivation of the finite rooted labelled copy from the
root, read in the countable copy through the isomorphism with matched references and forgotten
there, is the derivation of `G` it forgets to, read on the countable skeleton. -/
theorem forget_mapDerivation_toCountableCopyIso (τ : (rootedCopy G Φ s).Derivation none) :
    CountableSkeleton.LabeledCopy.forget s
        ((toCountableCopyIso Φ s).mapDerivation (τ.toCountable)) =
      (forget G Φ s τ).toCountable := by
  cases τ with
  | node a ch =>
    refine (congrArg (CountableSkeleton.LabeledCopy.forget s)
      (mapDerivation_toCountableCopyIso_node a ch)).trans ?_
    exact forget_mapDerivation_some (ch (some ⟨s, a⟩) _)

/-! ### The live parts -/

variable (ω : (rootedCopy G Φ s).ProdFun)
  (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)

/-- **The finite live part is the countable narrowed live part, with matched references**: every
copy goes to itself, every kept production to its image, every reference to the reference of the
same occurrence. -/
def toCountableLiveIso : CountableSkeleton.SkeletonRuleIso
    ((livePart G Φ s ω hr).toCountableSkeleton)
    (CountableSkeleton.narrowPart
      (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s)
      (toCountableTable Φ s ω) none ((isMaskProductive_support_iff_canFinish ω none).1 hr)) where
  ruleEquiv := Equiv.subtypeEquivRight (mem_keptReachSet_iff_isKept ω hr)
  productionEquiv x := toCountableLiveProductionEquiv ω x.1
  refEquiv x p y := copyRefEquiv Φ s x.1 p.1 y.1

/-- On copies and productions the isomorphism of the live parts with matched references is
`toCountableNarrowPartIso`. -/
theorem toCountableLiveIso_ruleEquiv_productionEquiv :
    (toCountableLiveIso ω hr).ruleEquiv = (toCountableNarrowPartIso ω hr).ruleEquiv ∧
      ∀ x, (toCountableLiveIso ω hr).productionEquiv x =
        (toCountableNarrowPartIso ω hr).productionEquiv x :=
  ⟨rfl, fun _ => rfl⟩

/-- **Reading a live derivation in the copy commutes with the isomorphisms**: a derivation of the
finite live part, carried to the countable narrowed live part and embedded in the countable copy,
is the derivation read in the finite copy and carried to the countable one. -/
theorem liveEmbed_mapDerivation_toCountableLiveIso {x} (t : (livePart G Φ s ω hr).Derivation x) :
    CountableSkeleton.liveEmbed _ _ _
        ((toCountableLiveIso ω hr).mapDerivation (t.toCountable)) =
      (toCountableCopyIso Φ s).mapDerivation
        ((((rootedCopy G Φ s).restrictToKeptCoarsening _ none hr).forget _ t).toCountable) := by
  induction t with
  | @node x p ch ih =>
    refine (congrArg (CountableSkeleton.liveEmbed _ _ _)
      (CountableSkeleton.SkeletonRuleIso.mapDerivation_node (toCountableLiveIso ω hr) p
        fun S i => (ch S i).toCountable)).trans ?_
    refine (CountableSkeleton.liveEmbed_node _ _).trans ?_
    refine Eq.trans ?_ (mapDerivation_toCountableCopyIso_node (s := s) p.1 _).symm
    refine congrArg (CountableSkeleton.Derivation.node _) ?_
    funext S i
    have hi : ((rootedCopy G Φ s).mult x.1 p.1 S) ≠ 0 :=
      Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt ((copyRefEquiv Φ s x.1 p.1 S).symm i).2)
    have hS : S ∈ (rootedCopy G Φ s).keptReachSet ((rootedCopy G Φ s).supportMask ω) none hr :=
      ((rootedCopy G Φ s).mem_keptReachSet _ hr).2
        ((((rootedCopy G Φ s).mem_keptReachSet _ hr).1 x.2).step p.1 p.2 hi)
    refine (congrArg (CountableSkeleton.liveEmbed _ _ _) (congrFun
      ((toCountableLiveIso ω hr).piCongrLeft_apply_ruleEquiv p (fun S j =>
        (toCountableLiveIso ω hr).mapDerivation
          ((ch S (((toCountableLiveIso ω hr).refEquiv x p S).symm j)).toCountable))
        ⟨S, hS⟩) i)).trans ?_
    exact ih ⟨S, hS⟩ _

/-- **Forgetting on the live part commutes with the isomorphism**: a derivation of the finite live
part from the root, carried to the countable narrowed live part, embedded in the countable copy
and forgotten there, is the derivation of `G` it forgets to, read on the countable skeleton. -/
theorem forget_liveEmbed_mapDerivation_toCountableLiveIso
    (t : (livePart G Φ s ω hr).Derivation (liveStart G Φ s ω hr)) :
    CountableSkeleton.LabeledCopy.forget s (CountableSkeleton.liveEmbed _ _ _
        ((toCountableLiveIso ω hr).mapDerivation (t.toCountable))) =
      (liveForget G Φ s ω hr t).toCountable :=
  (congrArg (CountableSkeleton.LabeledCopy.forget s)
    (liveEmbed_mapDerivation_toCountableLiveIso ω hr t)).trans
    (forget_mapDerivation_toCountableCopyIso _)

/-! ### The named laws and the draw laws -/

/-- The countable table read on the narrowed live part is, at the image of a kept production, its
finite weight read in `[0, ∞]`. -/
theorem narrowTable_toCountableLiveIso (x) (p : (livePart G Φ s ω hr).Production x) :
    CountableSkeleton.narrowTable _ (toCountableTable Φ s ω) none
        ((isMaskProductive_support_iff_canFinish ω none).1 hr)
        ((toCountableLiveIso ω hr).ruleEquiv x) ((toCountableLiveIso ω hr).productionEquiv x p) =
      ENNReal.ofReal (liveTable G Φ s ω hr x p) :=
  (CountableSkeleton.narrowTable_apply _ _ _ _ _).trans
    (toCountableTable_toCountableProduction x.1 p.1)

/-- **The tree totals of the two live parts agree** at every kept copy, at every real table whose
live part is formed. -/
theorem extinctionVector_narrowTable_toCountableLiveIso (x) :
    CountableSkeleton.extinctionVector _ (CountableSkeleton.narrowTable _ (toCountableTable Φ s ω)
        none ((isMaskProductive_support_iff_canFinish ω none).1 hr))
        ((toCountableLiveIso ω hr).ruleEquiv x) =
      NamedLaw.treeTotal (liveTable G Φ s ω hr) x :=
  ((toCountableLiveIso ω hr).extinctionVector_ruleEquiv
    (narrowTable_toCountableLiveIso ω hr) x).trans
    (extinctionVector_toCountableSkeleton_eq_treeTotal
      (fun x p => (liveTable_pos G Φ s ω hr x p).le) x)

/-- **The named laws agree**: at every real table on the finite rooted labelled copy whose live
part is formed and whose countable tree total at the root is finite, the finite named law on the
live part gives every kept production the probability the countable named law on the narrowed live
part gives its image. -/
theorem ofReal_liveRows_eq_narrowLaw_rows
    (hs' : (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).extinctionVector
      (toCountableTable Φ s ω) none ≠ ⊤) (x) (p : (livePart G Φ s ω hr).Production x) :
    ENNReal.ofReal (liveRows G Φ s ω hr x p) =
      (CountableSkeleton.narrowLaw _ (toCountableTable Φ s ω) none
        ((isMaskProductive_support_iff_canFinish ω none).1 hr) hs').rows
        ((toCountableLiveIso ω hr).ruleEquiv x)
        ((toCountableLiveIso ω hr).productionEquiv x p) := by
  classical
  have hZ := extinctionVector_narrowTable_toCountableLiveIso ω hr
  have hpos := fun x p => liveTable_pos G Φ s ω hr x p
  have hfin : ∀ y, NamedLaw.treeTotal (liveTable G Φ s ω hr) y ≠ ⊤ := fun y => by
    rw [← hZ, CountableSkeleton.extinctionVector_narrowTable]
    exact CountableSkeleton.IsKept.ne_top hs' ((toCountableLiveIso ω hr).ruleEquiv y).2
  have hne : ∀ y, NamedLaw.treeTotal (liveTable G Φ s ω hr) y ≠ 0 := fun y => by
    rw [← hZ, CountableSkeleton.extinctionVector_narrowTable]
    exact CountableSkeleton.IsKept.canFinish
      ((isMaskProductive_support_iff_canFinish ω none).1 hr)
      ((toCountableLiveIso ω hr).ruleEquiv y).2
  have hprod : ∏ S, NamedLaw.treeTotal (liveTable G Φ s ω hr) S ^
      (livePart G Φ s ω hr).mult x p S ≠ ⊤ :=
    ENNReal.prod_ne_top fun S _ => ENNReal.pow_ne_top (hfin S)
  refine (congrArg ENNReal.ofReal (NamedLaw.namedRows_apply_treeTotal _
    (fun x p => (hpos x p).le) x p)).trans ?_
  rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos (hne x) (hfin x)),
    ENNReal.ofReal_mul (hpos x p).le, ENNReal.ofReal_toReal hprod, ENNReal.ofReal_toReal (hfin x)]
  refine Eq.trans ?_ (CountableSkeleton.extinctionDualRows_apply (G := CountableSkeleton.narrowPart
    _ (toCountableTable Φ s ω) none ((isMaskProductive_support_iff_canFinish ω none).1 hr))
    (CountableSkeleton.narrowTable _ (toCountableTable Φ s ω) none
      ((isMaskProductive_support_iff_canFinish ω none).1 hr)) _ _).symm
  rw [hZ x, narrowTable_toCountableLiveIso]
  refine congrArg (fun a => _ * a / _) ?_
  rw [(toCountableLiveIso ω hr).mult_eq_mapDomain, Finsupp.prod_mapDomain_index_inj
    (toCountableLiveIso ω hr).ruleEquiv.injective, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  exact Finset.prod_congr rfl fun S _ => by rw [hZ S]; rfl

variable {ω hr}

/-- **The two draw laws are one law**: for a weight table on the finite rooted labelled copy whose
live part is formed, with the named law there proper and subcritical, the finite draw law is the
countable narrowed draw law of the table read in `[0, ∞]`, carried back along the identification
of the derivations of `G` with those of its countable skeleton. -/
theorem drawLaw_eq_toMeasure_map_drawLawN {π : Φ s → ℝ} (hω : IsWeightTableOn G Φ s π ω)
    (hQ : (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr))
    (hsub : (livePart G Φ s ω hr).IsSubcriticalLaw (liveRows G Φ s ω hr)) :
    drawLaw G Φ s ω hr hQ = ((CountableSkeleton.LabeledCopy.drawLawN Φ s (toCountableTable Φ s ω)
      ((isMaskProductive_support_iff_canFinish ω none).1 hr)
      (extinctionVector_toCountableTable_none_ne_top hω hQ)).map
        (G.toCountableDerivation s).symm).toMeasure := by
  classical
  refine Measure.ext_of_singleton fun τ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton τ), PMF.map_apply,
    drawLaw_singleton_toCountableN hω hr hQ hsub τ,
    tsum_eq_single (G.toCountableDerivation s τ) fun σ hσ => if_neg fun h => hσ ?_,
    if_pos (Equiv.symm_apply_apply _ _).symm]
  · rfl
  · rw [h, Equiv.apply_symm_apply]

end LabeledCopy

end PricedGrammars

end

end
