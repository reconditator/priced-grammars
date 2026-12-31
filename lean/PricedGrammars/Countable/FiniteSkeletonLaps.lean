/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeletonLabeledCopy
public import PricedGrammars.Countable.FiniteSkeletonReach
public import PricedGrammars.Countable.LapsDecoratedCopy
public import PricedGrammars.StructureChange.ReplicatingLaw
public import PricedGrammars.Sweep.Laps.DecoratedLaw
import PricedGrammars.Countable.FiniteSkeletonMasses -- shake: keep (example)
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# Laps' finite decorated skeleton and forced law as the countable ones

Let `G` be a finite skeleton and `σ` a finite setting of Laps
(`Laps.DecoratedSkeleton`: a minimum and a positive width per cyclic component, and a switch).
The countable library has its own setting on the countable skeleton of `G`
(`CountableSkeleton.Laps.DecoratedSkeleton`), its decorated table on the rooted labelled copy and
its forced law, a mass on derivations. This module reads the finite setting as a countable one and
proves that the label transitions, the kept rows, the decorated table, the fibre masses and the
forced law of the two agree, the finite values read in `[0, ∞]`.

## Main definitions

* `Laps.DecoratedSkeleton.toCountable` — the finite setting as a countable setting.
* `Laps.DecoratedSkeleton.toCountableLabel` — a finite label (a count in `Fin (K + 1)`, a bit) as
  a countable label in `ℕ × Bool`.
* `Laps.DecoratedSkeleton.toCountableValueTuple` — a finite value tuple of a production as a
  countable one.

## Main results

* `Laps.DecoratedSkeleton.entryMin_toCountable`, `Laps.DecoratedSkeleton.entryWidth_toCountable`
  — the entry window of every rule agrees, the values at a rule of an acyclic component included.
* `Laps.DecoratedSkeleton.exists_toCountableLabel_eq_iff` — the finite labels are the countable
  labels of count at most the bound `K`.
* `Laps.DecoratedSkeleton.occFactor_toCountable`, `Laps.DecoratedSkeleton.designations_toCountable`,
  `Laps.DecoratedSkeleton.labelFactor_toCountable` — the label transitions agree, at every node,
  designation and label.
* `Laps.DecoratedSkeleton.keptRow_toCountable`, `Laps.DecoratedSkeleton.table_toCountable` — for a
  proper law `P` that puts mass on every nonempty kept candidate set, the countable kept row and
  decorated table at the images are the finite kept row and the finite decorated rows.
* `Laps.DecoratedSkeleton.count_le_bound_of_table_ne_zero`,
  `Laps.DecoratedSkeleton.startLaw_toCountable_eq_zero` — the countable table and start law never
  reach a count above the bound from a finite label: only the images of finite labels carry weight.
* `Laps.DecoratedSkeleton.fiberMass_toCountable` — the fibre masses agree (same hypotheses as the
  table).
* `Laps.DecoratedSkeleton.forcedLaw_singleton_toCountable` — at a proper law that puts mass on every
  nonempty kept candidate set and subcritical decorated rows, the finite forced law of a derivation
  is the countable forced law of the countable derivation;
  `Laps.DecoratedSkeleton.forcedLaw_singleton_toCountable_of_isSubcriticalLaw` at a subcritical
  proper law with the same kept mass.

## Modeling decisions

* **Ranges.** The finite setting indexes its ranges by the cyclic components and reads them
  through `entryMin` and `entryWidth` (the values `0` and `1` at a rule of an acyclic component);
  the countable one indexes them by every component and reads them only at a rule on a cycle
  (the same values `0` and `1` elsewhere). `toCountable` carries a cyclic component's range to its
  countable component along the injection `Skeleton.CycComponent.toCountableComponent`
  (`Function.extend`), with minimum `0` and width `1` on the other components, which no rule
  reads; the two entry windows then agree at every rule.
* **The two vocabularies.** A rule on a cycle of the countable skeleton is a rule whose finite
  component is not acyclic, an exit rule a rule with an exit, and a rule reaching a cycle a rule
  that is not acyclic below (`Skeleton.isCyclicRule_toCountableSkeleton_iff`,
  `Skeleton.isExitRule_toCountableSkeleton_iff`, `Skeleton.reachesCyclic_toCountableSkeleton_iff`).
* **Labels.** The finite count lives in `Fin (K + 1)`, the countable one in `ℕ`; the embedding
  keeps the count and the bit. Every finite window fits under the bound, so no countable weight
  leaves the image from a finite label. Real values are read in `[0, ∞]` by `ENNReal.ofReal`; the
  rows of `P` enter the countable side as `fun R p => ENNReal.ofReal (P R p)`.
* **Junk values.** At a kept candidate set of zero mass the definitions return their junk
  values: the finite kept row (`Laps.keepRow`) is uniform on the set, the countable stay row is the
  zero row, and the countable reach row is the caller's row. The bridges of the kept row onwards
  carry the hypothesis that `P` puts positive mass on every nonempty kept candidate set
  (`Laps.DecoratedSkeleton.keptCandidates`); a strictly positive law has it
  (`Laps.DecoratedSkeleton.sum_keptCandidates_ne_zero_of_isPositiveLaw`).
* **A measure against a mass.** The finite forced law is a measure on the derivations, the zero
  measure when the decorated rows are not subcritical; the countable forced law gives every
  derivation the sum over its decorations at any row function. The bridge is stated at a
  singleton, where the decorated rows are subcritical.

## Scope

* The kept rows, the table, the fibre masses and the forced law are joined only under the
  kept-mass hypothesis above; without it nothing is stated (at a forced stay whose stays carry no
  mass, or a reach node whose candidates carry none, the two sides take the junk values above),
  and those finite values stay on the finite road.
* Where the decorated rows are not subcritical the finite forced law is the zero measure and is
  not compared with the countable forced law.
* The finite masked skeleton `Laps.DecoratedSkeleton.skeleton` and the countable decorated
  skeleton (the live part of the table), and the finite replicating duplication against the
  countable copy restricted to bounded labels, are not identified as skeletons here: the join is
  made on the rows, the table and the masses.
* Both proofs of every fact about the two forced laws stand; the one finite theorem re-derived
  here through the countable fall-back (the unforced setting) is an `example`, with the added
  hypothesis (the kept-mass hypothesis) in its binders.

## Tags

Laps, decorated skeleton, forced law, label embedding, finite skeleton, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Laps.DecoratedSkeleton

open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The setting -/

/-- **A finite setting as a setting of the countable skeleton**: a cyclic component's minimum and
width are read at its countable component; a countable component of rules on no cycle gets
minimum `0` and width `1`, values no rule reads. -/
def toCountable (σ : DecoratedSkeleton G) :
    CountableSkeleton.Laps.DecoratedSkeleton (G.toCountableSkeleton) where
  minimum := Function.extend (CycComponent.toCountableComponent) σ.minimum fun _ => 0
  width := Function.extend (CycComponent.toCountableComponent) σ.width fun _ => 1
  width_pos C := by
    classical
    rw [Function.extend_def]
    split_ifs
    · exact σ.width_pos _
    · exact Nat.one_pos
  switch := σ.switch

variable (σ : DecoratedSkeleton G)

theorem minimum_toCountable (C : G.CycComponent) :
    (σ.toCountable).minimum (C.toCountableComponent) = σ.minimum C :=
  (CycComponent.toCountableComponent_injective).extend_apply σ.minimum (fun _ => 0) C

theorem width_toCountable (C : G.CycComponent) :
    (σ.toCountable).width (C.toCountableComponent) = σ.width C :=
  (CycComponent.toCountableComponent_injective).extend_apply σ.width (fun _ => 1) C

theorem switch_toCountable : (σ.toCountable).switch = σ.switch := rfl

/-- **The entry minimum agrees at every rule**, the value `0` at a rule of an acyclic component
included. -/
theorem entryMin_toCountable (S : V) : (σ.toCountable).entryMin S = σ.entryMin S := by
  classical
  unfold CountableSkeleton.Laps.DecoratedSkeleton.entryMin entryMin
  by_cases h : IsAcyclicComponent G S
  · rw [dif_pos h,
      if_neg ((isCyclicRule_toCountableSkeleton_iff).not.mpr (not_not.mpr h))]
  · rw [dif_neg h, if_pos ((isCyclicRule_toCountableSkeleton_iff).mpr h),
      ← (cycComponentOf G h).toCountableComponent_eq_toComponent
        (mem_component_self G S)]
    exact σ.minimum_toCountable _

/-- **The entry width agrees at every rule**, the value `1` at a rule of an acyclic component
included. -/
theorem entryWidth_toCountable (S : V) : (σ.toCountable).entryWidth S = σ.entryWidth S := by
  classical
  unfold CountableSkeleton.Laps.DecoratedSkeleton.entryWidth entryWidth
  by_cases h : IsAcyclicComponent G S
  · rw [dif_pos h,
      if_neg ((isCyclicRule_toCountableSkeleton_iff).not.mpr (not_not.mpr h))]
  · rw [dif_neg h, if_pos ((isCyclicRule_toCountableSkeleton_iff).mpr h),
      ← (cycComponentOf G h).toCountableComponent_eq_toComponent
        (mem_component_self G S)]
    exact σ.width_toCountable _

/-! ### Labels -/

/-- **A finite label as a countable label**: the count read in `ℕ`, the bit kept. -/
def toCountableLabel (v : σ.Label) : CountableSkeleton.Laps.Label := ((v.1 : ℕ), v.2)

theorem toCountableLabel_fst (v : σ.Label) : (σ.toCountableLabel v).1 = (v.1 : ℕ) := rfl

theorem toCountableLabel_snd (v : σ.Label) : (σ.toCountableLabel v).2 = v.2 := rfl

theorem toCountableLabel_injective : Function.Injective σ.toCountableLabel := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [toCountableLabel, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) h.2

/-- **The finite labels are the countable labels of count at most the bound.** -/
theorem exists_toCountableLabel_eq_iff (a : CountableSkeleton.Laps.Label) :
    (∃ v, σ.toCountableLabel v = a) ↔ a.1 ≤ σ.bound := by
  constructor
  · rintro ⟨v, rfl⟩
    exact σ.count_le_bound v
  · intro h
    exact ⟨(⟨a.1, Nat.lt_succ_of_le h⟩, a.2), rfl⟩

/-- **A window read at a finite label** is the countable window at its image. -/
theorem labelWindow_toCountableLabel (b : Bool) (a w : ℕ) (v : σ.Label) :
    CountableSkeleton.Laps.labelWindow b a w (σ.toCountableLabel v) =
      ENNReal.ofReal (labelWindow b a w v) := by
  unfold labelWindow CountableSkeleton.Laps.labelWindow
  split_ifs with h1 h2 h2
  · have hw : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    rw [ENNReal.ofReal_inv_of_pos hw, ENNReal.ofReal_natCast]
  · exact absurd h1 h2
  · exact absurd h2 h1
  · exact ENNReal.ofReal_zero.symm

theorem entryFactor_toCountable (S : V) (v : σ.Label) :
    (σ.toCountable).entryFactor S (σ.toCountableLabel v) =
      ENNReal.ofReal (σ.entryFactor S v) := by
  rw [CountableSkeleton.Laps.DecoratedSkeleton.entryFactor, entryFactor, entryMin_toCountable,
    entryWidth_toCountable, labelWindow_toCountableLabel]

theorem target_toCountable (R : V) (v : σ.Label) :
    CountableSkeleton.Laps.DecoratedSkeleton.target (G := G.toCountableSkeleton) R
      (σ.toCountableLabel v) = σ.target R v := by
  classical
  unfold CountableSkeleton.Laps.DecoratedSkeleton.target target
  by_cases h : HasExit G R
  · rw [if_pos ((isExitRule_toCountableSkeleton_iff).mpr h), if_pos h]
    rfl
  · rw [if_neg (mt (isExitRule_toCountableSkeleton_iff).mp h), if_neg h]
    rfl

/-! ### The label transitions -/

/-- **The occurrence factors agree**: at a finite node, designation, child occurrence and child
label, the countable occurrence factor at the images is the finite factor read in `[0, ∞]`. -/
theorem occFactor_toCountable (R : V) (v : σ.Label) {p : G.Production R}
    (d : Option (Σ S, Fin (G.mult R p S))) (o : Σ S, Fin (G.mult R p S)) (w : σ.Label) :
    (σ.toCountable).occFactor R (σ.toCountableLabel v) (d.map (G.toCountableRefEquiv p))
        (G.toCountableRefEquiv p o) (σ.toCountableLabel w) =
      ENNReal.ofReal (σ.occFactor R v d o w) := by
  classical
  have hd : d.map (G.toCountableRefEquiv p) = some (G.toCountableRefEquiv p o) ↔
      d = some o := by
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨a, ha, he⟩
      rw [ha, (G.toCountableRefEquiv p).injective he]
    · intro h
      exact ⟨o, h, rfl⟩
  have hcyc : (G.toCountableSkeleton).IsCyclicRule R ↔ ¬ IsAcyclicComponent G R :=
    isCyclicRule_toCountableSkeleton_iff
  have hcycO : (G.toCountableSkeleton).IsCyclicRule (G.toCountableRefEquiv p o).1.1 ↔
      ¬ IsAcyclicComponent G o.1 :=
    isCyclicRule_toCountableSkeleton_iff
  have hcomp : (G.toCountableRefEquiv p o).1.1 ∈ (G.toCountableSkeleton).component R ↔
      o.1 ∈ component G R := by
    rw [component_toCountableSkeleton, Finset.mem_coe]
    rfl
  unfold CountableSkeleton.Laps.DecoratedSkeleton.occFactor occFactor
  split_ifs <;> first
    | exact σ.labelWindow_toCountableLabel _ _ _ _
    | exact σ.entryFactor_toCountable _ _
    | (rw [σ.target_toCountable]; exact σ.labelWindow_toCountableLabel _ _ _ _)
    | (exfalso; simp only [hcyc, hcycO, hcomp, hd, toCountableLabel_fst] at *; tauto)

/-- **Designable occurrences agree** through the reference equivalence. -/
theorem isDesignable_toCountable (R : V) (v : σ.Label) {p : G.Production R}
    (o : Σ S, Fin (G.mult R p S)) :
    CountableSkeleton.Laps.DecoratedSkeleton.IsDesignable (G := G.toCountableSkeleton) R
        (σ.toCountableLabel v) (G.toCountableRefEquiv p o) ↔ σ.IsDesignable R v o := by
  unfold CountableSkeleton.Laps.DecoratedSkeleton.IsDesignable IsDesignable
  rw [isCyclicRule_toCountableSkeleton_iff,
    coe_fst_toCountableRefEquiv, reachesCyclic_toCountableSkeleton_iff,
    component_toCountableSkeleton, Finset.mem_coe, not_not]
  rfl

/-- **The designations agree**: the countable designations at the image of a finite node are the
finite ones carried by the reference equivalence. -/
theorem designations_toCountable (R : V) (v : σ.Label) (p : G.Production R) :
    CountableSkeleton.Laps.DecoratedSkeleton.designations (G := G.toCountableSkeleton) R
        (σ.toCountableLabel v) p =
      (σ.designations R v p).map (Equiv.optionCongr (G.toCountableRefEquiv p)).toEmbedding := by
  classical
  have hne : (Finset.univ.filter fun z : (G.toCountableSkeleton).ChildRef p =>
        CountableSkeleton.Laps.DecoratedSkeleton.IsDesignable (G := G.toCountableSkeleton) R
          (σ.toCountableLabel v) z).Nonempty ↔
      (Finset.univ.filter fun o : Σ S, Fin (G.mult R p S) => σ.IsDesignable R v o).Nonempty := by
    simp only [Finset.filter_nonempty_iff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨o, rfl⟩ := (G.toCountableRefEquiv p).surjective z
      exact ⟨o, (σ.isDesignable_toCountable R v o).mp hz⟩
    · rintro ⟨o, ho⟩
      exact ⟨_, (σ.isDesignable_toCountable R v o).mpr ho⟩
  unfold CountableSkeleton.Laps.DecoratedSkeleton.designations designations
  by_cases h : (Finset.univ.filter fun o : Σ S, Fin (G.mult R p S) =>
      σ.IsDesignable R v o).Nonempty
  · rw [if_pos (hne.mpr h), if_pos h]
    ext d'
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, Equiv.optionCongr_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨o, rfl⟩ := (G.toCountableRefEquiv p).surjective z
      exact ⟨some o, ⟨o, (σ.isDesignable_toCountable R v o).mp hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨o, ho, rfl⟩, rfl⟩
      exact ⟨_, (σ.isDesignable_toCountable R v o).mpr ho, rfl⟩
  · rw [if_neg (mt hne.mp h), if_neg h]
    rfl

/-- **The finite value tuple of a production as a countable one**: the labels of the occurrences
read at the references of the countable skeleton
(`ReplicatingDuplication.toCountableValueTupleEquiv`), each label read as a countable label. -/
def toCountableValueTuple {R : V} {p : G.Production R} (c : ValueTuple G (fun _ => σ.Label) p) :
    CountableSkeleton.LabeledCopy.ValueTuple (G.toCountableSkeleton)
      (fun _ => CountableSkeleton.Laps.Label) p :=
  fun z => σ.toCountableLabel (toCountableValueTupleEquiv (fun _ => σ.Label) p c z)

theorem toCountableValueTuple_injective {R : V} (p : G.Production R) :
    Function.Injective (σ.toCountableValueTuple (p := p)) := fun c₁ c₂ h => by
  funext o
  exact σ.toCountableLabel_injective (congrFun h (G.toCountableRefEquiv p o))

/-- **The countable value tuples of bounded counts are the finite ones.** -/
theorem exists_toCountableValueTuple_eq {R : V} {p : G.Production R}
    {c' : CountableSkeleton.LabeledCopy.ValueTuple (G.toCountableSkeleton)
      (fun _ => CountableSkeleton.Laps.Label) p} (h : ∀ z, (c' z).1 ≤ σ.bound) :
    ∃ c, σ.toCountableValueTuple c = c' :=
  ⟨fun o => (⟨(c' (G.toCountableRefEquiv p o)).1, Nat.lt_succ_of_le (h _)⟩,
    (c' (G.toCountableRefEquiv p o)).2), rfl⟩

/-- **The label factors agree**: the countable label factor at the images of a finite node and
value tuple is the finite factor read in `[0, ∞]`. -/
theorem labelFactor_toCountable (R : V) (v : σ.Label) (p : G.Production R)
    (c : ValueTuple G (fun _ => σ.Label) p) :
    (σ.toCountable).labelFactor R (σ.toCountableLabel v) p (σ.toCountableValueTuple c) =
      ENNReal.ofReal (σ.labelFactor R v p c) := by
  have hcard : (0 : ℝ) < (σ.designations R v p).card := by
    exact_mod_cast (σ.designations_nonempty R v p).card_pos
  rw [CountableSkeleton.Laps.DecoratedSkeleton.labelFactor, labelFactor,
    designations_toCountable, Finset.card_map, Finset.sum_map,
    ENNReal.ofReal_mul (inv_nonneg.mpr hcard.le), ENNReal.ofReal_inv_of_pos hcard,
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun d _ =>
      Finset.prod_nonneg fun o _ => σ.occFactor_nonneg _ _ _ _ _]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun o _ => σ.occFactor_nonneg _ _ _ _ _]
  refine (Fintype.prod_equiv (G.toCountableRefEquiv p) _ _ fun o => ?_).symm
  rw [Equiv.coe_toEmbedding, Equiv.optionCongr_apply]
  exact (σ.occFactor_toCountable R v d o (c o)).symm

/-! ### The kept row and the decorated table -/

/-- **A strictly positive law puts mass on every nonempty kept candidate set.** -/
theorem sum_keptCandidates_ne_zero_of_isPositiveLaw {P : G.ProdFun} (hP : G.IsPositiveLaw P)
    (R : V) (v : σ.Label) (h : (σ.keptCandidates R v).Nonempty) :
    ∑ p ∈ σ.keptCandidates R v, P R p ≠ 0 :=
  (Finset.sum_pos (fun p _ => hP R p) h).ne'

/-- **The kept rows agree**: for a proper law `P` that puts mass on every nonempty kept candidate
set, the countable kept row of the rows `P` read in `[0, ∞]`, at the image of a finite node, is
the finite kept row `Laps.keepRow` at the kept set. -/
theorem keptRow_toCountable {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hkept : ∀ R (v : σ.Label), (σ.keptCandidates R v).Nonempty →
      ∑ p ∈ σ.keptCandidates R v, P R p ≠ 0)
    (R : V) (v : σ.Label) (p : G.Production R) :
    CountableSkeleton.Laps.DecoratedSkeleton.keptRow (G := G.toCountableSkeleton)
        (fun R p => ENNReal.ofReal (P R p)) R (σ.toCountableLabel v) p =
      ENNReal.ofReal (keepRow (P R) (σ.keptSet R v) p) := by
  classical
  have hmass : ∀ (A : Set (G.Production R)) (K : Finset (G.Production R)),
      (∀ q, q ∈ K ↔ q ∈ A) →
      ∑' q, A.indicator (fun q => ENNReal.ofReal (P R q)) q = ENNReal.ofReal (∑ q ∈ K, P R q) := by
    intro A K hK
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun q _ => hP.1 R q,
      ← Finset.sum_subset (Finset.subset_univ K) fun q _ hq =>
        Set.indicator_of_notMem (fun h => hq ((hK q).mpr h)) _]
    exact Finset.sum_congr rfl fun q hq => Set.indicator_of_mem ((hK q).mp hq) _
  have hcond : ∀ (A : Set (G.Production R)) (K : Finset (G.Production R)),
      (∀ q, q ∈ K ↔ q ∈ A) → ∑ q ∈ K, P R q ≠ 0 →
      A.indicator (fun q => ENNReal.ofReal (P R q)) p /
          ∑' q, A.indicator (fun q => ENNReal.ofReal (P R q)) q =
        ENNReal.ofReal (keepRow (P R) K p) := by
    intro A K hK hK0
    have hpos : 0 < ∑ q ∈ K, P R q :=
      lt_of_le_of_ne (Finset.sum_nonneg fun q _ => hP.1 R q) (Ne.symm hK0)
    rw [hmass A K hK]
    by_cases hp : p ∈ K
    · rw [Set.indicator_of_mem ((hK p).mp hp), keepRow, if_pos hp, if_neg hK0,
        ENNReal.ofReal_div_of_pos hpos]
    · rw [Set.indicator_of_notMem (fun h => hp ((hK p).mpr h)), keepRow_of_not_mem hp,
        ENNReal.ofReal_zero, ENNReal.zero_div]
  have hcyc : (G.toCountableSkeleton).IsCyclicRule R ↔ ¬ IsAcyclicComponent G R :=
    isCyclicRule_toCountableSkeleton_iff
  have hreach : ∀ q : G.Production R,
      q ∈ CountableSkeleton.Laps.DecoratedSkeleton.reachCandidates
          (G := G.toCountableSkeleton) R ↔
        ∃ S, G.mult R q S ≠ 0 ∧ ¬ IsAcyclicBelow G S := fun q => by
    unfold CountableSkeleton.Laps.DecoratedSkeleton.reachCandidates
    simp only [Set.mem_ofPred_eq, reachesCyclic_toCountableSkeleton_iff]
    rfl
  have hB : IsAcyclicComponent G R ∧ v.2 = true →
      σ.keptCandidates R v =
        Finset.univ.filter fun q => ∃ S, G.mult R q S ≠ 0 ∧ ¬ IsAcyclicBelow G S := by
    intro h
    unfold keptCandidates
    rw [if_neg fun h' => h'.1 h.1, if_pos h]
  have hKB : ∀ q, (q ∈ Finset.univ.filter fun q : G.Production R =>
      ∃ S, G.mult R q S ≠ 0 ∧ ¬ IsAcyclicBelow G S) ↔
        q ∈ CountableSkeleton.Laps.DecoratedSkeleton.reachCandidates
          (G := G.toCountableSkeleton) R := fun q => by
    rw [hreach, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ q)
  have huniv : keepRow (P R) Finset.univ p = P R p := keepRow_univ (hP.2 R) p
  unfold CountableSkeleton.Laps.DecoratedSkeleton.keptRow
  split_ifs with h1 h2
  · -- the forced stay
    have hA : ¬ IsAcyclicComponent G R ∧ (v.1 : ℕ) ≠ 0 ∧ HasExit G R :=
      ⟨hcyc.mp h1.2.1, h1.1, (isExitRule_toCountableSkeleton_iff).mp h1.2.2⟩
    have hK : σ.keptCandidates R v = Finset.univ.filter fun q => Condensation.IsStay G R q := by
      unfold keptCandidates
      rw [if_pos hA]
    have hne : (σ.keptCandidates R v).Nonempty := by
      obtain ⟨q, hq⟩ := h1.2.1
      rw [hK]
      exact ⟨q, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (isStay_toCountableSkeleton_iff q).mp hq⟩⟩
    have hS : σ.keptSet R v = σ.keptCandidates R v := by
      rw [keptSet_eq_ite_keptCandidates, if_pos hne]
    rw [hS]
    refine hcond _ _ (fun q => ?_) (hkept R v hne)
    rw [hK, Finset.mem_filter, Set.mem_ofPred_eq,
      isStay_toCountableSkeleton_iff]
    exact and_iff_right (Finset.mem_univ q)
  · -- the reach node
    have hBv : IsAcyclicComponent G R ∧ v.2 = true := ⟨not_not.mp (mt hcyc.mpr h2.1), h2.2.1⟩
    have hsum : ∑ q ∈ σ.keptCandidates R v, P R q ≠ 0 := by
      intro h0
      apply h2.2.2
      unfold CountableSkeleton.Laps.DecoratedSkeleton.reachMass
      rw [hmass _ (σ.keptCandidates R v) fun q => by rw [hB hBv]; exact hKB q, h0,
        ENNReal.ofReal_zero]
    have hne : (σ.keptCandidates R v).Nonempty :=
      Finset.nonempty_of_sum_ne_zero hsum
    have hS : σ.keptSet R v = σ.keptCandidates R v := by
      rw [keptSet_eq_ite_keptCandidates, if_pos hne]
    rw [hS]
    exact hcond _ _ (fun q => by rw [hB hBv]; exact hKB q) hsum
  · -- every production
    have hS : σ.keptSet R v = Finset.univ := by
      rw [keptSet_eq_ite_keptCandidates]
      split_ifs with hne
      · by_cases hBv : IsAcyclicComponent G R ∧ v.2 = true
        · exfalso
          apply h2
          refine ⟨fun h => hcyc.mp h hBv.1, hBv.2, ?_⟩
          unfold CountableSkeleton.Laps.DecoratedSkeleton.reachMass
          rw [hmass _ (σ.keptCandidates R v) fun q => by rw [hB hBv]; exact hKB q]
          exact (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne
            (Finset.sum_nonneg fun q _ => hP.1 R q) (Ne.symm (hkept R v hne)))).ne'
        · unfold keptCandidates
          rw [if_neg fun hA => h1 ⟨hA.2.1, hcyc.mpr hA.1,
            (isExitRule_toCountableSkeleton_iff).mpr hA.2.2⟩, if_neg hBv]
      · rfl
    rw [hS, huniv]

/-- **The decorated table at the image of a finite node is the finite rows** read in `[0, ∞]`:
for a proper law putting mass on every nonempty kept candidate set. -/
theorem table_toCountable {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hkept : ∀ R (v : σ.Label), (σ.keptCandidates R v).Nonempty →
      ∑ p ∈ σ.keptCandidates R v, P R p ≠ 0)
    (s R : V) (v : σ.Label) (p : G.Production R) (c : ValueTuple G (fun _ => σ.Label) p) :
    (σ.toCountable).table (fun R p => ENNReal.ofReal (P R p)) s
        (some ⟨R, σ.toCountableLabel v⟩) ⟨p, σ.toCountableValueTuple c⟩ =
      ENNReal.ofReal (σ.rows P ⟨R, v⟩ ⟨p, c⟩) := by
  rw [CountableSkeleton.Laps.DecoratedSkeleton.table_some, σ.keptRow_toCountable hP hkept,
    σ.labelFactor_toCountable, rows_apply, ENNReal.ofReal_mul (keepRow_nonneg (hP.1 R) _ _)]

/-- **Counts never exceed the bound**: at a node of count at most the bound, a production of
nonzero label factor gives every child a count at most the bound. -/
theorem count_le_bound_of_labelFactor_ne_zero {R : V} {a : CountableSkeleton.Laps.Label}
    (ha : a.1 ≤ σ.bound) {p : G.Production R}
    {c' : CountableSkeleton.LabeledCopy.ValueTuple (G.toCountableSkeleton)
      (fun _ => CountableSkeleton.Laps.Label) p}
    (h : (σ.toCountable).labelFactor R a p c' ≠ 0) (z) : (c' z).1 ≤ σ.bound := by
  classical
  unfold CountableSkeleton.Laps.DecoratedSkeleton.labelFactor at h
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have h' := (Finset.prod_ne_zero_iff.mp hd) z (Finset.mem_univ z)
  have hent : ∀ S w, (σ.toCountable).entryFactor S w ≠ 0 → w.1 ≤ σ.bound := by
    intro S w hw
    unfold CountableSkeleton.Laps.DecoratedSkeleton.entryFactor at hw
    have h1 := CountableSkeleton.Laps.labelWindow_ne_zero hw
    rw [entryMin_toCountable, entryWidth_toCountable] at h1
    have := σ.entryMin_add_entryWidth_le S
    omega
  unfold CountableSkeleton.Laps.DecoratedSkeleton.occFactor at h'
  split_ifs at h' <;> first
    | exact hent _ _ h'
    | (have := CountableSkeleton.Laps.labelWindow_ne_zero h'
       have := CountableSkeleton.Laps.DecoratedSkeleton.target_le
         (G := G.toCountableSkeleton) R a
       omega)

/-- **The decorated table keeps bounded counts**: a production of nonzero weight at a copy of
count at most the bound gives every child a count at most the bound, so the copies reached from a
finite label are the images of finite labels. -/
theorem count_le_bound_of_table_ne_zero (P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞)
    (s R : V) {a : CountableSkeleton.Laps.Label} (ha : a.1 ≤ σ.bound)
    (e : CountableSkeleton.LabeledCopy.ReplicatedProduction (G.toCountableSkeleton)
      (fun _ => CountableSkeleton.Laps.Label) R)
    (h : (σ.toCountable).table P s (some ⟨R, a⟩) e ≠ 0) (z) : (e.2 z).1 ≤ σ.bound :=
  σ.count_le_bound_of_labelFactor_ne_zero ha (right_ne_zero_of_mul h) z

/-! ### The start law, the fibre masses and the forced law -/

theorem startLaw_toCountable (s : V) (v : σ.Label) :
    (σ.toCountable).startLaw s (σ.toCountableLabel v) = ENNReal.ofReal (σ.startLaw s v) := by
  classical
  unfold CountableSkeleton.Laps.DecoratedSkeleton.startLaw startLaw
  by_cases h : IsAcyclicComponent G s
  · rw [if_neg ((isCyclicRule_toCountableSkeleton_iff).not.mpr (not_not.mpr h)),
      if_pos h]
    exact σ.labelWindow_toCountableLabel _ _ _ _
  · rw [if_pos ((isCyclicRule_toCountableSkeleton_iff).mpr h), if_neg h]
    exact σ.entryFactor_toCountable _ _

/-- The start law gives no weight to a count above the bound. -/
theorem startLaw_toCountable_eq_zero (s : V) {a : CountableSkeleton.Laps.Label}
    (ha : σ.bound < a.1) : (σ.toCountable).startLaw s a = 0 := by
  classical
  by_contra h
  unfold CountableSkeleton.Laps.DecoratedSkeleton.startLaw at h
  split_ifs at h
  · unfold CountableSkeleton.Laps.DecoratedSkeleton.entryFactor at h
    have h1 := CountableSkeleton.Laps.labelWindow_ne_zero h
    rw [entryMin_toCountable, entryWidth_toCountable] at h1
    have := σ.entryMin_add_entryWidth_le s
    omega
  · have := CountableSkeleton.Laps.labelWindow_ne_zero h
    omega

/-- **The fibre masses agree**: for a proper law putting mass on every nonempty kept candidate
set, the countable fibre mass of the countable derivation at the image of a finite label is the
finite fibre mass under the decorated skeleton's rows, read in `[0, ∞]`. -/
theorem fiberMass_toCountable {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hkept : ∀ R (v : σ.Label), (σ.keptCandidates R v).Nonempty →
      ∑ p ∈ σ.keptCandidates R v, P R p ≠ 0)
    (s : V) {R : V} (τ : G.Derivation R) (v : σ.Label) :
    CountableSkeleton.LabeledCopy.fiberMass s
        ((σ.toCountable).table (fun R p => ENNReal.ofReal (P R p)) s) (τ.toCountable)
        (σ.toCountableLabel v) =
      ENNReal.ofReal (ReplicatingAnnotation.fiberMass (σ.rows P) τ v) := by
  induction τ generalizing v with
  | @node R p ch ih =>
    have hr : ∀ c : ValueTuple G (fun _ => σ.Label) p, 0 ≤ σ.rows P ⟨R, v⟩ ⟨p, c⟩ :=
      fun c => rows_nonneg hP.1 _ _
    have hnn : ∀ c ∈ (Finset.univ : Finset (ValueTuple G (fun _ => σ.Label) p)),
        0 ≤ σ.rows P ⟨R, v⟩ ⟨p, c⟩ * ∏ o, ReplicatingAnnotation.fiberMass (σ.rows P)
          (ch o.1 o.2) (c o) := fun c _ => mul_nonneg (rows_nonneg hP.1 _ _)
        (Finset.prod_nonneg fun o _ => fiberMass_nonneg (rows_nonneg hP.1) _ _)
    rw [Derivation.toCountable_node, CountableSkeleton.LabeledCopy.fiberMass_node,
      ReplicatingAnnotation.fiberMass.eq_1, ENNReal.ofReal_sum_of_nonneg hnn,
      ← (σ.toCountableValueTuple_injective p).tsum_eq ?_, tsum_fintype]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [σ.table_toCountable hP hkept, ENNReal.ofReal_mul (hr c),
        ENNReal.ofReal_prod_of_nonneg fun o _ => fiberMass_nonneg (rows_nonneg hP.1) _ _]
      congr 1
      exact (Fintype.prod_equiv (G.toCountableRefEquiv p) _ _
        fun o => (ih o.1 o.2 (c o)).symm).symm
    · intro c' hc'
      exact σ.exists_toCountableValueTuple_eq fun z =>
        σ.count_le_bound_of_table_ne_zero _ s R (σ.count_le_bound v) _
          (left_ne_zero_of_mul hc') z

/-- **The forced law of a finite setting is the countable forced law** of the countable setting
at the rows read in `[0, ∞]`: at a proper law putting mass on every
nonempty kept candidate set, and subcritical decorated rows, the forced mass of a derivation is
the countable forced law at the countable derivation. -/
theorem forcedLaw_singleton_toCountable {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hkept : ∀ R (v : σ.Label), (σ.keptCandidates R v).Nonempty →
      ∑ p ∈ σ.keptCandidates R v, P R p ≠ 0)
    {s : V} (hsub : σ.replicate.IsSubcriticalLaw (σ.rows P)) (τ : G.Derivation s) :
    σ.forcedLaw P hP s {τ} =
      (σ.toCountable).forcedLaw (fun R p => ENNReal.ofReal (P R p)) s (τ.toCountable) := by
  rw [forcedLaw_singleton hP hsub τ, CountableSkeleton.Laps.DecoratedSkeleton.forcedLaw,
    ← σ.toCountableLabel_injective.tsum_eq ?_, tsum_fintype]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [σ.startLaw_toCountable, σ.fiberMass_toCountable hP hkept,
      tsum_fiber_eq_fiberMass (rows_nonneg hP.1)]
  · intro a ha
    rw [Set.mem_range, σ.exists_toCountableLabel_eq_iff]
    by_contra hb
    apply ha
    change (σ.toCountable).startLaw s a * _ = 0
    rw [σ.startLaw_toCountable_eq_zero s (not_le.mp hb), zero_mul]

/-- **The forced law of a subcritical law is the countable forced law**: the decorated rows of a
proper subcritical law are subcritical. Here the law also puts mass on every nonempty kept candidate
set. -/
theorem forcedLaw_singleton_toCountable_of_isSubcriticalLaw {P : G.ProdFun}
    (hP : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (hkept : ∀ R (v : σ.Label), (σ.keptCandidates R v).Nonempty →
      ∑ p ∈ σ.keptCandidates R v, P R p ≠ 0)
    {s : V} (τ : G.Derivation s) :
    σ.forcedLaw P hP s {τ} =
      (σ.toCountable).forcedLaw (fun R p => ENNReal.ofReal (P R p)) s (τ.toCountable) :=
  σ.forcedLaw_singleton_toCountable hP hkept (isSubcriticalLaw_rows hP hPsub) τ

/-! ### A finite theorem read through the countable one -/

/-- The finite forced law at minimum `0`, width `1` and the switch off is the base derivation law
(`Laps.DecoratedSkeleton.forcedLaw_eq_derivationMeasure_of_unforced`), read off the countable
fall-back `CountableSkeleton.Laps.DecoratedSkeleton.forcedLaw_spentSetting` through the bridge,
here with mass on every nonempty kept candidate set. -/
example (σ : DecoratedSkeleton G) (hmin : ∀ C, σ.minimum C = 0)
    (hwid : ∀ C, σ.width C = 1) (hsw : σ.switch = false) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (hkept : ∀ R (v : σ.Label), (σ.keptCandidates R v).Nonempty →
      ∑ p ∈ σ.keptCandidates R v, P R p ≠ 0) (s : V) :
    σ.forcedLaw P hPp s = G.derivationMeasure P hPp s := by
  classical
  refine MeasureTheory.Measure.ext_of_singleton fun τ => ?_
  have hmin' : ∀ C, (σ.toCountable).minimum C = 0 := fun C => by
    change Function.extend _ σ.minimum (fun _ => 0) C = 0
    rw [Function.extend_def]
    split_ifs
    · exact hmin _
    · rfl
  have hwid' : ∀ C, (σ.toCountable).width C = 1 := fun C => by
    change Function.extend _ σ.width (fun _ => 1) C = 1
    rw [Function.extend_def]
    split_ifs
    · exact hwid _
    · rfl
  rw [σ.forcedLaw_singleton_toCountable_of_isSubcriticalLaw hPp hPsub hkept τ,
    CountableSkeleton.Laps.DecoratedSkeleton.forcedLaw_spentSetting _ _ hmin' hwid' hsw,
    derivMass_toCountable hPp.1, SizeEquipartition.derivationMeasure_eq_tsum hPp hPsub,
    tsum_eq_single τ fun τ' h => Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr h) _,
    Set.indicator_of_mem (Set.mem_singleton τ)]

end Laps.DecoratedSkeleton

end PricedGrammars

end
