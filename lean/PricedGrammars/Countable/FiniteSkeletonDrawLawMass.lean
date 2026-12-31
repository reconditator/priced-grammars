/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeletonDrawLaw
public import PricedGrammars.Countable.NarrowDrawLaw
public import PricedGrammars.StructureChange.ReplicatingLaw
import PricedGrammars.Countable.DrawLaw
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.StructureChange.LabeledCopyMixture
import PricedGrammars.StructureChange.LabeledCopyTotals

/-!
# The finite draw law through the countable rooted labelled copy

Let `G` be a finite skeleton, `Φ R` a finite nonempty value set at every rule, `s` a start, `π` a
real start law on `Φ s` and `ω` a weight table on the finite rooted labelled copy
(`LabeledCopy.IsWeightTableOn`: nonnegative, its root row `π`). The finite draw law
(`LabeledCopy.drawLaw`) is the image under forgetting of the derivation measure, from the root, of
the named law of `ω` on its live part, which is formed when the root derives within the productions
of positive weight (`hr`). On the countable side, let `ω'` be a table on the rooted labelled copy of
the countable skeleton of `G` that reads `ω`: its root row is `π` read in `[0, ∞]`
(`CountableSkeleton.LabeledCopy.IsWeightTableOn`), and at every replicated production it is the
value of `ω` read in `[0, ∞]` (through `ReplicatingDuplication.toRootedCopyProductionEquiv`);
`LabeledCopy.toCountableTable` is one such table. This module proves that, where the finite draw law
is a probability law (a formed live part, its named law proper and subcritical), it gives every
derivation `τ` of `G` the mass of the countable formula: the total weight under `ω'` of the
derivations of the countable copy from the root that forget to `τ`, divided by the countable tree
total at the root; that this is the countable narrowed draw law
(`CountableSkeleton.LabeledCopy.drawLawN`) of `LabeledCopy.toCountableTable` at `τ`, with no
hypothesis on the countable tree totals.

## Main results

* `LabeledCopy.fiberMass_toCountable` — the countable fibre mass of a derivation at a value is the
  finite fibre mass of the values of `ω` below the root, read in `[0, ∞]`.
* `LabeledCopy.extinctionVector_some_toCountable`,
  `LabeledCopy.extinctionVector_none_toCountable` — the countable tree totals of `ω'` are the
  finite tree totals of `ω`, at every copy and at the root.
* `LabeledCopy.drawLaw_singleton_eq_fiberMass_toCountable`,
  `LabeledCopy.drawLaw_singleton_toCountable` — at a formed live part with a proper subcritical
  named law, the finite draw law of `{τ}` is
  `Σ_a π(a)·(countable fibre mass of τ at a) / Z_ω'(root)`, and equally the sum over the
  derivations of the countable copy forgetting to `τ` of their weight over `Z_ω'(root)`.
* `LabeledCopy.drawLaw_singleton_toCountableN` — under the same hypotheses, the finite draw law of
  `{τ}` is the countable narrowed draw law of `LabeledCopy.toCountableTable` at `τ` read on the
  countable skeleton; the tree total at the root, nonzero and finite, is derived.
* `LabeledCopy.drawLaw_singleton_toCountableTable` — the sum form at
  `LabeledCopy.toCountableTable`.

## Modeling decisions

* **The countable table is a hypothesis in the general forms.** `ω'` is any table on the countable
  copy that reads `ω` (two hypotheses, one at the root and one at the copies);
  `LabeledCopy.toCountableTable` satisfies both (`LabeledCopy.toCountableTable_none`).
* **The narrowed draw law needs nothing more.** `CountableSkeleton.LabeledCopy.drawLawN` takes the
  countable tree total at the root nonzero and finite. Both follow from the finite hypotheses: the
  first from the formation of the live part (`LabeledCopy.isMaskProductive_support_iff_canFinish`),
  the second from the proper named law
  (`LabeledCopy.extinctionVector_toCountableTable_none_ne_top`).
* **Through fibre masses.** The two sides are joined through fibre masses, which sum over the
  value tuples of a production and multiply over its child occurrences; they do not depend on how
  either side numbers repeated references to one copy.
* **Nothing is formed.** `π` and `ω` are read in `[0, ∞]`; the draw laws are read, not built.

## Scope

The derivation maps of the two forgetting operations are not compared, and the finite and
countable live parts are not compared as skeletons here (`LabeledCopy.toCountableNarrowPartIso`
does that). A named law that is not proper, or one that is not subcritical (where the finite draw
law is by definition the zero measure), stays on the finite road. The general statements hold for
every table that reads `ω`. This module joins the point masses of the finite draw law and the
narrowed draw law.

## Tags

draw law, narrowed draw law, rooted labelled copy, weight table, fibre mass, tree total, finite
skeleton, countable skeleton
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace PricedGrammars

namespace LabeledCopy

open Skeleton ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Φ : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] {s : V} {π : Φ s → ℝ}
  {ω : (rootedCopy G Φ s).ProdFun}

variable {ω' : ∀ x,
    (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).Production x → ℝ≥0∞}

/-- **The fibre masses agree**: for a weight table `ω` on the finite rooted labelled copy and a
table `ω'` on the countable rooted labelled copy that is `ω` read in `[0, ∞]` at every replicated
production, the countable fibre mass under `ω'` of a derivation `τ` of `G` at a value `a` is the
finite fibre mass of `τ` at `a` under the values of `ω` below the root, read in `[0, ∞]`. -/
theorem fiberMass_toCountable (hω : IsWeightTableOn G Φ s π ω)
    (hcopy : ∀ x (e : (replicateGraph G Φ).Production x),
      ω' (some x) (toRootedCopyProductionEquiv Φ s (some x) e) = ENNReal.ofReal (ω (some x) e))
    {R : V} (τ : G.Derivation R) (a : Φ R) :
    CountableSkeleton.LabeledCopy.fiberMass s ω' (τ.toCountable) a =
      ENNReal.ofReal (ReplicatingAnnotation.fiberMass (fun x e => ω (some x) e) τ a) := by
  have hμ : ∀ x (e : (replicateGraph G Φ).Production x), 0 ≤ ω (some x) e :=
    fun x e => hω.nonneg (some x) e
  induction τ with
  | node p ch ih =>
    rw [Derivation.toCountable_node, CountableSkeleton.LabeledCopy.fiberMass_node,
      ReplicatingAnnotation.fiberMass.eq_1]
    refine Eq.trans ?_ (ENNReal.ofReal_sum_of_nonneg fun c _ =>
      mul_nonneg (hμ _ _) (Finset.prod_nonneg fun o _ => fiberMass_nonneg hμ _ _)).symm
    refine ((toCountableValueTupleEquiv Φ p).tsum_eq _).symm.trans ((tsum_fintype _).trans ?_)
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Eq.trans ?_ (ENNReal.ofReal_mul (hμ _ _)).symm
    refine congrArg₂ (· * ·) ?_ ?_
    · have h1 := hcopy ⟨_, a⟩ ⟨p, c⟩
      exact h1
    refine (Equiv.prod_comp (G.toCountableRefEquiv p) _).symm.trans ?_
    refine Eq.trans ?_ (ENNReal.ofReal_prod_of_nonneg fun o _ => fiberMass_nonneg hμ _ _).symm
    exact Finset.prod_congr rfl fun o _ => ih o.1 o.2 (c o)

/-- **The tree totals below the root agree**: for a weight table `ω` on the finite rooted labelled
copy and a table `ω'` on the countable copy that is `ω` read in `[0, ∞]` at every replicated
production, the countable tree total of `ω'` at a copy `x` is the finite tree total of `ω` at
`x`. -/
theorem extinctionVector_some_toCountable (hω : IsWeightTableOn G Φ s π ω)
    (hcopy : ∀ x (e : (replicateGraph G Φ).Production x),
      ω' (some x) (toRootedCopyProductionEquiv Φ s (some x) e) = ENNReal.ofReal (ω (some x) e))
    (x : Σ R : V, Φ R) :
    (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).extinctionVector
        ω' (some x) = NamedLaw.treeTotal ω (some x) := by
  obtain ⟨R, a⟩ := x
  have hμ : ∀ x (e : (replicateGraph G Φ).Production x), 0 ≤ ω (some x) e :=
    fun x e => hω.nonneg (some x) e
  have hpart : NamedLaw.treeTotal ω (some ⟨R, a⟩) =
      NamedLaw.treeTotal (G := replicateGraph G Φ) (fun x e => ω (some x) e) ⟨R, a⟩ := by
    conv_lhs => rw [eq_rootTable_of_isWeightTableOn hω]
    exact treeTotal_rootTable_some G Φ s π hμ _
  rw [CountableSkeleton.LabeledCopy.extinctionVector_rootedCopy_some,
    ← (G.toCountableDerivation R).tsum_eq]
  simp only [toCountableDerivation_apply, fiberMass_toCountable hω hcopy]
  rw [hpart, NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hμ]
  have h := ReplicatingAnnotation.tsum_eraseValues_mul hμ a (fun _ => 1)
  simpa using h.symm

/-- **The tree totals at the root agree**: for a weight table `ω` on the finite rooted labelled
copy, and a table `ω'` on the countable copy that is `ω` read in `[0, ∞]` at every replicated
production and `π` read in `[0, ∞]` at the root, the countable tree total of `ω'` at the root is
the finite tree total of `ω` at the root. -/
theorem extinctionVector_none_toCountable (hω : IsWeightTableOn G Φ s π ω)
    (hcopy : ∀ x (e : (replicateGraph G Φ).Production x),
      ω' (some x) (toRootedCopyProductionEquiv Φ s (some x) e) = ENNReal.ofReal (ω (some x) e))
    (hroot : CountableSkeleton.LabeledCopy.IsWeightTableOn Φ s (fun a => ENNReal.ofReal (π a))
      ω') :
    (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).extinctionVector
        ω' none = NamedLaw.treeTotal ω none := by
  rw [CountableSkeleton.LabeledCopy.extinctionVector_rootedCopy_none,
    treeTotal_root G Φ s π hω, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [extinctionVector_some_toCountable hω hcopy, hroot a]

open Classical in
/-- **The finite draw law through the countable fibre masses**: on a finite skeleton, for a weight
table `ω` on the rooted labelled copy at a start law `π` whose live part is formed and whose named
law there is proper and subcritical, and a table `ω'` on the countable rooted labelled copy that
reads `ω` (`π` in `[0, ∞]` at the root, `ω` in `[0, ∞]` at the replicated productions), the draw law
gives a derivation `τ` of `G` the mass `Σ_a π(a)·(fibre mass of τ at a under ω') / Z_ω'(root)`: the
countable draw law's fibre formula. -/
theorem drawLaw_singleton_eq_fiberMass_toCountable (hω : IsWeightTableOn G Φ s π ω)
    (hcopy : ∀ x (e : (replicateGraph G Φ).Production x),
      ω' (some x) (toRootedCopyProductionEquiv Φ s (some x) e) = ENNReal.ofReal (ω (some x) e))
    (hroot : CountableSkeleton.LabeledCopy.IsWeightTableOn Φ s (fun a => ENNReal.ofReal (π a))
      ω')
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (hQ : (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr))
    (hsub : (livePart G Φ s ω hr).IsSubcriticalLaw (liveRows G Φ s ω hr)) (τ : G.Derivation s) :
    drawLaw G Φ s ω hr hQ {τ} =
      (∑' a : Φ s, ω' none (ULift.up a) *
          CountableSkeleton.LabeledCopy.fiberMass s ω'
            (τ.toCountable) a) /
        (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).extinctionVector
          ω' none := by
  have hμ : ∀ x (e : (replicateGraph G Φ).Production x), 0 ≤ ω (some x) e :=
    fun x e => hω.nonneg (some x) e
  have hZ : NamedLaw.treeTotal (liveTable G Φ s ω hr) (liveStart G Φ s ω hr) =
      NamedLaw.treeTotal ω none :=
    treeTotal_liveTable_liveStart G Φ s ω hr
  obtain ⟨hZ0, hZt⟩ := treeTotal_liveTable_ne_zero_ne_top hQ (liveStart G Φ s ω hr)
  rw [hZ] at hZ0 hZt
  rw [extinctionVector_none_toCountable hω hcopy hroot, drawLaw_singleton G Φ s ω hr hQ hsub τ]
  have hterm : ∀ t : (livePart G Φ s ω hr).Derivation (liveStart G Φ s ω hr),
      (if liveForget G Φ s ω hr t = τ then ENNReal.ofReal (t.prob (liveRows G Φ s ω hr))
        else 0) =
      (if forget G Φ s (liveLift G Φ s ω hr t) = τ then 1 else 0) *
        ENNReal.ofReal (t.prob (liveTable G Φ s ω hr)) * (NamedLaw.treeTotal ω none)⁻¹ := by
    intro t
    rw [prob_liveRows_eq_div hQ, hZ,
      ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hZ0 hZt), ENNReal.ofReal_toReal hZt,
      div_eq_mul_inv]
    change (if forget G Φ s (liveLift G Φ s ω hr t) = τ then _ else 0) = _
    split_ifs <;> simp
  rw [tsum_congr hterm, ENNReal.tsum_mul_right, div_eq_mul_inv,
    tsum_liveLift G Φ s ω hω.nonneg hr
      (fun T => if forget G Φ s T = τ then 1 else 0), tsum_rootedCopy G Φ s]
  congr 1
  simp only [forget_rootNode, prob_rootNode_of_isWeightTableOn hω]
  have hinner : ∀ a : Φ s,
      ∑' u : (replicateGraph G Φ).Derivation (startTarget Φ s a),
        (if (eraseValues u : G.Derivation s) = τ then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (π a * u.prob (fun x e => ω (some x) e)) =
      ENNReal.ofReal (π a) *
        ENNReal.ofReal (ReplicatingAnnotation.fiberMass (fun x e => ω (some x) e) τ a) := by
    intro a
    have hπa : 0 ≤ π a := (hω.root_eq a) ▸ hω.nonneg none a
    rw [← tsum_fiber_eq_fiberMass hμ τ a, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [ENNReal.ofReal_mul hπa]
    split_ifs <;> simp only [one_mul, zero_mul, mul_zero] <;> first | rfl | contradiction
  refine (Fintype.sum_congr _ _ hinner).trans ?_
  rw [tsum_fintype]
  simp only [fiberMass_toCountable hω hcopy,
    show ∀ a, ω' none (ULift.up a) = ENNReal.ofReal (π a) from hroot]

open Classical in
/-- **The finite draw law is the countable draw law's formula**: on a finite skeleton, for a weight
table `ω` on the rooted labelled copy at a start law `π` whose live part is formed and whose named
law there is proper and subcritical, and a table `ω'` on the countable rooted labelled copy that
reads `ω`, the draw law gives a derivation `τ` of `G` the total weight `Σ Π_{u∈τ'} ω'(p_u)` of the
derivations `τ'` of the countable copy from the root that forget to `τ`, divided by the countable
tree total of `ω'` at the root. -/
theorem drawLaw_singleton_toCountable (hω : IsWeightTableOn G Φ s π ω)
    (hcopy : ∀ x (e : (replicateGraph G Φ).Production x),
      ω' (some x) (toRootedCopyProductionEquiv Φ s (some x) e) = ENNReal.ofReal (ω (some x) e))
    (hroot : CountableSkeleton.LabeledCopy.IsWeightTableOn Φ s (fun a => ENNReal.ofReal (π a))
      ω')
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (hQ : (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr))
    (hsub : (livePart G Φ s ω hr).IsSubcriticalLaw (liveRows G Φ s ω hr)) (τ : G.Derivation s) :
    drawLaw G Φ s ω hr hQ {τ} =
      ∑' τ' : (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).Derivation
          none,
        if CountableSkeleton.LabeledCopy.forget s τ' = τ.toCountable then
          (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).derivMass
              ω' τ' /
            (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton)
              Φ s).extinctionVector ω' none
        else 0 := by
  rw [drawLaw_singleton_eq_fiberMass_toCountable hω hcopy hroot hr hQ hsub,
    ← CountableSkeleton.LabeledCopy.tsum_fiber_none_eq, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ' => ?_
  split_ifs <;> simp [div_eq_mul_inv]

/-! ### At the countable table of the weight table -/

/-- **The countable tree total at the root is finite** for the countable table of a weight table
whose live part is formed with a proper named law there. -/
theorem extinctionVector_toCountableTable_none_ne_top (hω : IsWeightTableOn G Φ s π ω)
    {hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none}
    (hQ : (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr)) :
    (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).extinctionVector
      (toCountableTable Φ s ω) none ≠ ⊤ := by
  rw [extinctionVector_none_toCountable hω
      (fun x e => toCountableTable_toCountableProduction (some x)
        (e : (rootedCopy G Φ s).Production (some x)))
      (fun a => toCountableTable_none hω a)]
  have hZ : NamedLaw.treeTotal (liveTable G Φ s ω hr) (liveStart G Φ s ω hr) =
      NamedLaw.treeTotal ω none :=
    treeTotal_liveTable_liveStart G Φ s ω hr
  rw [← hZ]
  exact (treeTotal_liveTable_ne_zero_ne_top hQ (liveStart G Φ s ω hr)).2

/-- **The finite draw law is the countable narrowed draw law** at the image of a derivation: for a
weight table `ω` on the finite rooted labelled copy whose live part is formed, with the named law
there proper and subcritical, the finite draw law gives every derivation `τ` of `G` the mass the
narrowed draw law of `LabeledCopy.toCountableTable` gives `τ` read on the countable skeleton. The
countable tree total at the root is nonzero (the formation of the live part) and finite (the
proper named law); no hypothesis bears on any other copy. -/
theorem drawLaw_singleton_toCountableN (hω : IsWeightTableOn G Φ s π ω)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (hQ : (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr))
    (hsub : (livePart G Φ s ω hr).IsSubcriticalLaw (liveRows G Φ s ω hr)) (τ : G.Derivation s) :
    drawLaw G Φ s ω hr hQ {τ} =
      CountableSkeleton.LabeledCopy.drawLawN Φ s (toCountableTable Φ s ω)
        ((isMaskProductive_support_iff_canFinish ω none).1 hr)
        (extinctionVector_toCountableTable_none_ne_top hω hQ) (τ.toCountable) := by
  rw [drawLaw_singleton_eq_fiberMass_toCountable hω
      (fun x e => toCountableTable_toCountableProduction (some x)
        (e : (rootedCopy G Φ s).Production (some x)))
      (fun a => toCountableTable_none hω a) hr hQ hsub,
    CountableSkeleton.LabeledCopy.drawLawN_apply_eq_fiberMass]

open Classical in
/-- **The finite draw law at the countable table of a weight table**: on a finite skeleton, for a
weight table `ω` on the rooted labelled copy at a start law `π` whose live part is formed and whose
named law there is proper and subcritical, the draw law gives a derivation `τ` of `G` the total
weight under `LabeledCopy.toCountableTable` (`ω` read in `[0, ∞]`) of the derivations of the
countable rooted labelled copy from the root that forget to `τ`, divided by the countable tree total
of that table at the root. -/
theorem drawLaw_singleton_toCountableTable (hω : IsWeightTableOn G Φ s π ω)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (hQ : (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr))
    (hsub : (livePart G Φ s ω hr).IsSubcriticalLaw (liveRows G Φ s ω hr)) (τ : G.Derivation s) :
    drawLaw G Φ s ω hr hQ {τ} =
      ∑' τ' : (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).Derivation
          none,
        if CountableSkeleton.LabeledCopy.forget s τ' = τ.toCountable then
          (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).derivMass
              (toCountableTable Φ s ω) τ' /
            (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton)
              Φ s).extinctionVector (toCountableTable Φ s ω) none
        else 0 :=
  drawLaw_singleton_toCountable hω
    (fun x e => toCountableTable_toCountableProduction (some x)
      (e : (rootedCopy G Φ s).Production (some x)))
    (fun a => toCountableTable_none hω a) hr hQ hsub τ

end LabeledCopy

end PricedGrammars

end
