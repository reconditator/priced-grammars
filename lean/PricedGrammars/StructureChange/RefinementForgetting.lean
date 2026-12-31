/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.CorpusCodelength
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.StructureChange.Refinement
import PricedGrammars.Classical.NonnegMatrix.Lumping
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.StructureChange.BisimulationMergePricing
import PricedGrammars.StructureChange.CoarseningPricing

/-!
# Forgetting a law whose copies agree

Along a refinement `G'` of a grammar `G` (`GrammarCoarsening.Refinement`), a fine law `P'` is a row
of probabilities on the productions of `G'`. Its copies *agree* when, at every rule `R` of `G`,
every copy of `R` gives the same total to the fine productions lying over each production of `R`;
the common totals are the *forgotten rows* `f = forgetRows P'`. This file proves that forgetting is
then exact on laws: for `P'` proper, `f` is a proper law of `G`, subcritical exactly when `P'` is,
and, for `P'` proper and subcritical, forgetting carries the derivation law of `P'` from the fine
start onto the derivation law of `f` from the start, the fibre of every derivation `τ` having
probability `Π_{u ∈ τ} f(p_u | R_u)`.

The fibre identity is proved for any set of copies that contains the fine start and is closed
under the children of the productions the fine law uses, with agreement asked only there; this is
the form that reads a law whose visited copies agree.

## Main results

* `Coarsening.tsum_forget_eq_ofReal_prob` — along any coarsening, for nonnegative fine rows whose
  fibre totals are the nonnegative rows `f` at every copy of a set closed under the children of
  the productions the fine rows charge: the fine derivations forgetting to a coarse derivation
  carry, in total, its probability under `f`.
* `Refinement.isProperLaw_of_fiberCount_eq`, `Coarsening.isLumpingOf_meanMatrix_of_fiberCount_eq`,
  `Refinement.isSubcriticalLaw_iff_of_fiberCount_eq` — for fine rows whose fibre totals at every
  copy are rows `f` of `G` at its image: `f` is proper when the fine law is, the fine mean matrix
  lumps to that of `f`, and (nonnegative fine rows) the two are subcritical together.
* `Refinement.isProperLaw_forgetRows`, `Refinement.isSubcriticalLaw_forgetRows_iff` — the same for
  the forgotten rows of fine rows whose copies agree at every rule.
* `Refinement.rowsMeasure_fiber_of_closed`, `Refinement.map_forgetDerivation_rowsMeasure_of_closed`
  — for a proper subcritical fine law agreeing with nonnegative rows `f` on a closed set of
  copies containing the fine start: fibre masses are products of `f`, and, for `f` proper and
  subcritical, forgetting carries the fine law onto the law of `f`.
* `Refinement.forgetRows_law` — for a proper subcritical fine law whose copies agree at every
  rule: the forgotten rows are proper and subcritical and forgetting carries the law onto theirs.
* `Refinement.forgetRows_repricedOutput_law` — the same for the re-priced output of a gated closed
  share vector of the refinement, on either arm, at an admissible grammar.
* `Skeleton.arm_repricedMeasure_eq_rowsMeasure` — the law at a closed share vector on the
  arm chosen by a flag is the law of the rows of its re-priced output.

## Modeling decisions

* **Laws are rows, measured.** Every statement takes fine rows `P'` (in the applications the
  re-priced output of a share vector) and measures their derivation law; no row is formed from
  another. The forgotten rows `forgetRows P'` are the descent of the fibre totals; when the
  copies agree they are those totals.
* **Fibre sums in `ℝ≥0∞`.** The fibre identity is a `tsum` of `ENNReal.ofReal` probabilities over
  the countable type of fine derivations, so no summability side condition appears.
* **Closed sets of copies.** Agreement is asked on a set `D` of copies containing the fine start
  and closed under the children of the productions of positive fine mass; copies outside `D` are
  never reached with positive probability and are unconstrained.

## Scope

The push-forward identity needs the fine law proper and subcritical and the rows `f` proper and
subcritical; at a fine law that is not subcritical nothing is claimed. Agreement of the copies is a
hypothesis: when the copies disagree nothing is stated here about the forgotten law. The
spectral-radius identity uses that the rule map of a refinement is onto.

## Tags

refinement, forgetting, fibre, copies agree, forgotten rows, push-forward, lumping
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace GrammarCoarsening

namespace Coarsening

open Skeleton DerivationLaw

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V} {G' : Skeleton V'}

open Classical in
/-- **The fibre of a coarse derivation carries the product of the rows `f`.** Along a coarsening,
let the nonnegative fine rows `P'` have as fibre totals the nonnegative rows `f` of `G` at every
copy of a set `D` of fine rules closed under the children of the productions `P'` charges. Then,
from every copy in `D` of a rule, the fine derivations forgetting to a coarse derivation `t` have
total probability the probability of `t` under `f`. -/
theorem tsum_forget_eq_ofReal_prob (c : Coarsening G' G) {P' : G'.ProdFun}
    (hP' : ∀ R' (p' : G'.Production R'), 0 ≤ P' R' p') {f : G.ProdFun}
    (hf0 : ∀ R (p : G.Production R), 0 ≤ f R p) (D : V' → Prop)
    (hD : ∀ R', D R' → ∀ p' : G'.Production R', P' R' p' ≠ 0 → ∀ S', G'.mult R' p' S' ≠ 0 → D S')
    (hf : ∀ R', D R' → ∀ p, c.fiberCount P' R' p = f (c.vmap R') p) :
    ∀ {R : V} (t : G.Derivation R) (R' : V') (h : c.vmap R' = R), D R' →
      ∑' u : G'.Derivation R', (if relabel h (c.forget R' u) = t then
        ENNReal.ofReal (u.prob P') else 0) = ENNReal.ofReal (t.prob f) := by
  intro R t
  induction t with
  | @node R p ch ih =>
    intro R' h hDR
    subst h
    refine (tsum_derivation_offspring _
      (fun p' c' => if relabel rfl (c.forget R' (Derivation.node p' fun U k => c' ⟨U, k⟩)) =
          Derivation.node p ch
        then ENNReal.ofReal ((Derivation.node p' fun U k => c' ⟨U, k⟩).prob P') else 0)
      fun _ _ => rfl).trans ?_
    set K : ℝ≥0∞ := ∏ x : Σ S : V, Fin (G.mult (c.vmap R') p S),
      ENNReal.ofReal ((ch x.1 x.2).prob f) with hK
    have key : ∀ p' : G'.Production R',
        (∑' c' : (∀ x : (Σ U : V', Fin (G'.mult R' p' U)), G'.Derivation x.1),
          if relabel rfl (c.forget R' (Derivation.node p' fun U k => c' ⟨U, k⟩)) =
            Derivation.node p ch
          then ENNReal.ofReal ((Derivation.node p' fun U k => c' ⟨U, k⟩).prob P') else 0) =
        if c.emap R' p' = p then ENNReal.ofReal (P' R' p') * K else 0 := by
      intro p'
      by_cases he : c.emap R' p' = p
      · subst he
        rw [if_pos rfl]
        by_cases hz : P' R' p' = 0
        · rw [hz, ENNReal.ofReal_zero, zero_mul]
          refine ENNReal.tsum_eq_zero.mpr fun c' => ?_
          split_ifs
          · rw [Derivation.prob_node, hz, zero_mul, ENNReal.ofReal_zero]
          · rfl
        let e := c.ref R' p'
        let E := (Equiv.piCongrLeft (fun y : (Σ U : V', Fin (G'.mult R' p' U)) =>
          G'.Derivation y.1) e).symm
        let g : (∀ x : Σ S : V, Fin (G.mult (c.vmap R') (c.emap R' p') S),
            G'.Derivation (e x).1) → ℝ≥0∞ := fun x => ENNReal.ofReal (P' R' p') *
          ∏ o, (if relabel (c.ref_fst R' p' o) (c.forget (e o).1 (x o)) = ch o.1 o.2
            then ENNReal.ofReal ((x o).prob P') else 0)
        calc _ = ∑' c', g (E c') := tsum_congr fun c' => by
                simp only [g, E, Equiv.piCongrLeft_symm_apply]
                rw [← ReplicatingLaw.ite_forall_mul_prod]
                refine if_congr ?_ ?_ rfl
                · rw [relabel_rfl, forget_node]
                  constructor
                  · intro hh o
                    exact congrFun (congrFun (eq_of_heq (Derivation.node.inj hh).2) o.1) o.2
                  · intro hh
                    exact congrArg (Derivation.node _)
                      (funext fun S => funext fun i => hh ⟨S, i⟩)
                · rw [Derivation.prob_node, ENNReal.ofReal_mul (hP' _ _),
                    ENNReal.ofReal_prod_of_nonneg fun y _ => Derivation.prob_nonneg hP' _]
                  exact congrArg _ (Fintype.prod_equiv e _ _ fun _ => rfl).symm
          _ = ∑' x, g x := E.tsum_eq g
          _ = ENNReal.ofReal (P' R' p') * ∏ o, ∑' u : G'.Derivation (e o).1,
                (if relabel (c.ref_fst R' p' o) (c.forget (e o).1 u) = ch o.1 o.2
                  then ENNReal.ofReal (u.prob P') else 0) := by
              rw [ENNReal.tsum_mul_left]
              exact congrArg _ (ENNReal.tsum_pi_prod fun o u =>
                if relabel (c.ref_fst R' p' o) (c.forget (e o).1 u) = ch o.1 o.2
                  then ENNReal.ofReal (u.prob P') else 0)
          _ = _ := congrArg _ (Finset.prod_congr rfl fun o _ =>
                ih o.1 o.2 (e o).1 (c.ref_fst R' p' o)
                  (hD R' hDR p' hz _ (Fin.pos (e o).2).ne'))
      · rw [if_neg he]
        refine ENNReal.tsum_eq_zero.mpr fun c' => if_neg fun hh => he ?_
        rw [relabel_rfl, forget_node] at hh
        exact (Derivation.node.inj hh).1
    rw [Finset.sum_congr rfl fun p' _ => key p', ← Finset.sum_filter, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg fun p' _ => hP' _ _]
    have hfc := hf R' hDR p
    rw [fiberCount_eq] at hfc
    rw [hfc, Derivation.prob_node, ENNReal.ofReal_mul (hf0 _ _),
      ENNReal.ofReal_prod_of_nonneg fun y _ => Derivation.prob_nonneg hf0 _]

end Coarsening

namespace Refinement

open Skeleton DerivationLaw

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V} {G' : Skeleton V'}
  {s : V} {s' : V'}

/-- When the copies agree, the fibre total of the fine rows at every copy is the forgotten row. -/
theorem fiberCount_eq_forgetRows (r : Refinement G' s' G s) {P' : G'.ProdFun}
    (hagree : ∀ R, r.AgreesAt (r.fiberTotal P') R) (R' : V') (p : G.Production (r.vmap R')) :
    r.fiberCount P' R' p = r.forgetRows P' (r.vmap R') p := by
  obtain ⟨p', rfl⟩ := r.emap_surjective R' p
  rw [r.forgetRows_apply_of_agreesAt (hagree _) p', Coarsening.fiberTotal_apply]

/-- **Rows read off the fibre totals of a proper fine law are proper**: if the fibre totals of a
proper fine law at every copy are the rows `f` of `G` at its image, `f` is a proper law. -/
theorem isProperLaw_of_fiberCount_eq (r : Refinement G' s' G s) {P' : G'.ProdFun}
    (hP' : G'.IsProperLaw P') {f : G.ProdFun}
    (hf : ∀ R' (p : G.Production (r.vmap R')), r.fiberCount P' R' p = f (r.vmap R') p) :
    G.IsProperLaw f := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · obtain ⟨R', rfl⟩ := r.vmap_surjective R
    rw [← hf, Coarsening.fiberCount_eq]
    exact Finset.sum_nonneg fun q _ => hP'.1 _ _
  · obtain ⟨R', rfl⟩ := r.vmap_surjective R
    have h := r.sum_mul_emap_eq_sum_fiberCount_mul P' R' fun _ => 1
    simp only [mul_one] at h
    simp_rw [← hf, ← h]
    exact hP'.2 R'

/-- **The forgotten rows of a proper fine law whose copies agree are proper.** -/
theorem isProperLaw_forgetRows (r : Refinement G' s' G s) {P' : G'.ProdFun}
    (hP' : G'.IsProperLaw P') (hagree : ∀ R, r.AgreesAt (r.fiberTotal P') R) :
    G.IsProperLaw (r.forgetRows P') :=
  r.isProperLaw_of_fiberCount_eq hP' (r.fiberCount_eq_forgetRows hagree)

end Refinement

namespace Coarsening

open Skeleton

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V} {G' : Skeleton V'}

/-- **The fine mean matrix lumps to the mean matrix of the fibre totals**: if the fibre totals of
fine rows at every copy are the rows `f` at its image, the row of the mean matrix of `f` at the
image of a fine rule is the row of the fine mean matrix with its columns summed over the
copies. -/
theorem isLumpingOf_meanMatrix_of_fiberCount_eq [DecidableEq V] (c : Coarsening G' G)
    {P' : G'.ProdFun} {f : G.ProdFun}
    (hf : ∀ R' (p : G.Production (c.vmap R')), c.fiberCount P' R' p = f (c.vmap R') p) :
    Merge.IsLumpingOf c.vmap (G'.meanMatrix P') (G.meanMatrix f) := by
  intro R' B
  rw [Merge.lumpColumns_apply, Skeleton.meanMatrix_apply]
  simp_rw [Skeleton.meanMatrix_apply]
  rw [Finset.sum_comm]
  have hfib : ∀ p' : G'.Production R',
      ∑ S' ∈ Finset.univ.filter (fun S' => c.vmap S' = B), (G'.mult R' p' S' : ℝ) =
        G.mult (c.vmap R') (c.emap R' p') B := by
    intro p'
    have h := c.sum_mult_comp_vmap R' p' (fun S => if S = B then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rw [Finset.sum_filter]
    exact h
  simp_rw [← Finset.mul_sum, hfib]
  rw [c.sum_mul_emap_eq_sum_fiberCount_mul P' R' fun p => (G.mult (c.vmap R') p B : ℝ)]
  simp_rw [hf]

end Coarsening

namespace Refinement

open Skeleton DerivationLaw

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V} {G' : Skeleton V'}
  {s : V} {s' : V'}

/-- **Rows read off the fibre totals are subcritical together with the fine rows**: for nonnegative
fine rows whose fibre totals at every copy are the rows `f` at its image, `f` is subcritical exactly
when the fine rows are. -/
theorem isSubcriticalLaw_iff_of_fiberCount_eq [DecidableEq V] [DecidableEq V']
    (r : Refinement G' s' G s) {P' : G'.ProdFun} (hP' : ∀ R' (p' : G'.Production R'), 0 ≤ P' R' p')
    {f : G.ProdFun}
    (hf : ∀ R' (p : G.Production (r.vmap R')), r.fiberCount P' R' p = f (r.vmap R') p) :
    G.IsSubcriticalLaw f ↔ G'.IsSubcriticalLaw P' := by
  unfold Skeleton.IsSubcriticalLaw
  rw [Matrix.spectralRadius_eq_of_lumping r.vmap_surjective (G'.meanMatrix_nonneg hP')
    (Merge.isLumpingOf_iff.1 (r.isLumpingOf_meanMatrix_of_fiberCount_eq hf))]

/-- **The forgotten rows are subcritical exactly when the fine rows are**, for nonnegative fine rows
whose copies agree. -/
theorem isSubcriticalLaw_forgetRows_iff [DecidableEq V] [DecidableEq V']
    (r : Refinement G' s' G s) {P' : G'.ProdFun} (hP' : ∀ R' (p' : G'.Production R'), 0 ≤ P' R' p')
    (hagree : ∀ R, r.AgreesAt (r.fiberTotal P') R) :
    G.IsSubcriticalLaw (r.forgetRows P') ↔ G'.IsSubcriticalLaw P' :=
  r.isSubcriticalLaw_iff_of_fiberCount_eq hP' (r.fiberCount_eq_forgetRows hagree)

/-- **The fibre of a derivation carries the product of the rows `f`**, for nonnegative rows `f` of
`G` and a proper subcritical fine law whose fibre totals are `f` at every copy of a set of copies
containing the fine start and closed under the children of the productions the fine law uses. -/
theorem rowsMeasure_fiber_of_closed [DecidableEq V'] (r : Refinement G' s' G s) {P' : G'.ProdFun}
    (hP' : G'.IsProperLaw P') (hsub' : G'.IsSubcriticalLaw P') {f : G.ProdFun}
    (hf0 : ∀ R (p : G.Production R), 0 ≤ f R p) (D : V' → Prop) (hs' : D s')
    (hD : ∀ R', D R' → ∀ p' : G'.Production R', P' R' p' ≠ 0 → ∀ S', G'.mult R' p' S' ≠ 0 → D S')
    (hf : ∀ R', D R' → ∀ p, r.fiberCount P' R' p = f (r.vmap R') p) (τ : G.Derivation s) :
    G'.rowsMeasure P' s' (r.fiber τ) = ENNReal.ofReal (τ.prob f) := by
  classical
  rw [← MeasureTheory.Measure.tsum_indicator_apply_singleton _ _ (MeasurableSet.of_discrete),
    ← r.tsum_forget_eq_ofReal_prob hP'.1 hf0 D hD hf τ s' r.vmap_start hs']
  refine tsum_congr fun u => ?_
  rw [rowsMeasure_of_isProperLaw _ _ _ hP', Set.indicator_apply,
    RootConditioning.derivationMeasure_singleton _ hP' hsub']
  rfl

/-- **Forgetting carries the fine law onto the law of the rows `f`**, for proper subcritical rows
`f` of `G` and a proper subcritical fine law whose fibre totals are `f` at every copy of a set of
copies containing the fine start and closed under the children of the productions the fine law uses.
-/
theorem map_forgetDerivation_rowsMeasure_of_closed [DecidableEq V] [DecidableEq V']
    (r : Refinement G' s' G s) {P' : G'.ProdFun} (hP' : G'.IsProperLaw P')
    (hsub' : G'.IsSubcriticalLaw P') {f : G.ProdFun} (hf : G.IsProperLaw f)
    (hfsub : G.IsSubcriticalLaw f) (D : V' → Prop) (hs' : D s')
    (hD : ∀ R', D R' → ∀ p' : G'.Production R', P' R' p' ≠ 0 → ∀ S', G'.mult R' p' S' ≠ 0 → D S')
    (hfD : ∀ R', D R' → ∀ p, r.fiberCount P' R' p = f (r.vmap R') p) :
    (G'.rowsMeasure P' s').map r.forgetDerivation = G.rowsMeasure f s := by
  refine Measure.ext_of_singleton fun τ => ?_
  rw [Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete),
    rowsMeasure_of_isProperLaw _ _ _ hf, RootConditioning.derivationMeasure_singleton _ hf hfsub]
  exact r.rowsMeasure_fiber_of_closed hP' hsub' hf.1 D hs' hD hfD τ

/-- **Forgetting a law whose copies agree** (a proper subcritical fine law): its forgotten rows are
a proper subcritical law, forgetting carries the fine law onto theirs, and the fibre of every
derivation has the probability of the derivation under the forgotten rows. -/
theorem forgetRows_law [DecidableEq V] [DecidableEq V'] (r : Refinement G' s' G s)
    {P' : G'.ProdFun} (hP' : G'.IsProperLaw P') (hsub' : G'.IsSubcriticalLaw P')
    (hagree : ∀ R, r.AgreesAt (r.fiberTotal P') R) :
    G.IsProperLaw (r.forgetRows P') ∧ G.IsSubcriticalLaw (r.forgetRows P') ∧
      (G'.rowsMeasure P' s').map r.forgetDerivation = G.rowsMeasure (r.forgetRows P') s ∧
      ∀ τ : G.Derivation s, G'.rowsMeasure P' s' (r.fiber τ) =
        ENNReal.ofReal (τ.prob (r.forgetRows P')) := by
  have hf := r.isProperLaw_forgetRows hP' hagree
  have hfsub := (r.isSubcriticalLaw_forgetRows_iff hP'.1 hagree).2 hsub'
  have hD : ∀ R', (fun _ => True) R' → ∀ p' : G'.Production R', P' R' p' ≠ 0 → ∀ S',
      G'.mult R' p' S' ≠ 0 → (fun _ => True) S' := fun _ _ _ _ _ _ => trivial
  have hfD : ∀ R', (fun _ => True) R' → ∀ p, r.fiberCount P' R' p = r.forgetRows P' (r.vmap R') p :=
    fun R' _ p => r.fiberCount_eq_forgetRows hagree R' p
  exact ⟨hf, hfsub,
    r.map_forgetDerivation_rowsMeasure_of_closed hP' hsub' hf hfsub _ trivial hD hfD,
    r.rowsMeasure_fiber_of_closed hP' hsub' hf.1 _ trivial hD hfD⟩

end Refinement

end GrammarCoarsening

end PricedGrammars

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The law at a closed share vector on the priced skeleton chosen by a flag is the law of the
rows of its re-priced output. -/
theorem arm_repricedMeasure_eq_rowsMeasure (G : Skeleton V) (cut : Bool) (γ m : G.ProdFun)
    (s : V) : (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s) =
      G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s := by
  cases cut <;> rfl

end PricedGrammars.Skeleton

namespace PricedGrammars.GrammarCoarsening.Refinement
open Skeleton
variable {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
  {G : Skeleton V} {G' : Skeleton V'} {s : V} {s' : V'}

/-- **Forgetting the law of a gated closed share vector whose copies agree**, on either arm of
the refinement at an admissible grammar: the forgotten rows of its re-priced output are a proper
subcritical law of `G`, forgetting carries the law at the share vector onto the law of these
rows, and the fibre of every derivation has its probability under them. -/
theorem forgetRows_repricedOutput_law (r : Refinement G' s' G s) {γ' : G'.ProdFun}
    (hadm' : G'.IsAdmissibleGrammar s' γ') (cut' : Bool) {m' : G'.ProdFun}
    (hm' : (G'.cutIf cut').IsGatedClosedShare m')
    (hagree : ∀ R, r.AgreesAt (r.fiberTotal ((G'.cutIf cut').repricedOutput γ' m')) R) :
    G.IsProperLaw (r.forgetRows ((G'.cutIf cut').repricedOutput γ' m')) ∧
    G.IsSubcriticalLaw (r.forgetRows ((G'.cutIf cut').repricedOutput γ' m')) ∧
    (bif cut' then G'.cutRepricedMeasure γ' m' s' else G'.repricedMeasure γ' m' s').map
        r.forgetDerivation =
      G.rowsMeasure (r.forgetRows ((G'.cutIf cut').repricedOutput γ' m')) s ∧
    ∀ τ : G.Derivation s,
      (bif cut' then G'.cutRepricedMeasure γ' m' s' else G'.repricedMeasure γ' m' s') (r.fiber τ) =
        ENNReal.ofReal (τ.prob (r.forgetRows ((G'.cutIf cut').repricedOutput γ' m'))) := by
  obtain ⟨_, _, hP, _, hsub⟩ := G'.repricedOutput_pricing_of_isGatedClosedShare hadm' cut' hm'
  rw [arm_repricedMeasure_eq_rowsMeasure]
  exact r.forgetRows_law hP hsub hagree

end PricedGrammars.GrammarCoarsening.Refinement
