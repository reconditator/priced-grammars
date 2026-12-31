/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.StructureChange.ForgetShares
public import PricedGrammars.StructureChange.ReplicatingPricing
import PricedGrammars.Classical.NonnegMatrix.Lumping
import PricedGrammars.StructureChange.BisimulationMergePricing
import PricedGrammars.StructureChange.BisimulationMergeTransport
import PricedGrammars.StructureChange.CoarseningPricing

/-!
# Refinements: forgetting onto a grammar, fibres, and the uniform refinement

A *refinement* of a grammar `G` with start `s` is a grammar `G'` with start `s'` together with a
coarsening onto `G` (`GrammarCoarsening.Coarsening`: rules to rules, each fine rule's productions to
the productions of its image, references matched bijectively and respecting the rule map) that
is onto at every level and whose only fine rule over `s` is `s'`. The rules over a rule `R` are
its *copies*. Forgetting relabels a derivation of `G'` from `s'` node by node into a derivation
of `G` from `s` of the same shape; the *fibre* of a derivation `τ` of `G` is the set of fine
derivations forgotten to `τ`, and the *fibre observation* of a partial observation of `G` is its
preimage.

The *uniform refinement* of rows `Q` of `G` gives every production of a copy `R'` over a production
`p` of `R` the mass `Q(p | R) / k`, where `k` is the number of productions of `R'` over `p`; it is
the assignment `GrammarCoarsening.Coarsening.spreadRows`. This file proves that it is proper when
`Q` is, positive exactly where `Q` is, and, for nonnegative `Q`, has the spectral radius of `Q` (so
it is subcritical exactly when `Q` is), and that its copies agree with forgotten row `Q`.

## Main definitions

* `GrammarCoarsening.Refinement` — a coarsening onto `G` with onto rule and production maps and a
  single fine rule over the start.
* `GrammarCoarsening.Refinement.forgetDerivation` — forgetting a derivation from the fine start.
* `GrammarCoarsening.Refinement.fiber` — the fibre of a derivation of `G` from `s`.
* `GrammarCoarsening.Refinement.fiberObservation`, `GrammarCoarsening.Refinement.fiberData` — the
  fibre observation of a partial observation, and fibre data of observation data (same weights).
* `GrammarCoarsening.Coarsening.prodFiberTotal` — the total of a fine production function over
  every fine production (at every copy) lying over a coarse production.
* `ReplicatingAnnotation.eraseRefinement` — the annotation by values, as a refinement, when the
  start carries a single value.
* `ReplicatingAnnotation.mapValuesRefinement` — forgetting some of the values, as a refinement of
  one annotation by another, when the maps to the values kept are onto and the start's value is the
  only one over its image.
* `Skeleton.duplicationRefinement` — copying a rule other than the start whole, as a
  refinement.

## Main results

* `Refinement.forgetDerivation_surjective` — forgetting is onto; `Refinement.fiber_nonempty` —
  every fibre is nonempty; `Refinement.fiber_disjoint` — fibres of distinct derivations are
  disjoint; `Refinement.preimage_eq_iUnion_fiber` — the preimage of a set of derivations is the
  union of their fibres; `Refinement.nodeCount_forgetDerivation` — forgetting keeps the node count.
* `Coarsening.spreadRows_pos_iff` — the uniform refinement is positive at a fine production exactly
  where `Q` is positive at its image (no hypothesis); `Coarsening.isPositiveLaw_spreadRows`.
* `Coarsening.sum_spreadRows_mul`, `Coarsening.isProperLaw_spreadRows` — along onto production
  maps, row sums are carried and a proper `Q` has a proper uniform refinement.
* `Coarsening.isLumpingOf_meanMatrix_spreadRows` — along onto production maps the mean matrix of
  the uniform refinement lumps to that of `Q`;
  `Coarsening.spectralRadius_meanMatrix_spreadRows`, `Coarsening.isSubcriticalLaw_spreadRows_iff`
  — along an onto rule map as well and for nonnegative `Q`, the two spectral radii are equal, so
  the uniform refinement is subcritical exactly when `Q` is.
* `Coarsening.agreesAt_fiberTotal_spreadRows` — the copies of every rule agree on the fibre totals
  of a uniform refinement (no hypothesis); `Refinement.spreadRows_theory` — for proper subcritical
  `Q`, the uniform refinement along a refinement is proper and subcritical, its copies agree, and
  its forgotten rows are `Q`.
* `Coarsening.prodCount_forget_eq_prodFiberTotal`, `Coarsening.sum_prodFiberTotal` — the uses of a
  coarse production by a forgotten derivation are the fibre total of the fine uses; summed over a
  rule's productions, a fibre total is the total over the copies of the rule.
* `ReplicatingAnnotation.exists_refinement_mapValues` — when the start has a single value and the
  maps to the values kept are onto, forgetting some of the values is a refinement, and a derivation
  and its image forget to the same derivation of `G`.

## Modeling decisions

* **The arrow is a coarsening, completed.** `Refinement` extends
  `GrammarCoarsening.Coarsening` by four fields: the rule map is onto, every production map is onto,
  the fine start maps to the start, and no other fine rule does. The reference bijection is the
  coarsening's own field.
* **Admissibility is not a field.** That `G'` is admissible at a charge is a hypothesis where a
  statement needs it, as for `G`; nothing in this file uses it.
* **Forgetting from the start** is `Coarsening.forget` at the fine start followed by the transport
  `GrammarCoarsening.relabel` along `vmap s' = s`, so it lands in derivations from `s`.
* **The uniform refinement is a named assignment.** It is `Coarsening.spreadRows`; the
  forgotten row is `Coarsening.forgetRows`, the per-copy fibre total
  `Coarsening.fiberTotal`, and agreement of copies `Coarsening.AgreesAt`. Applied to a
  pricing output the uniform refinement names a target law only; the statements here are about
  rows and derivations, and no share vector or pricing is formed.
* **Subcriticality** is read as in `Skeleton.IsSubcriticalLaw`: the spectral radius of the
  mean matrix below one; the radius identity is the lumping identity
  `Matrix.spectralRadius_eq_of_lumping`.

## Scope

Nothing here pushes a law on derivations forward along forgetting: the identity
`P'(fibre of τ) = Π f` for a fine law whose copies agree, the forgotten law of a pricing, its
expected uses as fibre totals of the fine expected uses, and divergences between laws are not proved
here. On a bare coarsening the uniform refinement's properness needs onto production maps, and its
spectral radius identity also an onto rule map and nonnegative rows; a refinement has both maps
onto. Copying a rule whole is presented as a refinement when the copied rule is not the start
(`Skeleton.duplicationRefinement`), and the annotation by values when the start carries one value
(`ReplicatingAnnotation.eraseRefinement`); a refinement has a single fine rule over the start, which
an annotation giving the start several values does not have. Forgetting only some of the values is a
refinement when no other value of the start has the image of the start's
(`ReplicatingAnnotation.mapValuesRefinement`).

## Tags

refinement, forgetting, fibre, fibre observation, uniform refinement, copies, lumping
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace GrammarCoarsening

open Skeleton ResidualLedger

variable {V V' : Type*} [Fintype V] [Fintype V']

/-- A **refinement** of a grammar `G` with start `s` by a grammar `G'` with start `s'`: a coarsening
of `G'` onto `G` (rules to rules, productions to productions, references in bijection respecting
the rule map) whose rule map and production maps are onto, and whose only fine rule over `s` is
`s'`. The fine rules over a rule are its copies. -/
structure Refinement (G' : Skeleton V') (s' : V') (G : Skeleton V) (s : V)
    extends Coarsening G' G where
  /-- Every rule of `G` has a copy. -/
  vmap_surjective : Function.Surjective vmap
  /-- Every production of a rule is the image of a production of each of its copies. -/
  emap_surjective : ∀ R' : V', Function.Surjective (emap R')
  /-- The fine start is a copy of the start. -/
  vmap_start : vmap s' = s
  /-- The fine start is the only copy of the start. -/
  eq_start_of_vmap_eq : ∀ R' : V', vmap R' = s → R' = s'

namespace Coarsening

variable {G : Skeleton V} {G' : Skeleton V'}

/-! ### The uniform refinement of rows -/

/-- **The uniform refinement is positive exactly where the rows are**: a fine production carries
positive mass exactly when its image does. -/
theorem spreadRows_pos_iff (c : Coarsening G' G) (Q : G.ProdFun) (R' : V')
    (p' : G'.Production R') : 0 < c.spreadRows Q R' p' ↔ 0 < Q (c.vmap R') (c.emap R' p') := by
  have hk : (0 : ℝ) < Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} := by
    have : 0 < Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} :=
      Nat.card_pos_iff.mpr ⟨⟨⟨p', rfl⟩⟩, inferInstance⟩
    exact_mod_cast this
  rw [spreadRows_apply]
  exact div_pos_iff_of_pos_right hk

/-- The uniform refinement of strictly positive rows is strictly positive. -/
theorem isPositiveLaw_spreadRows (c : Coarsening G' G) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) :
    G'.IsPositiveLaw (c.spreadRows Q) :=
  fun R' p' => (c.spreadRows_pos_iff Q R' p').2 (hQ _ _)

/-- The uniform refinement of nonnegative rows is nonnegative. -/
theorem spreadRows_nonneg (c : Coarsening G' G) {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) (R' : V') (p' : G'.Production R') :
    0 ≤ c.spreadRows Q R' p' := by
  rw [spreadRows_apply]
  exact div_nonneg (hQ _ _) (Nat.cast_nonneg _)

/-- **Row sums are carried by the uniform refinement**: at a copy whose production map is onto,
the uniform refinement of `Q` weighted by any function of the image production sums to `Q`
weighted by that function. -/
theorem sum_spreadRows_mul (c : Coarsening G' G) {R' : V'}
    (hsurj : Function.Surjective (c.emap R')) (Q : G.ProdFun)
    (h : G.Production (c.vmap R') → ℝ) :
    ∑ p', c.spreadRows Q R' p' * h (c.emap R' p') = ∑ p, Q (c.vmap R') p * h p := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (c.emap R')]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hterm : ∀ q ∈ Finset.univ.filter (fun q => c.emap R' q = p),
      c.spreadRows Q R' q * h (c.emap R' q) = c.spreadRows Q R' q * h p :=
    fun q hq => by rw [(Finset.mem_filter.mp hq).2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  obtain ⟨p', rfl⟩ := hsurj p
  have h0 := congrFun (congrFun (c.fiberTotal_spreadRows Q) R') p'
  rw [fiberTotal_apply, fiberCount_eq, pullProdFun_apply] at h0
  rw [← h0]

/-- **The uniform refinement of a proper law is proper** along onto production maps. -/
theorem isProperLaw_spreadRows (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) : G'.IsProperLaw (c.spreadRows Q) := by
  refine ⟨c.spreadRows_nonneg hQ.1, fun R' => ?_⟩
  have h := c.sum_spreadRows_mul (hsurj R') Q fun _ => 1
  simp only [mul_one] at h
  rw [h]
  exact hQ.2 _

/-- **The mean matrix of the uniform refinement lumps to that of the rows**: along onto production
maps, the row of the mean matrix of `Q` at the image of a fine rule is the row of the mean matrix
of the uniform refinement with its columns summed over the copies. -/
theorem isLumpingOf_meanMatrix_spreadRows [DecidableEq V] (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) (Q : G.ProdFun) :
    Merge.IsLumpingOf c.vmap (G'.meanMatrix (c.spreadRows Q)) (G.meanMatrix Q) := by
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
  exact (c.sum_spreadRows_mul (hsurj R') Q fun p => (G.mult (c.vmap R') p B : ℝ)).symm

/-- **The uniform refinement has the spectral radius of the rows**: along an onto rule map and
onto production maps, for nonnegative rows `Q`, the mean matrices of `Q` and of its uniform
refinement have the same spectral radius. -/
theorem spectralRadius_meanMatrix_spreadRows [DecidableEq V] [DecidableEq V']
    (c : Coarsening G' G) (hv : Function.Surjective c.vmap)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) :
    spectralRadius ℂ ((G'.meanMatrix (c.spreadRows Q)).map Complex.ofReal) =
      spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) :=
  Matrix.spectralRadius_eq_of_lumping hv (G'.meanMatrix_nonneg (c.spreadRows_nonneg hQ))
    (Merge.isLumpingOf_iff.1 (c.isLumpingOf_meanMatrix_spreadRows hsurj Q))

/-- **The uniform refinement is subcritical exactly when the rows are**, along an onto rule map and
onto production maps, for nonnegative rows. -/
theorem isSubcriticalLaw_spreadRows_iff [DecidableEq V] [DecidableEq V'] (c : Coarsening G' G)
    (hv : Function.Surjective c.vmap) (hsurj : ∀ R' : V', Function.Surjective (c.emap R'))
    {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) :
    G'.IsSubcriticalLaw (c.spreadRows Q) ↔ G.IsSubcriticalLaw Q := by
  unfold Skeleton.IsSubcriticalLaw
  rw [c.spectralRadius_meanMatrix_spreadRows hv hsurj hQ]

/-- **The copies agree on a uniform refinement**: at every coarse rule, the fibre totals of the
uniform refinement of any rows are the same at every copy. -/
theorem agreesAt_fiberTotal_spreadRows (c : Coarsening G' G) (Q : G.ProdFun) (R : V) :
    c.AgreesAt (c.fiberTotal (c.spreadRows Q)) R := by
  refine (c.chargeConsistent_iff_forall_agreesAt _).1 ?_ R
  rw [fiberTotal_spreadRows]
  exact c.chargeConsistent_pullback Q

/-! ### Fibre totals over all copies -/

open scoped Classical in
/-- **The fibre total over all copies** of a fine production function `f`, at a coarse production
`p` of `R`: the sum of `f` over every fine production, at every copy of `R`, whose image is `p`. -/
noncomputable def prodFiberTotal (c : Coarsening G' G) (f : G'.ProdFun) : G.ProdFun :=
  fun R p => ∑ e' ∈ c.prodFiber ⟨R, p⟩, f e'.1 e'.2

open scoped Classical in
/-- Unfolding the fibre total over all copies. -/
theorem prodFiberTotal_apply (c : Coarsening G' G) (f : G'.ProdFun) (R : V)
    (p : G.Production R) : c.prodFiberTotal f R p = ∑ e' ∈ c.prodFiber ⟨R, p⟩, f e'.1 e'.2 :=
  rfl

/-- **Uses are fibre totals**: a forgotten derivation uses a coarse production as often as the
derivation uses the fine productions over it, at every copy. -/
theorem prodCount_forget_eq_prodFiberTotal (c : Coarsening G' G) {R' : V'}
    (t' : G'.Derivation R') (R : V) (p : G.Production R) :
    (prodCount G p (c.forget R' t') : ℝ) =
      c.prodFiberTotal (fun _ q => (prodCount G' q t' : ℝ)) R p := by
  classical
  rw [prodFiberTotal_apply, c.prodCount_forget ⟨R, p⟩ t']
  push_cast
  rfl

/-- **A rule's fibre totals sum to the total over its copies**: summing the fibre totals of `f`
over the productions of `R` gives the sum of `f` over all productions of all copies of `R`. -/
theorem sum_prodFiberTotal (c : Coarsening G' G) (f : G'.ProdFun) (R : V) :
    ∑ p, c.prodFiberTotal f R p = ∑ R' ∈ c.ruleFiber R, ∑ p', f R' p' := by
  classical
  simp_rw [prodFiberTotal_apply, prodFiber, Finset.sum_filter]
  rw [Finset.sum_comm, ruleFiber, Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun R' _ => ?_
  split_ifs with h
  · refine Finset.sum_congr rfl fun p' _ => ?_
    subst h
    simp [imgProd]
  · refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun p _ => if_neg fun he => h ?_
    exact congrArg Sigma.fst he

end Coarsening

/-! ### Forgetting along a refinement -/

namespace Refinement

variable {G : Skeleton V} {G' : Skeleton V'} {s : V} {s' : V'}

/-- A fine rule is a copy of the start exactly when it is the fine start. -/
theorem vmap_eq_start_iff (r : Refinement G' s' G s) (R' : V') : r.vmap R' = s ↔ R' = s' :=
  ⟨r.eq_start_of_vmap_eq R', fun h => h ▸ r.vmap_start⟩

/-- **Forgetting** a derivation of the refinement from its start: relabel every node by its rule's
and production's images, giving a derivation of `G` from `s` of the same shape. -/
def forgetDerivation (r : Refinement G' s' G s) (τ' : G'.Derivation s') : G.Derivation s :=
  relabel r.vmap_start (r.forget s' τ')

/-- **Forgetting is onto**: every derivation of `G` from `s` is forgotten from one of `G'`. -/
theorem forgetDerivation_surjective (r : Refinement G' s' G s) :
    Function.Surjective r.forgetDerivation := fun τ =>
  r.exists_relabel_forget_eq r.emap_surjective τ s' r.vmap_start

/-- **Forgetting keeps the node count.** -/
theorem nodeCount_forgetDerivation (r : Refinement G' s' G s) (τ' : G'.Derivation s') :
    DerivationLaw.nodeCount (r.forgetDerivation τ') = DerivationLaw.nodeCount τ' := by
  rw [forgetDerivation, Coarsening.nodeCount_relabel, Coarsening.nodeCount_forget]

/-- **The fibre** of a derivation `τ` of `G` from `s`: the derivations of `G'` from `s'` that
forget to `τ`. -/
def fiber (r : Refinement G' s' G s) (τ : G.Derivation s) : Set (G'.Derivation s') :=
  r.forgetDerivation ⁻¹' {τ}

/-- Membership in a fibre. -/
@[simp] theorem mem_fiber (r : Refinement G' s' G s) (τ : G.Derivation s)
    (τ' : G'.Derivation s') : τ' ∈ r.fiber τ ↔ r.forgetDerivation τ' = τ := Iff.rfl

/-- **Every fibre is nonempty.** -/
theorem fiber_nonempty (r : Refinement G' s' G s) (τ : G.Derivation s) : (r.fiber τ).Nonempty :=
  r.forgetDerivation_surjective τ

/-- Fibres of distinct derivations are disjoint. -/
theorem fiber_disjoint (r : Refinement G' s' G s) {τ₁ τ₂ : G.Derivation s} (h : τ₁ ≠ τ₂) :
    Disjoint (r.fiber τ₁) (r.fiber τ₂) :=
  Set.disjoint_left.2 fun _ h₁ h₂ => h (h₁.symm.trans h₂)

/-- The preimage of a set of derivations under forgetting is the union of their fibres. -/
theorem preimage_eq_iUnion_fiber (r : Refinement G' s' G s) (O : Set (G.Derivation s)) :
    r.forgetDerivation ⁻¹' O = ⋃ τ ∈ O, r.fiber τ := by
  ext τ'
  simp

/-- **The fibre observation** of a partial observation `O` of `G` from `s`: the derivations of `G'`
from `s'` whose forgetting `O` allows; nonempty because forgetting is onto. -/
def fiberObservation (r : Refinement G' s' G s) (O : G.PartialObservation s) :
    G'.PartialObservation s' :=
  ⟨r.forgetDerivation ⁻¹' O.carrier,
    let ⟨τ, hτ⟩ := O.nonempty
    let ⟨τ', hτ'⟩ := r.forgetDerivation_surjective τ
    ⟨τ', by simpa [hτ'] using hτ⟩⟩

/-- The carrier of a fibre observation is the preimage of the observation. -/
@[simp] theorem fiberObservation_carrier (r : Refinement G' s' G s)
    (O : G.PartialObservation s) :
    (r.fiberObservation O).carrier = r.forgetDerivation ⁻¹' O.carrier := rfl

/-- The fibre observation of a completely seen derivation is its fibre. -/
theorem fiberObservation_singleton_carrier (r : Refinement G' s' G s) (τ : G.Derivation s) :
    (r.fiberObservation (PartialObservation.singleton τ)).carrier = r.fiber τ := rfl

/-- **Fibre data**: the fibre observations of observation data, with the same provenance
weights. -/
def fiberData (r : Refinement G' s' G s) (D : G.ObservationData s) : G'.ObservationData s' where
  size := D.size
  obs i := r.fiberObservation (D.obs i)
  weight := D.weight
  weight_pos := D.weight_pos
  weight_sum := D.weight_sum

/-- **The uniform refinement along a refinement**: for proper subcritical rows `Q` of `G`, the
uniform refinement is proper and subcritical, the copies of every rule agree on its fibre totals,
and its forgotten rows are `Q`. -/
theorem spreadRows_theory [DecidableEq V] [DecidableEq V'] (r : Refinement G' s' G s)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) :
    G'.IsProperLaw (r.spreadRows Q) ∧ G'.IsSubcriticalLaw (r.spreadRows Q) ∧
      (∀ R, r.AgreesAt (r.fiberTotal (r.spreadRows Q)) R) ∧
      r.forgetRows (r.spreadRows Q) = Q :=
  ⟨r.isProperLaw_spreadRows r.emap_surjective hQ,
    (r.isSubcriticalLaw_spreadRows_iff r.vmap_surjective r.emap_surjective hQ.1).2 hsub,
    r.agreesAt_fiberTotal_spreadRows Q,
    r.forgetRows_spreadRows r.vmap_surjective r.emap_surjective Q⟩

end Refinement

end GrammarCoarsening

/-! ### The annotation by values as a refinement -/

namespace ReplicatingAnnotation

open Skeleton GrammarCoarsening ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The annotation by values, as a refinement**: when the start `s` carries a single value `j`,
the value-erasing coarsening of the annotated grammar is a refinement of `G` with start
`⟨s, j⟩`. -/
noncomputable def eraseRefinement (G : Skeleton V) (Φ : V → Type) [∀ R, Fintype (Φ R)]
    [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (s : V) (j : Φ s) [Subsingleton (Φ s)] :
    Refinement (replicateGraph G Φ) ⟨s, j⟩ G s where
  toCoarsening := eraseCoarsening G Φ
  vmap_surjective := fun R => ⟨⟨R, Classical.arbitrary _⟩, rfl⟩
  emap_surjective := ReplicatingPricing.eraseCoarsening_emap_surjective G Φ
  vmap_start := rfl
  eq_start_of_vmap_eq := fun x hx => by
    obtain ⟨R, i⟩ := x
    change R = s at hx
    subst hx
    rw [Subsingleton.elim i j]

/-- When the start has a single value, forgetting along the refinement by the annotation erases the
values. -/
theorem eraseRefinement_forgetDerivation (G : Skeleton V) (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (s : V) (j : Φ s)
    [Subsingleton (Φ s)] (u : (replicateGraph G Φ).Derivation ⟨s, j⟩) :
    (eraseRefinement G Φ s j).forgetDerivation u = eraseValues u :=
  forget_eraseCoarsening u

section PartialForgetting

variable (G : Skeleton V) {Φ Ψ : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
  [∀ R, Fintype (Ψ R)] [∀ R, DecidableEq (Ψ R)] [∀ R, Nonempty (Ψ R)]

/-- **Forgetting some of the values, as a refinement**: when every `π R` is onto the kept values and
`j` is the only value of the start `s` over `π s j`, the annotation by `Φ` with start `⟨s, j⟩` is a
refinement of the annotation by `Ψ` with start `⟨s, π s j⟩`. -/
noncomputable def mapValuesRefinement (π : ∀ R, Φ R → Ψ R)
    (hπ : ∀ R, Function.Surjective (π R)) (s : V) (j : Φ s) (hj : ∀ i, π s i = π s j → i = j) :
    Refinement (replicateGraph G Φ) ⟨s, j⟩ (replicateGraph G Ψ) ⟨s, π s j⟩ where
  toCoarsening := mapValuesCoarsening G π
  vmap_surjective := fun ⟨R, k⟩ => by
    obtain ⟨i, rfl⟩ := hπ R k
    exact ⟨⟨R, i⟩, rfl⟩
  emap_surjective := fun _ e => by
    obtain ⟨p, d⟩ := e
    choose c hc using fun o => hπ o.1 (d o)
    exact ⟨⟨p, c⟩, congrArg (Sigma.mk p) (funext hc)⟩
  vmap_start := rfl
  eq_start_of_vmap_eq := fun ⟨R, i⟩ hx => by
    obtain rfl : R = s := congrArg Sigma.fst hx
    rw [hj i (eq_of_heq (Sigma.mk.inj hx).2)]

/-- **Forgetting only some of the values is a refinement.** When every `π R : Φ R → Ψ R` is onto the
kept values and the start has a single value `j`, there is a refinement of the annotation by `Ψ`,
start `⟨s, π s j⟩`, by the annotation by `Φ`, start `⟨s, j⟩`, which sends the copy `⟨R, i⟩` to
`⟨R, π R i⟩` and the replicated production `⟨p, c⟩` to `⟨p, π ∘ c⟩`, and under which a derivation
and its image forget to the same derivation of `G`. -/
theorem exists_refinement_mapValues (π : ∀ R, Φ R → Ψ R)
    (hπ : ∀ R, Function.Surjective (π R)) (s : V) (j : Φ s) [Subsingleton (Φ s)] :
    ∃ φ : Refinement (replicateGraph G Φ) ⟨s, j⟩ (replicateGraph G Ψ) ⟨s, π s j⟩,
      (∀ (x : Σ R, Φ R) (e : (replicateGraph G Φ).Production x),
        (⟨φ.vmap x, φ.emap x e⟩ : Σ y, (replicateGraph G Ψ).Production y) =
          ⟨⟨x.1, π x.1 x.2⟩, ⟨e.1, fun o => π o.1 (e.2 o)⟩⟩) ∧
      ∀ u : (replicateGraph G Φ).Derivation ⟨s, j⟩,
        eraseValues (φ.forgetDerivation u) = eraseValues u :=
  ⟨mapValuesRefinement G π hπ s j fun _ _ => Subsingleton.elim _ _, fun _ _ => rfl,
    fun u => eraseValues_forget_mapValuesCoarsening G π u⟩

end PartialForgetting

end ReplicatingAnnotation

/-! ### The copy made whole as a refinement -/

namespace Skeleton

open GrammarCoarsening

variable {V : Type*} [Fintype V] [DecidableEq V] {F : Type*} [Fintype F] [DecidableEq F]

/-- **Copying a rule whole, as a refinement**: when the copied rule `A` is not the start `s` and
there is at least one copy, the arrow forgetting the copies of `A` is a refinement of `G` with
start the uncopied `s`. -/
noncomputable def duplicationRefinement (G : Skeleton V) (A : V) [Nonempty F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) {s : V}
    (hs : s ≠ A) :
    Refinement (G.duplicate A F featOut featSelf) (dupStart A F hs) G s where
  toCoarsening := G.duplicationCoarsening A F featOut featSelf
  vmap_surjective := forgetCopies_surjective A
  emap_surjective := fun _ p => ⟨p, rfl⟩
  vmap_start := rfl
  eq_start_of_vmap_eq := fun R' hR' => by
    rcases R' with ⟨v, hv⟩ | j
    · change v = s at hR'
      subst hR'
      rfl
    · exact absurd hR'.symm hs

end Skeleton

end PricedGrammars
