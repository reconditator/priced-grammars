/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.StructureChange.Refinement
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.CoarseningPricing
import PricedGrammars.StructureChange.CutPreservingCoarsening
import PricedGrammars.StructureChange.RefinementSplit

/-!
# The charge carried along forgetting: copies with the same shares

Two refinements are read here at the charge carried along forgetting, `γ♯ = γ∘φ`
(`Coarsening.pullProdFun`): the annotation by values (`ReplicatingAnnotation.eraseRefinement`)
and the copy of a rule made whole (`Skeleton.duplicationRefinement`). The file proves that
copies given the same row of shares price alike, so their pricing outputs agree on the fibre
totals; and that, along the annotation by values, the refined shares at the carried charge of a
gated closed share vector price to the uniform refinement of its output on either arm, because
forgetting the values keeps the cut skeleton.

## Main results

* `ReplicatingDuplication.mem_component_iff_of_mult_ne_zero` — along a reference of the annotation
  by values (all value sets nonempty), the target lies in the component of the source exactly when
  its rule lies in the component of the source's rule.
* `ReplicatingAnnotation.cutIf_replicateGraph_mult_copy` — on either arm, two copies of a rule have
  the same numbers of references.
* `ReplicatingAnnotation.agreesAt_repricedOutput_of_row_eq` — when the start carries a single value,
  copies of a rule given the same row of shares agree on the fibre totals of its re-priced output,
  at the carried charge, on either arm.
* `ReplicatingAnnotation.isCutPreserving_eraseCoarsening`,
  `ReplicatingAnnotation.tiedShareLift_theory` — forgetting the values is cut-preserving; when the
  start carries a single value, the refined shares at the carried charge of a gated closed share
  vector are gated closed and re-price to the uniform refinement of the output, on either arm, and
  are a share vector when the shares are.
* `Skeleton.agreesAt_duplicate_repricedOutput` — for `A` other than the start, when the copies of
  `A` made whole carry the same row of shares, the copies of every rule agree on the fibre totals of
  the re-priced output (full arm, carried charge).

## Modeling decisions

* **Same local data, same pricing.** The congruence lemmas (`Skeleton.chart_eq_of_equiv`
  and its two companions, in `PricingOutput`, `ChargedSolve` and `ChargedAtShares`) compare two
  rules of one grammar through a bijection of their productions; for the annotation by values the
  two copies of a rule have the same production type and the bijection is the identity.
* **Paths through the copies.** The component statement reads the path lemmas of the replicating
  duplication (`ReplicatingDuplication.reach_fst` and its companions in `ReplicatingDuplication`).
* **The cut skeleton of the annotation.** `Coarsening.cutCoarsening` presents forgetting the values
  as a coarsening of cut skeletons once it is cut-preserving; the refined shares, the carried
  charge and the uniform refinement read the same rule and production maps on both arms.
* **Copies made whole.** Shares constant on the copies of `A` are the pull-back of their descent
  (`Coarsening.descendCharge`), which is the refined shares at the carried charge because the
  production maps are bijections.

## Scope

The agreement of copies made whole is proved on the full arm only: on the cut arm two copies of `A`
whose references leave their component are priced on different cut skeletons and can disagree
(`WholeCopyCutWitness.not_agreesAt_cut`). Agreement for the annotation is proved at the rule whose
copies carry equal rows; nothing is claimed at other rules. Admissibility is not read by these
statements.

## Tags

annotation by values, copies, carried charge, refined shares, cut skeleton, cut-preserving
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ReplicatingDuplication

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Φ : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)]

/-- **Components of the annotation along a reference**: the target `y` of a reference of a copy
`x` lies in the component of `x` exactly when the rule of `y` lies in the component of the rule
of `x`. -/
theorem mem_component_iff_of_mult_ne_zero [∀ R, Nonempty (Φ R)] {x y : Σ R : V, Φ R}
    {e : (replicateGraph G Φ).Production x} (h : (replicateGraph G Φ).mult x e y ≠ 0) :
    y ∈ Condensation.component (replicateGraph G Φ) x ↔
      y.1 ∈ Condensation.component G x.1 := by
  have hxy : (replicateGraph G Φ).Reach x y := CountFlow.UsedReaches.refl.step e trivial h
  obtain ⟨o, hy⟩ := (replicateGraph_mult_ne_zero_iff _ _ _).1 h
  have hm : G.mult x.1 e.1 y.1 ≠ 0 := by
    rw [hy]
    exact Nat.pos_iff_ne_zero.mp (Fin.pos o.2)
  rw [Condensation.mem_component_iff_reach_and_reach,
    Condensation.mem_component_iff_reach_and_reach]
  refine ⟨fun h' => ⟨reach_fst h'.1, reach_fst h'.2⟩, fun h' => ⟨hxy, ?_⟩⟩
  obtain ⟨R, j⟩ := x
  obtain ⟨S, k⟩ := y
  have h2 := h'.2
  cases h2 with
  | refl => exact reach_of_reach_of_mult_ne_zero .refl hm j
  | step hST q _ hq =>
    obtain ⟨l, hl⟩ := exists_reach_of_reach hST k
    exact reach_of_reach_of_mult_ne_zero hl hq j

end ReplicatingDuplication

namespace ReplicatingAnnotation

open Skeleton ReplicatingDuplication GrammarCoarsening

variable {V : Type} [Fintype V] [DecidableEq V]

/-- On either arm, two copies of a rule of the annotation by values have the same numbers of
references at every production. -/
theorem cutIf_replicateGraph_mult_copy (G : Skeleton V) (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (cut : Bool) (R : V)
    (j j' : Φ R) (e : Σ p : G.Production R, ValueTuple G Φ p) (y : Σ S : V, Φ S) :
    ((replicateGraph G Φ).cutIf cut).mult ⟨R, j⟩ e y =
      ((replicateGraph G Φ).cutIf cut).mult ⟨R, j'⟩ e y := by
  have hmeq : (replicateGraph G Φ).mult ⟨R, j⟩ e y = (replicateGraph G Φ).mult ⟨R, j'⟩ e y := rfl
  cases cut
  · exact hmeq
  · change (if y ∈ Condensation.component (replicateGraph G Φ) ⟨R, j⟩ then
        (replicateGraph G Φ).mult ⟨R, j⟩ e y else 0) =
      (if y ∈ Condensation.component (replicateGraph G Φ) ⟨R, j'⟩ then
        (replicateGraph G Φ).mult ⟨R, j'⟩ e y else 0)
    by_cases h : (replicateGraph G Φ).mult ⟨R, j⟩ e y = 0
    · rw [← hmeq, h, ite_self, ite_self]
    · have h' : (replicateGraph G Φ).mult ⟨R, j'⟩ e y ≠ 0 := hmeq ▸ h
      rw [if_congr ((mem_component_iff_of_mult_ne_zero h).trans
        (mem_component_iff_of_mult_ne_zero h').symm) rfl rfl, hmeq]

/-- **Copies with the same row of shares agree** (the annotation by values, the start carrying a
single value; either arm): at the charge carried along forgetting, if a production function `m'` of
the annotated grammar's skeleton gives every copy of a rule `R` the same row, the copies of `R`
agree on the fibre totals of its re-priced output (no other property of `m'` is used). -/
theorem agreesAt_repricedOutput_of_row_eq (G : Skeleton V) (s : V) (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (j₀ : Φ s)
    [Subsingleton (Φ s)] (γ : G.ProdFun) (cut : Bool) {m' : (replicateGraph G Φ).ProdFun}
    (R : V)
    (hrow : ∀ (j j' : Φ R) (e : Σ p : G.Production R, ValueTuple G Φ p),
      m' ⟨R, j⟩ e = m' ⟨R, j'⟩ e) :
    (eraseRefinement G Φ s j₀).AgreesAt
      ((eraseRefinement G Φ s j₀).fiberTotal
        (((replicateGraph G Φ).cutIf cut).repricedOutput
          ((eraseRefinement G Φ s j₀).pullProdFun γ) m')) R := by
  classical
  set H := (replicateGraph G Φ).cutIf cut
  set γ' := (eraseRefinement G Φ s j₀).pullProdFun γ
  have hout : H.repricedOutput γ' m' = H.chart γ' m' :=
    repricedOutput_eq _ _ _
  have hrowout : ∀ (j j' : Φ R) (e : Σ p : G.Production R, ValueTuple G Φ p),
      H.chart γ' m' ⟨R, j⟩ e = H.chart γ' m' ⟨R, j'⟩ e := fun j j' e =>
    chart_eq_of_equiv (H := H) (R₁ := ⟨R, j⟩) (R₂ := ⟨R, j'⟩) γ' m'
      (Equiv.refl (Σ p : G.Production R, ValueTuple G Φ p)) (fun _ => rfl) (hrow j j')
      (cutIf_replicateGraph_mult_copy G Φ cut R j j') e
  rintro ⟨R₁, j₁⟩ ⟨R₂, j₂⟩ p' q' h₁ h₂
  change R₁ = R at h₁
  subst h₁
  have hR : R₂ = R₁ := (congrArg Sigma.fst h₂).symm
  subst hR
  have hp : p'.1 = q'.1 := eq_of_heq (Sigma.mk.inj h₂).2
  have hterm : ∀ q : Σ p : G.Production R₂, ValueTuple G Φ p,
      H.repricedOutput γ' m' ⟨R₂, j₁⟩ q = H.repricedOutput γ' m' ⟨R₂, j₂⟩ q := fun q =>
    (congrFun (congrFun hout ⟨R₂, j₁⟩) q).trans
      ((hrowout j₁ j₂ q).trans (congrFun (congrFun hout ⟨R₂, j₂⟩) q).symm)
  change ∑ q ∈ Finset.univ.filter (fun q : Σ p : G.Production R₂, ValueTuple G Φ p =>
      q.1 = p'.1), H.repricedOutput γ' m' ⟨R₂, j₁⟩ q =
    ∑ q ∈ Finset.univ.filter (fun q : Σ p : G.Production R₂, ValueTuple G Φ p =>
      q.1 = q'.1), H.repricedOutput γ' m' ⟨R₂, j₂⟩ q
  rw [hp]
  exact Finset.sum_congr rfl fun q _ => hterm q

/-- **The annotation by values keeps the cut skeleton**: its value-erasing coarsening is
cut-preserving. -/
theorem isCutPreserving_eraseCoarsening (G : Skeleton V) (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] :
    (eraseCoarsening G Φ).IsCutPreserving := by
  refine ⟨fun x y h => ?_, fun x e y h => mem_component_iff_of_mult_ne_zero h⟩
  rw [Condensation.mem_component_iff_reach_and_reach] at h ⊢
  exact ⟨reach_fst h.1, reach_fst h.2⟩

/-- **The refined shares of an annotation by values, on either arm**: where the start carries a
single value, at the charge carried along forgetting, the refined shares
(`Coarsening.tiedShareLift`) of a gated closed share vector `m` of `G`'s priced skeleton are a gated
closed share vector of the annotated grammar's priced skeleton on the same arm, re-pricing to the
uniform refinement of `m`'s output, and a share vector when `m` is. -/
theorem tiedShareLift_theory (G : Skeleton V) (s : V) (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (j₀ : Φ s)
    [Subsingleton (Φ s)] (γ : G.ProdFun) (cut : Bool) {m : G.ProdFun}
    (hm : (G.cutIf cut).IsGatedClosedShare m) :
    ((replicateGraph G Φ).cutIf cut).IsGatedClosedShare
      ((eraseRefinement G Φ s j₀).tiedShareLift m) ∧
    ((replicateGraph G Φ).cutIf cut).repricedOutput
        ((eraseRefinement G Φ s j₀).pullProdFun γ) ((eraseRefinement G Φ s j₀).tiedShareLift m) =
      (eraseRefinement G Φ s j₀).spreadRows ((G.cutIf cut).repricedOutput γ m) ∧
    (G.IsShareVector m →
      (replicateGraph G Φ).IsShareVector ((eraseRefinement G Φ s j₀).tiedShareLift m)) := by
  have hsv := fun hsv : G.IsShareVector m => (eraseRefinement G Φ s j₀).isShareVector_tiedShareLift
    (eraseRefinement G Φ s j₀).emap_surjective hsv
  cases cut
  · exact ⟨(eraseRefinement G Φ s j₀).isGatedClosedShare_tiedShareLift
      (eraseRefinement G Φ s j₀).emap_surjective hm,
      (eraseRefinement G Φ s j₀).repricedOutput_tiedShareLift
        (eraseRefinement G Φ s j₀).emap_surjective γ, hsv⟩
  · let c := (eraseCoarsening G Φ).cutCoarsening (isCutPreserving_eraseCoarsening G Φ)
    have hsurj : ∀ R', Function.Surjective (c.emap R') :=
      (eraseRefinement G Φ s j₀).emap_surjective
    exact ⟨c.isGatedClosedShare_tiedShareLift hsurj hm,
      c.repricedOutput_tiedShareLift hsurj γ, hsv⟩

end ReplicatingAnnotation

namespace Skeleton

open GrammarCoarsening

variable {V : Type*} [Fintype V] [DecidableEq V] {F : Type*} [Fintype F] [DecidableEq F]

/-- **Copies made whole with the same row of shares agree** (full arm): at the charge carried along
forgetting, for `A` other than the start, if a function on the productions of the copied grammar,
taken as its shares, gives every copy of `A` the same row, the copies of every rule agree on the
fibre totals of its re-priced output. -/
theorem agreesAt_duplicate_repricedOutput (G : Skeleton V) (s A : V) [Nonempty F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) (hs : s ≠ A)
    (γ : G.ProdFun) {m' : (G.duplicate A F featOut featSelf).ProdFun}
    (hrow : ∀ (j j' : F) (p : G.Production A), m' (Sum.inr j) p = m' (Sum.inr j') p) (R : V) :
    (G.duplicationRefinement A featOut featSelf hs).AgreesAt
      ((G.duplicationRefinement A featOut featSelf hs).fiberTotal
        ((G.duplicate A F featOut featSelf).repricedOutput
          ((G.duplicationRefinement A featOut featSelf hs).pullProdFun γ) m')) R := by
  set r := G.duplicationRefinement A featOut featSelf hs
  have hcons : r.ChargeConsistent m' := by
    rintro (⟨v, hv⟩ | j) (⟨w, hw⟩ | j') p' q' h
    · have hvw : v = w := congrArg Sigma.fst h
      subst hvw
      exact congrArg (m' _) (eq_of_heq (Sigma.mk.inj h).2)
    · exact absurd (congrArg Sigma.fst h) hv
    · exact absurd (congrArg Sigma.fst h).symm hw
    · have hpq : p' = q' := eq_of_heq (Sigma.mk.inj h).2
      subst hpq
      exact hrow j j' p'
  have hbij : ∀ R', Function.Bijective (r.emap R') := fun _ => Function.bijective_id
  have heq : m' = r.tiedShareLift (r.descendCharge m') := by
    rw [r.tiedShareLift_eq_pullProdFun hbij]
    funext R' p'
    exact (r.descendCharge_apply hcons R' p').symm
  rw [heq, r.repricedOutput_tiedShareLift r.emap_surjective γ]
  exact r.agreesAt_fiberTotal_spreadRows _ R

end Skeleton

end PricedGrammars
