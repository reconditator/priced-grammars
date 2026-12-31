/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Merge
public import PricedGrammars.StructureChange.Duplication

/-!
# Duplicating a rule of a countable skeleton by a countable copy set

*Duplicating* a rule `A` of a countable skeleton by a countable nonempty copy set `F` replaces
`A` by copies `A_j`, `j ∈ F`, each carrying `A`'s productions, and relabels every reference to
`A`. The references of a production form a multiset, so an occurrence assignment is read as counts:
at every rule `R'` of the duplicated alphabet (an uncopied rule, or a copy `A_j`) and every
production `p` of the rule it forgets to, a multiset `feat R' p` on the copies says how many
references to `A` go to each copy; it is a *copy assignment* when these counts add up to the
references of `p` to `A`. The counts at an uncopied rule play the role of the assignment on other
rules' occurrences, and the counts read in the copy `A_j` that of the copy-aware assignment on `A`'s
own occurrences.

Forgetting the copies sends every rule of the duplicated alphabet to the rule it copies and every
production to itself; under a copy assignment the references of each production are sent to its
reference multiset in `G`. With the start not duplicated, forgetting the copies is a bisimulation
merge onto `G`, and the duplication of the pricing is that merge read backward: at the charge and
shares of `G` carried to the copies, the charged operator commutes with forgetting, the least fixed
point of the duplicate is that of `G` composed with forgetting, every copy's pricing output is
`A`'s, and exactness and boundedness hold on the duplicate exactly when they hold on `G`.

## Main definitions

* `CountableSkeleton.duplicate` — the duplicated skeleton on `SplitGrammar.SplitRule V A F`.
* `CountableSkeleton.IsCopyAssignment` — the counts on the copies add up to the references to
  `A`.
* `Skeleton.duplicateCopyCounts` — the copy counts of a finite duplication.

## Main results

* `CountableSkeleton.mapDomain_forgetCopies_duplicate_mult` — under a copy assignment, forgetting
  the copies sends the references of every production of the duplicate to its references in `G`.
* `CountableSkeleton.isBisimulationMerge_duplicate` — under a copy assignment, with the start not
  duplicated and at least one copy, forgetting the copies is a bisimulation merge onto `G`.
* `CountableSkeleton.duplicate_pricing` — under a copy assignment with at least one copy, at the
  charge and shares of `G` carried to the duplicate, the charged operator commutes with forgetting,
  `Γ̄' = Γ̄ ∘ forget`, the chart is carried production by production, and exactness and boundedness
  transfer both ways; any charge, any shares, any countable skeleton, no floor, no productivity.
* `Skeleton.isCopyAssignment_duplicateCopyCounts`, `Skeleton.duplicate_toCountableSkeleton_mult`
  — the duplication of a finite skeleton has, as a countable skeleton, the reference multisets of
  the countable duplication at the copy counts of its assignment, which are a copy assignment.

## Modeling decisions

* **The alphabet** is the finite library's `SplitGrammar.SplitRule V A F = {v // v ≠ A} ⊕ F`
  with `Skeleton.forgetCopies`; the copy set may be any countable type.
* **Counts, not per-reference assignments.** A countable skeleton carries the references of each
  production as a multiset, so the per-reference assignment of the finite library is read through
  the number of references sent to each copy. The counts are given at every rule of the duplicated
  alphabet and every production; the copy assignment condition asks that they add up to the
  references to `A`.
* **Carried pricing.** The charge and shares of the duplicate are those of `G` read through
  forgetting (`fun R' p => γ (forget R') p`): every copy gets `A`'s charges and shares.

## Scope

Copies that receive no reference are kept (they are unreachable,
`CountableSkeleton.not_mem_reachSet_of_unreferenced`, not pruned). Only one rule is duplicated at a
time. Nothing is said about cut preservation or re-based charges; exactness is transferred, not
established — on finitely many rules it follows from
`CountableSkeleton.IsBisimulationMerge.isExactProfile_of_hasChargeFloor`.

## Tags

duplication, copy, occurrence assignment, forgetting copies, bisimulation merge, pricing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open SplitGrammar

variable {V : Type*} (G : CountableSkeleton V) (A : V) (F : Type*)

/-- **The duplicated skeleton**: the rules other than `A` and one copy of `A` per element of `F`;
a rule carries the productions of the rule it forgets to, and a production keeps its references to
the other rules and sends its references to `A` to the copies as `feat` counts them. -/
abbrev duplicate
    (feat : ∀ R' : SplitRule V A F, G.Production (Skeleton.forgetCopies A F R') → F →₀ ℕ) :
    CountableSkeleton (SplitRule V A F) where
  Production R' := G.Production (Skeleton.forgetCopies A F R')
  countable _ := G.countable _
  nonempty _ := G.nonempty _
  mult R' p :=
    ((G.mult _ p).subtypeDomain (· ≠ A)).mapDomain Sum.inl + (feat R' p).mapDomain Sum.inr

/-- **A copy assignment**: at every rule of the duplicated alphabet and every production, the
references sent to the copies add up to the references to `A`. -/
def IsCopyAssignment
    (feat : ∀ R' : SplitRule V A F, G.Production (Skeleton.forgetCopies A F R') → F →₀ ℕ) :
    Prop :=
  ∀ R' p, (feat R' p).mapDomain (fun _ => A) =
    Finsupp.single A (G.mult (Skeleton.forgetCopies A F R') p A)

variable {G A F}
  {feat : ∀ R' : SplitRule V A F, G.Production (Skeleton.forgetCopies A F R') → F →₀ ℕ}

/-- **Under a copy assignment forgetting the copies sends the references of every production of the
duplicate to its references in `G`.** -/
theorem mapDomain_forgetCopies_duplicate_mult (hf : G.IsCopyAssignment A F feat)
    (R' : SplitRule V A F) (p : G.Production (Skeleton.forgetCopies A F R')) :
    ((G.duplicate A F feat).mult R' p).mapDomain (Skeleton.forgetCopies A F) =
      G.mult (Skeleton.forgetCopies A F R') p := by
  classical
  change (((G.mult _ p).subtypeDomain (· ≠ A)).mapDomain Sum.inl +
    (feat R' p).mapDomain Sum.inr).mapDomain (Skeleton.forgetCopies A F) = _
  rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  change ((G.mult _ p).subtypeDomain (· ≠ A)).mapDomain Subtype.val +
    (feat R' p).mapDomain (fun _ => A) = _
  rw [hf R' p]
  ext b
  rw [Finsupp.add_apply]
  by_cases hb : b = A
  · subst hb
    rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨v, hv⟩ => v.2 hv, Finsupp.single_eq_same,
      zero_add]
  · rw [Finsupp.single_apply, if_neg fun h => hb h.symm, add_zero]
    have := Finsupp.mapDomain_apply Subtype.val_injective
      ((G.mult _ p).subtypeDomain (· ≠ A)) ⟨b, hb⟩
    rw [this, Finsupp.subtypeDomain_apply]

/-- **Forgetting the copies is a bisimulation merge** onto `G`, with the start not duplicated and at
least one copy, under a copy assignment: every production goes to itself. -/
theorem isBisimulationMerge_duplicate [Nonempty F] (hf : G.IsCopyAssignment A F feat) {s : V}
    (hs : s ≠ A) :
    (G.duplicate A F feat).IsBisimulationMerge G (Sum.inl ⟨s, hs⟩) (Skeleton.forgetCopies A F)
      (fun _ p => p) where
  surjective := Skeleton.forgetCopies_surjective A
  start_fiber
    | Sum.inl v, h => by
      have : v.1 = s := h
      exact congrArg Sum.inl (Subtype.ext this)
    | Sum.inr _, h => (hs (h.symm.trans rfl)).elim
  bijective _ := Function.bijective_id
  mult_eq R' p := (mapDomain_forgetCopies_duplicate_mult hf R' p).symm

/-- **The duplication of the pricing** (duplication × charge). Under a copy assignment with at
least one copy, at the charge `γ` and shares `m` of `G` carried to the duplicate: the charged
operator commutes with forgetting the copies, the least fixed point of the duplicate is `Γ̄ ∘
forget` (every copy at `A`'s value), the chart of the duplicate is that of `G` at every production
(each copy prices `A`'s row), the shares are a share profile on the duplicate exactly when on `G`,
and the profile is exact, or bounded, on the duplicate exactly when on `G`. Any countable skeleton,
any charge, any shares. -/
theorem duplicate_pricing [Nonempty F] (hf : G.IsCopyAssignment A F feat)
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) :
    (∀ x : V → ℝ≥0∞, (G.duplicate A F feat).chargedPhiAtShares
        (fun R' p => γ (Skeleton.forgetCopies A F R') p)
        (fun R' p => m (Skeleton.forgetCopies A F R') p) (x ∘ Skeleton.forgetCopies A F) =
      G.chargedPhiAtShares γ m x ∘ Skeleton.forgetCopies A F) ∧
    (G.duplicate A F feat).chargedLfp (fun R' p => γ (Skeleton.forgetCopies A F R') p)
        (fun R' p => m (Skeleton.forgetCopies A F R') p) =
      G.chargedLfp γ m ∘ Skeleton.forgetCopies A F ∧
    (∀ R' p, (G.duplicate A F feat).chart (fun R' p => γ (Skeleton.forgetCopies A F R') p)
        (fun R' p => m (Skeleton.forgetCopies A F R') p) R' p =
      G.chart γ m (Skeleton.forgetCopies A F R') p) ∧
    ((G.duplicate A F feat).IsShareProfile (fun R' p => m (Skeleton.forgetCopies A F R') p) ↔
      G.IsShareProfile m) ∧
    ((G.duplicate A F feat).IsExactProfile (fun R' p => γ (Skeleton.forgetCopies A F R') p)
        (fun R' p => m (Skeleton.forgetCopies A F R') p) ↔ G.IsExactProfile γ m) ∧
    ((fun R' p => m (Skeleton.forgetCopies A F R') p) ∈
        (G.duplicate A F feat).boundedChargeProfiles
          (fun R' p => γ (Skeleton.forgetCopies A F R') p) ↔
      m ∈ G.boundedChargeProfiles γ) := by
  classical
  have hsurj := Skeleton.forgetCopies_surjective (V := V) A (F := F)
  have hL : (G.duplicate A F feat).IsPricingLumpingOf G (Skeleton.forgetCopies A F)
      (fun R' p => γ (Skeleton.forgetCopies A F R') p)
      (fun R' p => m (Skeleton.forgetCopies A F R') p) γ m := by
    intro R' x
    simp_rw [mapDomain_forgetCopies_duplicate_mult hf]
  have hS := hL.chargedLfp_eq_comp
  have hsp : (G.duplicate A F feat).IsShareProfile
      (fun R' p => m (Skeleton.forgetCopies A F R') p) ↔ G.IsShareProfile m := by
    constructor
    · rintro ⟨hpos, hone⟩
      refine ⟨fun R p => ?_, fun R => ?_⟩
      · obtain ⟨R', rfl⟩ := hsurj R
        exact hpos R' p
      · obtain ⟨R', rfl⟩ := hsurj R
        exact hone R'
    · rintro ⟨hpos, hone⟩
      exact ⟨fun R' p => hpos _ p, fun R' => hone _⟩
  refine ⟨hL.chargedPhiAtShares_comp, hS, fun R' p => ?_, hsp,
    hL.isExactProfile_iff hsurj, ?_⟩
  · rw [chart_apply, chart_apply, hS, pricingOutput_apply, pricingOutput_apply,
      CountableSkeleton.prodCharge_comp, prodCharge_eq_tsum,
      mapDomain_forgetCopies_duplicate_mult hf]
    rfl
  · rw [mem_boundedChargeProfiles_iff, mem_boundedChargeProfiles_iff, hS, hsp]
    refine and_congr_right fun _ => exists_congr fun C => ⟨fun h R => ?_, fun h R' => h _⟩
    obtain ⟨R', rfl⟩ := hsurj R
    exact h R'

end CountableSkeleton

/-! ### The finite duplication as an instance -/

namespace Skeleton

open SplitGrammar

variable {V : Type*} [Fintype V] [DecidableEq V] {F : Type*} [Fintype F] [DecidableEq F]

/-- **The copy counts of a finite duplication**: at a production read in a rule of the
duplicated alphabet, the number of its references sent to each copy. -/
def duplicateCopyCounts (G : Skeleton V) (A : V)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (R' : SplitRule V A F) (p : G.Production (forgetCopies A F R')) : F →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => (duplicate G A F featOut featSelf).mult R' p (Sum.inr k)

/-- **The copy counts of a finite duplication are a copy assignment** of its countable
skeleton. -/
theorem isCopyAssignment_duplicateCopyCounts (G : Skeleton V) (A : V)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) :
    (G.toCountableSkeleton).IsCopyAssignment A F (G.duplicateCopyCounts A featOut featSelf) := by
  intro R' p
  change (G.duplicateCopyCounts A featOut featSelf R' p).sum (fun _ n => Finsupp.single A n) = _
  rw [← Finsupp.single_sum, Finsupp.sum_fintype _ _ fun _ => rfl]
  change _ = Finsupp.single A (G.mult (forgetCopies A F R') p A)
  rw [← sum_duplicate_mult_copies G A featOut featSelf R' p]
  rfl

/-- **The finite duplication is the countable one**: as a countable skeleton, the duplication
of a finite skeleton has the reference multisets of the duplication of its countable
skeleton at its copy counts. -/
theorem duplicate_toCountableSkeleton_mult (G : Skeleton V) (A : V)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (R' : SplitRule V A F)
    (p : G.Production (forgetCopies A F R')) :
    ((duplicate G A F featOut featSelf).toCountableSkeleton).mult R' p =
      ((G.toCountableSkeleton).duplicate A F (G.duplicateCopyCounts A featOut featSelf)).mult
        R' p := by
  ext S'
  rcases S' with S | k
  · change (duplicate G A F featOut featSelf).mult R' p (Sum.inl S) = _
    rw [duplicate_mult_inl, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ => Sum.inr_ne_inl h,
      Finsupp.subtypeDomain_apply, add_zero]
    rfl
  · change (duplicate G A F featOut featSelf).mult R' p (Sum.inr k) = _
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inr_injective,
      Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ => Sum.inl_ne_inr h, zero_add]
    rfl

end Skeleton

end PricedGrammars
