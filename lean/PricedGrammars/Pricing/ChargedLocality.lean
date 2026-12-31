/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ChargedMaxDerivationProb
public import PricedGrammars.Skeleton.DescendantRestrict

/-!
# The derivation-count recursion, locality, and what a sub-skeleton shows above it

`ChargedMaxDerivationProb` prices the minimal derivations of a rule at an export vector `pool`,
through the maximal derivation probability `maxDerivProb G pool R`; `Condensation` charges a
production by the reciprocal of the count below it at that export vector (`Condensation.charge`).
This file defines one round of the derivation-count recursion, `pool ↦ (maxDerivProb G pool ·)⁻¹`,
and its iterate from the constant vector `1`, and proves two transport facts about the charge: a
rule's component reads the export vector only strictly below itself, and outside a forward-closed
sub-skeleton two skeletons with matching productions have the same reachability, the same components
and (for export vectors agreeing outside the sub-skeleton and at its entry rule) the same charges.

## Main definitions

* `derivationCountStep G pool R` — one round of the derivation-count recursion,
  `(maxDerivProb G pool R)⁻¹`.
* `derivationCountIter G k` — the iterate of `derivationCountStep` from the constant vector `1`.

## Main results

* `below_congr_of_eq_off_component`, `charge_congr_of_eq_off_component` — locality: the count below,
  and the charge of, a production of a rule of `R`'s component read the export vector only at rules
  outside that component that `R` reaches.
* `mem_of_reach_of_descClosed`, `not_mem_of_mem_component` — a forward-closed set is closed under
  reachability, so the component of a rule outside it lies wholly outside it.
* `reach_congr_of_refs`, `reach_congr_outside`, `component_congr_outside` — for two skeletons
  related outside a sub-skeleton `D` by per-rule equivalences of productions preserving
  multiplicities, and with `D` forward-closed in both: the reachability and the components agree
  outside `D` (the references agree there by `Condensation.refs_congr_outside` of
  `PricedGrammars.Skeleton.ReferenceComponents`).
* `charge_congr_outside` — under the same correspondence, with every production of a rule
  outside `D` entering `D` only at an entry rule `R₀`, and export vectors agreeing outside `D`
  and at `R₀`: the charges of corresponding productions agree.

## Modeling decisions

* **Locality is stated as agreement STRICTLY BELOW the component, and the two export vectors may
  differ ON it.** The component's own charges read `pool` only off the component (`below`), so for
  two export vectors that agree there the charges of the component coincide, whatever the export
  vectors do on the component itself.
* **The sub-skeleton is a `DescendantRestrict.DescClosed` set.** That predicate — every rule a
  production of a member names is a member — is the forward-closure hypothesis, and it is reused
  by name rather than restated. The entry condition is separate: from outside the set, only the
  entry rule is referenced.
* The two skeletons share the rule type `V`; their productions are matched outside `D` by
  explicit equivalences `e`, and multiplicities are compared through them (`hm`).

## Scope

* The results are about the charge of `Condensation.charge` (the reciprocal of the count below
  a production at the export vector), not about an arbitrary positive charge.
* No fixed point of the derivation-count recursion is constructed here, and nothing is said about
  the convergence of `derivationCountIter` or the uniqueness of a self-consistent export vector.
* The transport results compare charges only; nothing here compares the solves, solved
  charges or assignments of the two skeletons. Agreement of the export vectors outside the
  sub-skeleton and at its entry rule is a hypothesis (`hout`, `h0`), not derived.
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Locality: the component reads the export vector only strictly below itself -/

/-- The count below a production of a rule of `R`'s component reads the export vector only at
rules outside that component that `R` reaches. -/
lemma below_congr_of_eq_off_component (G : Skeleton V) (pool pool' : V → ℝ) {R : V}
    (h : ∀ T : V, T ∉ component G R → ReachByStep G R T → pool T = pool' T) {S : V}
    (hS : S ∈ component G R)
    (p : G.Production S) : below G pool S p = below G pool' S p := by
  have hcomp : component G S = component G R := component_eq_of_mem G hS
  simp only [below, hcomp]
  refine Finset.prod_congr rfl fun T hT => ?_
  have hTnot : T ∉ component G R := (Finset.mem_filter.mp hT).2
  by_cases hm : G.mult S p T = 0
  · rw [hm, pow_zero, pow_zero]
  · have hreach : ReachByStep G R T := by
      rcases (mem_component_iff G R S).mp hS with rfl | ⟨hRS, -⟩
      · exact reach_of_mult_ne_zero G p hm
      · exact hRS.trans (reach_of_mult_ne_zero G p hm)
    rw [h T hTnot hreach]

/-- The charge of a production of a rule of `R`'s component reads the export vector only at
rules outside that component that `R` reaches. -/
lemma charge_congr_of_eq_off_component (G : Skeleton V) (pool pool' : V → ℝ) {R : V}
    (h : ∀ T : V, T ∉ component G R → ReachByStep G R T → pool T = pool' T) {S : V}
    (hS : S ∈ component G R)
    (p : G.Production S) : charge G pool S p = charge G pool' S p := by
  rw [charge, charge, below_congr_of_eq_off_component G pool pool' h hS p]

/-! ### The derivation-count recursion and its iterate -/

/-- One round of the derivation-count recursion: what a rule exports when the export vector below it
is the one supplied. JUNK VALUE: `0` where `maxDerivProb G pool R = 0`. -/
noncomputable def derivationCountStep (G : Skeleton V) (pool : V → ℝ) (R : V) : ℝ :=
  (maxDerivProb G pool R)⁻¹

/-- The **derivation-count iterate** from the constant vector `1`. -/
noncomputable def derivationCountIter (G : Skeleton V) : ℕ → V → ℝ
  | 0 => fun _ => 1
  | k + 1 => derivationCountStep G (derivationCountIter G k)

@[simp] lemma derivationCountIter_zero (G : Skeleton V) (R : V) : derivationCountIter G 0 R
    = 1 := rfl

/-! ### Abstraction soundness: what a sub-skeleton shows the rules above it -/

omit [DecidableEq V] in
/-- A rule of a forward-closed set reaches only rules of that set. -/
lemma mem_of_reach_of_descClosed (G : Skeleton V) {D : Finset V}
    (hD : DescendantRestrict.DescClosed G D) {S T : V} (hS : S ∈ D) (h : ReachByStep G S T) :
    T ∈ D := by
  have h' : Relation.TransGen (Refs G) S T := h
  clear h
  induction h' with
  | single hb => obtain ⟨p, hp⟩ := hb; exact hD S hS p _ hp
  | @tail b c _ hbc ih => obtain ⟨p, hp⟩ := hbc; exact hD b ih p c hp

/-- The component of a rule outside a forward-closed set lies wholly outside it. -/
lemma not_mem_of_mem_component (G : Skeleton V) {D : Finset V}
    (hD : DescendantRestrict.DescClosed G D) {R S : V} (hR : R ∉ D) (hS : S ∈ component G R) : S ∉ D
        := by
  rcases (mem_component_iff G R S).mp hS with rfl | ⟨-, hSR⟩
  · exact hR
  · exact fun hmem => hR (mem_of_reach_of_descClosed G hD hmem hSR)

omit [DecidableEq V] in
/-- A reference path between rules outside a forward-closed set never enters it, so it transports
to any skeleton with the same references outside. -/
lemma reach_congr_of_refs (G G' : Skeleton V) {D : Finset V}
    (hcl : DescendantRestrict.DescClosed G D)
    (hrefs : ∀ T : V, T ∉ D → ∀ S : V, Refs G T S → Refs G' T S) {R : V} (hR : R ∉ D) :
    ∀ {S : V}, ReachByStep G R S → S ∉ D → ReachByStep G' R S := by
  intro S h
  have h' : Relation.TransGen (Refs G) R S := h
  clear h
  induction h' with
  | single hb => exact fun _ => Relation.TransGen.single (hrefs R hR _ hb)
  | @tail b c _ hbc ih =>
      intro hc
      have hb : b ∉ D := fun hmem => hc (by obtain ⟨p, hp⟩ := hbc; exact hcl b hmem p c hp)
      exact (ih hb).tail (hrefs b hb c hbc)

omit [DecidableEq V] in
/-- **Outside the sub-skeleton the two skeletons have the same reachability.** Here `G` and `G'`
have, at every rule outside the set `D`, matched productions with the same multiplicities, `D` is
forward-closed in both, and `R` and `S` lie outside `D`. -/
lemma reach_congr_outside (G G' : Skeleton V) {D : Finset V}
    (e : ∀ R : V, R ∉ D → (G'.Production R ≃ G.Production R))
    (hm : ∀ (R : V) (h : R ∉ D) (p : G'.Production R) (S : V), G'.mult R p S = G.mult R (e R h p) S)
    (hcl : DescendantRestrict.DescClosed G D) (hcl' : DescendantRestrict.DescClosed G' D) {R S : V}
    (hR : R ∉ D) (hS : S ∉ D) : ReachByStep G' R S ↔ ReachByStep G R S :=
  ⟨fun h => reach_congr_of_refs G' G hcl'
      (fun _T hT U hU => (refs_congr_outside G G' e hm hT U).mp hU) hR h hS,
    fun h => reach_congr_of_refs G G' hcl
      (fun _T hT U hU => (refs_congr_outside G G' e hm hT U).mpr hU) hR h hS⟩

/-- **Outside the sub-skeleton the two skeletons have the same components.** A path that enters the
sub-skeleton stays in it, so mutual reachability between rules outside it is decided outside it.
Here `G` and `G'` have, at every rule outside the set `D`, matched productions with the same
multiplicities, `D` is forward-closed in both, and `R` lies outside `D`. -/
lemma component_congr_outside (G G' : Skeleton V) {D : Finset V}
    (e : ∀ R : V, R ∉ D → (G'.Production R ≃ G.Production R))
    (hm : ∀ (R : V) (h : R ∉ D) (p : G'.Production R) (S : V), G'.mult R p S = G.mult R (e R h p) S)
    (hcl : DescendantRestrict.DescClosed G D) (hcl' : DescendantRestrict.DescClosed G' D) {R : V}
    (hR : R ∉ D) : component G' R = component G R := by
  ext S
  rw [mem_component_iff, mem_component_iff]
  by_cases hS : S ∈ D
  · refine iff_of_false (fun hcase => ?_) fun hcase => ?_
    · rcases hcase with rfl | ⟨-, h2⟩
      · exact hR hS
      · exact hR (mem_of_reach_of_descClosed G' hcl' hS h2)
    · rcases hcase with rfl | ⟨-, h2⟩
      · exact hR hS
      · exact hR (mem_of_reach_of_descClosed G hcl hS h2)
  · rw [reach_congr_outside G G' e hm hcl hcl' hR hS,
      reach_congr_outside G G' e hm hcl hcl' hS hR]

/-- **Outside the sub-skeleton the charges agree**, as soon as the export vectors agree outside it
and at the entry rule: a production of a rule outside the sub-skeleton references it only at the
entry rule. Here `G` and `G'` have, at every rule outside the sub-skeleton, matched productions with
the same multiplicities and the same components, and the charges compared are those of matched
productions. -/
lemma charge_congr_outside (G G' : Skeleton V) (pool pool' : V → ℝ) {D : Finset V} {R₀ : V}
    (e : ∀ R : V, R ∉ D → (G'.Production R ≃ G.Production R))
    (hm : ∀ (R : V) (h : R ∉ D) (p : G'.Production R) (S : V), G'.mult R p S = G.mult R (e R h p) S)
    (hcomp : ∀ S : V, S ∉ D → component G' S = component G S)
    (hentry : ∀ R : V, R ∉ D → ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S ∈ D → S = R₀)
    (hout : ∀ S : V, S ∉ D → pool' S = pool S) (h0 : pool' R₀ = pool R₀) {R : V} (hR : R ∉ D)
    (p : G'.Production R) : charge G' pool' R p = charge G pool R (e R hR p) := by
  have hb : below G' pool' R p = below G pool R (e R hR p) := by
    simp only [below, hcomp R hR]
    refine Finset.prod_congr rfl fun T _ => ?_
    rw [hm R hR p T]
    by_cases hmT : G.mult R (e R hR p) T = 0
    · rw [hmT, pow_zero, pow_zero]
    · by_cases hTD : T ∈ D
      · rw [hentry R hR (e R hR p) T hmT hTD, h0]
      · rw [hout T hTD]
  rw [charge, charge, hb]

end Condensation

end PricedGrammars
