/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.TreeSystemFixedPoints

/-!
# The fixed points of the tree system as the dead families of components

On a finite productive skeleton `G` with a proper strictly positive law `Q`, the fixed points of
the tree system are in bijection with the *dead families*: sets of supercritical components that
are closed upward under reachability. A fixed point `q` corresponds to the family of
supercritical components on which `q < 1`; its antichain `A(q)` of `TreeSystemFixedPoints` is the
set of members of the family that reach no other member.

## Main definitions

* `Skeleton.IsDeadFamily` — a set of supercritical components closed under reachability from
  supercritical components.
* `Skeleton.treeFamily` — the supercritical components on which a vector `q` is below one.
* `Skeleton.familyMinimal` — the members of a family that reach no other member.

## Main results

* `Skeleton.treeSystem_family` — the family form: `treeFamily q` is a dead family, `A(q)` is its
  set of non-reaching members, `q_R < 1` exactly on the rules in or reaching a member, and
  `q ↦ treeFamily q` is injective and onto the dead families.
* `Skeleton.treeSystem_fixedPoints_deadFamilies_bijection` — the family form with its corollaries:
  finitely many fixed points, the antichain form, a family determined by its minimal members, and
  `1` the fixed point with the empty family.
* `Skeleton.ncard_treeFixedPoints_eq_ncard_deadFamilies` — the two counts agree.
* `Skeleton.deadFamilies_eq_of_independent_pair` — when the supercritical components are two,
  neither reaching the other, the dead families are the empty one, each alone, and both.
* `Skeleton.ncard_treeFixedPoints_of_independent_pair` — for two distinct such components, on a
  productive skeleton with a proper strictly positive law, there are four fixed points.
* `Skeleton.componentRadius_singleton` — the radius of a one-rule component.
* `Skeleton.deadFamilies_eq_of_chain_pair` — when the supercritical components are two, the first
  reaching the second, the dead families are the empty one, the first alone, and
  both.
* `Skeleton.ncard_treeFixedPoints_of_chain_pair` — in that chain, on a productive skeleton with a
  proper strictly positive law, there are three fixed points.
* `Skeleton.not_compReaches_symm` — two distinct components do not reach each other both ways.
* `Skeleton.not_isDeadFamily_second` — in the chain, the second component alone is not a dead
  family.

## Modeling decisions

* `CompReaches D C` means `D` reaches `C` (a rule of `D` reaches a rule of `C`, `D ≠ C`); a dead
  family is closed upward: a supercritical `D` reaching a member is a member.
* The supercritical components of the counts are named by a hypothesis
  `∀ C, IsSupercriticalComponent Q C ↔ C = C₁ ∨ C = C₂`; the skeleton may have any other components,
  subcritical or critical.
* `treeFamily q` and the antichain `treeAntichain` (`A(q)`) of `TreeSystemFixedPoints` are
  related by `treeSystem_family`: `A(q)` is the set of members reaching no other member.

## Scope

Finite productive skeletons, proper strictly positive laws, as in `TreeSystemFixedPoints`.

## Tags

tree system, fixed point, dead family, supercritical component
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The family of a vector `q`: the supercritical components on which `q < 1`. -/
def treeFamily (G : Skeleton V) (Q : G.ProdFun) (q : V → ℝ) : Set (Finset V) :=
  {C | G.IsSupercriticalComponent Q C ∧ ∀ R ∈ C, q R < 1}

/-- A dead family: supercritical components, closed upward under reachability from
supercritical components. -/
def IsDeadFamily (G : Skeleton V) (Q : G.ProdFun) (F : Set (Finset V)) : Prop :=
  (∀ C ∈ F, G.IsSupercriticalComponent Q C) ∧
    ∀ C ∈ F, ∀ D, G.IsSupercriticalComponent Q D → G.CompReaches D C → D ∈ F

theorem strictlyBelow_of_compReaches {C D : Finset V} (hC : G.IsRefComponent C)
    (hD : G.IsRefComponent D) (hne : C ≠ D) {R S : V} (hR : R ∈ C) (hS : S ∈ D)
    (h : Condensation.ReachByStep G R S) : Condensation.StrictlyBelow G S R := by
  refine ⟨h, fun hm => hne ?_⟩
  rw [← component_eq_of_mem_refComponent hC hR, ← component_eq_of_mem_refComponent hD hS,
    Condensation.component_eq_of_mem G hm]

/-- Two distinct components do not reach each other both ways. -/
theorem not_compReaches_symm {C D : Finset V} (hC : G.IsRefComponent C) (hD : G.IsRefComponent D)
    (h : G.CompReaches C D) : ¬ G.CompReaches D C := by
  rintro ⟨-, S', hS', R', hR', hSR⟩
  obtain ⟨hne, R, hR, S, hS, hRS⟩ := h
  have hRS' : Condensation.ReachByStep G R S' := by
    have h' : S' ∈ Condensation.component G S := by
      rw [component_eq_of_mem_refComponent hD hS]
      exact hS'
    rcases (Condensation.mem_component_iff G S S').1 h' with rfl | h'
    · exact hRS
    · exact hRS.trans h'.1
  have hm : S' ∈ Condensation.component G R :=
    Condensation.mem_component_of_reach_of_reach G (Condensation.mem_component_self G R)
      (by rw [component_eq_of_mem_refComponent hC hR]; exact hR') hRS' hSR
  refine hne ?_
  rw [← component_eq_of_mem_refComponent hC hR, ← component_eq_of_mem_refComponent hD hS',
    Condensation.component_eq_of_mem G hm]

namespace IsTreeFixedPoint

variable {Q : G.ProdFun} {q : V → ℝ}

theorem treeAntichain_subset_treeFamily : treeAntichain G Q q ⊆ treeFamily G Q q :=
  fun _ hC => ⟨hC.1, hC.2.1⟩

theorem isDeadFamily (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) : G.IsDeadFamily Q (treeFamily G Q q) := by
  refine ⟨fun C hC => hC.1, fun C hC D hD hDC => ?_⟩
  obtain ⟨hne, R, hR, S, hS, hRS⟩ := hDC
  refine ⟨hD, fun R' hR' => ?_⟩
  by_contra hnot
  have h1 : q R' = 1 := le_antisymm (hq.1 R').2 (not_lt.1 hnot)
  have hRR : q R = 1 := by
    by_cases he : R' = R
    · rw [← he]; exact h1
    · have hmem : R' ∈ Condensation.component G R := by
        rw [component_eq_of_mem_refComponent hD.1 hR]; exact hR'
      exact eq_one_of_reach hQ hpos hq h1
        (Condensation.reach_of_mem_component_of_ne G hmem
          (Condensation.mem_component_self G R) he)
  exact (hC.2 S hS).ne (eq_one_of_reach hQ hpos hq hRR hRS)

theorem treeAntichain_eq (hG : G.Productive) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) :
    treeAntichain G Q q =
      {C ∈ treeFamily G Q q | ∀ D ∈ treeFamily G Q q, ¬ G.CompReaches C D} := by
  ext C
  constructor
  · intro hC
    refine ⟨treeAntichain_subset_treeFamily hC, fun D hD hCD => ?_⟩
    obtain ⟨hne, R, hR, S, hS, hRS⟩ := hCD
    have hb := strictlyBelow_of_compReaches hC.1.1 hD.1.1 hne hR hS hRS
    exact (hD.2 S hS).ne (hC.2.2 R hR S hb)
  · rintro ⟨⟨hsup, hlt⟩, hno⟩
    refine ⟨hsup, hlt, fun R hR S hb => ?_⟩
    by_contra hS1
    have hSlt : q S < 1 := lt_of_le_of_ne (hq.1 S).2 hS1
    obtain ⟨E, hE, hcase⟩ := hq.inOrReaches_of_lt_one hG hQ hpos hSlt
    have hEfam := treeAntichain_subset_treeFamily hE
    have hRC : Condensation.component G R = C := component_eq_of_mem_refComponent hsup.1 hR
    have hSnot := hb.2
    obtain ⟨T, hT, hST⟩ : ∃ T ∈ E, T = S ∨ Condensation.ReachByStep G S T := by
      rcases hcase with hS' | ⟨T, hT, hST⟩
      · exact ⟨S, hS', Or.inl rfl⟩
      · exact ⟨T, hT, Or.inr hST⟩
    by_cases hEC : C = E
    · subst hEC
      rcases hST with rfl | hST
      · exact hSnot (hRC ▸ hT)
      · exact hSnot (Condensation.mem_component_of_reach_of_reach G
          (Condensation.mem_component_self G R) (hRC ▸ hT) hb.1 hST)
    · refine hno E hEfam ⟨hEC, R, hR, T, hT, ?_⟩
      rcases hST with rfl | hST
      · exact hb.1
      · exact hb.1.trans hST

theorem lt_one_iff_inOrReaches (hG : G.Productive) (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hq : IsTreeFixedPoint G Q q) (R : V) :
    q R < 1 ↔ InOrReaches G (treeFamily G Q q) R := by
  constructor
  · intro h
    obtain ⟨C, hC, h'⟩ := hq.inOrReaches_of_lt_one hG hQ hpos h
    exact ⟨C, treeAntichain_subset_treeFamily hC, h'⟩
  · rintro ⟨C, hC, hR | ⟨S, hS, hRS⟩⟩
    · exact hC.2 R hR
    · by_contra hnot
      have h1 : q R = 1 := le_antisymm (hq.1 R).2 (not_lt.1 hnot)
      exact (hC.2 S hS).ne (eq_one_of_reach hQ hpos hq h1 hRS)

end IsTreeFixedPoint

/-- The set of members of a family that reach no other member of it. -/
def familyMinimal (G : Skeleton V) (F : Set (Finset V)) : Set (Finset V) :=
  {C ∈ F | ∀ D ∈ F, ¬ G.CompReaches C D}

theorem isDeadFamily_exists_fixedPoint {Q : G.ProdFun} (hG : G.Productive)
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) {F : Set (Finset V)}
    (hF : G.IsDeadFamily Q F) : ∃ q, IsTreeFixedPoint G Q q ∧ treeFamily G Q q = F := by
  have hA : G.IsSupercriticalAntichain Q (familyMinimal G F) :=
    ⟨fun C hC => hF.1 C hC.1, fun C hC D hD => hC.2 D hD.1⟩
  obtain ⟨q, hq, hqA⟩ := treeSystem_exists_fixedPoint hQ hpos hA
  refine ⟨q, hq, Set.Subset.antisymm ?_ ?_⟩
  · rintro C ⟨hsup, hlt⟩
    obtain ⟨R0, hR0⟩ := hsup.1
    have hR0C : R0 ∈ C := hR0 ▸ Condensation.mem_component_self G R0
    obtain ⟨E, hE, hcase⟩ := hq.inOrReaches_of_lt_one hG hQ hpos (hlt R0 hR0C)
    rw [hqA] at hE
    by_cases hEC : C = E
    · exact hEC ▸ hE.1
    · refine hF.2 E hE.1 C hsup ⟨hEC, R0, hR0C, ?_⟩
      rcases hcase with hh | ⟨T, hT, hRT⟩
      · exact absurd (hR0.symm.trans (component_eq_of_mem_refComponent (hF.1 E hE.1).1 hh)) hEC
      · exact ⟨T, hT, hRT⟩
  · intro C hC
    refine ⟨hF.1 C hC, ?_⟩
    have key : ∀ R, Condensation.component G R ∈ F → InOrReaches G (familyMinimal G F) R := by
      intro R
      refine Condensation.strictlyBelow_induction G
        (P := fun R => Condensation.component G R ∈ F → InOrReaches G (familyMinimal G F) R)
        (fun R ih hR => ?_) R
      by_cases hmin : ∀ D ∈ F, ¬ G.CompReaches (Condensation.component G R) D
      · exact ⟨_, ⟨hR, hmin⟩, Or.inl (Condensation.mem_component_self G R)⟩
      · push Not at hmin
        obtain ⟨D, hD, hne, R', hR', S, hS, hRS⟩ := hmin
        have hbel : Condensation.StrictlyBelow G S R' := by
          refine ⟨hRS, fun hm => hne ?_⟩
          rw [← Condensation.component_eq_of_mem G hR', ← Condensation.component_eq_of_mem G hm]
          exact component_eq_of_mem_refComponent (hF.1 D hD).1 hS
        have hSD : Condensation.component G S ∈ F := by
          rw [component_eq_of_mem_refComponent (hF.1 D hD).1 hS]; exact hD
        have hbel' := (Condensation.strictlyBelow_iff_of_mem_component G hR' S).1 hbel
        exact inOrReaches_of_reach hbel'.1 (ih S hbel' hSD)
    intro R hRC
    have h := key R (by rw [component_eq_of_mem_refComponent (hF.1 C hC).1 hRC]; exact hC)
    exact hq.lt_one_of_inOrReaches hQ hpos (by rw [hqA]; exact h)

/-- **The tree system's fixed points as dead families** (the family form of
`treeSystem_fixedPoints`), on a finite productive skeleton at a proper strictly positive law:
`q ↦ treeFamily q` is a bijection from the fixed points onto the dead families; `A(q)` is the set
of members of `treeFamily q` that reach no other member; `q_R < 1` exactly on the rules in or
reaching a member. -/
theorem treeSystem_family {Q : G.ProdFun} (hG : G.Productive)
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) :
    (∀ q, IsTreeFixedPoint G Q q →
      G.IsDeadFamily Q (treeFamily G Q q) ∧
      treeAntichain G Q q = familyMinimal G (treeFamily G Q q) ∧
      ∀ R, q R < 1 ↔ InOrReaches G (treeFamily G Q q) R) ∧
    (∀ q q', IsTreeFixedPoint G Q q → IsTreeFixedPoint G Q q' →
      treeFamily G Q q = treeFamily G Q q' → q = q') ∧
    (∀ F, G.IsDeadFamily Q F → ∃ q, IsTreeFixedPoint G Q q ∧ treeFamily G Q q = F) :=
  ⟨fun _ hq => ⟨hq.isDeadFamily hQ hpos, hq.treeAntichain_eq hG hQ hpos,
      hq.lt_one_iff_inOrReaches hG hQ hpos⟩,
    fun _ _ hq hq' h => treeSystem_antichain_injective hG hQ hpos hq hq'
      ((hq.treeAntichain_eq hG hQ hpos).trans (h ▸ (hq'.treeAntichain_eq hG hQ hpos).symm)),
    fun _ hF => isDeadFamily_exists_fixedPoint hG hQ hpos hF⟩

/-- **The bijection with the dead families, in full.** On a finite productive skeleton at a proper
strictly positive law: `q ↦ treeFamily q` takes fixed points to dead families, is injective and
onto them; the fixed points are finitely many; `q` is determined by its antichain `A(q)`, and
every supercritical antichain is some `A(q)`; a dead family is determined by its minimal members
(`familyMinimal`); and `1` is a tree fixed point whose family is empty. -/
theorem treeSystem_fixedPoints_deadFamilies_bijection (G : Skeleton V) (hG : G.Productive)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) :
    (∀ q : V → ℝ, IsTreeFixedPoint G Q q → G.IsDeadFamily Q (treeFamily G Q q)) ∧
    (∀ q q' : V → ℝ, IsTreeFixedPoint G Q q → IsTreeFixedPoint G Q q' →
      treeFamily G Q q = treeFamily G Q q' → q = q') ∧
    (∀ F : Set (Finset V), G.IsDeadFamily Q F →
      ∃ q : V → ℝ, IsTreeFixedPoint G Q q ∧ treeFamily G Q q = F) ∧
    {q : V → ℝ | IsTreeFixedPoint G Q q}.Finite ∧
    (∀ q q' : V → ℝ, IsTreeFixedPoint G Q q → IsTreeFixedPoint G Q q' →
      treeAntichain G Q q = treeAntichain G Q q' → q = q') ∧
    (∀ A : Set (Finset V), G.IsSupercriticalAntichain Q A →
      ∃ q : V → ℝ, IsTreeFixedPoint G Q q ∧ treeAntichain G Q q = A) ∧
    (∀ F F' : Set (Finset V), G.IsDeadFamily Q F → G.IsDeadFamily Q F' →
      familyMinimal G F = familyMinimal G F' → F = F') ∧
    (IsTreeFixedPoint G Q 1 ∧ treeFamily G Q 1 = ∅) := by
  have hfam := treeSystem_family hG hQ hpos
  have hfp := treeSystem_fixedPoints hG hQ hpos
  refine ⟨fun q hq => (hfam.1 q hq).1, hfam.2.1, hfam.2.2,
    Set.Finite.of_injOn (f := treeFamily G Q) (t := Set.univ) (Set.mapsTo_univ _ _)
      (fun q hq q' hq' h => hfam.2.1 q q' hq hq' h) Set.finite_univ,
    hfp.2.1, hfp.2.2.1, fun F F' hF hF' h => ?_, ?_⟩
  · obtain ⟨q, hq, hqF⟩ := hfam.2.2 F hF
    obtain ⟨q', hq', hqF'⟩ := hfam.2.2 F' hF'
    have hq1 : q = q' := hfp.2.1 q q' hq hq'
      (((hfam.1 q hq).2.1.trans (congrArg (familyMinimal G) hqF)).trans
        (h.trans ((hfam.1 q' hq').2.1.trans (congrArg (familyMinimal G) hqF')).symm))
    exact hqF.symm.trans ((congrArg (treeFamily G Q) hq1).trans hqF')
  · obtain ⟨q, hq, hqF⟩ := hfam.2.2 ∅ ⟨fun _ h => h.elim, fun _ h => h.elim⟩
    have h1 : q = 1 := funext fun R => le_antisymm (hq.1 R).2 (not_lt.mp fun h => by
      obtain ⟨_, hC, _⟩ := ((hfam.1 q hq).2.2 R).mp h
      exact (hqF ▸ hC : _ ∈ (∅ : Set (Finset V))).elim)
    exact h1 ▸ ⟨hq, hqF⟩

/-- The fixed points of the tree system in `[0,1]^V` are as many as the dead families. Here `G` is
productive and `Q` proper and strictly positive. -/
theorem ncard_treeFixedPoints_eq_ncard_deadFamilies {Q : G.ProdFun} (hG : G.Productive)
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) :
    {q : V → ℝ | IsTreeFixedPoint G Q q}.ncard = {F | G.IsDeadFamily Q F}.ncard := by
  obtain ⟨h1, h2, h3⟩ := treeSystem_family hG hQ hpos
  refine Set.ncard_congr (fun q _ => treeFamily G Q q) (fun q hq => (h1 q hq).1)
    (fun q q' hq hq' h => h2 q q' hq hq' h) (fun F hF => ?_)
  obtain ⟨q, hq, hqF⟩ := h3 F hF
  exact ⟨q, hq, hqF⟩

/-- When the supercritical components are `C₁` and `C₂`, neither reaching the other, the dead
families are `∅`, `{C₁}`, `{C₂}` and `{C₁, C₂}`. -/
theorem deadFamilies_eq_of_independent_pair {Q : G.ProdFun} {C₁ C₂ : Finset V}
    (hsup : ∀ C, G.IsSupercriticalComponent Q C ↔ C = C₁ ∨ C = C₂)
    (h12 : ¬ G.CompReaches C₁ C₂) (h21 : ¬ G.CompReaches C₂ C₁) :
    {F | G.IsDeadFamily Q F} = {∅, {C₁}, {C₂}, {C₁, C₂}} := by
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, IsDeadFamily]
  constructor
  · rintro ⟨hF, -⟩
    have hsub : ∀ C ∈ F, C = C₁ ∨ C = C₂ := fun C hC => (hsup C).1 (hF C hC)
    by_cases a : C₁ ∈ F <;> by_cases b : C₂ ∈ F
    · exact Or.inr (Or.inr (Or.inr (Set.ext fun C => by
        constructor
        · intro hC; rcases hsub C hC with rfl | rfl <;> simp
        · intro hC; rcases hC with rfl | rfl <;> assumption)))
    · exact Or.inr (Or.inl (Set.ext fun C => by
        constructor
        · intro hC; rcases hsub C hC with rfl | rfl
          · rfl
          · exact absurd hC b
        · intro hC; rw [hC]; exact a))
    · exact Or.inr (Or.inr (Or.inl (Set.ext fun C => by
        constructor
        · intro hC; rcases hsub C hC with rfl | rfl
          · exact absurd hC a
          · rfl
        · intro hC; rw [hC]; exact b)))
    · exact Or.inl (Set.eq_empty_of_forall_notMem fun C hC => by
        rcases hsub C hC with rfl | rfl
        · exact a hC
        · exact b hC)
  · intro h
    refine ⟨fun C hC => ?_, fun C hC D hD hDC => ?_⟩
    · rcases h with rfl | rfl | rfl | rfl
      · exact absurd hC (Set.notMem_empty C)
      · rw [Set.mem_singleton_iff.1 hC]; exact (hsup _).2 (Or.inl rfl)
      · rw [Set.mem_singleton_iff.1 hC]; exact (hsup _).2 (Or.inr rfl)
      · rcases hC with rfl | rfl
        · exact (hsup _).2 (Or.inl rfl)
        · exact (hsup _).2 (Or.inr rfl)
    · rcases (hsup D).1 hD with rfl | rfl <;> rcases h with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd hC (Set.notMem_empty _)
        | (rcases hC with rfl | rfl <;> simp_all)

/-- When the supercritical components are `C₁` and `C₂`, and `C₁` reaches `C₂`, the dead families
are `∅`, `{C₁}` and `{C₁, C₂}`; the second component alone is not one
(`Skeleton.not_isDeadFamily_second`). -/
theorem deadFamilies_eq_of_chain_pair {Q : G.ProdFun} {C₁ C₂ : Finset V}
    (hsup : ∀ C, G.IsSupercriticalComponent Q C ↔ C = C₁ ∨ C = C₂)
    (h12 : G.CompReaches C₁ C₂) :
    {F | G.IsDeadFamily Q F} = {∅, {C₁}, {C₁, C₂}} := by
  have h21 : ¬ G.CompReaches C₂ C₁ := not_compReaches_symm ((hsup _).2 (Or.inl rfl)).1
    ((hsup _).2 (Or.inr rfl)).1 h12
  have hne : C₁ ≠ C₂ := h12.1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, IsDeadFamily]
  constructor
  · rintro ⟨hF, hcl⟩
    have hsub : ∀ C ∈ F, C = C₁ ∨ C = C₂ := fun C hC => (hsup C).1 (hF C hC)
    by_cases a : C₁ ∈ F
    · by_cases b : C₂ ∈ F
      · exact Or.inr (Or.inr (Set.ext fun C => by
          constructor
          · intro hC; rcases hsub C hC with rfl | rfl <;> simp
          · intro hC; rcases hC with rfl | rfl <;> assumption))
      · exact Or.inr (Or.inl (Set.ext fun C => by
          constructor
          · intro hC; rcases hsub C hC with rfl | rfl
            · rfl
            · exact absurd hC b
          · intro hC; rw [hC]; exact a))
    · have b : C₂ ∉ F := fun b => a (hcl C₂ b C₁ ((hsup _).2 (Or.inl rfl)) h12)
      exact Or.inl (Set.eq_empty_of_forall_notMem fun C hC => by
        rcases hsub C hC with rfl | rfl
        · exact a hC
        · exact b hC)
  · intro h
    refine ⟨fun C hC => ?_, fun C hC D hD hDC => ?_⟩
    · rcases h with rfl | rfl | rfl
      · exact absurd hC (Set.notMem_empty C)
      · rw [Set.mem_singleton_iff.1 hC]; exact (hsup _).2 (Or.inl rfl)
      · rcases hC with rfl | rfl
        · exact (hsup _).2 (Or.inl rfl)
        · exact (hsup _).2 (Or.inr rfl)
    · rcases (hsup D).1 hD with rfl | rfl <;> rcases h with rfl | rfl | rfl
      all_goals first
        | exact absurd hC (Set.notMem_empty _)
        | (rcases hC with rfl | rfl <;> simp_all)

/-- When the supercritical components are `C₁` and `C₂`, and `C₁` reaches `C₂`, the second component
alone is not a dead family. -/
theorem not_isDeadFamily_second {Q : G.ProdFun} {C₁ C₂ : Finset V}
    (hsup : ∀ C, G.IsSupercriticalComponent Q C ↔ C = C₁ ∨ C = C₂)
    (h12 : G.CompReaches C₁ C₂) : ¬ G.IsDeadFamily Q {C₂} := fun h =>
  h12.1 (Set.mem_singleton_iff.1 (h.2 C₂ rfl C₁ ((hsup _).2 (Or.inl rfl)) h12))

/-- The tree system has four fixed points in `[0,1]^V` when the two supercritical components are
independent. Here `G` is productive and `Q` proper and strictly positive. -/
theorem ncard_treeFixedPoints_of_independent_pair {Q : G.ProdFun} {C₁ C₂ : Finset V}
    (hG : G.Productive) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsup : ∀ C, G.IsSupercriticalComponent Q C ↔ C = C₁ ∨ C = C₂)
    (hne : C₁ ≠ C₂) (h12 : ¬ G.CompReaches C₁ C₂) (h21 : ¬ G.CompReaches C₂ C₁) :
    {q : V → ℝ | IsTreeFixedPoint G Q q}.ncard = 4 := by
  rw [ncard_treeFixedPoints_eq_ncard_deadFamilies hG hQ hpos,
    deadFamilies_eq_of_independent_pair hsup h12 h21]
  have e1 : ({C₁} : Set (Finset V)) ≠ {C₂} := fun h => hne (Set.singleton_eq_singleton_iff.1 h)
  have e2 : ({C₁} : Set (Finset V)) ≠ {C₁, C₂} := fun h => hne (by
    have : C₂ ∈ ({C₁} : Set (Finset V)) := h ▸ (by simp)
    exact (Set.mem_singleton_iff.1 this).symm)
  have e3 : ({C₂} : Set (Finset V)) ≠ {C₁, C₂} := fun h => hne (by
    have : C₁ ∈ ({C₂} : Set (Finset V)) := h ▸ (by simp)
    exact Set.mem_singleton_iff.1 this)
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair e3]
  · simp [e1, e2]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨(Set.singleton_ne_empty _).symm, (Set.singleton_ne_empty _).symm,
      (Set.insert_nonempty _ _).ne_empty.symm⟩

/-- The tree system has three fixed points in `[0,1]^V` in the chain. Here `G` is productive, `Q` is
proper and strictly positive, and its supercritical components are `C₁` and `C₂`, of which `C₁`
reaches `C₂`. -/
theorem ncard_treeFixedPoints_of_chain_pair {Q : G.ProdFun} {C₁ C₂ : Finset V}
    (hG : G.Productive) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsup : ∀ C, G.IsSupercriticalComponent Q C ↔ C = C₁ ∨ C = C₂)
    (h12 : G.CompReaches C₁ C₂) :
    {q : V → ℝ | IsTreeFixedPoint G Q q}.ncard = 3 := by
  rw [ncard_treeFixedPoints_eq_ncard_deadFamilies hG hQ hpos,
    deadFamilies_eq_of_chain_pair hsup h12]
  have e2 : ({C₁} : Set (Finset V)) ≠ {C₁, C₂} := fun h => h12.1 (by
    have : C₂ ∈ ({C₁} : Set (Finset V)) := h ▸ (by simp)
    exact (Set.mem_singleton_iff.1 this).symm)
  rw [Set.ncard_insert_of_notMem, Set.ncard_pair e2]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨(Set.singleton_ne_empty _).symm, (Set.insert_nonempty _ _).ne_empty.symm⟩

/-- The radius of a one-rule component is the absolute value of its diagonal entry of the
mean matrix. -/
theorem componentRadius_singleton (Q : G.ProdFun) (R : V) :
    G.componentRadius Q {R} = ENNReal.ofReal |G.meanMatrix Q R R| := by
  classical
  unfold componentRadius
  have hM : (((G.meanMatrix Q).submatrix ((↑) : ({R} : Finset V) → V)
      ((↑) : ({R} : Finset V) → V)).map Complex.ofReal) =
      algebraMap ℂ (Matrix ({R} : Finset V) ({R} : Finset V) ℂ) (G.meanMatrix Q R R : ℂ) := by
    ext i j
    have hi : i = j := Subsingleton.elim _ _
    have hiR : (i : V) = R := Finset.mem_singleton.1 i.2
    subst hi
    simp [Matrix.algebraMap_eq_diagonal, hiR]
  rw [hM, spectralRadius, spectrum.scalar_eq]
  simp only [iSup_singleton]
  rw [Complex.nnnorm_real]
  simp [ENNReal.ofReal]
  rfl

end Skeleton

end PricedGrammars
