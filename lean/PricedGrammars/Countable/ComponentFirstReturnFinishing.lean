/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.FiniteRuleFinishing
import PricedGrammars.Countable.LeastShareScaleByClass

/-!
# Finishing on a component: no unfinished mass at a rule and a superharmonic vector

At a rule `o`, a strictly positive law on a productive skeleton finishes from every rule of the
component `C(o)` exactly when it has no unfinished mass at the one-rule core `{o}` and the mean
matrix restricted to `C(o)` has a superharmonic vector that is positive and finite at every rule
of `C(o)`. The second condition is the local rate at `o` at most one: return paths to `o` stay in
`C(o)`, so the local rate is the restricted kernel's, and an irreducible kernel has a positive
finite superharmonic vector exactly when its convergence norm is at most one.

## Main results

* `CountableSkeleton.convergenceNorm_restrict_component` — for any rows, the convergence norm of
  the mean matrix restricted to `C(o)` at `o` is the convergence norm of the mean matrix at `o`.
* `CountableSkeleton.isIrreducible_restrict_component` — for a strictly positive law, if `o`
  references itself through a path, the mean matrix restricted to `C(o)` is irreducible.
* The criterion on a component,
  `CountableSkeleton.extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_exists_restrict_smul_le`
  — `G` productive, `Q` strictly positive, `R ∈ C(o)`: `q(R) = 1` iff `em_{{o}}(o) = 0` and some
  `y` positive and finite on `C(o)` has `M_Q|_{C(o)} y ≤ y`.
* The criterion on an irreducible skeleton, in the namespace `CountableSkeleton`,
  `extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_exists_meanMatrix_smul_le`: with `G`
  productive, `Q` strictly positive and `M_Q` irreducible, at every rule: `q(R) = 1` iff
  `em_{{o}}(o) = 0` and some `y` positive and finite on `V` has `M_Q y ≤ y`.
* `CountableSkeleton.convergenceNorm_firstEntranceKernel_le_one` — `M_Q` irreducible,
  `ρ_loc(o) ≤ 1`: the first-entrance kernel at every set `V₀` has convergence norm at most one.
* `CountableSkeleton.not_hasOpenBlock_of_forall_localRate_le_one` — finitely many rules, `G`
  productive, `Q` strictly positive, local rates at most one: no open block at any `V₀`.

## Modeling decisions

* **Positive means positive and finite.** The vector `y` is asked positive AND finite at every
  rule: the vector `∞` satisfies `M y ≤ y` for every kernel, so without finiteness the condition
  would always hold and the equivalence would fail at every supercritical law with `em = 0`.
* **The restricted kernel** is `NonnegKernel.restrict` of `M_Q` to the component's rules; an
  acyclic component (no path from `o` back to `o`) has the zero restricted kernel, local rate `0`,
  and the vector `1`.

## Scope

* Boundedly many references per production and finitely many productions at every rule are not used.
  The criterion is at one-rule cores `{o}`. At a core rule set of several rules only one direction
  is proved, with `M_Q` irreducible: local rate at most one bounds the first-entrance kernel; the
  converse is not proved here.
* The absence of an open block is proved at finitely many rules and local rates at most one
  only; at a law with a local rate above one it is not proved here.

## Tags

countable skeleton, component, finishing, superharmonic vector, convergence norm, local rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- A nonzero entry of a power `n + 1` of the mean matrix is a nonempty path of references. -/
theorem transGen_refs_of_meanMatrix_pow_succ_ne_zero (Q : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ (n : ℕ) {i j : V}, (G.meanMatrix Q ^ (n + 1)) i j ≠ 0 → Relation.TransGen G.Refs i j := by
  intro n
  induction n with
  | zero =>
    intro i j h
    rw [zero_add, pow_one] at h
    obtain ⟨p, -, hp⟩ := (meanMatrix_ne_zero_iff Q i j).1 h
    exact Relation.TransGen.single ⟨p, hp⟩
  | succ n ih =>
    intro i j h
    rw [pow_succ, NonnegKernel.mul_apply] at h
    obtain ⟨m, hm⟩ : ∃ m, (G.meanMatrix Q ^ (n + 1)) i m * G.meanMatrix Q m j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (ENNReal.tsum_eq_zero.2 hc)
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hm
    obtain ⟨p, -, hp⟩ := (meanMatrix_ne_zero_iff Q m j).1 h2
    exact (ih h1).tail ⟨p, hp⟩

/-- A nonzero entry of a power of the mean matrix is a path of references. -/
theorem reach_of_meanMatrix_pow_ne_zero (Q : ∀ R, G.Production R → ℝ≥0∞) {n : ℕ} {i j : V}
    (h : (G.meanMatrix Q ^ n) i j ≠ 0) : G.Reach i j := by
  rcases n with _ | n
  · rw [pow_zero] at h
    by_contra hij
    exact h (NonnegKernel.one_apply_of_ne fun h' => hij (h' ▸ Relation.ReflTransGen.refl))
  · exact (transGen_refs_of_meanMatrix_pow_succ_ne_zero Q n h).to_reflTransGen

/-- **Paths between rules of a component stay in it**: on `C(o)`, the powers of the mean matrix
are the powers of its restriction to `C(o)`. -/
theorem meanMatrix_pow_apply_eq_restrict_component (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    ∀ (n : ℕ) (i j : G.component o),
      (G.meanMatrix Q ^ n) i j = ((G.meanMatrix Q).restrict (G.component o) ^ n) i j := by
  intro n
  induction n with
  | zero =>
    intro i j
    by_cases h : i = j
    · subst h
      rw [pow_zero, pow_zero, NonnegKernel.one_apply_self, NonnegKernel.one_apply_self]
    · rw [pow_zero, pow_zero, NonnegKernel.one_apply_of_ne (fun h' => h (Subtype.ext h')),
        NonnegKernel.one_apply_of_ne h]
  | succ n ih =>
    intro i j
    rw [pow_succ, pow_succ, NonnegKernel.mul_apply, NonnegKernel.mul_apply]
    simp only [← ih, NonnegKernel.restrict_apply]
    symm
    refine tsum_subtype_eq_of_support_subset
      (f := fun m => (G.meanMatrix Q ^ n) i m * G.meanMatrix Q m j) ?_
    intro m hm
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (Function.mem_support.1 hm)
    obtain ⟨p, -, hp⟩ := (meanMatrix_ne_zero_iff Q m j).1 h2
    exact ⟨(mem_component_iff.1 i.2).1.trans (reach_of_meanMatrix_pow_ne_zero Q h1),
      (Relation.ReflTransGen.single ⟨p, hp⟩).trans (mem_component_iff.1 j.2).2⟩

/-- **The local rate is read on the component**: for any rows, the convergence norm at `o` of the
mean matrix restricted to `C(o)` is the convergence norm of the mean matrix at `o`. -/
theorem convergenceNorm_restrict_component (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    ((G.meanMatrix Q).restrict (G.component o)).convergenceNorm ⟨o, self_mem_component o⟩ =
      (G.meanMatrix Q).convergenceNorm o := by
  simp only [NonnegKernel.convergenceNorm, ← meanMatrix_pow_apply_eq_restrict_component]

/-- **A cyclic component carries an irreducible kernel**: for a strictly positive law, if `o`
references itself through a path, the mean matrix restricted to `C(o)` is irreducible. -/
theorem isIrreducible_restrict_component {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {o : V}
    (hcyc : Relation.TransGen G.Refs o o) :
    ((G.meanMatrix Q.rows).restrict (G.component o)).IsIrreducible := by
  set C := G.component o with hC
  have hstep : ∀ a b : C, G.Refs a b → (G.meanMatrix Q.rows).restrict C a b ≠ 0 :=
    fun a b h => by
      rw [NonnegKernel.restrict_apply]
      exact (meanMatrix_ne_zero_iff_refs hQ a b).2 h
  have hpath : ∀ (i : V) (hi : i ∈ C) {j : V}, G.Reach i j → ∀ hj : j ∈ C,
      Relation.ReflTransGen (fun a b : C => (G.meanMatrix Q.rows).restrict C a b ≠ 0)
        ⟨i, hi⟩ ⟨j, hj⟩ := by
    intro i hi j h
    induction h with
    | refl => exact fun _ => Relation.ReflTransGen.refl
    | @tail m j _ hmj ih =>
      intro hj
      have hmC : m ∈ C := ⟨(mem_component_iff.1 hi).1.trans ‹G.Reach i m›,
        (Relation.ReflTransGen.single hmj).trans (mem_component_iff.1 hj).2⟩
      exact (ih hmC).tail (hstep ⟨m, hmC⟩ ⟨j, hj⟩ hmj)
  have ho : o ∈ C := self_mem_component o
  have hoo : Relation.TransGen (fun a b : C => (G.meanMatrix Q.rows).restrict C a b ≠ 0)
      ⟨o, ho⟩ ⟨o, ho⟩ := by
    obtain ⟨m, hom, hmo⟩ := Relation.TransGen.head'_iff.1 hcyc
    have hmC : m ∈ C := ⟨Relation.ReflTransGen.single hom, hmo⟩
    exact Relation.TransGen.head' (hstep ⟨o, ho⟩ ⟨m, hmC⟩ hom) (hpath m hmC hmo ho)
  intro i j
  exact Relation.TransGen.trans_left
    (Relation.TransGen.trans_right (hpath i.1 i.2 (mem_component_iff.1 i.2).2 ho) hoo)
    (hpath o ho (mem_component_iff.1 j.2).1 j.2)

/-- **Finishing on a component**: on a productive skeleton, for a strictly
positive law, a rule `o` and a rule `R` of its component, `q(R) = 1` iff the law has no unfinished
mass at the one-rule core `{o}` and some vector positive and finite on `C(o)` is superharmonic for
the mean matrix restricted to `C(o)`. -/
theorem extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_exists_restrict_smul_le
    (hG : G.Productive) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (o : V) {R : V}
    (hR : R ∈ G.component o) :
    G.extinctionVector Q.rows R = 1 ↔ G.unfinishedMass Q.rows {o} o = 0 ∧
      ∃ y : G.component o → ℝ≥0∞, (∀ S, 0 < y S) ∧ (∀ S, y S ≠ ⊤) ∧
        (G.meanMatrix Q.rows).restrict (G.component o) • y ≤ y := by
  have hRo : G.extinctionVector Q.rows R = 1 ↔ G.extinctionVector Q.rows o = 1 :=
    ⟨extinctionVector_eq_one_of_reach hQ (mem_component_iff.1 hR).2,
      extinctionVector_eq_one_of_reach hQ (mem_component_iff.1 hR).1⟩
  rw [hRo, extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_firstReturnMass_le_one hG hQ o,
    firstReturnMass_le_one_iff_localRate_le_one, localRate_eq,
    ← convergenceNorm_restrict_component]
  refine and_congr Iff.rfl ?_
  by_cases hcyc : Relation.TransGen G.Refs o o
  · rw [← (isIrreducible_restrict_component hQ hcyc).exists_smul_le_self_iff]
    exact ⟨fun ⟨y, h0, h1, h2⟩ => ⟨y, fun S => pos_iff_ne_zero.2 (h0 S), h1, h2⟩,
      fun ⟨y, h0, h1, h2⟩ => ⟨y, fun S => (h0 S).ne', h1, h2⟩⟩
  · have hzero : ∀ a b : G.component o,
        (G.meanMatrix Q.rows).restrict (G.component o) a b = 0 := by
      intro a b
      by_contra h
      rw [NonnegKernel.restrict_apply] at h
      obtain ⟨p, -, hp⟩ := (meanMatrix_ne_zero_iff Q.rows a b).1 h
      exact hcyc (Relation.TransGen.trans_left (Relation.TransGen.trans_right
        (mem_component_iff.1 a.2).1 (Relation.TransGen.single ⟨p, hp⟩))
        (mem_component_iff.1 b.2).2)
    constructor
    · intro _
      refine ⟨1, fun _ => one_pos, fun _ => ENNReal.one_ne_top, fun a => ?_⟩
      rw [NonnegKernel.smul_apply]
      simp [hzero]
    · intro _
      refine NonnegKernel.convergenceNorm_le_one fun n => ?_
      rcases n with _ | n
      · rw [pow_zero, NonnegKernel.one_apply_self]
      · rw [pow_succ, NonnegKernel.mul_apply]
        simp [hzero]

/-- **Finishing at an irreducible law**, at every rule: on a productive skeleton, for a
strictly positive law with `M_Q` irreducible and any rules `o`, `R`, `q(R) = 1` iff the law has no
unfinished mass at `{o}` and some vector positive and finite at every rule is superharmonic for
`M_Q`. -/
theorem extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_exists_meanMatrix_smul_le
    (hG : G.Productive) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (o R : V) :
    G.extinctionVector Q.rows R = 1 ↔ G.unfinishedMass Q.rows {o} o = 0 ∧
      ∃ y : V → ℝ≥0∞, (∀ S, 0 < y S) ∧ (∀ S, y S ≠ ⊤) ∧ G.meanMatrix Q.rows • y ≤ y := by
  have hpath := (isIrreducible_meanMatrix_iff hQ).1 hirr
  rw [show G.extinctionVector Q.rows R = 1 ↔ G.extinctionVector Q.rows o = 1 from
      ⟨extinctionVector_eq_one_of_reach hQ (hpath R o).to_reflTransGen,
        extinctionVector_eq_one_of_reach hQ (hpath o R).to_reflTransGen⟩,
    extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_firstReturnMass_le_one hG hQ o,
    firstReturnMass_le_one_iff_localRate_le_one,
    localRate_le_one_iff_exists_meanMatrix_smul_le hirr o]

/-! ### The first-entrance kernel at a core rule set -/

/-- **Local rate at most one bounds the first-entrance kernel** (one direction only): for any
rows with `M_Q` irreducible, if `ρ_loc(o) ≤ 1` at one rule, then at every set `V₀` of rules the
first-entrance mean matrix `M^{V₀}` has convergence norm at most one at every rule of `V₀`. -/
theorem convergenceNorm_firstEntranceKernel_le_one {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hirr : (G.meanMatrix Q).IsIrreducible) {o : V} (hloc : G.localRate Q o ≤ 1) (V₀ : Set V)
    (R : V₀) : ((G.meanMatrix Q).firstEntranceKernel V₀).convergenceNorm R ≤ 1 := by
  obtain ⟨y, hy0, hytop, hy⟩ := (localRate_le_one_iff_exists_meanMatrix_smul_le hirr o).1 hloc
  refine NonnegKernel.convergenceNorm_le_one_of_isExcessive (x := fun j : V₀ => y j)
    (fun i => ?_) (hy0 R).ne' (hytop R)
  have h := NonnegKernel.potential_taboo_add_firstEntranceKernel_smul_le (G.meanMatrix Q) V₀
    (d := 0) (y := y) (by simpa using hy) i
  exact le_trans le_add_self h

/-- **At finitely many rules a law with local rates at most one has no open block**: on a
productive skeleton with finitely many rules, a strictly positive law with local
rate at most one at every rule has no open block at any set `V₀`. -/
theorem not_hasOpenBlock_of_forall_localRate_le_one [Finite V] (hG : G.Productive)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (hloc : ∀ R, G.localRate Q.rows R ≤ 1)
    (V₀ : Set V) : ¬ G.HasOpenBlock Q.rows V₀ :=
  not_hasOpenBlock_of_isFinishing Q V₀ ((isFinishing_iff_forall_localRate_le_one hG hQ).2 hloc)

end CountableSkeleton

end PricedGrammars

end
