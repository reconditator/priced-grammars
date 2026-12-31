/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Estimation.TreeSystemComponentFixedPoints
public import PricedGrammars.Skeleton.ComponentStructure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.Classical.NonnegMatrix.SubstochasticLeak
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion
import PricedGrammars.Pricing.ChargedCertificate

/-!
# Fixed points of the tree system on a finite grammar, and which conditioned laws are safe

On a finite productive skeleton `G` with a proper, strictly positive law `Q`, the tree system is the
generating map `q ↦ f_Q(q)`, `f_Q(q)(R) = Σ_p Q(p|R) Π_S q_S ^ c_p(S)`. This module states, as one
theorem, that its fixed points in `[0,1]^V` are in bijection with the antichains of supercritical
components of the reference graph, and that the law `Q_fx` conditioned at a fixed point is safe
exactly when every critical or supercritical component is a member or reaches one.

## Main results

* `Skeleton.treeSystem_fixedPoints` — the whole statement: positivity of every fixed point, the
  antichain `A(q)` of a fixed point, `q_R < 1` exactly on rules in or reaching a member, `q|_C`
  least on a member, the bijection with antichains, and safety of `Q_fx`.
* `Skeleton.IsTreeFixedPoint.pos`, `Skeleton.IsTreeFixedPoint.eq_one_of_mem_ref` and
  `Skeleton.IsTreeFixedPoint.eq_one_of_reach` — positivity and the propagation of `q = 1`.
* `Skeleton.IsTreeFixedPoint.isAntichain` — `A(q)` is an antichain of supercritical components.
* `Skeleton.treeSystem_isSubcriticalLaw_iff` — the safety criterion for `Q_fx`.
* `Skeleton.treeConditionedRows_isProperLaw`, `Skeleton.treeConditionedRows_isPositiveLaw` — the
  conditioned rows are proper and strictly positive.

## Modeling decisions

* A component is the library's `Condensation.component G R`; `C` reaches `D` when `C ≠ D` and some
  rule of `C` reaches (along a nonempty path) some rule of `D`.
* The radius of a component is the spectral radius over `ℂ` of the principal submatrix of
  `G.meanMatrix Q` on it; a non-cyclic component has radius `0`, so "subcritical" covers it,
  "critical" is radius `1` and "supercritical" is radius above `1`.
* Safe is `Skeleton.IsSubcriticalLaw`; `Q_fx` is `treeConditionedRows Q q`.

## Scope

Finite skeletons only.

## Implementation notes

The classification, leastness, injectivity and surjectivity are proved from the one-component lemmas
of `TreeSystemComponentFixedPoints`; the safety criterion is proved class by class from the strongly
connected classes of the conditioned mean matrix, with the defect odds `(1 - q_S) / q_S` as the
weight vector of a leak certificate.

## Tags

tree system, fixed point, antichain of components, conditioned law, safe law
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- A fixed point of the tree system `f_Q` in the cube `[0,1]^V`. -/
def IsTreeFixedPoint (Q : G.ProdFun) (q : V → ℝ) : Prop :=
  (∀ R, 0 ≤ q R ∧ q R ≤ 1) ∧ G.generatingMap Q q = q

/-- The rows `Q_fx(p|R) = Q(p|R) Π_S q_S ^ c_p(S) / q_R` conditioned at a vector `q`. JUNK VALUE:
`0` at a rule with `q_R = 0`. -/
noncomputable def treeConditionedRows (Q : G.ProdFun) (q : V → ℝ) : G.ProdFun :=
  fun R p => Q R p * (∏ S, q S ^ G.mult R p S) / q R

/-- A strongly connected class of the reference graph. -/
def IsRefComponent (C : Finset V) : Prop := ∃ R, Condensation.component G R = C

/-- `C` reaches `D`: they differ and a rule of `C` reaches a rule of `D` along a nonempty path. -/
def CompReaches (C D : Finset V) : Prop :=
  C ≠ D ∧ ∃ R ∈ C, ∃ S ∈ D, Condensation.ReachByStep G R S

/-- The radius of a component, in `[0, ∞]`: the spectral radius over `ℂ` of the principal block of
the mean matrix of `Q` on it. `one_lt_componentRadius_iff` compares it with the real radius
`Matrix.componentRadius` of the same block. -/
noncomputable def componentRadius (Q : G.ProdFun) (C : Finset V) : ENNReal :=
  spectralRadius ℂ
    (((G.meanMatrix Q).submatrix ((↑) : C → V) ((↑) : C → V)).map Complex.ofReal)

/-- A supercritical component: a component whose radius exceeds one. -/
def IsSupercriticalComponent (Q : G.ProdFun) (C : Finset V) : Prop :=
  G.IsRefComponent C ∧ 1 < G.componentRadius Q C

/-- An antichain of supercritical components: no member reaches another. -/
def IsSupercriticalAntichain (Q : G.ProdFun) (A : Set (Finset V)) : Prop :=
  (∀ C ∈ A, G.IsSupercriticalComponent Q C) ∧ ∀ C ∈ A, ∀ D ∈ A, ¬ G.CompReaches C D

/-- The antichain `A(q)` of a vector `q`: the supercritical components on which `q < 1` and below
which `q = 1`. -/
def treeAntichain (Q : G.ProdFun) (q : V → ℝ) : Set (Finset V) :=
  {C | G.IsSupercriticalComponent Q C ∧ (∀ R ∈ C, q R < 1) ∧
    ∀ R ∈ C, ∀ S, Condensation.StrictlyBelow G S R → q S = 1}

/-- A rule lies in a member of `A` or reaches one. -/
def InOrReaches (A : Set (Finset V)) (R : V) : Prop :=
  ∃ C ∈ A, R ∈ C ∨ ∃ S ∈ C, Condensation.ReachByStep G R S

variable {G}

namespace IsTreeFixedPoint

variable {Q : G.ProdFun} {q : V → ℝ}

omit [DecidableEq V] in
/-- At a fixed point `q` of the tree system in `[0,1]^V`, the product `Π_S q_S ^ c_p(S)` over the
references of a production `p` is at most `1`. -/
theorem prod_pow_le_one (hq : IsTreeFixedPoint G Q q) (R : V) (p : G.Production R) :
    ∏ S, q S ^ G.mult R p S ≤ 1 :=
  Finset.prod_le_one (fun S _ => pow_nonneg (hq.1 S).1 _)
    fun S _ => pow_le_one₀ (hq.1 S).1 (hq.1 S).2

omit [DecidableEq V] in
/-- **Propagation, one step**: if `q_R = 1` at a fixed point then `q_S = 1` for every rule `S` that
a production of `R` references. Here `Q` is proper and strictly positive, and `q` is a fixed point
of the tree system in `[0,1]^V`. -/
theorem eq_one_of_mem_ref (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) {R S : V} (hR : q R = 1) (p : G.Production R)
    (hS : G.mult R p S ≠ 0) : q S = 1 := by
  classical
  have hfix : q R = ∑ p' : G.Production R, Q R p' * ∏ T, q T ^ G.mult R p' T := by
    have := congrFun hq.2 R
    rw [generatingMap_apply] at this
    exact this.symm
  have hsum : ∑ p' : G.Production R, Q R p' * (1 - ∏ T, q T ^ G.mult R p' T) = 0 := by
    have : ∑ p' : G.Production R, Q R p' * (1 - ∏ T, q T ^ G.mult R p' T) =
        ∑ p' : G.Production R, Q R p' - ∑ p' : G.Production R, Q R p' *
          ∏ T, q T ^ G.mult R p' T := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, hQ.2 R, ← hfix, hR]
    ring
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ =>
    mul_nonneg (hQ.1 R p') (sub_nonneg.2 (prod_pow_le_one hq R p'))).1 hsum p (Finset.mem_univ p)
  have h1 : ∏ T, q T ^ G.mult R p T = 1 := by
    rcases mul_eq_zero.1 hterm with h | h
    · exact absurd h (hpos R p).ne'
    · linarith
  have hle : ∏ T, q T ^ G.mult R p T ≤ q S ^ G.mult R p S := by
    rw [← Finset.mul_prod_erase Finset.univ (fun T => q T ^ G.mult R p T) (Finset.mem_univ S)]
    refine mul_le_of_le_one_right (pow_nonneg (hq.1 S).1 _) ?_
    exact Finset.prod_le_one (fun T _ => pow_nonneg (hq.1 T).1 _)
      fun T _ => pow_le_one₀ (hq.1 T).1 (hq.1 T).2
  have h2 : q S ^ G.mult R p S = 1 :=
    le_antisymm (pow_le_one₀ (hq.1 S).1 (hq.1 S).2) (h1 ▸ hle)
  exact (pow_eq_one_iff_of_nonneg (hq.1 S).1 hS).1 h2

omit [DecidableEq V] in
/-- **Propagation along reach**: `q_R = 1` forces `q_S = 1` on every rule `S` that `R` reaches. Here
`Q` is proper and strictly positive, and `q` is a fixed point of the tree system in `[0,1]^V`. -/
theorem eq_one_of_reach (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) {R S : V} (hR : q R = 1) (h : Condensation.ReachByStep G R S) :
    q S = 1 := by
  induction h with
  | single hab =>
      obtain ⟨p, hp⟩ := hab
      exact eq_one_of_mem_ref hQ hpos hq hR p hp
  | tail _ hbc ih =>
      obtain ⟨p, hp⟩ := hbc
      exact eq_one_of_mem_ref hQ hpos hq ih p hp

omit [DecidableEq V] in
/-- **Positivity**: every fixed point of the tree system on a productive skeleton, at a proper
strictly positive law, is strictly positive. -/
theorem pos (hG : G.Productive) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) (R : V) : 0 < q R := by
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hpos R p).le
  have hx : (0 : V → ℝ) ≤ q := fun S => (hq.1 S).1
  have hle := extinctionVector_le_of_generatingMap_le hQ0 hx hq.2.le R
  exact (extinctionVector_pos_of_productive hG hQ hpos R).trans_le hle

/-- If a rule `R` lies in a member of the antichain `A(q)` or reaches one, then `q_R < 1`. Here `Q`
is proper and strictly positive, and `q` is a fixed point of the tree system in `[0,1]^V`. -/
theorem lt_one_of_inOrReaches (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) {R : V} (h : InOrReaches G (treeAntichain G Q q) R) :
    q R < 1 := by
  obtain ⟨C, hC, hR | ⟨S, hS, hRS⟩⟩ := h
  · exact hC.2.1 R hR
  · by_contra hnot
    have h1 : q R = 1 := le_antisymm (hq.1 R).2 (not_lt.1 hnot)
    exact (hC.2.1 S hS).ne (eq_one_of_reach hQ hpos hq h1 hRS)

/-- **`A(q)` is an antichain of supercritical components**, for every vector `q` (the bar
`q = 1` below a member and `q < 1` on it makes two comparable members impossible). -/
theorem isAntichain : G.IsSupercriticalAntichain Q (treeAntichain G Q q) := by
  refine ⟨fun C hC => hC.1, fun C hC D hD hCD => ?_⟩
  obtain ⟨hne, R, hR, S, hS, hRS⟩ := hCD
  obtain ⟨R0, hR0⟩ := hC.1.1
  have hCR : Condensation.component G R = C := by
    rw [← hR0]; exact Condensation.component_eq_of_mem G (hR0 ▸ hR)
  obtain ⟨S0, hS0⟩ := hD.1.1
  have hDS : Condensation.component G S = D := by
    rw [← hS0]; exact Condensation.component_eq_of_mem G (hS0 ▸ hS)
  have hnot : S ∉ Condensation.component G R := by
    intro hm
    apply hne
    rw [← hCR, ← Condensation.component_eq_of_mem G hm, hDS]
  have hbel : Condensation.StrictlyBelow G S R := ⟨hRS, hnot⟩
  exact (hD.2.1 S hS).ne (hC.2.2 R hR S hbel)

/-- **A component is all at one or all below one**: `q_R = 1` on one rule of a component forces `q =
1` on the whole component. Here `Q` is proper and strictly positive, and `q` is a fixed point of the
tree system in `[0,1]^V`. -/
theorem eq_one_of_mem_component (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) {R S : V} (hR : q R = 1)
    (hS : S ∈ Condensation.component G R) : q S = 1 := by
  rcases (Condensation.mem_component_iff G R S).1 hS with rfl | ⟨h, _⟩
  · exact hR
  · exact eq_one_of_reach hQ hpos hq hR h

omit [DecidableEq V] in
/-- **Defect spreads up**: if `q < 1` on a rule that `R` reaches, then `q_R < 1`. Here `Q` is proper
and strictly positive, and `q` is a fixed point of the tree system in `[0,1]^V`. -/
theorem lt_one_of_reach (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) {R S : V} (hS : q S < 1) (h : Condensation.ReachByStep G R S) :
    q R < 1 := by
  by_contra hnot
  exact hS.ne (eq_one_of_reach hQ hpos hq (le_antisymm (hq.1 R).2 (not_lt.1 hnot)) h)

end IsTreeFixedPoint

omit [DecidableEq V] in
/-- The conditioned rows at a fixed point are proper. Here `G` is productive and `Q` proper and
strictly positive. -/
theorem treeConditionedRows_isProperLaw {Q : G.ProdFun} {q : V → ℝ}
    (hG : G.Productive) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) : G.IsProperLaw (treeConditionedRows G Q q) := by
  have hq0 := hq.pos hG hQ hpos
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · exact div_nonneg (mul_nonneg (hpos R p).le (Finset.prod_nonneg fun S _ =>
      pow_nonneg (hq0 S).le _)) (hq0 R).le
  · have hfix : q R = ∑ p : G.Production R, Q R p * ∏ S, q S ^ G.mult R p S := by
      have := congrFun hq.2 R
      rw [generatingMap_apply] at this
      exact this.symm
    simp only [treeConditionedRows]
    rw [← Finset.sum_div, ← hfix]
    exact div_self (hq0 R).ne'

omit [DecidableEq V] in
/-- The conditioned rows at a fixed point are strictly positive. Here `G` is productive and `Q`
proper and strictly positive. -/
theorem treeConditionedRows_isPositiveLaw {Q : G.ProdFun} {q : V → ℝ}
    (hG : G.Productive) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) : G.IsPositiveLaw (treeConditionedRows G Q q) := fun R p =>
  div_pos (mul_pos (hpos R p) (Finset.prod_pos fun S _ => pow_pos (hq.pos hG hQ hpos S) _))
    (hq.pos hG hQ hpos R)

/-! ### Assembly: components, frames and the cone of a rule -/

omit [DecidableEq V] in
/-- The value `f_Q(x)(R)` of the generating map of `Q` depends only on the values of `x` at the
rules referenced from `R`. -/
theorem gen_congr_at {Q : G.ProdFun} {x y : V → ℝ} {R : V}
    (h : ∀ (p : G.Production R) S, G.mult R p S ≠ 0 → x S = y S) :
    G.generatingMap Q x R = G.generatingMap Q y R := by
  rw [generatingMap_apply, generatingMap_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun S _ => ?_
  by_cases hS : G.mult R p S = 0
  · simp [hS]
  · rw [h p S hS]

omit [DecidableEq V] in
/-- If every rule that `R` references has value one, so has the image under the generating map of
`Q` at `R`. Here `Q` is proper. -/
theorem gen_eq_one_at {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {x : V → ℝ} {R : V}
    (h : ∀ (p : G.Production R) S, G.mult R p S ≠ 0 → x S = 1) :
    G.generatingMap Q x R = 1 := by
  rw [generatingMap_apply]
  have : ∀ p : G.Production R, ∏ S, x S ^ G.mult R p S = 1 := fun p =>
    Finset.prod_eq_one fun S _ => by
      by_cases hS : G.mult R p S = 0
      · simp [hS]
      · simp [h p S hS]
  simp [this, hQ.2 R]

/-- Rules of the component of `R` are `R` or reached from `R`. -/
theorem eq_or_reach_of_mem_component {R T : V} (hT : T ∈ Condensation.component G R) :
    T = R ∨ Condensation.ReachByStep G R T := by
  rcases (Condensation.mem_component_iff G R T).1 hT with h | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

/-- A rule referenced from the component of `R` is reached from `R`. -/
theorem reach_of_ref {R T S : V} (hT : T ∈ Condensation.component G R) {p : G.Production T}
    (hp : G.mult T p S ≠ 0) : Condensation.ReachByStep G R S := by
  have hr : Condensation.ReachByStep G T S := Relation.TransGen.single ⟨p, hp⟩
  rcases eq_or_reach_of_mem_component hT with rfl | h
  · exact hr
  · exact h.trans hr

/-- A component's rules are mutually reached, or equal. -/
theorem eq_or_reach_of_mem_component_pair {R T S : V} (hT : T ∈ Condensation.component G R)
    (hS : S ∈ Condensation.component G R) : T = S ∨ Condensation.ReachByStep G T S := by
  rcases (Condensation.mem_component_iff G R T).1 hT with rfl | ⟨hRT, hTR⟩
  · rcases eq_or_reach_of_mem_component hS with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  · rcases (Condensation.mem_component_iff G R S).1 hS with rfl | ⟨hRS, _⟩
    · exact Or.inr hTR
    · exact Or.inr (hTR.trans hRS)

/-- The rules of a reference component share its component. -/
theorem component_eq_of_mem_refComponent {C : Finset V} (hC : G.IsRefComponent C) {R : V}
    (hR : R ∈ C) : Condensation.component G R = C := by
  obtain ⟨R0, hR0⟩ := hC
  rw [← hR0]
  exact Condensation.component_eq_of_mem G (hR0 ▸ hR)

/-- The radius of `C` in `[0, ∞]` exceeds one exactly when the real component radius of the mean
matrix of `Q` on `C` does. -/
theorem one_lt_componentRadius_iff (Q : G.ProdFun) (C : Finset V) :
    1 < G.componentRadius Q C ↔ 1 < Matrix.componentRadius (G.meanMatrix Q) C := by
  have : G.componentRadius Q C = ENNReal.ofReal (Matrix.componentRadius (G.meanMatrix Q) C) :=
    (Matrix.ofReal_componentRadius_submatrix _ _).symm
  rw [this, ENNReal.one_lt_ofReal]

variable (G) in
/-- The cone vector: `q` on the component of `R` and on what `R` reaches, `1` elsewhere. -/
noncomputable def coneVec (q : V → ℝ) (R : V) : V → ℝ := by
  classical
  exact fun S => if S ∈ Condensation.component G R ∨ Condensation.ReachByStep G R S then q S else 1

variable (G) in
theorem coneVec_of_mem {q : V → ℝ} {R S : V} (h : S ∈ Condensation.component G R) :
    coneVec G q R S = q S := by
  classical
  simp [coneVec, h]

variable (G) in
theorem coneVec_of_reach {q : V → ℝ} {R S : V} (h : Condensation.ReachByStep G R S) :
    coneVec G q R S = q S := by
  classical
  simp [coneVec, h]

variable (G) in
theorem coneVec_of_not {q : V → ℝ} {R S : V} (h1 : S ∉ Condensation.component G R)
    (h2 : ¬ Condensation.ReachByStep G R S) : coneVec G q R S = 1 := by
  classical
  simp [coneVec, h1, h2]

/-- The cone vector of a fixed point of the tree system at a rule `R` is a frame fixed point on the
component of `R`, with its own values frozen off it. -/
theorem IsTreeFixedPoint.coneVec_frameFixed {Q : G.ProdFun} {q : V → ℝ}
    (hq : IsTreeFixedPoint G Q q) (R : V) :
    IsFrameFixed G Q (Condensation.component G R) (coneVec G q R) (coneVec G q R) := by
  classical
  refine ⟨fun S => ?_, fun _ _ => rfl, fun R' hR' => ?_⟩
  · by_cases h : S ∈ Condensation.component G R ∨ Condensation.ReachByStep G R S
    · have : coneVec G q R S = q S := by simp [coneVec, h]
      rw [this]; exact hq.1 S
    · rw [coneVec_of_not G (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h'))]
      exact ⟨zero_le_one, le_rfl⟩
  · rw [gen_congr_at (y := q) fun p S hS => coneVec_of_reach G (reach_of_ref hR' hS),
      coneVec_of_mem G hR']
    exact congrFun hq.2 R'

omit [DecidableEq V] in
/-- A rule reaching a rule in or reaching a member is in or reaching a member. -/
theorem inOrReaches_of_reach {A : Set (Finset V)} {R S : V} (h : Condensation.ReachByStep G R S)
    (hS : InOrReaches G A S) : InOrReaches G A R := by
  obtain ⟨C, hC, hS | ⟨T, hT, hST⟩⟩ := hS
  · exact ⟨C, hC, Or.inr ⟨S, hS, h⟩⟩
  · exact ⟨C, hC, Or.inr ⟨T, hT, h.trans hST⟩⟩

/-- **The component of a rule below which a fixed point is `1` and on which it is `< 1` is a member
of `A(q)`.** Here `G` is productive, `Q` is proper and strictly positive, and the fixed point `q`
lies in `[0,1]^V`. -/
theorem IsTreeFixedPoint.component_mem_treeAntichain {Q : G.ProdFun} {q : V → ℝ}
    (hG : G.Productive) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) {R : V} (hR : q R < 1)
    (hbel : ∀ S, Condensation.StrictlyBelow G S R → q S = 1) :
    Condensation.component G R ∈ treeAntichain G Q q := by
  have hfr : IsFrameFixed G Q (Condensation.component G R) q q :=
    ⟨hq.1, fun _ _ => rfl, fun R' _ => congrFun hq.2 R'⟩
  have hnd : NoDefect G (Condensation.component G R) q := fun R' hR' p S hS hSn =>
    hbel S (Condensation.strictlyBelow_of_mult_ne_zero G hR' hS hSn)
  have hC : ∃ R₀, Condensation.component G R₀ = Condensation.component G R := ⟨R, rfl⟩
  have hlt : ∀ T ∈ Condensation.component G R, q T < 1 := by
    rcases frameFixed_noDefect_dichotomy hQ hpos hC hfr with h | h
    · exact absurd (h R (Condensation.mem_component_self G R)) hR.ne
    · exact h
  have hrad := frameFixed_noDefect_radius_gt_one hG hQ hpos hC hnd hfr hlt
  exact ⟨⟨⟨R, rfl⟩, (one_lt_componentRadius_iff _ _).2 hrad⟩, hlt, fun R' hR' S hS =>
    hbel S ((Condensation.strictlyBelow_iff_of_mem_component G hR' S).1 hS)⟩

/-- **Only if** (the classification step): at a fixed point, `q_R < 1` only on rules lying in or
reaching a member of `A(q)`, by induction up the condensation. Here `G` is productive, `Q` is proper
and strictly positive, and the fixed point `q` lies in `[0,1]^V`. -/
theorem IsTreeFixedPoint.inOrReaches_of_lt_one {Q : G.ProdFun} {q : V → ℝ}
    (hG : G.Productive) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) {R : V} (hR : q R < 1) :
    InOrReaches G (treeAntichain G Q q) R := by
  refine Condensation.strictlyBelow_induction G
    (P := fun R => q R < 1 → InOrReaches G (treeAntichain G Q q) R) (fun R ih hR => ?_) R hR
  by_cases hex : ∃ S, Condensation.StrictlyBelow G S R ∧ q S < 1
  · obtain ⟨S, hS, hSq⟩ := hex
    exact inOrReaches_of_reach hS.1 (ih S hS hSq)
  · push Not at hex
    exact ⟨Condensation.component G R, hq.component_mem_treeAntichain hG hQ hpos hR
      fun S hS => le_antisymm (hq.1 S).2 (hex S hS), Or.inl (Condensation.mem_component_self G R)⟩

/-- **`q|_C` is least on a member `C` of `A(q)`**: below every vector of the cube that is `1` off
`C` and fixed by `f_Q` on `C`. Here `G` is productive, `Q` is proper and strictly positive, and `q`
is a fixed point of the tree system in `[0,1]^V`. -/
theorem IsTreeFixedPoint.le_of_mem_treeAntichain {Q : G.ProdFun} {q : V → ℝ}
    (hG : G.Productive) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) {C : Finset V} (hC : C ∈ treeAntichain G Q q) {y : V → ℝ}
    (hy : ∀ R, 0 ≤ y R ∧ y R ≤ 1) (hy1 : ∀ R, R ∉ C → y R = 1)
    (hfix : ∀ R ∈ C, G.generatingMap Q y R = y R) {R : V} (hR : R ∈ C) : q R ≤ y R := by
  classical
  have hCref := hC.1.1
  have hcomp : ∀ R' ∈ C, Condensation.component G R' = C := fun R' hR' =>
    component_eq_of_mem_refComponent hCref hR'
  let x' : V → ℝ := fun S => if S ∈ C then q S else 1
  have hx' : IsFrameFixed G Q C (fun _ => 1) x' := by
    refine ⟨fun S => ?_, fun S hS => by simp [x', hS], fun R' hR' => ?_⟩
    · by_cases h : S ∈ C
      · simp only [x', h, if_true]; exact hq.1 S
      · simp only [x', h, if_false]; exact ⟨zero_le_one, le_rfl⟩
    · rw [gen_congr_at (y := q) fun p S hS => ?_]
      · simp only [x', hR', if_true]; exact congrFun hq.2 R'
      · by_cases h : S ∈ C
        · simp [x', h]
        · simp only [x', h, if_false]
          refine (hC.2.2 R' hR' S (Condensation.strictlyBelow_of_mult_ne_zero G
            (Condensation.mem_component_self G R') hS ?_)).symm
          rwa [hcomp R' hR']
  have hy' : IsFrameFixed G Q C (fun _ => 1) y := ⟨hy, hy1, hfix⟩
  have hnd : NoDefect G C (fun _ => 1) := fun _ _ _ _ _ _ => rfl
  have hle := frameFixed_noDefect_le hG hQ hpos hCref hnd hx' hy' (fun T hT => by
    simp only [x', hT, if_true]; exact hC.2.1 T hT) R
  simpa [x', hR] using hle

/-- **Injectivity**: a fixed point is determined by its antichain, by induction up the condensation.
Here `G` is productive, `Q` is proper and strictly positive, and the fixed points lie in `[0,1]^V`.
-/
theorem treeSystem_antichain_injective {Q : G.ProdFun} {q q' : V → ℝ}
    (hG : G.Productive) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) (hq' : IsTreeFixedPoint G Q q')
    (h : treeAntichain G Q q = treeAntichain G Q q') : q = q' := by
  classical
  have key : ∀ R, ∀ T ∈ Condensation.component G R, q T = q' T := by
    intro R
    refine Condensation.strictlyBelow_induction G
      (P := fun R => ∀ T ∈ Condensation.component G R, q T = q' T) (fun R ih => ?_) R
    have hIH : ∀ S, Condensation.ReachByStep G R S → S ∉ Condensation.component G R →
        q S = q' S :=
      fun S h hn => ih S ⟨h, hn⟩ S (Condensation.mem_component_self G S)
    have hC : ∃ R₀, Condensation.component G R₀ = Condensation.component G R := ⟨R, rfl⟩
    have hx := hq.coneVec_frameFixed R
    have hx' : IsFrameFixed G Q (Condensation.component G R) (coneVec G q R) (coneVec G q' R) := by
      have hx'0 := hq'.coneVec_frameFixed R
      refine ⟨hx'0.1, fun S hS => ?_, hx'0.2.2⟩
      by_cases hr : Condensation.ReachByStep G R S
      · rw [coneVec_of_reach G hr, coneVec_of_reach G hr]; exact (hIH S hr hS).symm
      · rw [coneVec_of_not G hS hr, coneVec_of_not G hS hr]
    suffices hxx : ∀ T ∈ Condensation.component G R, coneVec G q R T = coneVec G q' R T by
      intro T hT
      have := hxx T hT
      rwa [coneVec_of_mem G hT, coneVec_of_mem G hT] at this
    by_cases hdef : HasDefect G (Condensation.component G R) (coneVec G q R)
    · have := frameFixed_defect_unique hQ hpos hC hx.1 hdef hx hx'
      exact fun T _ => congrFun this T
    · have hnd : NoDefect G (Condensation.component G R) (coneVec G q R) :=
        fun R' hR' p S hS hSn => by
          by_contra hne
          exact hdef ⟨R', hR', p, S, hS, hSn, lt_of_le_of_ne (hx.1 S).2 hne⟩
      have hRm := Condensation.mem_component_self G R
      -- a member of `A` is `< 1` on its component
      have hbad : ∀ {u u' : V → ℝ}, IsTreeFixedPoint G Q u → IsTreeFixedPoint G Q u' →
          treeAntichain G Q u = treeAntichain G Q u' →
          (∀ S, Condensation.ReachByStep G R S → S ∉ Condensation.component G R → u S = u' S) →
          u R = 1 → u' R < 1 → False := by
        intro u u' hu hu' huu hIH' hR1 hR2
        have hmem := hu'.component_mem_treeAntichain hG hQ hpos hR2 fun S hS => by
          rw [← hIH' S hS.1 hS.2]
          exact hu.eq_one_of_reach hQ hpos hR1 hS.1
        rw [← huu] at hmem
        exact (hmem.2.1 R hRm).ne hR1
      rcases frameFixed_noDefect_dichotomy hQ hpos hC hx with h1 | h1 <;>
        rcases frameFixed_noDefect_dichotomy hQ hpos hC hx' with h2 | h2
      · exact fun T hT => by rw [h1 T hT, h2 T hT]
      · exfalso
        refine hbad hq hq' h hIH ?_ ?_
        · have := h1 R hRm; rwa [coneVec_of_mem G hRm] at this
        · have := h2 R hRm; rwa [coneVec_of_mem G hRm] at this
      · exfalso
        refine hbad hq' hq h.symm (fun S hr hn => (hIH S hr hn).symm) ?_ ?_
        · have := h2 R hRm; rwa [coneVec_of_mem G hRm] at this
        · have := h1 R hRm; rwa [coneVec_of_mem G hRm] at this
      · have := frameFixed_noDefect_unique hG hQ hpos hC hnd hx hx' h1 h2
        exact fun T _ => congrFun this T
  exact funext fun R => key R R (Condensation.mem_component_self G R)

/-- Rules of the component of `R` reach `R`, or are `R`. -/
theorem eq_or_reach_back {R T : V} (hT : T ∈ Condensation.component G R) :
    T = R ∨ Condensation.ReachByStep G T R := by
  rcases (Condensation.mem_component_iff G R T).1 hT with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- A path from the component of `R` either stays in it or leaves it by a reference. -/
theorem reach_exit {R T S : V} (h : Condensation.ReachByStep G T S)
    (hT : T ∈ Condensation.component G R) :
    S ∈ Condensation.component G R ∨ ∃ U, U ∉ Condensation.component G R ∧
      (∃ R' ∈ Condensation.component G R, ∃ p : G.Production R', G.mult R' p U ≠ 0) ∧
      (U = S ∨ Condensation.ReachByStep G U S) := by
  revert hT
  induction h using Relation.TransGen.head_induction_on with
  | single hab =>
      intro hT
      obtain ⟨p, hp⟩ := hab
      by_cases hS : S ∈ Condensation.component G R
      · exact Or.inl hS
      · exact Or.inr ⟨S, hS, ⟨_, hT, p, hp⟩, Or.inl rfl⟩
  | @head T' U hab hbc ih =>
      intro hT
      obtain ⟨p, hp⟩ := hab
      by_cases hU : U ∈ Condensation.component G R
      · exact ih hU
      · exact Or.inr ⟨U, hU, ⟨T', hT, p, hp⟩, Or.inr hbc⟩

/-- **The induction of the surjectivity**: on a set of rules closed under reach, there is a vector
in the cube, `1` outside the set, fixed on the set, and `< 1` there exactly on the rules in or
reaching a member of `A`. Built bottom-up, one component at a time. Here `Q` is proper and strictly
positive, and `A` is an antichain of supercritical components. -/
theorem exists_partial_fixed {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) {A : Set (Finset V)} (hA : G.IsSupercriticalAntichain Q A) :
    ∀ D : Finset V, (∀ R ∈ D, ∀ S, Condensation.ReachByStep G R S → S ∈ D) →
      ∃ x : V → ℝ, (∀ R, 0 ≤ x R ∧ x R ≤ 1) ∧ (∀ R, R ∉ D → x R = 1) ∧
        (∀ R ∈ D, G.generatingMap Q x R = x R) ∧
        (∀ R ∈ D, (x R < 1 ↔ InOrReaches G A R)) := by
  classical
  intro D
  induction D using Finset.strongInduction with
  | H D ih =>
  intro hD
  by_cases hne : D.Nonempty
  swap
  · have : D = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    subst this
    exact ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => rfl, by simp, by simp⟩
  obtain ⟨R, hRD, hmax⟩ := Finset.exists_max_image D (Condensation.closureSize G) hne
  have hRm := Condensation.mem_component_self G R
  have hCD : ∀ T ∈ Condensation.component G R, T ∈ D := fun T hT => by
    rcases eq_or_reach_of_mem_component hT with rfl | h
    · exact hRD
    · exact hD R hRD T h
  have htop : ∀ T ∈ D, T ∉ Condensation.component G R → ∀ S, Condensation.ReachByStep G T S →
      S ∉ Condensation.component G R := by
    intro T hT hTC S hTS hSC
    have hTR : Condensation.ReachByStep G T R := by
      rcases eq_or_reach_back hSC with rfl | h
      · exact hTS
      · exact hTS.trans h
    have hbel : Condensation.StrictlyBelow G R T := by
      refine ⟨hTR, fun hRT => hTC ?_⟩
      rcases (Condensation.mem_component_iff G T R).1 hRT with rfl | ⟨_, hRT'⟩
      · exact hRm
      · exact (Condensation.mem_component_iff G R T).2 (Or.inr ⟨hRT', hTR⟩)
    exact absurd (hmax T hT) (not_le.2 (Condensation.closureSize_lt_of_strictlyBelow G hbel))
  set D₀ : Finset V := D.filter (fun T => T ∉ Condensation.component G R) with hD₀def
  have hD₀ : ∀ T ∈ D₀, ∀ S, Condensation.ReachByStep G T S → S ∈ D₀ := by
    intro T hT S hTS
    obtain ⟨hTD, hTC⟩ := Finset.mem_filter.1 hT
    exact Finset.mem_filter.2 ⟨hD T hTD S hTS, htop T hTD hTC S hTS⟩
  have hsub : D₀ ⊂ D := Finset.filter_ssubset.2 ⟨R, hRD, not_not.2 hRm⟩
  obtain ⟨x₀, hc0, hout0, hfix0, hchar0⟩ := ih D₀ hsub hD₀
  have hnotD₀ : ∀ T ∈ Condensation.component G R, T ∉ D₀ := fun T hT h =>
    (Finset.mem_filter.1 h).2 hT
  have hmemD₀ : ∀ S, S ∈ D → S ∉ Condensation.component G R → S ∈ D₀ :=
    fun S h1 h2 =>
    Finset.mem_filter.2 ⟨h1, h2⟩
  have build : ∃ y, IsFrameFixed G Q (Condensation.component G R) x₀ y ∧
      ∀ T ∈ Condensation.component G R,
        (y T < 1 ↔ (HasDefect G (Condensation.component G R) x₀ ∨
          Condensation.component G R ∈ A)) := by
    by_cases hdef : HasDefect G (Condensation.component G R) x₀
    · obtain ⟨y, hy, hlt⟩ := frameFixed_defect_exists hQ hpos ⟨R, rfl⟩ hc0 hdef
      exact ⟨y, hy, fun T hT => ⟨fun _ => Or.inl hdef, fun _ => hlt T hT⟩⟩
    · have hnd : NoDefect G (Condensation.component G R) x₀ := fun R' hR' p S hS hSn => by
        by_contra hne'
        exact hdef ⟨R', hR', p, S, hS, hSn, lt_of_le_of_ne (hc0 S).2 hne'⟩
      by_cases hCA : Condensation.component G R ∈ A
      · obtain ⟨y, hy, hlt⟩ := frameFixed_noDefect_exists hQ hpos ⟨R, rfl⟩ hc0 hnd
          ((one_lt_componentRadius_iff Q _).1 (hA.1 _ hCA).2)
        exact ⟨y, hy, fun T hT => ⟨fun _ => Or.inr hCA, fun _ => hlt T hT⟩⟩
      · refine ⟨x₀, ⟨hc0, fun _ _ => rfl, fun R' hR' => ?_⟩, fun T hT => ?_⟩
        · rw [gen_eq_one_at hQ (fun p S hS => ?_), hout0 R' (hnotD₀ R' hR')]
          by_cases hSC : S ∈ Condensation.component G R
          · exact hout0 S (hnotD₀ S hSC)
          · exact hnd R' hR' p S hS hSC
        · refine ⟨fun h => ?_, fun h => ?_⟩
          · rw [hout0 T (hnotD₀ T hT)] at h
            exact absurd h (lt_irrefl _)
          · rcases h with h | h
            · exact absurd h hdef
            · exact absurd h hCA
  obtain ⟨y, hy, hychar⟩ := build
  refine ⟨y, hy.1, fun S hS => ?_, fun T hT => ?_, fun T hT => ?_⟩
  · have hSC : S ∉ Condensation.component G R := fun h => hS (hCD S h)
    rw [hy.2.1 S hSC]
    exact hout0 S fun h => hS (Finset.mem_filter.1 h).1
  · by_cases hTC : T ∈ Condensation.component G R
    · exact hy.2.2 T hTC
    · have hT₀ := hmemD₀ T hT hTC
      have hg : G.generatingMap Q y T = G.generatingMap Q x₀ T :=
        gen_congr_at fun p S hS =>
          hy.2.1 S
            ((hD₀ T hT₀ S (Relation.TransGen.single ⟨p, hS⟩) |> Finset.mem_filter.1).2)
      rw [hg, hy.2.1 T hTC]
      exact hfix0 T hT₀
  · by_cases hTC : T ∈ Condensation.component G R
    · rw [hychar T hTC]
      constructor
      · rintro (⟨R', hR', p, S, hS, hSC, hlt⟩ | hCA)
        · have hSD : S ∈ D := hD R' (hCD R' hR') S (Relation.TransGen.single ⟨p, hS⟩)
          have hin := (hchar0 S (hmemD₀ S hSD hSC)).1 hlt
          have hTS : Condensation.ReachByStep G T S := by
            have hs : Condensation.ReachByStep G R' S := Relation.TransGen.single ⟨p, hS⟩
            rcases eq_or_reach_of_mem_component_pair hTC hR' with rfl | h
            · exact hs
            · exact h.trans hs
          exact inOrReaches_of_reach hTS hin
        · exact ⟨_, hCA, Or.inl hTC⟩
      · intro hin
        by_contra hnot
        rw [not_or] at hnot
        obtain ⟨hnd', hCnA⟩ := hnot
        obtain ⟨C', hC', hin'⟩ := hin
        have hcomp' : ∀ S ∈ C', Condensation.component G S = C' := fun S hS =>
          component_eq_of_mem_refComponent (hA.1 C' hC').1 hS
        have hTcomp : Condensation.component G T = Condensation.component G R :=
          Condensation.component_eq_of_mem G hTC
        rcases hin' with hTC' | ⟨S, hSC', hTS⟩
        · exact hCnA (by rw [← hTcomp, hcomp' T hTC']; exact hC')
        · rcases reach_exit hTS hTC with hSC | ⟨U, hUC, ⟨R', hR', p, hp⟩, hU⟩
          · exact hCnA (by
              rw [← Condensation.component_eq_of_mem G hSC, hcomp' S hSC']; exact hC')
          · apply hnd'
            have hUD : U ∈ D := hD R' (hCD R' hR') U (Relation.TransGen.single ⟨p, hp⟩)
            have hin : InOrReaches G A U := by
              rcases hU with rfl | h
              · exact ⟨C', hC', Or.inl hSC'⟩
              · exact ⟨C', hC', Or.inr ⟨S, hSC', h⟩⟩
            exact ⟨R', hR', p, U, hp, hUC, (hchar0 U (hmemD₀ U hUD hUC)).2 hin⟩
    · have hT₀ := hmemD₀ T hT hTC
      rw [hy.2.1 T hTC]
      exact hchar0 T hT₀

/-- **Surjectivity**: every antichain of supercritical components is the antichain of a fixed point
of the tree system in `[0,1]^V`. Here `Q` is proper and strictly positive. -/
theorem treeSystem_exists_fixedPoint {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) {A : Set (Finset V)}
    (hA : G.IsSupercriticalAntichain Q A) :
    ∃ q, IsTreeFixedPoint G Q q ∧ treeAntichain G Q q = A := by
  classical
  obtain ⟨x, hx1, -, hfix, hchar⟩ :=
    exists_partial_fixed hQ hpos hA Finset.univ fun _ _ _ _ => Finset.mem_univ _
  have hq : IsTreeFixedPoint G Q x := ⟨hx1, funext fun R => hfix R (Finset.mem_univ R)⟩
  have hchar' : ∀ R, x R < 1 ↔ InOrReaches G A R := fun R => hchar R (Finset.mem_univ R)
  refine ⟨x, hq, Set.ext fun C => ⟨fun hC => ?_, fun hC => ?_⟩⟩
  · obtain ⟨R0, hR0⟩ := hC.1.1
    have hR0C : R0 ∈ C := hR0 ▸ Condensation.mem_component_self G R0
    obtain ⟨C', hC', hin⟩ := (hchar' R0).1 (hC.2.1 R0 hR0C)
    have hcomp' : ∀ S ∈ C', Condensation.component G S = C' := fun S hS =>
      component_eq_of_mem_refComponent (hA.1 C' hC').1 hS
    rcases hin with h | ⟨S, hS, hR0S⟩
    · have : C = C' := hR0.symm.trans (hcomp' R0 h)
      exact this ▸ hC'
    · by_cases hSC : S ∈ C
      · have : C = C' :=
          (component_eq_of_mem_refComponent hC.1.1 hSC).symm.trans (hcomp' S hS)
        exact this ▸ hC'
      · exfalso
        have hbel : Condensation.StrictlyBelow G S R0 := ⟨hR0S, by rwa [hR0]⟩
        have h2 : x S < 1 := (hchar' S).2 ⟨C', hC', Or.inl hS⟩
        exact h2.ne (hC.2.2 R0 hR0C S hbel)
  · refine ⟨hA.1 C hC, fun R hR => (hchar' R).2 ⟨C, hC, Or.inl hR⟩, fun R hR S hS => ?_⟩
    by_contra hne
    have hlt : x S < 1 := lt_of_le_of_ne (hx1 S).2 hne
    obtain ⟨C', hC', hin⟩ := (hchar' S).1 hlt
    have hcompR : Condensation.component G R = C :=
      component_eq_of_mem_refComponent (hA.1 C hC).1 hR
    refine hA.2 C hC C' hC' ?_
    rcases hin with hSC' | ⟨S', hS', hSS'⟩
    · exact ⟨fun hCC' => hS.2 (by rw [hcompR, hCC']; exact hSC'), R, hR, S, hSC', hS.1⟩
    · refine ⟨fun hCC' => hS.2 ?_, R, hR, S', hS', hS.1.trans hSS'⟩
      have hS'C : S' ∈ Condensation.component G R := by rw [hcompR, hCC']; exact hS'
      have hSR : Condensation.ReachByStep G S R := by
        rcases eq_or_reach_back hS'C with rfl | h
        · exact hSS'
        · exact hSS'.trans h
      exact (Condensation.mem_component_iff G R S).2 (Or.inr ⟨hS.1, hSR⟩)

section TreeSystemSafety

/-- One factor `1 + a`, `a ≥ 0`, of the Bernoulli product bound: if `0 ≤ T` and `1 + T ≤ P`, with
`0 < T` once `K ≥ 1` and `1 + T < P` once `K ≥ 2`, the same holds for `T + a`, `(1 + a)·P` and the
count `K`, raised by one when `a > 0`. -/
theorem bern_step {P T a : ℝ} {K : ℕ} (ha : 0 ≤ a) (h0 : 0 ≤ T) (h1 : 1 + T ≤ P)
    (h2 : 1 ≤ K → 0 < T) (h3 : 2 ≤ K → 1 + T < P) :
    0 ≤ T + a ∧ 1 + (T + a) ≤ (1 + a) * P ∧
      (1 ≤ K + (if 0 < a then 1 else 0) → 0 < T + a) ∧
      (2 ≤ K + (if 0 < a then 1 else 0) → 1 + (T + a) < (1 + a) * P) := by
  refine ⟨by linarith, by nlinarith, fun hK => ?_, fun hK => ?_⟩
  · by_cases hpa : 0 < a
    · linarith
    · simp only [hpa, if_false, add_zero] at hK
      linarith [h2 hK]
  · by_cases hpa : 0 < a
    · simp only [hpa, if_true] at hK
      rcases Nat.eq_zero_or_pos K with rfl | hKp
      · omega
      · by_cases hK2 : 2 ≤ K
        · have := h3 hK2
          nlinarith
        · have hT := h2 hKp
          nlinarith
    · simp only [hpa, if_false, add_zero] at hK
      have := h3 hK
      nlinarith

/-- A power `(1 + a)^k`, `a ≥ 0`, of the Bernoulli product bound: if `0 ≤ T` and `1 + T ≤ P`, with
`0 < T` once `K ≥ 1` and `1 + T < P` once `K ≥ 2`, the same holds for `T + k·a`, `(1 + a)^k·P` and
the count `K`, raised by `k` when `a > 0`. -/
theorem bern_pow {P T a : ℝ} {K : ℕ} (ha : 0 ≤ a) (h0 : 0 ≤ T) (h1 : 1 + T ≤ P)
    (h2 : 1 ≤ K → 0 < T) (h3 : 2 ≤ K → 1 + T < P) (k : ℕ) :
    0 ≤ T + k * a ∧ 1 + (T + k * a) ≤ (1 + a) ^ k * P ∧
      (1 ≤ K + (if 0 < a then k else 0) → 0 < T + k * a) ∧
      (2 ≤ K + (if 0 < a then k else 0) → 1 + (T + k * a) < (1 + a) ^ k * P) := by
  induction k with
  | zero => simpa using ⟨h0, h1, h2, h3⟩
  | succ k ih =>
    obtain ⟨i0, i1, i2, i3⟩ := ih
    have hs := bern_step (a := a) ha i0 i1 i2 i3
    have e1 : (1 + a) ^ (k + 1) * P = (1 + a) * ((1 + a) ^ k * P) := by ring
    have e2 : T + ((k + 1 : ℕ) : ℝ) * a = T + k * a + a := by push_cast; ring
    have e3 : K + (if 0 < a then k + 1 else 0) =
        (K + (if 0 < a then k else 0)) + (if 0 < a then 1 else 0) := by
      by_cases hpa : 0 < a <;> simp [hpa]; omega
    rw [e1, e2, e3]
    exact hs

/-- **Bernoulli's inequality for a product of powers**: `∏ (1 + a_i)^{n_i} ≥ 1 + Σ n_i a_i`,
strictly when the exponents of the positive `a_i` add up to at least two. Here every `a_i` is
nonnegative; so is the sum `Σ n_i a_i`, and it is positive when those exponents add up to at least
one. -/
theorem bern_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ) (n : ι → ℕ)
    (ha : ∀ i, 0 ≤ a i) :
    0 ≤ ∑ i ∈ s, (n i : ℝ) * a i ∧
    1 + ∑ i ∈ s, (n i : ℝ) * a i ≤ ∏ i ∈ s, (1 + a i) ^ n i ∧
    (1 ≤ ∑ i ∈ s.filter (fun i => 0 < a i), n i → 0 < ∑ i ∈ s, (n i : ℝ) * a i) ∧
    (2 ≤ ∑ i ∈ s.filter (fun i => 0 < a i), n i →
      1 + ∑ i ∈ s, (n i : ℝ) * a i < ∏ i ∈ s, (1 + a i) ^ n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨i0, i1, i2, i3⟩ := ih
    have hb := bern_pow (a := a j) (ha j) i0 i1 i2 i3 (n j)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.filter_insert]
    have hsum : ∑ i ∈ (if 0 < a j then insert j (s.filter (fun i => 0 < a i))
        else s.filter (fun i => 0 < a i)), n i
        = (∑ i ∈ s.filter (fun i => 0 < a i), n i) + (if 0 < a j then n j else 0) := by
      by_cases hpa : 0 < a j
      · simp only [hpa, if_true]
        rw [Finset.sum_insert (by simp [hj])]
        ring
      · simp [hpa]
    rw [hsum]
    have e : (n j : ℝ) * a j + ∑ i ∈ s, (n i : ℝ) * a i =
        ∑ i ∈ s, (n i : ℝ) * a i + (n j : ℝ) * a j := by ring
    rw [e]
    exact hb


variable {Q : G.ProdFun} {q : V → ℝ}

/-- The defect odds `u_S = (1 - q_S) / q_S`. JUNK VALUE: `0` at `q_S = 0`. -/
noncomputable def defectOdds (q : V → ℝ) (S : V) : ℝ := (1 - q S) / q S

omit [Fintype V] [DecidableEq V] in
theorem defectOdds_nonneg (hq0 : ∀ S, 0 < q S) (hq1 : ∀ S, q S ≤ 1) (S : V) :
    0 ≤ defectOdds q S :=
  div_nonneg (sub_nonneg.2 (hq1 S)) (hq0 S).le

omit [Fintype V] [DecidableEq V] in
theorem defectOdds_pos_iff (hq0 : ∀ S, 0 < q S) (S : V) :
    0 < defectOdds q S ↔ q S < 1 := by
  unfold defectOdds
  rw [div_pos_iff_of_pos_right (hq0 S), sub_pos]

omit [DecidableEq V] in
theorem prod_defect_eq (hq0 : ∀ S, 0 < q S) (c : V → ℕ) :
    ∏ S, (1 + defectOdds q S) ^ c S = (∏ S, q S ^ c S)⁻¹ := by
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun S _ => ?_
  rw [← inv_pow]
  congr 1
  unfold defectOdds
  have := (hq0 S).ne'
  field_simp
  ring

omit [DecidableEq V] in
/-- Bernoulli at a production: `P (1 + Σ_S c_S u_S) ≤ 1` for the monomial `P = Π_S q_S ^ c_S` and
the defect odds `u` of a vector `q` with `0 < q ≤ 1`, strictly when the exponents of the coordinates
`q_S < 1` add up to at least two. -/
theorem prod_slack (hq0 : ∀ S, 0 < q S) (hq1 : ∀ S, q S ≤ 1) (c : V → ℕ) :
    0 ≤ 1 - (∏ S, q S ^ c S) - (∏ S, q S ^ c S) * ∑ S, (c S : ℝ) * defectOdds q S ∧
    (2 ≤ ∑ S ∈ Finset.univ.filter (fun S => q S < 1), c S →
      0 < 1 - (∏ S, q S ^ c S) - (∏ S, q S ^ c S) * ∑ S, (c S : ℝ) * defectOdds q S) := by
  classical
  obtain ⟨-, h1, -, h3⟩ :=
    bern_prod Finset.univ (defectOdds q) c (defectOdds_nonneg hq0 hq1)
  rw [prod_defect_eq hq0] at h1 h3
  have hP : 0 < ∏ S, q S ^ c S := Finset.prod_pos fun S _ => pow_pos (hq0 S) _
  have hfil : Finset.univ.filter (fun S => 0 < defectOdds q S)
      = Finset.univ.filter (fun S => q S < 1) :=
    Finset.filter_congr fun S _ => defectOdds_pos_iff hq0 S
  rw [hfil] at h3
  constructor
  · have := mul_le_mul_of_nonneg_left h1 hP.le
    rw [mul_inv_cancel₀ hP.ne'] at this
    nlinarith
  · intro h
    have := mul_lt_mul_of_pos_left (h3 h) hP
    rw [mul_inv_cancel₀ hP.ne'] at this
    nlinarith

omit [DecidableEq V] in
theorem condMean_apply (Q : G.ProdFun) (q : V → ℝ) (R S : V) :
    G.meanMatrix (treeConditionedRows G Q q) R S =
      ∑ p : G.Production R,
        Q R p * (∏ T, q T ^ G.mult R p T) / q R * (G.mult R p S : ℝ) := rfl

omit [DecidableEq V] in
theorem row_slack_eq (hQ : G.IsProperLaw Q) (hq : IsTreeFixedPoint G Q q) (R : V) :
    defectOdds q R - ∑ S, G.meanMatrix (treeConditionedRows G Q q) R S * defectOdds q S =
      ∑ p : G.Production R, Q R p / q R *
        (1 - (∏ S, q S ^ G.mult R p S) - (∏ S, q S ^ G.mult R p S) *
          ∑ S, (G.mult R p S : ℝ) * defectOdds q S) := by
  have hfix : q R = ∑ p : G.Production R, Q R p * ∏ T, q T ^ G.mult R p T := by
    have := congrFun hq.2 R
    rw [generatingMap_apply] at this
    exact this.symm
  have hsum1 := hQ.2 R
  have h1 : defectOdds q R = ∑ p : G.Production R, Q R p / q R *
      (1 - ∏ S, q S ^ G.mult R p S) := by
    unfold defectOdds
    have : 1 - q R = ∑ p : G.Production R, Q R p * (1 - ∏ S, q S ^ G.mult R p S) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1, ← hfix]
    rw [this, Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => by ring
  have h2 : ∑ S, G.meanMatrix (treeConditionedRows G Q q) R S * defectOdds q S =
      ∑ p : G.Production R, Q R p / q R *
        ((∏ S, q S ^ G.mult R p S) * ∑ S, (G.mult R p S : ℝ) * defectOdds q S) := by
    simp_rw [condMean_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

omit [DecidableEq V] in
theorem row_slack_nonneg (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) (hq0 : ∀ S, 0 < q S) (R : V) :
    0 ≤ defectOdds q R -
        ∑ S, G.meanMatrix (treeConditionedRows G Q q) R S * defectOdds q S ∧
    ((∃ p : G.Production R,
        2 ≤ ∑ S ∈ Finset.univ.filter (fun S => q S < 1), G.mult R p S) →
      0 < defectOdds q R -
        ∑ S, G.meanMatrix (treeConditionedRows G Q q) R S * defectOdds q S) := by
  rw [row_slack_eq hQ hq R]
  have hq1 : ∀ S, q S ≤ 1 := fun S => (hq.1 S).2
  have hc : 0 < q R := hq0 R
  refine ⟨Finset.sum_nonneg fun p _ => mul_nonneg (div_nonneg (hpos R p).le hc.le)
    (prod_slack hq0 hq1 _).1, fun ⟨p, hp⟩ => ?_⟩
  exact Finset.sum_pos' (fun p _ => mul_nonneg (div_nonneg (hpos R p).le hc.le)
    (prod_slack hq0 hq1 _).1)
    ⟨p, Finset.mem_univ _, mul_pos (div_pos (hpos R p) hc) ((prod_slack hq0 hq1 _).2 hp)⟩

/-! ### The pattern of the conditioned mean matrix -/

omit [DecidableEq V] in
theorem condMean_nonneg (hG : G.Productive) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) (i j : V) :
    0 ≤ G.meanMatrix (treeConditionedRows G Q q) i j :=
  G.meanMatrix_nonneg (fun R p => (treeConditionedRows_isPositiveLaw hG hQ hpos hq R p).le) i j

theorem reach_of_condReachable (hG : G.Productive) (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hq : IsTreeFixedPoint G Q q) {i j : V}
    (h : Matrix.Reachable (G.meanMatrix (treeConditionedRows G Q q)) i j) :
    Condensation.ReachByStep G i j :=
  Condensation.reach_of_reaches_le_meanMatrix G
    (fun R p => (treeConditionedRows_isPositiveLaw hG hQ hpos hq R p).le)
    (condMean_nonneg hG hQ hpos hq) (fun _ _ => le_rfl) h

theorem condReachable_of_reach (hG : G.Productive) (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hq : IsTreeFixedPoint G Q q) {i j : V}
    (h : Condensation.ReachByStep G i j) :
    Matrix.Reachable (G.meanMatrix (treeConditionedRows G Q q)) i j := by
  have hP := treeConditionedRows_isPositiveLaw hG hQ hpos hq
  have hstep : ∀ a b : V, (∃ p : G.Production a, G.mult a p b ≠ 0) →
      0 < G.meanMatrix (treeConditionedRows G Q q) a b := fun a b ⟨p, hp⟩ =>
    (meanMatrix_pos_iff G (fun R p => (hP R p).le) a b).2 ⟨p, hP a p, hp⟩
  induction h with
  | single hab => exact Matrix.reachable_of_apply_pos (hstep _ _ hab)
  | tail _ hbc ih =>
    exact Matrix.Reachable.trans (condMean_nonneg hG hQ hpos hq) ih
      (Matrix.reachable_of_apply_pos (hstep _ _ hbc))

omit [DecidableEq V] in
theorem condMean_pos_of_ref (hG : G.Productive) (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hq : IsTreeFixedPoint G Q q) {a b : V} {p : G.Production a}
    (hp : G.mult a p b ≠ 0) : 0 < G.meanMatrix (treeConditionedRows G Q q) a b :=
  (meanMatrix_pos_iff G (fun R p => (treeConditionedRows_isPositiveLaw hG hQ hpos hq R p).le) a b).2
    ⟨p, treeConditionedRows_isPositiveLaw hG hQ hpos hq a p, hp⟩

omit [DecidableEq V] in
/-- At a rule with `q = 1` the mean matrix of the conditioned rows has the row of the mean matrix of
`Q`. Here `Q` is proper and strictly positive, and `q` is a fixed point of the tree system in
`[0,1]^V`. -/
theorem condMean_eq_of_eq_one (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) {R : V} (hR : q R = 1) (S : V) :
    G.meanMatrix (treeConditionedRows G Q q) R S = G.meanMatrix Q R S := by
  rw [condMean_apply, meanMatrix_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : ∏ T, q T ^ G.mult R p T = 1 :=
    Finset.prod_eq_one fun T _ => by
      by_cases hT : G.mult R p T = 0
      · simp [hT]
      · rw [hq.eq_one_of_mem_ref hQ hpos hR p hT, one_pow]
  rw [this, hR]
  simp

omit [DecidableEq V] in
/-- A path from a rule of a set `C` to a rule `S` outside it leaves `C` by a reference to a rule
outside `C`, which is `S` or reaches `S`. -/
theorem exists_exit_reach {C : Finset V} {R S : V} (h : Condensation.ReachByStep G R S) (hR : R ∈ C)
    (hS : S ∉ C) : ∃ a ∈ C, ∃ p : G.Production a, ∃ b, b ∉ C ∧ G.mult a p b ≠ 0 ∧
      (b = S ∨ Condensation.ReachByStep G b S) := by
  induction h using Relation.TransGen.head_induction_on with
  | single hab =>
    obtain ⟨p, hp⟩ := hab
    exact ⟨_, hR, p, _, hS, hp, Or.inl rfl⟩
  | @head a b hab hbc ih =>
    obtain ⟨p, hp⟩ := hab
    by_cases hb : b ∈ C
    · exact ih hb
    · exact ⟨a, hR, p, b, hb, hp, Or.inr hbc⟩

/-- A path of a nonnegative matrix leaves a set by a first edge: a positive entry of a power from an
index of the set to one outside gives a positive entry of the matrix from the set to its outside. -/
theorem exists_exit_matrix {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {T : Finset n} {j : n} (hj : j ∉ T) :
    ∀ (k : ℕ) (i : n), i ∈ T → 0 < (A ^ k) i j →
      ∃ a ∈ T, ∃ b, b ∉ T ∧ 0 < A a b := by
  intro k
  induction k with
  | zero =>
    intro i hi h
    rw [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hij
    · exact absurd (hij ▸ hi) hj
    · exact absurd h (lt_irrefl _)
  | succ k ih =>
    intro i hi h
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨m, -, hm⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun m _ => mul_nonneg (hA i m) (Matrix.pow_apply_nonneg hA k m j))).1 h
    have h1 : 0 < A i m := by
      rcases (hA i m).lt_or_eq with hl | he
      · exact hl
      · rw [← he, zero_mul] at hm; exact absurd hm (lt_irrefl _)
    have h2 : 0 < (A ^ k) m j := by
      rcases (Matrix.pow_apply_nonneg hA k m j).lt_or_eq with hl | he
      · exact hl
      · rw [← he, mul_zero] at hm; exact absurd hm (lt_irrefl _)
    by_cases hmT : m ∈ T
    · exact ih m hmT h2
    · exact ⟨i, hi, m, hmT, h1⟩

/-- A class of the conditioned mean matrix is the component of any of its rules. Here `G` is
productive, `Q` is proper and strictly positive, and `q` is a fixed point of the tree system in
`[0,1]^V`. -/
theorem class_eq_component (hG : G.Productive) (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hq : IsTreeFixedPoint G Q q) {C : Finset V}
    (hC : Matrix.IsClass (G.meanMatrix (treeConditionedRows G Q q)) (C : Set V)) {R0 : V}
    (hR0 : R0 ∈ C) : C = Condensation.component G R0 := by
  ext i
  constructor
  · intro hi
    have h1 := reach_of_condReachable hG hQ hpos hq (hC.connected R0 hR0 i hi)
    have h2 := reach_of_condReachable hG hQ hpos hq (hC.connected i hi R0 hR0)
    exact (Condensation.mem_component_iff G R0 i).2 (Or.inr ⟨h1, h2⟩)
  · intro hi
    by_cases hiR : i = R0
    · exact hiR ▸ hR0
    · have hi' := (Condensation.mem_component_iff G R0 i).1 hi
      rcases hi' with h | ⟨h1, h2⟩
      · exact absurd h hiR
      · have := hC.maximal i ⟨R0, hR0, condReachable_of_reach hG hQ hpos hq h2⟩
          ⟨R0, hR0, condReachable_of_reach hG hQ hpos hq h1⟩
        exact this

omit [DecidableEq V] in
/-- For `y ∈ [0,1]^V`, when the exponents of the coordinates below one add up to at most one, the
monomial is exactly affine: `Π_S y_S ^ c_S = 1 - Σ_S c_S (1 - y_S)`. -/
theorem prod_eq_one_sub {y : V → ℝ} (hy : ∀ S, 0 ≤ y S ∧ y S ≤ 1) (c : V → ℕ)
    (hc : ∑ S ∈ Finset.univ.filter (fun S => y S < 1), c S ≤ 1) :
    ∏ S, y S ^ c S = 1 - ∑ S, (c S : ℝ) * (1 - y S) := by
  classical
  have hone : ∀ S, S ∉ Finset.univ.filter (fun S => y S < 1) → y S = 1 := fun S hS =>
    le_antisymm (hy S).2 (not_lt.1 (by simpa using hS))
  by_cases h : ∃ S1 ∈ Finset.univ.filter (fun S => y S < 1), 1 ≤ c S1
  · obtain ⟨S1, hS1F, hc1⟩ := h
    have hsplit := Finset.add_sum_erase (Finset.univ.filter (fun S => y S < 1)) c hS1F
    have hz : ∀ S ∈ (Finset.univ.filter (fun S => y S < 1)).erase S1, c S = 0 := by
      have : ∑ S ∈ (Finset.univ.filter (fun S => y S < 1)).erase S1, c S = 0 := by omega
      exact Finset.sum_eq_zero_iff.1 this
    have hc1' : c S1 = 1 := by
      have : ∑ S ∈ (Finset.univ.filter (fun S => y S < 1)).erase S1, c S = 0 := by omega
      omega
    have hkey : ∀ S, S ≠ S1 → y S ^ c S = 1 ∧ (c S : ℝ) * (1 - y S) = 0 := fun S hne => by
      by_cases hF : S ∈ Finset.univ.filter (fun S => y S < 1)
      · have := hz S (Finset.mem_erase.2 ⟨hne, hF⟩)
        simp [this]
      · simp [hone S hF]
    rw [Finset.prod_eq_single S1 (fun S _ hne => (hkey S hne).1) (by simp),
      Finset.sum_eq_single S1 (fun S _ hne => (hkey S hne).2) (by simp), hc1']
    simp
  · push Not at h
    have hz : ∀ S, c S = 0 ∨ y S = 1 := fun S => by
      by_cases hF : S ∈ Finset.univ.filter (fun S => y S < 1)
      · exact Or.inl (by have := h S hF; omega)
      · exact Or.inr (hone S hF)
    rw [Finset.prod_eq_one (fun S _ => by rcases hz S with h | h <;> simp [h]),
      Finset.sum_eq_zero (fun S _ => by rcases hz S with h | h <;> simp [h])]
    simp

omit [Fintype V] [DecidableEq V] in
theorem exists_delta {n : Type*} [Finite n] (A : Matrix n n ℝ)
    (v : n → ℝ) (hv : ∀ i, 0 < v i)
    (hslack : ∀ T : Finset n, T.Nonempty → ∃ R ∈ T, 0 < v R - ∑ S ∈ T, A R S * v S) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ T : Finset n, T.Nonempty →
      ∃ R ∈ T, ∑ S ∈ T, A R S * v S ≤ (1 - δ) * v R := by
  classical
  have := Fintype.ofFinite n
  let s : n × Finset n → ℝ := fun x => (v x.1 - ∑ S ∈ x.2, A x.1 S * v S) / v x.1
  by_cases hF : (Finset.univ.filter (fun x : n × Finset n => 0 < s x)).Nonempty
  · obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image _ s hF
    have hx0pos : 0 < s x0 := (Finset.mem_filter.1 hx0).2
    refine ⟨min 1 (s x0), lt_min one_pos hx0pos, min_le_left _ _, fun T hT => ?_⟩
    obtain ⟨R, hRT, hR⟩ := hslack T hT
    refine ⟨R, hRT, ?_⟩
    have hsR : 0 < s (R, T) := div_pos hR (hv R)
    have hle : s x0 ≤ s (R, T) := hmin (R, T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsR⟩)
    have h2 : min 1 (s x0) ≤ s (R, T) := (min_le_right _ _).trans hle
    have h3 : min 1 (s x0) * v R ≤ v R - ∑ S ∈ T, A R S * v S := by
      have := mul_le_mul_of_nonneg_right h2 (hv R).le
      have e : s (R, T) * v R = v R - ∑ S ∈ T, A R S * v S := by
        simp only [s]; field_simp [(hv R).ne']
      linarith
    linarith
  · refine ⟨1, one_pos, le_rfl, fun T hT => ?_⟩
    obtain ⟨R, hRT, hR⟩ := hslack T hT
    exact absurd ⟨(R, T), Finset.mem_filter.2 ⟨Finset.mem_univ _, div_pos hR (hv R)⟩⟩ hF

theorem lt_one_of_mem_component_of_lt_one (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) {R S : V} (hR : q R < 1)
    (hS : S ∈ Condensation.component G R) : q S < 1 := by
  by_contra hnot
  have hS1 : q S = 1 := le_antisymm (hq.1 S).2 (not_lt.1 hnot)
  have hc : Condensation.component G S = Condensation.component G R :=
    Condensation.component_eq_of_mem G hS
  have hRS : R ∈ Condensation.component G S := by
    rw [hc]; exact Condensation.mem_component_self G R
  exact hR.ne (hq.eq_one_of_mem_component hQ hpos hS1 hRS)

/-- **The strict row.** On a class of the conditioned mean matrix, some row keeps strictly less than
the defect odds inside the class. Here `G` is productive, `Q` is proper and strictly positive, `q`
is a fixed point of the tree system and the class `C` contains a rule `R0` with `q R0 < 1`. -/
theorem exists_strict_row (hG : G.Productive) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) {C : Finset V}
    (hC : Matrix.IsClass (G.meanMatrix (treeConditionedRows G Q q)) (C : Set V)) {R0 : V}
    (hR0 : R0 ∈ C) (hlt : q R0 < 1) :
    ∃ a ∈ C, 0 < defectOdds q a -
      ∑ S ∈ C, G.meanMatrix (treeConditionedRows G Q q) a S * defectOdds q S := by
  classical
  by_contra hno
  push Not at hno
  have hq0 := hq.pos hG hQ hpos
  have hq1 : ∀ S, q S ≤ 1 := fun S => (hq.1 S).2
  have hu0 := defectOdds_nonneg hq0 hq1
  have hNnn := condMean_nonneg hG hQ hpos hq
  have hsplit : ∀ a, ∑ S, G.meanMatrix (treeConditionedRows G Q q) a S * defectOdds q S =
      ∑ S ∈ C, G.meanMatrix (treeConditionedRows G Q q) a S * defectOdds q S +
      ∑ S ∈ Cᶜ, G.meanMatrix (treeConditionedRows G Q q) a S * defectOdds q S := fun a =>
    (Finset.sum_add_sum_compl C _).symm
  have hout : ∀ a, 0 ≤ ∑ S ∈ Cᶜ, G.meanMatrix (treeConditionedRows G Q q) a S *
      defectOdds q S := fun a => Finset.sum_nonneg fun S _ => mul_nonneg (hNnn a S) (hu0 S)
  have hX : ∀ a ∈ C, defectOdds q a -
      ∑ S, G.meanMatrix (treeConditionedRows G Q q) a S * defectOdds q S = 0 ∧
      ∑ S ∈ Cᶜ, G.meanMatrix (treeConditionedRows G Q q) a S * defectOdds q S = 0 := by
    intro a ha
    have h1 := (row_slack_nonneg hQ hpos hq hq0 a).1
    have h2 := hno a ha
    have h3 := hsplit a
    have h4 := hout a
    constructor <;> linarith
  have X1 : ∀ a ∈ C, ∀ p : G.Production a,
      ∑ S ∈ Finset.univ.filter (fun S => q S < 1), G.mult a p S ≤ 1 := by
    intro a ha p
    by_contra hcon
    push Not at hcon
    have := (row_slack_nonneg hQ hpos hq hq0 a).2 ⟨p, hcon⟩
    linarith [(hX a ha).1]
  have X2 : ∀ a ∈ C, ∀ p : G.Production a, ∀ S, G.mult a p S ≠ 0 → S ∉ C →
      q S = 1 := by
    intro a ha p S hS hSC
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun S _ => mul_nonneg (hNnn a S) (hu0 S))).1 (hX a ha).2 S (by simpa using hSC)
    have hpos' := condMean_pos_of_ref hG hQ hpos hq hS
    have hu : defectOdds q S = 0 := by
      rcases mul_eq_zero.1 hterm with h | h
      · exact absurd h hpos'.ne'
      · exact h
    by_contra hne
    have := (defectOdds_pos_iff hq0 S).2 (lt_of_le_of_ne (hq1 S) hne)
    linarith
  have hceq := class_eq_component hG hQ hpos hq hC hR0
  obtain ⟨D, hD, hcase⟩ := hq.inOrReaches_of_lt_one hG hQ hpos hlt
  have hS0 : ∃ S0 ∈ C, S0 ∈ D := by
    rcases hcase with hR0D | ⟨S, hSD, hreach⟩
    · exact ⟨R0, hR0, hR0D⟩
    · by_cases hSC : S ∈ C
      · exact ⟨S, hSC, hSD⟩
      · exfalso
        obtain ⟨a, ha, p, b, hbC, hab, hb⟩ := exists_exit_reach hreach hR0 hSC
        have hb1 := X2 a ha p b hab hbC
        have hSlt := hD.2.1 S hSD
        rcases hb with rfl | hbS
        · linarith
        · have := hq.lt_one_of_reach hQ hpos hSlt hbS
          linarith
  obtain ⟨S0, hS0C, hS0D⟩ := hS0
  have hDeq : D = C := by
    have h1 := component_eq_of_mem_refComponent hD.1.1 hS0D
    have h2 : Condensation.component G S0 = Condensation.component G R0 :=
      Condensation.component_eq_of_mem G (by rw [← hceq]; exact hS0C)
    rw [← h1, h2, ← hceq]
  have hrad : 1 < Matrix.componentRadius (G.meanMatrix Q) C :=
    (one_lt_componentRadius_iff Q C).1 (hDeq ▸ hD.1.2)
  have hqlt : ∀ S ∈ C, q S < 1 := fun S hS =>
    lt_one_of_mem_component_of_lt_one hQ hpos hq hlt (by rw [← hceq]; exact hS)
  have hid : ∀ a ∈ C, ∑ S ∈ C, G.meanMatrix Q a S * (1 - q S) = 1 - q a := by
    intro a ha
    rw [ShareCeilingFence.sum_meanMatrix_mul_eq _ Q (fun S => 1 - q S) a C]
    have hfix : q a = ∑ p : G.Production a, Q a p * ∏ T, q T ^ G.mult a p T := by
      have := congrFun hq.2 a
      rw [generatingMap_apply] at this
      exact this.symm
    have : 1 - q a = ∑ p : G.Production a, Q a p * (1 - ∏ S, q S ^ G.mult a p S) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hQ.2 a, ← hfix]
    rw [this]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    have hP := prod_eq_one_sub (fun S => ⟨(hq.1 S).1, hq1 S⟩) (G.mult a p) (X1 a ha p)
    have hsub : ∑ S ∈ C, (G.mult a p S : ℝ) * (1 - q S) =
        ∑ S, (G.mult a p S : ℝ) * (1 - q S) := by
      refine Finset.sum_subset (Finset.subset_univ C) fun S _ hS => ?_
      by_cases h : G.mult a p S = 0
      · simp [h]
      · rw [X2 a ha p S h hS]; simp
    rw [hsub, hP]
    ring
  have hMnn : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg fun R p => (hpos R p).le
  have hle : Matrix.componentRadius (G.meanMatrix Q) C ≤ 1 := by
    apply Matrix.componentRadius_le_one_of_exists_subinvariant hMnn
    obtain ⟨T0, hT0, hmin⟩ := Finset.exists_min_image C (fun i => 1 - q i) ⟨R0, hR0⟩
    have hm : 0 < 1 - q T0 := sub_pos.2 (hqlt T0 hT0)
    refine ⟨fun i => (1 - q i) / (1 - q T0), fun i hi => ?_, fun i hi => ?_⟩
    · rw [le_div_iff₀ hm]; simpa using hmin i hi
    · have : ∑ j ∈ C, G.meanMatrix Q i j * ((1 - q j) / (1 - q T0)) =
          (∑ j ∈ C, G.meanMatrix Q i j * (1 - q j)) / (1 - q T0) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hid i hi]
  linarith

/-- A class of the conditioned mean matrix with a rule at which `q < 1` has block radius below one.
Here `G` is productive, `Q` is proper and strictly positive, and `q` is a fixed point of the tree
system in `[0,1]^V`. -/
theorem class_radius_lt_one_of_lt_one (hG : G.Productive) (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hq : IsTreeFixedPoint G Q q) {C : Finset V}
    (hC : Matrix.IsClass (G.meanMatrix (treeConditionedRows G Q q)) (C : Set V)) {R0 : V}
    (hR0 : R0 ∈ C) (hlt : q R0 < 1) :
    Matrix.componentRadius (G.meanMatrix (treeConditionedRows G Q q)) C < 1 := by
  classical
  have hq0 := hq.pos hG hQ hpos
  have hq1 : ∀ S, q S ≤ 1 := fun S => (hq.1 S).2
  have hu0 := defectOdds_nonneg hq0 hq1
  have hNnn := condMean_nonneg hG hQ hpos hq
  set N := G.meanMatrix (treeConditionedRows G Q q) with hN
  have hceq := class_eq_component hG hQ hpos hq hC hR0
  have hqlt : ∀ S ∈ C, q S < 1 := fun S hS =>
    lt_one_of_mem_component_of_lt_one hQ hpos hq hlt (by rw [← hceq]; exact hS)
  have : Nonempty (C : Set V) := ⟨⟨R0, hR0⟩⟩
  have : Nonempty {x // x ∈ C} := ⟨⟨R0, hR0⟩⟩
  let A : Matrix {x // x ∈ C} {x // x ∈ C} ℝ :=
    N.submatrix ((↑) : {x // x ∈ C} → V) ((↑) : {x // x ∈ C} → V)
  let v : {x // x ∈ C} → ℝ := fun i => defectOdds q i
  have hA : ∀ i j, 0 ≤ A i j := fun i j => hNnn _ _
  have hv : ∀ i, 0 < v i := fun i => (defectOdds_pos_iff hq0 _).2 (hqlt i i.2)
  have hsubU : ∀ i : {x // x ∈ C}, ∑ j, A i j * v j ≤ v i := fun i => by
    have h1 : ∑ j, A i j * v j = ∑ S ∈ C, N i S * defectOdds q S :=
      Finset.sum_coe_sort C (fun S => N i S * defectOdds q S)
    have h2 : ∑ S ∈ C, N i S * defectOdds q S ≤ ∑ S, N i S * defectOdds q S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
        fun S _ _ => mul_nonneg (hNnn _ _) (hu0 S)
    have h3 := (row_slack_nonneg hQ hpos hq hq0 i).1
    change _ ≤ defectOdds q i
    linarith
  have hslack : ∀ T : Finset {x // x ∈ C}, T.Nonempty →
      ∃ R ∈ T, 0 < v R - ∑ S ∈ T, A R S * v S := by
    intro T hT
    by_cases hTu : T = Finset.univ
    · subst hTu
      obtain ⟨a, ha, hstrict⟩ := exists_strict_row hG hQ hpos hq hC hR0 hlt
      refine ⟨⟨a, ha⟩, Finset.mem_univ _, ?_⟩
      have h1 : ∑ j, A ⟨a, ha⟩ j * v j = ∑ S ∈ C, N a S * defectOdds q S :=
        Finset.sum_coe_sort C (fun S => N a S * defectOdds q S)
      change 0 < defectOdds q a - _
      rw [h1]
      exact hstrict
    · obtain ⟨b, hb⟩ : ∃ b, b ∉ T := by
        by_contra hcon
        push Not at hcon
        exact hTu (Finset.eq_univ_of_forall hcon)
      obtain ⟨R1, hR1⟩ := hT
      have hirr := Matrix.IsBlockClass.isIrreducible_submatrix hNnn (T := C)
        (Matrix.IsClass.isBlockClass hNnn hC)
      have hsc := (Matrix.isIrreducible_iff_stronglyConnectedOn_univ hA).1 hirr
      obtain ⟨k, -, hkpos⟩ := hsc R1 (Set.mem_univ _) b (Set.mem_univ _)
      obtain ⟨a, haT, b', hb'T, hAab⟩ := exists_exit_matrix hA hb k R1 hR1 hkpos
      refine ⟨a, haT, ?_⟩
      have h1 : ∑ S ∈ insert b' T, A a S * v S ≤ ∑ S, A a S * v S :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun S _ _ => mul_nonneg (hA _ _) (hv S).le
      rw [Finset.sum_insert hb'T] at h1
      have := hsubU a
      have := mul_pos hAab (hv b')
      linarith
  obtain ⟨δ, hδ0, hδ1, hdef⟩ := exists_delta A v hv hslack
  have hρ := Matrix.spectralRadius_lt_one_of_deficient_mulVec (A := A) (v := v) hA hv hδ0 hδ1
    (fun i => by simpa [Matrix.mulVec, dotProduct] using hsubU i) hdef
  have := Matrix.ofReal_componentRadius_submatrix N C
  rw [← this] at hρ
  exact (ENNReal.ofReal_lt_one).1 hρ

/-- When every component of radius at least one is a member of `A(q)` or reaches one, every class of
the conditioned mean matrix has block radius below one. Here `G` is productive, `Q` is proper and
strictly positive, and `q` is a fixed point of the tree system in `[0,1]^V`. -/
theorem class_radius_lt_one (hG : G.Productive) (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hq : IsTreeFixedPoint G Q q)
    (H : ∀ C, G.IsRefComponent C → ¬ G.componentRadius Q C < 1 →
        C ∈ treeAntichain G Q q ∨ ∃ D ∈ treeAntichain G Q q, G.CompReaches C D)
    {C : Finset V}
    (hC : Matrix.IsClass (G.meanMatrix (treeConditionedRows G Q q)) (C : Set V)) :
    Matrix.componentRadius (G.meanMatrix (treeConditionedRows G Q q)) C < 1 := by
  classical
  obtain ⟨R0, hR0⟩ := hC.nonempty
  have hR0' : R0 ∈ C := hR0
  by_cases h1 : q R0 = 1
  · have : Nonempty V := ⟨R0⟩
    have hceq := class_eq_component hG hQ hpos hq hC hR0'
    have hq1C : ∀ i ∈ C, q i = 1 := fun i hi =>
      hq.eq_one_of_mem_component hQ hpos h1 (by rw [← hceq]; exact hi)
    have hrefC : G.IsRefComponent C := ⟨R0, hceq.symm⟩
    have hlt : G.componentRadius Q C < 1 := by
      by_contra hnot
      rcases H C hrefC hnot with hCA | ⟨D, hD, hCD⟩
      · exact (hCA.2.1 R0 hR0').ne h1
      · obtain ⟨-, R, hR, S, hS, hreach⟩ := hCD
        have := hq.eq_one_of_reach hQ hpos (hq1C R hR) hreach
        exact (hD.2.1 S hS).ne this
    have hMlt : Matrix.componentRadius (G.meanMatrix Q) C < 1 := by
      have := Matrix.ofReal_componentRadius_submatrix (G.meanMatrix Q) C
      unfold componentRadius at hlt
      rw [← this] at hlt
      exact (ENNReal.ofReal_lt_one).1 hlt
    refine lt_of_le_of_lt ?_ hMlt
    rw [Matrix.componentRadius_eq, Matrix.componentRadius_eq]
    refine Matrix.realRadius_mono (Matrix.blockOn_nonneg (condMean_nonneg hG hQ hpos hq) _)
      fun i j => ?_
    unfold Matrix.blockOn
    simp only [Matrix.of_apply]
    split_ifs with h
    · exact (condMean_eq_of_eq_one hQ hpos hq (hq1C i h.1) j).le
    · exact le_rfl
  · exact class_radius_lt_one_of_lt_one hG hQ hpos hq hC hR0'
      (lt_of_le_of_ne (hq.1 R0).2 h1)

/-- **Safety of the conditioned law, `←`**: the conditioned law is subcritical. Here `G` is
productive and `Q` is proper and strictly positive, `q` is a fixed point of the tree system in
`[0,1]^V`, and every critical or supercritical component is a member of the antichain `A(q)` or
reaches one. -/
theorem isSubcriticalLaw_of_components (hG : G.Productive) (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hq : IsTreeFixedPoint G Q q)
    (H : ∀ C, G.IsRefComponent C → ¬ G.componentRadius Q C < 1 →
        C ∈ treeAntichain G Q q ∨ ∃ D ∈ treeAntichain G Q q, G.CompReaches C D) :
    G.IsSubcriticalLaw (treeConditionedRows G Q q) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact G.isSubcriticalLaw_of_isEmpty _
  unfold IsSubcriticalLaw
  rw [← Matrix.realRadius_lt_one_iff,
    Matrix.realRadius_lt_one_iff_forall_isClass_gap (condMean_nonneg hG hQ hpos hq)]
  intro C hC
  exact (Matrix.componentRadius_lt_one_iff_exists_gap (condMean_nonneg hG hQ hpos hq) C).1
    (class_radius_lt_one hG hQ hpos hq H hC)

/-- **Safety of the conditioned law, `→`**: every critical or supercritical component is a member of
the antichain `A(q)` or reaches one. Here `G` is productive and `Q` is proper and strictly positive,
`q` is a fixed point of the tree system in `[0,1]^V`, and the law conditioned on `q` is subcritical.
-/
theorem components_of_isSubcriticalLaw (hG : G.Productive) (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hq : IsTreeFixedPoint G Q q)
    (hsub : G.IsSubcriticalLaw (treeConditionedRows G Q q)) :
    ∀ C, G.IsRefComponent C → ¬ G.componentRadius Q C < 1 →
        C ∈ treeAntichain G Q q ∨ ∃ D ∈ treeAntichain G Q q, G.CompReaches C D := by
  classical
  intro C hCref hnot
  by_contra hcon
  push Not at hcon
  obtain ⟨hCA, hCD⟩ := hcon
  obtain ⟨R0, hR0⟩ := hCref
  have hR0C : R0 ∈ C := hR0 ▸ Condensation.mem_component_self G R0
  have : Nonempty V := ⟨R0⟩
  have hq1C : ∀ R ∈ C, q R = 1 := by
    intro R hR
    by_contra hne
    have hlt : q R < 1 := lt_of_le_of_ne (hq.1 R).2 hne
    obtain ⟨D, hD, hcase⟩ := hq.inOrReaches_of_lt_one hG hQ hpos hlt
    have hCcomp : Condensation.component G R = C :=
      component_eq_of_mem_refComponent ⟨R0, hR0⟩ hR
    rcases hcase with hRD | ⟨S, hSD, hreach⟩
    · have := component_eq_of_mem_refComponent hD.1.1 hRD
      exact hCA (by rw [← hCcomp, this]; exact hD)
    · by_cases hDC : D = C
      · exact hCA (hDC ▸ hD)
      · exact hCD D hD ⟨fun h => hDC h.symm, R, hR, S, hSD, hreach⟩
  have hMlt : spectralRadius ℂ
      ((G.meanMatrix (treeConditionedRows G Q q)).map Complex.ofReal) < 1 := hsub
  have hblock : (G.meanMatrix (treeConditionedRows G Q q)).blockOn (C : Set V) =
      (G.meanMatrix Q).blockOn (C : Set V) := by
    ext i j
    unfold Matrix.blockOn
    simp only [Matrix.of_apply]
    split_ifs with h
    · exact condMean_eq_of_eq_one hQ hpos hq (hq1C i h.1) j
    · rfl
  have h1 := Matrix.spectralRadius_blockOn_le (condMean_nonneg hG hQ hpos hq) (C : Set V)
  rw [hblock] at h1
  have h2 := Matrix.ofReal_componentRadius_submatrix (G.meanMatrix Q) C
  rw [Matrix.ofReal_componentRadius] at h2
  unfold componentRadius at hnot
  exact hnot (h2 ▸ lt_of_le_of_lt h1 hMlt)

end TreeSystemSafety

/-- **Safety of the conditioned law**: `Q_fx` is subcritical iff every critical or supercritical
component is a member of `A(q)` or reaches one. Here `G` is productive and `Q` is proper and
strictly positive, and `q` is a fixed point of the tree system in `[0,1]^V`. -/
theorem treeSystem_isSubcriticalLaw_iff {Q : G.ProdFun} {q : V → ℝ}
    (hG : G.Productive) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) :
    G.IsSubcriticalLaw (treeConditionedRows G Q q) ↔
      ∀ C, G.IsRefComponent C → ¬ G.componentRadius Q C < 1 →
        C ∈ treeAntichain G Q q ∨ ∃ D ∈ treeAntichain G Q q, G.CompReaches C D := by
  exact ⟨fun h => components_of_isSubcriticalLaw hG hQ hpos hq h,
    fun h => isSubcriticalLaw_of_components hG hQ hpos hq h⟩

/-- **The tree system's fixed points** on a finite productive skeleton at a proper strictly positive
law: (i) every fixed point is positive, `A(q)` is an antichain of supercritical components,
`q_R < 1` exactly on the rules in or reaching a member, on a member `C` the values of `q` are least
among the vectors of `[0,1]^V` that equal `1` off `C` and satisfy the system on `C`, `q ↦ A(q)` is a
bijection onto the antichains; (ii) the rows `Q_fx` conditioned at `q` are proper and strictly
positive, and are safe (subcritical) iff every critical or supercritical component is a member of
`A(q)` or reaches one. -/
theorem treeSystem_fixedPoints {Q : G.ProdFun} (hG : G.Productive)
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) :
    (∀ q, IsTreeFixedPoint G Q q →
      (∀ R, 0 < q R) ∧ G.IsSupercriticalAntichain Q (treeAntichain G Q q) ∧
      (∀ R, q R < 1 ↔ InOrReaches G (treeAntichain G Q q) R) ∧
      (∀ C ∈ treeAntichain G Q q, ∀ y : V → ℝ, (∀ R, 0 ≤ y R ∧ y R ≤ 1) →
        (∀ R, R ∉ C → y R = 1) → (∀ R ∈ C, G.generatingMap Q y R = y R) →
          ∀ R ∈ C, q R ≤ y R)) ∧
    (∀ q q', IsTreeFixedPoint G Q q → IsTreeFixedPoint G Q q' →
      treeAntichain G Q q = treeAntichain G Q q' → q = q') ∧
    (∀ A, G.IsSupercriticalAntichain Q A →
      ∃ q, IsTreeFixedPoint G Q q ∧ treeAntichain G Q q = A) ∧
    (∀ q, IsTreeFixedPoint G Q q →
      G.IsProperLaw (treeConditionedRows G Q q) ∧
      G.IsPositiveLaw (treeConditionedRows G Q q) ∧
      (G.IsSubcriticalLaw (treeConditionedRows G Q q) ↔
        ∀ C, G.IsRefComponent C → ¬ G.componentRadius Q C < 1 →
          C ∈ treeAntichain G Q q ∨ ∃ D ∈ treeAntichain G Q q, G.CompReaches C D)) :=
  ⟨fun _ hq => ⟨hq.pos hG hQ hpos, IsTreeFixedPoint.isAntichain,
      fun _ => ⟨hq.inOrReaches_of_lt_one hG hQ hpos,
        hq.lt_one_of_inOrReaches hQ hpos⟩,
      fun _ hC _ hy hy1 hfix _ hR => hq.le_of_mem_treeAntichain hG hQ hpos hC hy hy1 hfix hR⟩,
    fun _ _ hq hq' h => treeSystem_antichain_injective hG hQ hpos hq hq' h,
    fun _ hA => treeSystem_exists_fixedPoint hQ hpos hA,
    fun _ hq => ⟨treeConditionedRows_isProperLaw hG hQ hpos hq,
      treeConditionedRows_isPositiveLaw hG hQ hpos hq,
      treeSystem_isSubcriticalLaw_iff hG hQ hpos hq⟩⟩

end Skeleton

end PricedGrammars
