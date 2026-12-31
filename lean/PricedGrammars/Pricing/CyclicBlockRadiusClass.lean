/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.BlockClass
public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.DerivationLaw.Census.PathClassIdentity
import PricedGrammars.DerivationLaw.Collision.PoweredSums
import PricedGrammars.Pricing.ChargedCertificate
import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.Skeleton.ComponentShape

/-!
# At a strictly positive law the cyclic components are the classes of the mean matrix

Let `Q` be a strictly positive law on a skeleton and `M_Q` its mean matrix. The cyclic components
of the condensation of the skeleton (the reference components carrying a cycle) are exactly the
classes of the digraph of `M_Q` (`Matrix.IsClass`: nonempty, strongly connected through nonempty
paths, maximal), so each of them is an irreducible block (`Matrix.IsBlockClass`) of `M_Q`. Read
through this dictionary, the grammar forms of the component-radius criteria are instances of the
criteria for nonnegative matrices: the subinvariant and the critical criteria are the block-class
criteria at `A = M_Q`, the gap criterion is the matrix criterion at every set, and the two
whole-radius criteria are the class-by-class matrix criteria.

## Main results

* `Skeleton.isBlockClass_meanMatrix` — at a strictly positive law, a cyclic component is an
  irreducible block of the mean matrix.
* `Skeleton.mem_cycComponents_iff_isClass_meanMatrix` — at a strictly positive law, a set of
  rules is a cyclic component exactly when it is a class of the mean matrix.

## Modeling decisions

* The grammar side reads reachability through references (`Condensation.ReachByStep`), the matrix
  side through positive entries of positive powers (`Matrix.Reachable`); at a strictly positive law
  the two coincide, which is the whole content of the dictionary.
* The five grammar forms of the criteria (`Skeleton.componentRadius_le_one_iff_exists_subinvariant`,
  `Skeleton.componentRadius_lt_one_iff_exists_gap`,
  `Skeleton.componentRadius_eq_one_iff_subinvariant_not_gap`,
  `Skeleton.realRadius_meanMatrix_le_one_iff_forall_subinvariant`,
  `Skeleton.realRadius_meanMatrix_lt_one_iff_forall_gap`) are re-derived below as `example`s from
  the matrix forms; their own proofs stand beside these.

## Scope

* The converse direction is stated at a strictly positive law: the mean matrix `M_Q` has no
  positive entry for a reference carried only by productions where `Q` vanishes, while
  `Condensation.ReachByStep` reads every reference of every production.
* The matrix gap criterion holds at every set and every nonnegative matrix; the grammar gap
  criterion is the instance at a cyclic component and a strictly positive law only, and nothing
  is added here beyond the derivation.
* The five `example`s state the conclusions of the grammar criteria at their own hypotheses (a
  strictly positive law; for the block forms, a cyclic component) and add none.
* No statement about finishing probabilities, derivation laws or countable skeletons is made.

## Tags

condensation, cyclic component, class, irreducible block, mean matrix, spectral radius
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A cyclic component is an irreducible block of the mean matrix**, at a strictly positive
law. -/
theorem isBlockClass_meanMatrix {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) : (G.meanMatrix Q).IsBlockClass (C : Set V) :=
  (isClass_meanMatrix hQ hC).isBlockClass (G.meanMatrix_nonneg fun R p => (hQ R p).le)

/-- **The cyclic components are the classes of the mean matrix**: at a strictly positive law, a
set of rules is a cyclic component of the condensation exactly when it is a class of the digraph
of the mean matrix. -/
theorem mem_cycComponents_iff_isClass_meanMatrix {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {C : Finset V} :
    C ∈ Condensation.cycComponents G ↔ (G.meanMatrix Q).IsClass (C : Set V) := by
  refine ⟨isClass_meanMatrix hQ, fun h => ?_⟩
  have hQ0 : ∀ R p, 0 ≤ Q R p := fun R p => (hQ R p).le
  have hreach : ∀ {S T : V}, (G.meanMatrix Q).Reachable S T → Condensation.ReachByStep G S T :=
    fun hST => Condensation.reach_of_reaches_meanMatrix G hQ0 hST
  have hmat : ∀ {S T : V}, Condensation.ReachByStep G S T → (G.meanMatrix Q).Reachable S T :=
    fun hST => by
      obtain ⟨k, hk, hkp⟩ := PathClassPressure.exists_pow_pos_of_reach hQ 1 hST
      rw [poweredMatrix_one] at hkp
      exact ⟨k, Nat.pos_of_ne_zero hk, hkp⟩
  obtain ⟨R, hR⟩ := h.nonempty
  refine (Condensation.mem_cycComponents G C).2 ⟨R, ?_, ?_⟩
  · rw [Condensation.isAcyclicComponent_iff_not_reach_self, not_not]
    exact hreach (h.connected R hR R hR)
  · ext S
    rw [Condensation.mem_component_iff]
    constructor
    · rintro (hS | ⟨h1, h2⟩)
      · exact hS ▸ hR
      · exact Finset.mem_coe.1 (h.maximal S ⟨R, hR, hmat h2⟩ ⟨R, hR, hmat h1⟩)
    · intro hS
      exact Or.inr ⟨hreach (h.connected R hR S hS), hreach (h.connected S hS R hR)⟩

/-! ### The grammar forms of the criteria, read from the matrix forms -/

/-- The subinvariant criterion on a cyclic block
(`Skeleton.componentRadius_le_one_iff_exists_subinvariant`, at its own hypotheses), from the
block-class criterion. -/
example {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) :
    (G.meanMatrix Q).componentRadius C ≤ 1 ↔
      ∃ y : V → ℝ, (∀ R ∈ C, 1 ≤ y R) ∧ ∀ R ∈ C, ∑ S ∈ C, G.meanMatrix Q R S * y S ≤ y R :=
  (isBlockClass_meanMatrix hQ hC).componentRadius_le_one_iff_exists_subinvariant
    (G.meanMatrix_nonneg fun R p => (hQ R p).le)

/-- The gap criterion on a cyclic block (`Skeleton.componentRadius_lt_one_iff_exists_gap`, at
its own hypotheses), from the matrix criterion at every set. -/
example {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (_hC : C ∈ Condensation.cycComponents G) :
    (G.meanMatrix Q).componentRadius C < 1 ↔
      ∃ y : V → ℝ, (∀ R ∈ C, 0 ≤ y R) ∧
        ∀ R ∈ C, 1 ≤ y R - ∑ S ∈ C, G.meanMatrix Q R S * y S :=
  Matrix.componentRadius_lt_one_iff_exists_gap (G.meanMatrix_nonneg fun R p => (hQ R p).le) C

/-- The critical criterion on a cyclic block
(`Skeleton.componentRadius_eq_one_iff_subinvariant_not_gap`, at its own hypotheses), from the
block-class criterion. -/
example {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) :
    (G.meanMatrix Q).componentRadius C = 1 ↔
      (∃ y : V → ℝ, (∀ R ∈ C, 1 ≤ y R) ∧
          ∀ R ∈ C, ∑ S ∈ C, G.meanMatrix Q R S * y S ≤ y R) ∧
        ¬ ∃ y : V → ℝ, (∀ R ∈ C, 0 ≤ y R) ∧
          ∀ R ∈ C, 1 ≤ y R - ∑ S ∈ C, G.meanMatrix Q R S * y S :=
  (isBlockClass_meanMatrix hQ hC).componentRadius_eq_one_iff_subinvariant_not_gap
    (G.meanMatrix_nonneg fun R p => (hQ R p).le)

/-- The whole radius against one by subinvariant systems
(`Skeleton.realRadius_meanMatrix_le_one_iff_forall_subinvariant`, at its own hypotheses), from
the class-by-class criterion. -/
example {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) :
    (G.meanMatrix Q).realRadius ≤ 1 ↔
      ∀ C ∈ Condensation.cycComponents G, ∃ y : V → ℝ, (∀ R ∈ C, 1 ≤ y R) ∧
        ∀ R ∈ C, ∑ S ∈ C, G.meanMatrix Q R S * y S ≤ y R := by
  rw [Matrix.realRadius_le_one_iff_forall_isClass_subinvariant
    (G.meanMatrix_nonneg fun R p => (hQ R p).le)]
  exact forall_congr' fun C => imp_congr_left (mem_cycComponents_iff_isClass_meanMatrix hQ).symm

/-- The whole radius below one by gap systems
(`Skeleton.realRadius_meanMatrix_lt_one_iff_forall_gap`, at its own hypotheses), from the
class-by-class criterion. -/
example {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) :
    (G.meanMatrix Q).realRadius < 1 ↔
      ∀ C ∈ Condensation.cycComponents G, ∃ y : V → ℝ, (∀ R ∈ C, 0 ≤ y R) ∧
        ∀ R ∈ C, 1 ≤ y R - ∑ S ∈ C, G.meanMatrix Q R S * y S := by
  rw [Matrix.realRadius_lt_one_iff_forall_isClass_gap
    (G.meanMatrix_nonneg fun R p => (hQ R p).le)]
  exact forall_congr' fun C => imp_congr_left (mem_cycComponents_iff_isClass_meanMatrix hQ).symm

end Skeleton

end PricedGrammars
