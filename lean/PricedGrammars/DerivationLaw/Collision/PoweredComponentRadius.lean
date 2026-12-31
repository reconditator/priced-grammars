/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Collision.PoweredSums
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.RealRadiusContinuity
import PricedGrammars.DerivationLaw.Census.PathClassIdentity
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Pricing.ChargedCertificate

/-!
# The radius of the powered transfer matrix on a cyclic component

The powered transfer matrix `M_β(R,S) = Σ_p Q(p|R)^β·c_p(S)` of a row assignment `Q` reads the
references of the skeleton weighted by the `β`-th powers of the row entries. This file studies its
principal block on a cyclic component of the dependency graph — the strongly connected components
that are not a single rule without a self-reference — and the way the radius of that block moves
with the order `β`.

A cyclic component is a component of the matrix in the sense the Perron theory of a reducible
nonnegative matrix uses, so the block carries a left and a right Perron vector, both strictly
positive on the component, at the block's own radius. Everything here is read off that pair: a
component whose in-component row sums are at least one has radius at least one; raising one entry of
the block strictly raises the radius; and the entries of the block are nonincreasing in the order,
strictly at some entry, because a priced law is a probability row and at least one rule of a cyclic
component has two productions — otherwise the component would be a deterministic cycle, whose mean
matrix has in-component row sums at least one, which subcriticality forbids.

The order axis then reads: the radius is continuous in the order, strictly decreasing, at least
one at order zero and below one at order one, so it is one at exactly one order of `[0, 1]`.

## Main definitions

* `PoweredComponent.componentOrder` — the order at which the radius of the block on a cyclic
  component is one.

## Main results

* `PoweredComponent.isClass_poweredMatrix` — a cyclic component is a component of the powered
  transfer matrix.
* `PoweredComponent.exists_stay_lt_one` — some rule of a cyclic component carries a production it
  keeps inside the component with probability strictly below one.
* `PoweredComponent.componentRadius_antitone`, `PoweredComponent.componentRadius_strictAnti` — the
  radius
  is nonincreasing in the order, and strictly decreasing at a cyclic component.
* `PoweredComponent.continuous_componentRadius` — the radius is continuous in the order.
* `PoweredComponent.one_le_componentRadius_zero`, `PoweredComponent.componentRadius_one_lt_one` —
  the two
  endpoints of the order interval.
* `PoweredComponent.existsUnique_componentRadius_eq_one`, `PoweredComponent.componentOrder_spec` —
  the root
  and its uniqueness, and the named order lies in `[0, 1]` with radius one there.
* `PoweredComponent.continuousOn_componentRadius_of_isDrawnRows`,
  `PoweredComponent.strictAntiOn_componentRadius_of_isDrawnRows`,
  `PoweredComponent.one_le_componentRadius_zero_of_isDrawnRows`,
  `PoweredComponent.componentRadius_meanMatrix_lt_one_of_isDrawnRows`,
  `PoweredComponent.existsUnique_componentRadius_eq_one_of_isDrawnRows` — the powered radius of a
  cyclic component on `[0, 1]`, at drawn rows.

## Modeling decisions

* **Pricing coordinates.** Nothing here forms or edits a law. The rows `Q` are a hypothesis — a
  strictly positive probability law, subcritical where the strict statements need it, which is what
  the priced rows are — and every object is a function of them; a power `Q(p|R)^β` is a
  number the transfer matrix sums, never a new row.
* **The component is the strongly connected component of the dependency graph**,
  `Condensation.component`, and
  "cyclic" is membership of `Condensation.cycComponents`. The radius is the
  `Matrix.componentRadius`,
  the real spectral radius of the zero-padded principal block. The two Perron facts read here
  (in-component row sums at least one force radius at least one; raising one entry strictly raises
  the radius) are another module's lemmas
  (`PoweredComponent.one_le_componentRadius_of_one_le_rowSum`,
  `PoweredComponent.componentRadius_lt_of_lt_entry`, of `ComponentSystems`).
* **Nondegeneracy comes from subcriticality, not from productivity.** The one fact that keeps the
  radius strictly decreasing is that a cyclic component cannot consist of rules with a single
  production: such a component has in-component row sums at least one at order one, and a
  subcritical mean matrix has every component radius below one.
* **The root is defined by choice** on the set of orders in `[0, 1]` where the radius is one; the
  two statements that name it show the set is a singleton, so the choice is the root itself.

## Scope

The block's radius as a function of the order, on one cyclic component, at a strictly positive
probability law whose mean matrix is subcritical. Nothing here relates that radius to a derivation
sum, a pressure, a growth rate or a counting function; nothing is proved about acyclic components
beyond what the block calculus already gives, and nothing is said about the radius of the
whole reach.

## Tags

powered transfer matrix, spectral radius, cyclic component, Perron vector, order axis
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

namespace PoweredComponent

open Condensation Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The powered transfer matrix as a mean matrix -/

/-! ### A cyclic component is a component of the powered transfer matrix -/

/-- **A cyclic component is a component of the powered transfer matrix**: its rules reach each
other, and nothing outside it is mutually reachable with it. Here `Q` is strictly positive. -/
theorem isClass_poweredMatrix {Q : G.ProdFun} (hQpos : G.IsPositiveLaw Q) (β : ℝ) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) :
    Matrix.IsClass (G.poweredMatrix Q β) (C : Set V) := by
  obtain ⟨R, hRac, hRC⟩ := (Condensation.mem_cycComponents G C).1 hC
  have hnn : ∀ (T : V) (p : G.Production T), 0 ≤ Q T p ^ β := fun T p =>
    Real.rpow_nonneg (hQpos T p).le β
  refine ⟨nonempty_of_mem_cycComponents hC, fun i hi j hj => ?_, fun v hto hfrom => ?_⟩
  · obtain ⟨k, hk, hkp⟩ := PathClassPressure.exists_pow_pos_of_reach hQpos β
      (reach_of_mem_cycComponents hC hi hj)
    exact ⟨k, Nat.pos_of_ne_zero hk, hkp⟩
  · obtain ⟨c, hc, hvc⟩ := hto
    obtain ⟨d, hd, hdv⟩ := hfrom
    rw [← hRC] at hc hd ⊢
    exact Condensation.mem_component_of_reach_of_reach G hd hc
      (Condensation.reach_of_reaches_meanMatrix G hnn hdv)
      (Condensation.reach_of_reaches_meanMatrix G hnn hvc)

/-! ### The Perron pair of the block on a cyclic component -/

/-! ### The two Perron bounds on a component -/

/-! ### Stays of a cyclic component -/

/-- **At order zero the in-component row sums of a cyclic component are at least one.** -/
theorem one_le_rowSum_poweredMatrix_zero (Q : G.ProdFun) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {i : V} (hi : i ∈ C) :
    1 ≤ ∑ j ∈ C, G.poweredMatrix Q 0 i j := by
  obtain ⟨p, j, hj, hmult⟩ := exists_stay_of_mem_cycComponents hC hi
  have hnn : ∀ k ∈ C, 0 ≤ G.poweredMatrix Q 0 i k := fun k _ => by
    rw [poweredMatrix_zero_apply]
    exact Finset.sum_nonneg fun q _ => Nat.cast_nonneg _
  refine le_trans ?_ (Finset.single_le_sum hnn hj)
  rw [poweredMatrix_zero_apply]
  refine le_trans ?_ (Finset.single_le_sum (f := fun q : G.Production i => (G.mult i q j : ℝ))
    (fun q _ => Nat.cast_nonneg _) (Finset.mem_univ p))
  exact_mod_cast Nat.one_le_iff_ne_zero.2 hmult

/-- **At order zero the radius of the block on a cyclic component is at least one.** Here `Q` is
strictly positive. -/
theorem one_le_componentRadius_zero {Q : G.ProdFun} (hQpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) : 1 ≤ componentRadius (G.poweredMatrix Q 0) C := by
  refine one_le_componentRadius_of_one_le_rowSum ?_ (isClass_poweredMatrix hQpos 0 hC)
    fun i hi => one_le_rowSum_poweredMatrix_zero Q hC hi
  intro i j
  rw [poweredMatrix_zero_apply]
  exact Finset.sum_nonneg fun q _ => Nat.cast_nonneg _

/-- **At order one the radius of the block on any component is below one**, at a proper, subcritical
law. -/
theorem componentRadius_one_lt_one {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (C : Finset V) : componentRadius (G.poweredMatrix Q 1) C < 1 := by
  rw [G.poweredMatrix_one Q]
  exact componentRadius_lt_one_of_spectralRadius_lt_one (G.meanMatrix_nonneg hQp.1) hsub C

/-! ### A cyclic component is not a deterministic cycle -/

/-- **Some rule of a cyclic component keeps a production inside the component with probability
strictly below one.** Otherwise every rule of the component would carry all its mass on a production
that stays, the in-component row sums of the mean matrix would be at least one, and the component
would not be subcritical. Here `Q` is proper, strictly positive and subcritical. -/
theorem exists_stay_lt_one {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G) :
    ∃ i ∈ C, ∃ (p : G.Production i) (j : V), j ∈ C ∧ G.mult i p j ≠ 0 ∧ Q i p < 1 := by
  by_contra hcon
  push Not at hcon
  have hrow : ∀ i ∈ C, 1 ≤ ∑ j ∈ C, G.meanMatrix Q i j := by
    intro i hi
    obtain ⟨p, j, hj, hmult⟩ := exists_stay_of_mem_cycComponents hC hi
    have hQ1 : Q i p = 1 := le_antisymm (apply_le_one hQp p) (hcon i hi p j hj hmult)
    have hnn : ∀ k ∈ C, 0 ≤ G.meanMatrix Q i k := fun k _ =>
      G.meanMatrix_nonneg hQp.1 i k
    refine le_trans ?_ (Finset.single_le_sum hnn hj)
    rw [Skeleton.meanMatrix_apply]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun q : G.Production i => Q i q * (G.mult i q j : ℝ))
      (fun q _ => mul_nonneg (hQp.1 i q) (Nat.cast_nonneg _)) (Finset.mem_univ p))
    rw [hQ1, one_mul]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hmult
  have hone : (1 : ℝ) ≤ componentRadius (G.meanMatrix Q) C := by
    have hcl : Matrix.IsClass (G.meanMatrix Q) (C : Set V) := by
      have h := isClass_poweredMatrix hQpos 1 hC
      rwa [G.poweredMatrix_one Q] at h
    exact one_le_componentRadius_of_one_le_rowSum (G.meanMatrix_nonneg hQp.1) hcl hrow
  exact absurd hone (not_le.2
    (componentRadius_lt_one_of_spectralRadius_lt_one (G.meanMatrix_nonneg hQp.1) hsub C))

/-! ### The radius along the order axis -/

/-- **Raising the order lowers the radius of the block on a component.** Here `Q` is proper and
strictly positive, and the component `C` is cyclic. -/
theorem componentRadius_antitone {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G) :
    Antitone fun β : ℝ => componentRadius (G.poweredMatrix Q β) C := by
  obtain ⟨c₀, hc₀⟩ := nonempty_of_mem_cycComponents hC
  have : Nonempty V := ⟨c₀⟩
  intro β₁ β₂ h
  exact componentRadius_le_of_entrywise_le
    (SingleReferenceStrata.poweredMatrix_nonneg (fun R p => (hQpos R p).le) β₂)
    (fun i j => poweredMatrix_le_of_le hQp hQpos h i j) C

/-- **Raising the order strictly lowers the radius of the block on a cyclic component**: some rule
of the component keeps a production inside it with probability strictly below one, and that entry of
the block strictly falls. Here `Q` is proper, strictly positive and subcritical. -/
theorem componentRadius_strictAnti {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) :
    StrictAnti fun β : ℝ => componentRadius (G.poweredMatrix Q β) C := by
  obtain ⟨i₀, hi₀, p, j₀, hj₀, hmult, hlt1⟩ := exists_stay_lt_one hQp hQpos hsub hC
  intro β₁ β₂ h
  refine componentRadius_lt_of_lt_entry
    (SingleReferenceStrata.poweredMatrix_nonneg (fun R q => (hQpos R q).le) β₂)
    (SingleReferenceStrata.poweredMatrix_nonneg (fun R q => (hQpos R q).le) β₁)
    (isClass_poweredMatrix hQpos β₂ hC) (isClass_poweredMatrix hQpos β₁ hC)
    (fun i j => poweredMatrix_le_of_le hQp hQpos h.le i j) hi₀ hj₀ ?_
  simp only [poweredMatrix_apply]
  refine Finset.sum_lt_sum (fun q _ => mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge (hQpos i₀ q) (apply_le_one hQp q) h.le)
    (Nat.cast_nonneg _)) ⟨p, Finset.mem_univ p, ?_⟩
  refine mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_gt (hQpos i₀ p) hlt1 h) ?_
  exact_mod_cast Nat.pos_of_ne_zero hmult

/-- **The radius of the block moves continuously with the order.** Here `Q` is strictly positive. -/
theorem continuous_componentRadius [Nonempty V] {Q : G.ProdFun} (hQpos : G.IsPositiveLaw Q)
    (C : Finset V) : Continuous fun β : ℝ => componentRadius (G.poweredMatrix Q β) C :=
  (Matrix.continuous_toReal_spectralRadius_real.comp
    (continuous_blockOn C)).comp (continuous_poweredMatrix hQpos)

/-! ### The order at which the radius is one -/

/-- **The order at which the radius of the block on a component is one**: the least order in `[0,
1]` where the block's radius is one (junk `0` where there is none). -/
noncomputable def componentOrder (G : Skeleton V) (Q : G.ProdFun) (C : Finset V) : ℝ :=
  sInf {β : ℝ | β ∈ Set.Icc (0 : ℝ) 1 ∧ componentRadius (G.poweredMatrix Q β) C = 1}

/-- **The radius of the block on a cyclic component is one at exactly one order of `[0, 1]`.** It is
continuous and strictly decreasing there, at least one at order zero and below one at order one.
Here `Q` is proper, strictly positive and subcritical. -/
theorem existsUnique_componentRadius_eq_one {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) :
    ∃! β : ℝ, β ∈ Set.Icc (0 : ℝ) 1 ∧ componentRadius (G.poweredMatrix Q β) C = 1 := by
  obtain ⟨c₀, hc₀⟩ := nonempty_of_mem_cycComponents hC
  have : Nonempty V := ⟨c₀⟩
  set f : ℝ → ℝ := fun β => componentRadius (G.poweredMatrix Q β) C with hf
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    (continuous_componentRadius hQpos C).continuousOn
  have hzero : 1 ≤ f 0 := one_le_componentRadius_zero hQpos hC
  have hone : f 1 < 1 := componentRadius_one_lt_one hQp hsub C
  obtain ⟨β, hβ, hfβ⟩ : ∃ β ∈ Set.Icc (0 : ℝ) 1, f β = 1 := by
    have hsub' : Set.Icc (f 1) (f 0) ⊆ f '' Set.Icc 0 1 :=
      intermediate_value_Icc' zero_le_one hcont
    obtain ⟨β, hβ, hfβ⟩ := hsub' ⟨hone.le, hzero⟩
    exact ⟨β, hβ, hfβ⟩
  refine ⟨β, ⟨hβ, hfβ⟩, fun γ hγ => ?_⟩
  exact (componentRadius_strictAnti hQp hQpos hsub hC).injective (hγ.2.trans hfβ.symm)

/-- **The root of the radius lies in `[0, 1]` and the radius there is one.** Here `Q` is proper,
strictly positive and subcritical, and the component `C` is cyclic. -/
theorem componentOrder_spec {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G) :
    componentOrder G Q C ∈ Set.Icc (0 : ℝ) 1 ∧
      componentRadius (G.poweredMatrix Q (componentOrder G Q C)) C = 1 := by
  obtain ⟨β, hβ, huniq⟩ := existsUnique_componentRadius_eq_one hQp hQpos hsub hC
  have hset : {γ : ℝ | γ ∈ Set.Icc (0 : ℝ) 1 ∧ componentRadius (G.poweredMatrix Q γ) C = 1}
      = {β} := Set.eq_singleton_iff_unique_mem.2 ⟨hβ, huniq⟩
  have : componentOrder G Q C = β := by rw [componentOrder, hset, csInf_singleton]
  rw [this]
  exact hβ

open Matrix (componentRadius) in
/-- At drawn rows the powered radius of a component is continuous in the order on `[0, 1]`. -/
theorem continuousOn_componentRadius_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) (C : Finset V) :
    ContinuousOn (fun β ↦ (G.poweredMatrix Q β).componentRadius C) (Set.Icc (0 : ℝ) (1 : ℝ)) :=
  haveI : Nonempty V := ⟨s⟩
  (continuous_componentRadius (Skeleton.isPositiveLaw_of_isDrawnRows hQ) C).continuousOn

open Matrix (componentRadius) in
/-- At drawn rows the powered radius of a cyclic component strictly decreases on `[0, 1]`. -/
theorem strictAntiOn_componentRadius_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) : StrictAntiOn (fun β
        ↦ (G.poweredMatrix
    Q β).componentRadius C) (Set.Icc (0 : ℝ) (1 : ℝ)) :=
  (componentRadius_strictAnti (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)
    hC).strictAntiOn _

open Matrix (componentRadius) in
/-- **At drawn rows the powered radius of a cyclic component at order zero is at least one.** -/
theorem one_le_componentRadius_zero_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) : (1 : ℝ) ≤ (G.poweredMatrix Q
    (0 : ℝ)).componentRadius C :=
  one_le_componentRadius_zero (Skeleton.isPositiveLaw_of_isDrawnRows hQ) hC

open Matrix (componentRadius) in
/-- At drawn rows the mean matrix has radius below one on every component. -/
theorem componentRadius_meanMatrix_lt_one_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (C : Finset V) : (G.meanMatrix
    Q).componentRadius C < (1 : ℝ) :=
  Matrix.componentRadius_lt_one_of_spectralRadius_lt_one
    (G.meanMatrix_nonneg (Skeleton.isProperLaw_of_isDrawnRows hQ).1)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) C

open Matrix (componentRadius) in
/-- At drawn rows a cyclic component has exactly one order in `[0, 1]` at which its powered radius
is one. -/
theorem existsUnique_componentRadius_eq_one_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) : ∃! βC, βC ∈ Set.Icc (0 : ℝ) (1
    : ℝ) ∧ (G.poweredMatrix Q βC).componentRadius C = (1 : ℝ) :=
  existsUnique_componentRadius_eq_one (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) hC

end PoweredComponent

end PricedGrammars
