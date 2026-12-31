/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Order.FixedPoints
public import PricedGrammars.Countable.Charge
import PricedGrammars.Classical.Order.FixedPointSemiconj

/-!
# The charged operator of a countable skeleton

At a charge `γ` and unnormalised shares `m`, a vector `x ∈ [0, ∞]^V` prices a production at
`γ_x(p) = γ(p) + Σ_S c_p(S)·x(S)` and a rule at the share-weighted harmonic mean
`Φ_m(x)(R) = (Σ_{p ∈ out(R)} m_p/γ_x(p))⁻¹`, with `1/∞ = 0` and `1/0 = ∞`. This module defines the
charged operator as a monotone map of the complete lattice `V → ℝ≥0∞`, its least fixed point, the
solved charges and solved pairs, the pricing output `P_x(p|R) = m_p·x(R)/γ_x(p)` (its charge per
node `d_x(R)` and mean matrix `M_x(R,S)` are `CountableSkeleton.chargePerNode` and
`CountableSkeleton.meanMatrix` read at the pricing output), the rule floor `Φ_m(0)`, and the
structural bound along the witness productions.

## Main definitions

* `CountableSkeleton.prodCharge` — `γ_x(p)`, the production charge.
* `CountableSkeleton.chargedPhiAtShares` — the charged operator `Φ_m`, an order homomorphism.
* `CountableSkeleton.chargedLfp` — `Γ̄_m`, the least fixed point of `Φ_m`.
* `CountableSkeleton.IsSolvedCharge`, `CountableSkeleton.IsSolvedPair` — a fixed point finite and
  positive at every rule; unnormalised shares with such a fixed point.
* `CountableSkeleton.pricingOutput` — `P_x(p|R)`, a row function; the charge per node is
  `chargePerNode γ (pricingOutput γ m x)` and the mean matrix `meanMatrix (pricingOutput γ m x)`.
* `CountableSkeleton.pricingOutputPMF` — the pricing output at a rule as a `PMF`, at a fixed point
  finite and positive there.
* `CountableSkeleton.structuralBound` — `bnd_m(R) = γ_{bnd}(p^wit_R)/m_{p^wit_R}` by recursion on
  productive depth.

## Main results

* `CountableSkeleton.chargedPhiAtShares_chargedLfp` — the least fixed point is a fixed
  point; no hypothesis.
* `CountableSkeleton.chargedPhiAtShares_zero_apply`, `CountableSkeleton.hasPositiveRuleFloor_iff` —
  `Φ_m(0)(R) = (Σ_p m_p/γ(p))⁻¹`, the rule floor, so (RF) is positivity of the rule floor at every
  rule; no hypothesis.
* `CountableSkeleton.tsum_pricingOutput` — at a rule where `x` is finite, positive and fixed by
  `Φ_m`, the pricing output sums to one over the row.
* `CountableSkeleton.IsSolvedCharge.tsum_toReal_pricingOutput` — at a solved charge the pricing
  output, read in the reals, sums to one over every row.
* `CountableSkeleton.pricingOutput_pos` — at positive shares, `x` positive at the rule and finite
  everywhere, every pricing output is positive.
* `CountableSkeleton.structuralBound_of_isProductive`,
  `CountableSkeleton.structuralBound_of_not_isProductive` — the recursion of the structural bound
  at a productive rule, and its value `⊤` elsewhere.
* `CountableSkeleton.prodCharge_precondition`, `CountableSkeleton.chargedPhiAtShares_precondition`,
  `CountableSkeleton.chargedLfp_precondition` — on the skeleton preconditioned at a start,
  at the charge and shares read on the kept rules (`fun R p => γ R.1 p`), the production
  charge, the charged operator and its least fixed point are those of the skeleton
  read on the kept rules; any charge, any shares.

## Modeling decisions

* **Values in `[0, ∞]`.** The charged operator acts on `V → ℝ≥0∞`, a complete lattice, so its least
  fixed point `OrderHom.lfp` exists with no hypothesis; the row series are `tsum`s in `ℝ≥0∞`, and
  `ENNReal`'s `0⁻¹ = ⊤`, `⊤⁻¹ = 0` and `0 · ⊤ = 0` are exactly the conventions of the charged
  operator (a reference to a rule priced at `⊤` makes the production's term vanish).
* **At unnormalised shares.** Every object is defined at unnormalised shares `m`; a share profile
  is the case of share scale one, read with no coercion.
* **Monotone with no hypothesis.** `Φ_m` is monotone on all of `V → ℝ≥0∞` at every charge and
  all shares, so it is an `OrderHom` outright.
* **Solved charges and pairs are predicates.** A solved charge at `m` is any fixed point finite
  and positive at every rule; the least fixed point is one where it is finite and positive, which
  is a theorem, not part of the definition.
* **The pricing output is total.** `P_x(p|R) = m_p·x(R)/γ_x(p)` is defined at every `x`; it is a
  probability row at a rule where `x` is finite, positive and fixed (`tsum_pricingOutput`), at any
  unnormalised shares, not only at a profile.
* **The charge per node and the mean matrix at a vector** are those of the row function
  `pricingOutput γ m x` (`PricedGrammars/Countable/Moments.lean`), the same definitions as for a
  law's rows; the mean matrix is a `NonnegKernel V`.
* **The profile normalisation.** At a positive charge and a finite skeleton's positive share vector
  `m`, the charged operator here read at `m / n_R` is the finite library's operator at `m` on every
  nonnegative real state (`Skeleton.chargedPhiAtShares_toCountableSkeleton`); the least fixed point
  is the order-theoretic least fixed point in `[0, ∞]^V`, not a real supremum of iterates.
* **Structural bound.** `structuralBound` recurses on productive depth along
  `CountableSkeleton.witnessProduction`, as the finite structural bound does; with the profile
  normalisation it divides by the witness production's share, not by `m_p/n_R`. JUNK VALUE: `⊤` at
  a rule that is not productive (the bound is read only at productive rules).

## Scope

Definitions with their unfolding equations and the immediate facts above only; on a
preconditioned skeleton nothing is said about the rules not reached from the start. Nothing here
proves that the least fixed point is finite, positive, unique, bounded by the structural bound or
reached by iteration, or that the structural bound is finite or a supersolution. The iterates
`Φ_m^[n] 0` and `Φ_m^[n] bnd` are written as iterates and not named; the rule truncation is not
defined. No law is read here (the law priced at a solved charge is in
`PricedGrammars/Countable/LawFamily.lean`).

## Tags

countable skeleton, charged operator, harmonic mean, least fixed point, solved charge, pricing
output, mean matrix, structural bound
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-! ### The production charge and the charged operator -/

/-- The **production charge** `γ_x(p) = γ(p) + Σ_S c_p(S)·x(S)` at a charge
`γ` and a vector `x ∈ [0, ∞]^V` (a finite sum over the references). -/
def prodCharge (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞) {R : V} (p : G.Production R) :
    ℝ≥0∞ :=
  γ R p + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * x S

variable {G}

/-- The production charge as a series over all rules. -/
theorem prodCharge_eq_tsum (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞) {R : V}
    (p : G.Production R) :
    G.prodCharge γ x p = γ R p + ∑' S, (G.mult R p S : ℝ≥0∞) * x S := by
  rw [prodCharge, tsum_eq_sum]
  intro S hS
  rw [Finsupp.notMem_support_iff.mp hS, Nat.cast_zero, zero_mul]

/-- The production charge at the zero vector is its charge. -/
@[simp]
theorem prodCharge_zero (γ : ∀ R, G.Production R → ℝ≥0) {R : V} (p : G.Production R) :
    G.prodCharge γ 0 p = γ R p := by
  simp [prodCharge]

/-- The production charge is at least its charge. -/
theorem le_prodCharge (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞) {R : V}
    (p : G.Production R) : (γ R p : ℝ≥0∞) ≤ G.prodCharge γ x p :=
  le_self_add

/-- The production charge is monotone in the vector. -/
theorem prodCharge_mono (γ : ∀ R, G.Production R → ℝ≥0) {x y : V → ℝ≥0∞} (hxy : x ≤ y) {R : V}
    (p : G.Production R) : G.prodCharge γ x p ≤ G.prodCharge γ y p := by
  unfold prodCharge
  gcongr with S
  exact hxy S

/-- At a positive charge the production charge is positive. -/
theorem prodCharge_pos {γ : ∀ R, G.Production R → ℝ≥0} (x : V → ℝ≥0∞) {R : V}
    {p : G.Production R} (hγ : 0 < γ R p) : 0 < G.prodCharge γ x p :=
  (ENNReal.coe_pos.mpr hγ).trans_le (le_prodCharge γ x p)

/-- At a finite vector the production charge is finite. -/
theorem prodCharge_ne_top (γ : ∀ R, G.Production R → ℝ≥0) {x : V → ℝ≥0∞} (hx : ∀ S, x S ≠ ⊤)
    {R : V} (p : G.Production R) : G.prodCharge γ x p ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.sum_ne_top.mpr fun S _ =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx S)⟩

variable (G)

/-- **The charged operator** `Φ_m(x)(R) = (Σ_{p ∈ out(R)} m_p/γ_x(p))⁻¹` on `[0, ∞]^V`, at a charge
`γ` and shares `m` measured against one: the share-weighted harmonic mean of the production charges
of the productions of `R`, with `1/∞ = 0` and `1/0 = ∞`. It is monotone. On a finite skeleton, at a
positive charge and positive shares `m`, it is the finite library's operator read at `m / n_R` (the
profile normalisation) at every nonnegative real state
(`Skeleton.chargedPhiAtShares_toCountableSkeleton`). Where a production charge vanishes the two read
the zero denominator differently: here `m_p / 0 = ∞` for `m_p > 0`, while the finite operator reads
`0⁻¹ = 0` and drops the term. -/
def chargedPhiAtShares (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) :
    (V → ℝ≥0∞) →o (V → ℝ≥0∞) where
  toFun x R := (∑' p, m R p / G.prodCharge γ x p)⁻¹
  monotone' := fun _ _ hxy _ =>
    ENNReal.inv_le_inv.mpr (ENNReal.tsum_le_tsum fun p =>
      ENNReal.div_le_div_left (prodCharge_mono γ hxy p) _)

/-- **The least fixed point** `Γ̄_m` of the charged operator: the order-theoretic least fixed point
in the complete lattice `[0, ∞]^V`. Where it is finite and positive at every rule it is the solved
charge of the shares. -/
def chargedLfp (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) :
    V → ℝ≥0∞ :=
  OrderHom.lfp (G.chargedPhiAtShares γ m)

/-- A **solved charge** at shares `m`: ANY fixed point of the charged operator finite and positive
at every rule (there may be none, one or many); the solved charge of a profile in the singular means
its least fixed point where that is finite and positive. -/
structure IsSolvedCharge (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (y : V → ℝ≥0∞) : Prop where
  /-- Positive at every rule. -/
  pos : ∀ R, 0 < y R
  /-- Finite at every rule. -/
  ne_top : ∀ R, y R ≠ ⊤
  /-- A fixed point of the charged operator. -/
  fixed : G.chargedPhiAtShares γ m y = y

/-- A **solved pair** `(m, y)`: unnormalised shares `m` with a vector `y ∈ (0, ∞)^V` that the
charged operator at `m` fixes. -/
structure IsSolvedPair (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (y : V → ℝ≥0∞) : Prop where
  /-- The shares are unnormalised shares. -/
  shares : G.IsUnnormalizedShares m
  /-- The vector is a solved charge at the shares. -/
  solved : G.IsSolvedCharge γ m y

/-! ### The pricing output, the charge per node and the mean matrix -/

/-- **The pricing output** `P_x(p|R) = m_p·x(R)/γ_x(p)` at a charge `γ`, shares `m` and a vector
`x`; a probability row at a rule where `x` is finite, positive and fixed by the charged operator
(`tsum_pricingOutput`). The quotient is in `[0, ∞]`: `0/0` and `a/∞` read `0`, and `a/0 = ∞` for
`a > 0`. -/
def pricingOutput (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (R : V) (p : G.Production R) : ℝ≥0∞ :=
  m R p * x R / G.prodCharge γ x p

/-! ### The structural bound -/

open Classical in
/-- **The structural bound** `bnd_m(R) = (γ(p^wit_R) + Σ_S c_{p^wit_R}(S)·bnd_m(S))/m_{p^wit_R}`,
by recursion on productive depth along the witness production `p^wit_R` of a productive rule
(whose references have smaller productive depth). JUNK VALUE: `⊤` at a rule that is not
productive. The value depends on which witness production is chosen
(`CountableSkeleton.witnessProduction`, a choice); another choice may give another bound. -/
def structuralBound (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    ℝ≥0∞ :=
  if h : G.IsProductive R then
    (γ R (G.witnessProduction h) + ∑ S ∈ (G.mult R (G.witnessProduction h)).support.attach,
      (G.mult R (G.witnessProduction h) S.1 : ℝ≥0∞) * structuralBound γ m S.1) /
      m R (G.witnessProduction h)
  else ⊤
termination_by G.depth R
decreasing_by
  exact (G.witnessProduction_spec h (Finsupp.mem_support_iff.mp S.2)).2

variable {G}

/-! ### Unfolding and immediate facts -/

/-- Unfolding the charged operator. -/
theorem chargedPhiAtShares_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) (R : V) :
    G.chargedPhiAtShares γ m x R = (∑' p, m R p / G.prodCharge γ x p)⁻¹ := rfl

/-- **The rule floor**: the charged operator at the zero vector is
`Φ_m(0)(R) = (Σ_{p ∈ out(R)} m_p/γ(p))⁻¹`. -/
theorem chargedPhiAtShares_zero_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.chargedPhiAtShares γ m 0 R = (∑' p, m R p / (γ R p : ℝ≥0∞))⁻¹ := by
  simp only [chargedPhiAtShares_apply, prodCharge_zero]

/-- **(RF) is positivity of the rule floor** `Φ_m(0)` at every rule. -/
theorem hasPositiveRuleFloor_iff (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) :
    G.HasPositiveRuleFloor γ m ↔ ∀ R, 0 < G.chargedPhiAtShares γ m 0 R := by
  simp only [chargedPhiAtShares_zero_apply, ENNReal.inv_pos, HasPositiveRuleFloor]

/-- The least fixed point is a fixed point of the charged operator. -/
theorem chargedPhiAtShares_chargedLfp (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) :
    G.chargedPhiAtShares γ m (G.chargedLfp γ m) = G.chargedLfp γ m :=
  OrderHom.map_lfp _

/-- Unfolding the pricing output. -/
theorem pricingOutput_apply (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (R : V) (p : G.Production R) :
    G.pricingOutput γ m x R p = m R p * x R / G.prodCharge γ x p := rfl

/-- **The pricing output is a probability row** at a rule where `x` is finite, positive and fixed
by the charged operator. -/
theorem tsum_pricingOutput {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    {x : V → ℝ≥0∞} {R : V} (hpos : 0 < x R) (hfin : x R ≠ ⊤)
    (hfix : G.chargedPhiAtShares γ m x R = x R) : ∑' p, G.pricingOutput γ m x R p = 1 := by
  have hsum : ∑' p, m R p / G.prodCharge γ x p = (x R)⁻¹ := by
    rw [← hfix, chargedPhiAtShares_apply, inv_inv]
  calc ∑' p, G.pricingOutput γ m x R p = ∑' p, x R * (m R p / G.prodCharge γ x p) := by
        refine tsum_congr fun p => ?_
        rw [pricingOutput_apply, mul_comm (m R p), mul_div_assoc]
    _ = x R * (x R)⁻¹ := by rw [ENNReal.tsum_mul_left, hsum]
    _ = 1 := ENNReal.mul_inv_cancel hpos.ne' hfin

/-- **The pricing output at a rule as a probability mass function**, at a vector finite, positive
and fixed by the charged operator at that rule. -/
def pricingOutputPMF (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (R : V) (hpos : 0 < x R) (hfin : x R ≠ ⊤)
    (hfix : G.chargedPhiAtShares γ m x R = x R) : PMF (G.Production R) :=
  ⟨G.pricingOutput γ m x R, ENNReal.summable.hasSum_iff.mpr (tsum_pricingOutput hpos hfin hfix)⟩

/-- The pricing output as a probability mass function reads the pricing output. -/
@[simp]
theorem pricingOutputPMF_apply (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (R : V) (hpos : 0 < x R) (hfin : x R ≠ ⊤)
    (hfix : G.chargedPhiAtShares γ m x R = x R) (p : G.Production R) :
    G.pricingOutputPMF γ m x R hpos hfin hfix p = G.pricingOutput γ m x R p := rfl

/-- The real row of the priced law at a solved charge sums to one. -/
theorem IsSolvedCharge.tsum_toReal_pricingOutput {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (R : V) :
    ∑' p, (G.pricingOutput γ m x R p).toReal = 1 := by
  have h := tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)
  have hne : ∀ p, G.pricingOutput γ m x R p ≠ ⊤ := fun p =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ ENNReal.le_tsum p)
  rw [← ENNReal.tsum_toReal_eq hne, h, ENNReal.toReal_one]

/-- **The pricing output is positive** at a positive share, at `x` positive at the rule and finite
at every rule. -/
theorem pricingOutput_pos {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    {x : V → ℝ≥0∞} {R : V} {p : G.Production R} (hm : 0 < m R p) (hpos : 0 < x R)
    (hfin : ∀ S, x S ≠ ⊤) : 0 < G.pricingOutput γ m x R p :=
  ENNReal.div_pos_iff.mpr ⟨mul_ne_zero hm.ne' hpos.ne', prodCharge_ne_top γ hfin p⟩

/-- **The structural bound at a productive rule**:
`bnd_m(R) = γ_{bnd_m}(p^wit_R)/m_{p^wit_R}`. -/
theorem structuralBound_of_isProductive (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {R : V} (h : G.IsProductive R) :
    G.structuralBound γ m R =
      G.prodCharge γ (G.structuralBound γ m) (G.witnessProduction h) /
        m R (G.witnessProduction h) := by
  classical
  rw [structuralBound, dif_pos h, prodCharge,
    Finset.sum_attach (G.mult R (G.witnessProduction h)).support
      (fun S => (G.mult R (G.witnessProduction h) S : ℝ≥0∞) * G.structuralBound γ m S)]

/-- The structural bound is `⊤` at a rule that is not productive. -/
theorem structuralBound_of_not_isProductive (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {R : V} (h : ¬ G.IsProductive R) :
    G.structuralBound γ m R = ⊤ := by
  classical
  rw [structuralBound, dif_neg h]

end CountableSkeleton

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V) (s : V)

/-- **The production charge of a production of a kept rule** of the preconditioned skeleton, at the
charge and a vector read on the kept rules, is that of the skeleton. -/
theorem prodCharge_precondition (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞)
    {R : {R : V // G.Reach s R}} (p : (G.precondition s).Production R) :
    (G.precondition s).prodCharge (fun R p => γ R.1 p) (x ∘ Subtype.val) p =
      G.prodCharge γ x (R := R.1) p := by
  refine (prodCharge_eq_tsum (G := G.precondition s) _ _ p).trans (Eq.trans ?_
    (prodCharge_eq_tsum (G := G) γ x (R := R.1) p).symm)
  congr 1
  refine tsum_subtype_eq_of_support_subset (s := {S | G.Reach s S})
    (f := fun S => (G.mult R.1 p S : ℝ≥0∞) * x S) fun S hS => ?_
  have hb : G.mult R.1 p S ≠ 0 := fun h => hS (by simp [h])
  exact Relation.ReflTransGen.tail R.2 ⟨p, hb⟩

/-- **The charged operator of the preconditioned skeleton** at the charge, shares and vector read on
the kept rules is the charged operator of the skeleton read on the kept rules. -/
theorem chargedPhiAtShares_precondition (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) :
    (G.precondition s).chargedPhiAtShares (fun R p => γ R.1 p) (fun R p => m R.1 p)
        (x ∘ Subtype.val) =
      G.chargedPhiAtShares γ m x ∘ Subtype.val := by
  funext R
  rw [chargedPhiAtShares_apply (G := G.precondition s), Function.comp_apply,
    chargedPhiAtShares_apply (G := G)]
  simp_rw [prodCharge_precondition]
  rfl

/-- **The least fixed point of a preconditioned skeleton** is the least fixed point of the skeleton
at the kept rules, at the charge and shares read on the kept rules; any charge, any shares. -/
theorem chargedLfp_precondition (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) :
    (G.precondition s).chargedLfp (fun R p => γ R.1 p) (fun R p => m R.1 p) =
      G.chargedLfp γ m ∘ Subtype.val :=
  OrderHom.lfp_eq_comp_of_semiconj Subtype.val (chargedPhiAtShares_precondition G s γ m)


end CountableSkeleton

end PricedGrammars

end
