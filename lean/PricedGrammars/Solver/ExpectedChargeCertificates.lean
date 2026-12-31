/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.RealTransfer
public import PricedGrammars.Estimation.CornerTransfer
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius
import PricedGrammars.DerivationLaw.BranchingProcess.SurvivalCertificate
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# Certificates for a law's expected charge: corners, operator, extinction dual

An external law `Q` is read by the chart as data: its rows are read, never edited. This file
names the pricing-coordinate objects the certificates of the law's expected charge
`Γ̄^γ_Q` are phrased through, and proves the first comparison lemmas on them.

* The **law's operator** `Φ_Q(x)(R) = Σ_p Q(p|R)·γ_x(p)`, with `γ_x(p) = γ(p) + Σ_S c_p(S)·x(S)` the
  production charges at a charge `γ` and a trial state `x`: the affine map `x ↦ d^γ_Q + M_Q·x` of
  the law's charge vector and mean matrix. Its least nonnegative fixed point, when finite, is the
  expected charge `Γ̄^γ_Q` of `Q`.
* The **corner operators** `Φ^up(x)(R) = max_{q ∈ 𝔹_R} Σ_p q_p·γ_x(p)` and `Φ^dn` with `min`,
  over the confidence box `𝔹_R` around an empirical row. They are the pricing-coordinate
  companions of the corner matrices `CornerTransfer.cornerUp` and `CornerTransfer.cornerDn`.
* The **box event** (every row of `Q` lies in its box), a
  **margin** (a positive `u` with `Φ^up(u) ≤ u`), and the **share enclosure**: the
  extreme shares `n_R·q_p·γ_x(p) / Σ_{p'} q_{p'}·γ_x(p')` over rows `q` in the box and states
  `x` in a bracket.
* The **generating map** `f_Q(s)(R) = Σ_p Q(p|R)·Π_S s_S^{c_p(S)}` of a law, its **extinction
  vector** (the Kleene supremum of `f_Q^k(0)`), and the **extinction-dual rows**
  `Q̃(p|R) = Q(p|R)·Π_S q_S^{c_p(S)} / q_R`.

## Main definitions

* `Skeleton.expectedChargeOp` — the law's operator `Φ_Q` at a charge `γ`.
* `Skeleton.expectedChargeCornerUp`, `Skeleton.expectedChargeCornerDn` — the
  corner operators.
* `Skeleton.RowsInBox` — the box event for a law.
* `Skeleton.IsExpectedChargeMargin` — a positive supersolution of the upper corner
  operator.
* `Skeleton.rowShareAt` — the share row a row `q` reads at a state `x`.
* `Skeleton.shareEnclosureUp`, `Skeleton.shareEnclosureDn` — the extreme shares over
  the box and a state bracket.
* `Skeleton.generatingMap`, `Skeleton.extinctionVector`,
  `Skeleton.extinctionDualRows` — the generating map, the extinction vector and the
  extinction-dual rows of a law.

## Main results

* `CertifiedDecisions.sum_mul_prodChargeFun_le_of_isExpectedChargeMargin` — on a skeleton and on the
  box event, a margin `u` is a supersolution of the law's operator, `Σ_p Q(p|R)·γ_u(p) ≤ u(R)`.
* `CertifiedDecisions.expectedChargeCornerDn_iterate_nonneg` — at a nonnegative
  function in place of the charge, with the empirical rows probability rows
  (`ProbabilityTheory.ConfidenceBox.IsRow`) and nonnegative radii, the iterates of the lower
  corner operator from `0` are nonnegative.
* `CertifiedDecisions.expectedChargeCornerDn_iterate_le_expectedCharge` — on the box event of a
  nonnegative subcritical law at a positive charge, those iterates stay at or below the expected
  charge of the law (`Skeleton.expectedCharge`).
* `CertifiedDecisions.rowShareAt_nonneg_le` — the share row read from a nonnegative row at
  a nonnegative state and a nonnegative function in place of the charge lies in
  `[0, n_R]`.
* `CertifiedDecisions.spectralRadius_meanMatrix_le_of_sum_mul_prodChargeFun_le` — for
  a proper law: a positive `u ≤ umax` with `Σ_p Q(p|R)·γ_u(p) ≤ u(R)` at a nonnegative function in
  place of the charge bounded below by `γ_min ≥ 0` gives `ρ(M_Q) ≤ 1 − γ_min/umax`.
* `CertifiedDecisions.generatingMap_iterate_le_mass` — for a proper law the iterates
  `f_Q^[k](0)` lie between `0` and the extinction mass of the law's offspring law;
  `Skeleton.generatingMap_iterate_zero_le_one` — so they stay at most one.
* `CertifiedDecisions.extinctionVector_lt_one_of_flag` — for a proper law on the box event, a flag
  `M_dn·u ≥ g·u` with `u ≥ 0` and `g > 1` places the extinction vector below one at every rule
  where `u` is positive.
* `Skeleton.generatingMap_mono`, `Skeleton.generatingMap_nonneg` — for nonnegative
  rows the generating map is monotone on nonnegative vectors and keeps them nonnegative.
* `Skeleton.extinctionVector_le_of_generatingMap_le` — for nonnegative rows, `q` lies below
  every nonnegative `x` with `f_Q(x) ≤ x` (no properness needed).
* Definitional lemmas: unfolding equations for every object, the value of the generating map, the
  zeroth Kleene iterate, and `Skeleton.expectedChargeOp_eq_affineOp`, the identity of the law's
  operator with the affine operator `CornerTransfer.affineOp` at the law's mean matrix `M_Q` and
  charge vector `d^γ_Q`.

## Modeling decisions

* **Rows are data.** Every object takes a law `Q`, or an empirical row `P̂` with radii `h`, as an
  argument and returns expected charges, operator values, shares or rows read off them. No object
  here edits, mixes, floors or tilts a probability row, and none is applied to a pricing output.
* **The charge is a separate argument.** Production charges are the
  `prodChargeFun γ x`, at a general charge `γ : G.ProdFun`; the skeleton's `cost` field is
  never read.
* **The box is the one.** `ConfidenceBox.box P̂ h` is the set of probability rows within
  `h` of `P̂` coordinatewise; the corner values are the `Dinkelbach.boxSup` and
  `Dinkelbach.boxInf`. JUNK VALUE: a rule whose box is empty
  (a negative radius; an empirical row far from every probability row) gets corner value `0`
  (Lean's `sSup ∅ = sInf ∅ = 0`).
* **The box event** is required at every rule, as in the certified-decision theorems
  (`CertifiedFlag`).
* **The share enclosure** is `sSup`/`sInf` of the image of the box times the bracket
  `Set.Icc lo hi` under `(q, x) ↦ rowShareAt γ x R q p`. JUNK VALUES: `rowShareAt` is `0` where
  its denominator vanishes (Lean's `a / 0 = 0`); the enclosure is `0` where the image is empty or
  not bounded on the relevant side (Lean's conditionally complete `sSup`/`sInf` on `ℝ`).
* **The extinction vector is a Kleene supremum**, `⨆ k, f_Q^[k] 0`, over the reals. It needs no
  fixed-point theorem to be defined. JUNK VALUE: `0` at a coordinate where the iterates are not
  bounded above (Mathlib's `iSup` over `ℝ` of an unbounded family); for nonnegative rows summing
  to at most one the iterates stay in `[0, 1]`, and that it is then the least fixed point is a
  theorem, not part of the object.
* **Extinction-dual rows** divide by the extinction vector at the rule. JUNK VALUE: `0` where
  `q_R = 0`. The rows describe the law of a derivation of `Q` conditioned on finishing, i.e. the law
  of complete-parse data of `Q` (for a proper law, `Skeleton.prob_extinctionDualRows`); they are
  read by the chart as the identity of what such data measure, never installed as the rows.

## Scope

Nothing here proves that the corner operators bracket the law's operator on the box event (only the
two one-sided comparisons above), that they are monotone, or that a margin bounds the expected
charge of the law. The radius bound is stated for a supersolution of the law's operator; that a
margin is one on the box event is the separate lemma above, and the two are not combined into one
statement here. Nothing here proves that the share enclosure contains the shares the chart reads off
the law, that the extinction vector is a fixed point of the generating map (only that it lies below
every nonnegative supersolution), or that the extinction-dual rows are proper or subcritical.

## Tags

external law, confidence box, corner operator, share enclosure, extinction, dual law
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

open ProbabilityTheory.ConfidenceBox CornerTransfer Dinkelbach

/-! ### The accumulated-charge operator -/

/-- **The law's operator** `Φ_Q(x)(R) := Σ_p Q(p|R)·γ_x(p)` for a law `Q` at a charge `γ`, with
`γ_x(p) = γ(p) + Σ_S c_p(S)·x(S)` the production charges at `x`. -/
noncomputable def expectedChargeOp (γ Q : G.ProdFun) (x : V → ℝ) : V → ℝ :=
  fun R => ∑ p : G.Production R, Q R p * G.prodChargeFun γ x R p

/-- Unfolding the law's operator. -/
@[simp]
lemma expectedChargeOp_apply (γ Q : G.ProdFun) (x : V → ℝ) (R : V) :
    G.expectedChargeOp γ Q x R = ∑ p : G.Production R, Q R p * G.prodChargeFun γ x R p := rfl

/-- The law's operator is the affine operator `x ↦ d^γ_Q + M_Q·x` at the mean matrix `M_Q` and the
charge vector `d^γ_Q` of the law `Q`. -/
lemma expectedChargeOp_eq_affineOp (γ Q : G.ProdFun) (x : V → ℝ) :
    G.expectedChargeOp γ Q x = affineOp (G.meanMatrix Q) (G.chargePerNode γ Q) x := by
  funext R
  simp only [expectedChargeOp_apply, prodChargeFun_apply, affineOp_apply,
      meanMatrix_apply, chargePerNode_apply,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ### Corner operators on the confidence box -/

/-- **The upper corner operator** `Φ^up(x)(R) := max_{q ∈ 𝔹_R} Σ_p q_p·γ_x(p)`, over the
confidence box `𝔹_R = box (P̂ R) (h R)` around the empirical row `P̂ R` at radius `h R`,
with `γ_x` the production charges at the charge `γ`. JUNK VALUE: `0` at a rule whose box is
empty. -/
noncomputable def expectedChargeCornerUp (γ Phat : G.ProdFun) (h x : V → ℝ) : V → ℝ :=
  fun R => boxSup (Phat R) (h R) (fun p => G.prodChargeFun γ x R p)

/-- **The lower corner operator** `Φ^dn(x)(R) := min_{q ∈ 𝔹_R} Σ_p q_p·γ_x(p)`, over the confidence
box `𝔹_R = box (P̂ R) (h R)` around the empirical row `P̂ R` at radius `h R`, with `γ_x` the
production charges at the charge `γ`. JUNK VALUE: `0` at a rule whose box is empty. -/
noncomputable def expectedChargeCornerDn (γ Phat : G.ProdFun) (h x : V → ℝ) : V → ℝ :=
  fun R => boxInf (Phat R) (h R) (fun p => G.prodChargeFun γ x R p)

/-- **The box event** for a law `Q`: at every rule, the row `Q R` lies in the confidence box
`box (P̂ R) (h R)` around the empirical row `P̂ R` at radius `h R`. -/
def RowsInBox (Phat : G.ProdFun) (h : V → ℝ) (Q : G.ProdFun) : Prop :=
  ∀ R, Q R ∈ box (Phat R) (h R)

/-- A **margin** at a charge `γ` on the box `(P̂, h)`: a strictly positive vector `u` with
`Φ^up(u) ≤ u` at every rule, `Φ^up` the upper corner operator of the empirical rows `P̂` and radii
`h`. -/
def IsExpectedChargeMargin (γ Phat : G.ProdFun) (h u : V → ℝ) : Prop :=
  (∀ R, 0 < u R) ∧ ∀ R, G.expectedChargeCornerUp γ Phat h u R ≤ u R

/-! ### The share enclosure -/

/-- **The share row read from a row `q` at a state `x`**, at a rule `R` and a charge `γ`:
`n_R·q_p·γ_x(p) / Σ_{p'} q_{p'}·γ_x(p')`. At the expected charge of a subcritical law, and at the
law's own row, this is the share row the chart reads off the law
(`Skeleton.rowShareAt_expectedCharge`). JUNK VALUE: `0` where the denominator vanishes. -/
noncomputable def rowShareAt (γ : G.ProdFun) (x : V → ℝ) (R : V) (q : G.Production R → ℝ)
    (p : G.Production R) : ℝ :=
  (G.n R : ℝ) * q p * G.prodChargeFun γ x R p / ∑ p' : G.Production R,
      q p' * G.prodChargeFun γ x R p'

/-- Unfolding the share row. -/
@[simp]
lemma rowShareAt_apply (γ : G.ProdFun) (x : V → ℝ) (R : V) (q : G.Production R → ℝ) (p :
    G.Production R) :
    G.rowShareAt γ x R q p =
      (G.n R : ℝ) * q p * G.prodChargeFun γ x R p /
        ∑ p' : G.Production R, q p' * G.prodChargeFun γ x R p' := rfl

/-- **The upper share enclosure** at a charge `γ`, on the box `(P̂, h)` and the state
bracket `[lo, hi]`: the supremum of `rowShareAt γ x R q p` over rows `q ∈ box (P̂ R) (h R)` and
trial states `lo ≤ x ≤ hi`. JUNK VALUE: `0` where that set of values is empty or
unbounded above. -/
noncomputable def shareEnclosureUp (γ Phat : G.ProdFun) (h lo hi : V → ℝ) (R : V)
    (p : G.Production R) : ℝ :=
  sSup ((fun qx : (G.Production R → ℝ) × (V → ℝ) => G.rowShareAt γ qx.2 R qx.1 p) ''
    (box (Phat R) (h R) ×ˢ Set.Icc lo hi))

/-- **The lower share enclosure** at a charge `γ`, on the box `(P̂, h)` and the state bracket
`[lo, hi]`: the infimum of `rowShareAt γ x R q p` over rows `q ∈ box (P̂ R) (h R)` and trial states
`lo ≤ x ≤ hi`. JUNK VALUE: `0` where that set of values is empty or unbounded below. -/
noncomputable def shareEnclosureDn (γ Phat : G.ProdFun) (h lo hi : V → ℝ) (R : V)
    (p : G.Production R) : ℝ :=
  sInf ((fun qx : (G.Production R → ℝ) × (V → ℝ) => G.rowShareAt γ qx.2 R qx.1 p) ''
    (box (Phat R) (h R) ×ˢ Set.Icc lo hi))

/-! ### The extinction vector and the extinction-dual rows -/

/-- **The generating map** of a law `Q`: `f_Q(s)(R) := Σ_p Q(p|R)·Π_S s_S^{c_p(S)}`. -/
noncomputable def generatingMap (Q : G.ProdFun) (s : V → ℝ) : V → ℝ :=
  fun R => ∑ p : G.Production R, Q R p * ∏ S, s S ^ G.mult R p S

/-- The generating map is the sum over productions. -/
lemma generatingMap_apply (Q : G.ProdFun) (s : V → ℝ) {R : V} :
    G.generatingMap Q s R = ∑ p : G.Production R, Q R p * ∏ S, s S ^ G.mult R p S := rfl

/-- **The extinction vector** of a law `Q`: the Kleene supremum `q_R := ⨆ k, f_Q^[k](0)(R)` of
the iterates of the generating map from `0`. JUNK VALUE: `0` at a coordinate where the iterates
are not bounded above. -/
noncomputable def extinctionVector (Q : G.ProdFun) : V → ℝ :=
  fun R => ⨆ k : ℕ, (G.generatingMap Q)^[k] 0 R

/-- Unfolding the extinction vector. -/
lemma extinctionVector_apply (Q : G.ProdFun) (R : V) :
    G.extinctionVector Q R = ⨆ k : ℕ, (G.generatingMap Q)^[k] 0 R := rfl

/-- The zeroth Kleene iterate of the generating map is `0`. -/
lemma generatingMap_iterate_zero (Q : G.ProdFun) (R : V) :
    (G.generatingMap Q)^[0] 0 R = 0 := rfl

/-- **The extinction-dual rows** of a law `Q`:
`Q̃(p|R) := Q(p|R)·Π_S q_S^{c_p(S)} / q_R`, with `q` the extinction vector of `Q`. JUNK VALUE:
`0` where `q_R = 0`, and it inherits the junk value of `extinctionVector`. -/
noncomputable def extinctionDualRows (Q : G.ProdFun) : G.ProdFun :=
  fun R p => Q R p * (∏ S, G.extinctionVector Q S ^ G.mult R p S) / G.extinctionVector Q R

/-- Unfolding the extinction-dual rows. -/
@[simp]
lemma extinctionDualRows_apply (Q : G.ProdFun) (R : V) (p : G.Production R) :
    G.extinctionDualRows Q R p =
      Q R p * (∏ S, G.extinctionVector Q S ^ G.mult R p S) / G.extinctionVector Q R := rfl

end Skeleton

open Filter MeasureTheory ProbabilityTheory.ConfidenceBox
  PricedGrammars.CornerTransfer PricedGrammars.Skeleton in
open scoped ENNReal Topology Uniformity in
/-- On the box event, a margin is a supersolution of the law's operator: the upper corner operator
dominates the law's operator at every rule. -/
theorem CertifiedDecisions.sum_mul_prodChargeFun_le_of_isExpectedChargeMargin {V :
    Type*} [Fintype V]
    {H : PricedGrammars.Skeleton V} {γ Q Phat : H.ProdFun}
    {h u : V → ℝ} (hbox : H.RowsInBox Phat h Q) (hm : H.IsExpectedChargeMargin γ Phat h u) (R
        : V) : ∑ p, Q
    R p * H.prodChargeFun γ u R p ≤ u R :=
  (Dinkelbach.le_boxSup (fun p => H.prodChargeFun γ u R p) (hbox R)).trans (hm.2 R)

open Filter MeasureTheory ProbabilityTheory.ConfidenceBox
  PricedGrammars.CornerTransfer PricedGrammars.Skeleton in
open scoped ENNReal Topology Uniformity in
/-- The iterates of the lower corner operator from `0` are nonnegative, at a nonnegative function in
place of the charge. Here every empirical row is a probability row and every radius is nonnegative.
-/
theorem CertifiedDecisions.expectedChargeCornerDn_iterate_nonneg {V : Type*} [Fintype V]
    {H : PricedGrammars.Skeleton V} {γ Phat : H.ProdFun} {h : V → ℝ}
    (hγ : ∀ (R : V) (p : H.Production R), (0 : ℝ) ≤ γ R p)
    (hrow : ∀ (R : V), ProbabilityTheory.ConfidenceBox.IsRow (Phat R))
    (hh : ∀ (R : V),
        (0 : ℝ) ≤ h R) (k : ℕ) (R : V) : (0 : ℝ) ≤ (H.expectedChargeCornerDn γ Phat h)^[k] (0 :
    V → ℝ) R := by
  induction k generalizing R with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨q, hq, heq⟩ := Dinkelbach.exists_isLeast_boxImage (hrow R) (hh R)
      (fun p => H.prodChargeFun γ ((H.expectedChargeCornerDn γ Phat h)^[k] 0) R p)
    change 0 ≤ Dinkelbach.boxInf _ _ _
    rw [heq]
    refine Finset.sum_nonneg fun p _ => mul_nonneg (hq.1.1 p) ?_
    rw [prodChargeFun_apply]
    exact add_nonneg (hγ R p)
      (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (ih S))

open Filter MeasureTheory ProbabilityTheory.ConfidenceBox
  PricedGrammars.CornerTransfer PricedGrammars.Skeleton in
open scoped ENNReal Topology Uniformity in
/-- On the box event, the iterates of the lower corner operator from `0` stay below the accumulated
charge of a subcritical law. Here `γ` is a positive charge. -/
theorem CertifiedDecisions.expectedChargeCornerDn_iterate_le_expectedCharge {V :
    Type*} [Fintype V]
    [DecidableEq V] {H : PricedGrammars.Skeleton V}
    {γ Q Phat : H.ProdFun} {h : V → ℝ} (hγ : H.IsPositiveCharge γ)
    (hQ0 : ∀ (R : V) (p : H.Production R), (0 : ℝ) ≤ Q R p) (hsub : H.IsSubcriticalLaw Q)
    (hbox : H.RowsInBox Phat h Q) (k : ℕ) (R : V) : (H.expectedChargeCornerDn γ Phat h)^[k] (0
        : V → ℝ) R ≤
    H.expectedCharge γ Q R := by
  induction k generalizing R with
  | zero => exact ChargedChartBijection.expectedCharge_nonneg hγ hQ0 R
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set x := (H.expectedChargeCornerDn γ Phat h)^[k] 0
    set E := H.expectedCharge γ Q
    have hfix : ∑ p : H.Production R, Q R p * H.prodChargeFun γ E R p = E R :=
      ChargedChartBijection.sum_mul_prodChargeAtExpected hsub γ R
    calc H.expectedChargeCornerDn γ Phat h x R
        ≤ ∑ p : H.Production R, Q R p * H.prodChargeFun γ x R p :=
          Dinkelbach.boxInf_le (fun p => H.prodChargeFun γ x R p) (hbox R)
      _ ≤ ∑ p : H.Production R, Q R p * H.prodChargeFun γ E R p := by
          refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hQ0 R p)
          rw [prodChargeFun_apply, prodChargeFun_apply]
          exact add_le_add_right (Finset.sum_le_sum fun S _ =>
            mul_le_mul_of_nonneg_left (ih S) (Nat.cast_nonneg _)) _
      _ = E R := hfix

open Filter MeasureTheory ProbabilityTheory.ConfidenceBox
  PricedGrammars.CornerTransfer PricedGrammars.Skeleton in
open scoped ENNReal Topology Uniformity in
/-- The share row read from a nonnegative row at a nonnegative state and a nonnegative
function in place of the charge lies in `[0, n_R]`. -/
theorem CertifiedDecisions.rowShareAt_nonneg_le {V : Type*} [Fintype V]
    {H : PricedGrammars.Skeleton V} {γ : H.ProdFun}
    (hγ : ∀ (R : V) (p : H.Production R), (0 : ℝ) ≤ γ R p) {x : V → ℝ} (hx : (0 : V → ℝ) ≤ x) {R :
        V}
    {q : H.Production R → ℝ} (hq : ∀ (p : H.Production R), (0 : ℝ) ≤ q p) (p : H.Production R) : (0
        : ℝ) ≤
    H.rowShareAt γ x R q p ∧ H.rowShareAt γ x R q p ≤ (↑(H.n R) : ℝ) := by
  have hw : ∀ p', 0 ≤ H.prodChargeFun γ x R p' := fun p' => by
    rw [prodChargeFun_apply]
    exact add_nonneg (hγ R p') (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S))
  have hterm : ∀ p', 0 ≤ q p' * H.prodChargeFun γ x R p' := fun p' =>
      mul_nonneg (hq p') (hw p')
  have hden : 0 ≤ ∑ p' : H.Production R, q p' * H.prodChargeFun γ x R p' :=
    Finset.sum_nonneg fun p' _ => hterm p'
  have hle : q p * H.prodChargeFun γ x R p ≤ ∑ p' : H.Production R,
      q p' * H.prodChargeFun γ x R p' :=
    Finset.single_le_sum (f := fun p' =>
        q p' * H.prodChargeFun γ x R p') (fun p' _ => hterm p')
      (Finset.mem_univ p)
  have heq : H.rowShareAt γ x R q p = (H.n R : ℝ) *
      (q p * H.prodChargeFun γ x R p / ∑ p' : H.Production R,
          q p' * H.prodChargeFun γ x R p') := by
    rw [rowShareAt_apply, mul_assoc, mul_div_assoc]
  rw [heq]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hterm p) hden), ?_⟩
  calc (H.n R : ℝ) * (q p * H.prodChargeFun γ x R p / ∑ p' : H.Production R,
      q p' * H.prodChargeFun γ x R p')
      ≤ (H.n R : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hle hden) (Nat.cast_nonneg _)
    _ = H.n R := mul_one _

open Filter MeasureTheory ProbabilityTheory.ConfidenceBox
  PricedGrammars.CornerTransfer PricedGrammars.Skeleton in
open scoped ENNReal Topology Uniformity in
/-- **The radius bound of a supersolution of the law's operator.** If a nonnegative function in
place of the charge is bounded below by `0 ≤ γ_min`, the operator of a proper law `Q` at that
function takes `u > 0` to at most `u`, and `u ≤ umax`, then `ρ(M_Q) ≤ 1 − γ_min/umax`, with `M_Q`
the mean matrix of the law. -/
theorem CertifiedDecisions.spectralRadius_meanMatrix_le_of_sum_mul_prodChargeFun_le {V : Type*}
    [Fintype V]
    [DecidableEq V] [Nonempty V] {H : PricedGrammars.Skeleton V}
    {γ Q : H.ProdFun} (hQ : H.IsProperLaw Q) {u : V → ℝ} (hu : ∀ (R : V), (0 : ℝ) < u R)
    (hdoor : ∀ (R : V), ∑ p, Q R p * H.prodChargeFun γ u R p ≤ u R) {cmin umax : ℝ}
    (hc : ∀ (R : V) (p : H.Production R), cmin ≤ γ R p) (humax : ∀ (R : V), u R ≤ umax)
    (hcmin : (0 : ℝ) ≤ cmin) : spectralRadius ℂ ((H.meanMatrix Q).map Complex.ofReal)
        ≤ ENNReal.ofReal
    ((1 : ℝ) - cmin / umax) := by
  have hA : ∀ i j, 0 ≤ H.meanMatrix Q i j := fun i j => by
    rw [meanMatrix_apply]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hQ.1 i p) (Nat.cast_nonneg _)
  have hMu : ∀ R, 0 ≤ (H.meanMatrix Q *ᵥ u) R := fun R =>
    Finset.sum_nonneg fun S _ => mul_nonneg (hA R S) (hu S).le
  have hd : ∀ R, cmin ≤ H.chargePerNode γ Q R := fun R => by
    rw [chargePerNode_apply]
    calc cmin = ∑ p : H.Production R, Q R p * cmin := by
          rw [← Finset.sum_mul, hQ.2 R, one_mul]
      _ ≤ ∑ p : H.Production R, Q R p * γ R p :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hc R p) (hQ.1 R p)
  have haff : ∀ R, H.chargePerNode γ Q R + (H.meanMatrix Q *ᵥ u) R ≤ u R := fun R =>
    H.chargePerNode_add_mulVec_le_of_sum_mul_prodChargeFun_le hdoor R
  obtain ⟨R₀⟩ := (inferInstance : Nonempty V)
  have humax0 : 0 < umax := (hu R₀).trans_le (humax R₀)
  have hcle : cmin ≤ umax := by
    have := haff R₀
    linarith [hd R₀, hMu R₀, humax R₀]
  have hc0 : 0 ≤ 1 - cmin / umax := by
    rw [sub_nonneg]
    exact div_le_one_of_le₀ hcle humax0.le
  refine Matrix.spectralRadius_le_of_mulVec_le hA hu hc0 fun R => ?_
  have hfrac : u R / umax ≤ 1 := div_le_one_of_le₀ (humax R) humax0.le
  have hmul : cmin * (u R / umax) ≤ cmin := by
    simpa using mul_le_mul_of_nonneg_left hfrac hcmin
  have hexp : (1 - cmin / umax) * u R = u R - cmin * (u R / umax) := by ring
  rw [hexp]
  linarith [haff R, hd R]

open Filter MeasureTheory ProbabilityTheory.ConfidenceBox
  PricedGrammars.CornerTransfer PricedGrammars.Skeleton in
open scoped ENNReal Topology Uniformity in
/-- The iterates of the generating map of a proper law from `0` are nonnegative and bounded by
the total mass of the law's offspring law. -/
theorem CertifiedDecisions.generatingMap_iterate_le_mass {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (k : ℕ)
    (R : V) : (0 : ℝ) ≤ (G.generatingMap Q)^[k] (0 : V → ℝ) R ∧ (G.generatingMap Q)^[k] (0 : V → ℝ)
    R ≤ (PricedGrammars.DerivationLaw.mass
    (PricedGrammars.DerivationLaw.ofAssignment Q hQ.left hQ.right) R).toReal := by
  set L := DerivationLaw.ofAssignment Q hQ.1 hQ.2
  induction k generalizing R with
  | zero => exact ⟨le_rfl, ENNReal.toReal_nonneg⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rw [generatingMap_apply _ _ _, DerivationLaw.mass_recursion L]
    have hmass : ∀ S, DerivationLaw.mass L S ≠ ⊤ := fun S =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (DerivationLaw.mass_le_one L S)
    rw [ENNReal.toReal_sum fun p _ => ENNReal.mul_ne_top
      ((L.productionLaw R).apply_ne_top p)
      (ENNReal.prod_ne_top fun S _ => ENNReal.pow_ne_top (hmass S))]
    refine ⟨Finset.sum_nonneg fun p _ => mul_nonneg (hQ.1 R p)
      (Finset.prod_nonneg fun S _ => pow_nonneg (ih S).1 _), ?_⟩
    refine Finset.sum_le_sum fun p _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod, DerivationLaw.productionLaw_ofAssignment,
      ENNReal.toReal_ofReal (hQ.1 R p)]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod
      (fun S _ => pow_nonneg (ih S).1 _) fun S _ => ?_) (hQ.1 R p)
    rw [ENNReal.toReal_pow]
    exact pow_le_pow_left₀ (ih S).1 (ih S).2 _

/-- At a proper law the iterates of the generating map from `0` stay at most one. -/
theorem Skeleton.generatingMap_iterate_zero_le_one {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (n : ℕ) (R : V) :
    (G.generatingMap Q)^[n] 0 R ≤ 1 :=
  (CertifiedDecisions.generatingMap_iterate_le_mass hQ n R).2.trans
    (ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((DerivationLaw.mass_le_one _ R).trans ENNReal.ofReal_one.ge))

open Filter MeasureTheory ProbabilityTheory.ConfidenceBox
  PricedGrammars.CornerTransfer PricedGrammars.Skeleton in
open scoped ENNReal Topology Uniformity in
/-- **Extinction below one under the flag.** On the box event of a proper law, a flag `M_dn·u ≥ g·u`
with `u ≥ 0` and `g > 1`, `M_dn` the lower corner matrix, places the extinction vector of the law
below one at every rule where `u` is positive. -/
theorem CertifiedDecisions.extinctionVector_lt_one_of_flag {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {Phat : G.ProdFun} {h u : V → ℝ} (hbox : G.RowsInBox Phat h Q) (hu : ∀ (R : V), (0 : ℝ) ≤ u R)
    {g : ℝ} (hg : (1 : ℝ) < g)
    (hflag : ∀ (R : V), g * u R ≤
      (PricedGrammars.CornerTransfer.cornerDn G Phat h).mulVec u R)
    {R : V} (hR : (0 : ℝ) < u R) : G.extinctionVector Q R < (1 : ℝ) := by
  set L := DerivationLaw.ofAssignment Q hQ.1 hQ.2
  have hprob : DerivationLaw.prodProb L = Q := by
    funext R p
    exact DerivationLaw.prodProb_ofAssignment R p
  have hwit : ∀ S, g * u S ≤ (G.meanMatrix (DerivationLaw.prodProb L) *ᵥ u) S := by
    intro S
    rw [hprob]
    refine (hflag S).trans (Finset.sum_le_sum fun T _ => ?_)
    exact mul_le_mul_of_nonneg_right (cornerDn_le_meanMatrix hbox S T) (hu T)
  have hmass := DerivationLaw.mass_lt_one_of_mulVec_ge L hu hg hwit hR
  rw [extinctionVector_apply]
  refine lt_of_le_of_lt (ciSup_le fun k => (generatingMap_iterate_le_mass hQ k R).2) ?_
  exact ENNReal.toReal_lt_of_lt_ofReal (by simpa using hmass)

open PricedGrammars.DerivationLaw in
/-- The generating map is monotone on nonnegative vectors when the rows are nonnegative. -/
theorem Skeleton.generatingMap_mono {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ0 : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ Q R p) {x y : V → ℝ} (hx : (0 : V → ℝ) ≤ x)
    (hxy : x ≤ y) : G.generatingMap Q x ≤ G.generatingMap Q y := by
  intro R
  rw [generatingMap_apply _ _ _, generatingMap_apply _ _ _]
  refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hQ0 R p)
  exact Finset.prod_le_prod (fun S _ => pow_nonneg (hx S) _)
    fun S _ => pow_le_pow_left₀ (hx S) (hxy S) _

open PricedGrammars.DerivationLaw in
/-- The generating map sends nonnegative vectors to nonnegative vectors when the rows are
nonnegative. -/
theorem Skeleton.generatingMap_nonneg {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ0 : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ Q R p) {x : V → ℝ} (hx : (0 : V → ℝ) ≤ x) :
    (0 : V → ℝ) ≤ G.generatingMap Q x := by
  intro R
  rw [generatingMap_apply _ _ _]
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (hQ0 R p) (Finset.prod_nonneg fun S _ => pow_nonneg (hx S) _)

open PricedGrammars.DerivationLaw in
/-- **The extinction vector lies below every nonnegative supersolution** of the extinction equations
(Kleene): if the rows `Q` are nonnegative, `x ≥ 0` and `f_Q(x) ≤ x`, then `q ≤ x`, with `f_Q` the
generating map and `q` the extinction vector. At a proper law `q` gives the finishing probabilities
(`Skeleton.extinctionVector_eq_toReal_mass`). -/
theorem Skeleton.extinctionVector_le_of_generatingMap_le {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ0 : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ Q R p) {x : V → ℝ} (hx : (0 : V → ℝ) ≤ x)
    (hsup : G.generatingMap Q x ≤ x) (R : V) : G.extinctionVector Q R ≤ x R := by
  have key : ∀ k : ℕ, 0 ≤ (G.generatingMap Q)^[k] 0 ∧ (G.generatingMap Q)^[k] 0 ≤ x := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, hx⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨generatingMap_nonneg hQ0 ih.1,
        (generatingMap_mono hQ0 ih.1 ih.2).trans hsup⟩
  exact ciSup_le fun k => (key k).2 R

end PricedGrammars
