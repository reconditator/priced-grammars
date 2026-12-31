/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import PricedGrammars.Countable.DerivationLaw
public import PricedGrammars.Countable.Law
import PricedGrammars.Classical.Analysis.ENNRealPowSums

/-!
# The charge-tilted reading, the finishing classes, and the fixed points of the tree system

For a row function `Q` (the rows of a law), a charge `γ` and `x ∈ [0, ∞]`, the *charge transform*
is `L_x(R) = Σ_τ Q(τ)·x^{Γ(τ)}` over the finite derivations `τ` from `R`, `Γ(τ)` the accumulated
charge; for a law and `0 < x < 1` it is `𝔼_Q[x^Γ; the derivation is finite]`. The *charge tilt* is
`Q^{(x)}(p|R) = Q(p|R)·x^{γ(p)}·Π_S L_x(S)^{c_p(S)}/L_x(R)`. The *finishing classes* at a rule are
FC (finishes, finite expected charge), IC (finishes, infinite expected charge) and SV (survives with
positive probability). A *fixed point of the tree system* is `fx ∈ [0, 1]^V` with `T_Q(fx) = fx`;
its *conditioned rows* are `Q(p|R)·Π_S fx(S)^{c_p(S)}/fx(R)`, the conditioned law at the finishing
probabilities being the instance `fx = q`.

## Main definitions

* `CountableSkeleton.chargeTransform` — `L_x`.
* `CountableSkeleton.chargeTiltRows`, `CountableSkeleton.ProperLaw.chargeTiltLaw` — the charge
  tilt as rows, and as a law where it is one.
* `CountableSkeleton.IsFiniteChargeFinishing`, `CountableSkeleton.IsInfiniteChargeFinishing`,
  `CountableSkeleton.IsSurviving` — the classes FC, IC, SV at a rule.
* `CountableSkeleton.IsTreeSystemFixedPoint` — a fixed point of the tree system in `[0, 1]^V`.
* `CountableSkeleton.fixedPointDualRows`, `CountableSkeleton.ProperLaw.fixedPointConditionedLaw` —
  the rows conditioned by a fixed point, and the law they form where the fixed point is positive.

## Main results

* `CountableSkeleton.derivMass_chargeTable` — the mass of a derivation under the table
  `Q(p|R)·x^{γ(p)}` is its mass under `Q` times `x^{Γ}`; no hypothesis.
* `CountableSkeleton.chargeTransform_eq_extinctionVector` — `L_x` is the tree total of the
  table `Q(p|R)·x^{γ(p)}`; no hypothesis.
* `CountableSkeleton.chargeTransform_le_extinctionVector` — at `x ≤ 1`, `L_x ≤ q`.
* `CountableSkeleton.tsum_chargeTiltRows` — the charge tilt is a probability row where `L_x` is
  positive and finite.
* `CountableSkeleton.tsum_fixedPointDualRows` — the rows conditioned by a fixed point are a
  probability row where it is positive and finite.
* `CountableSkeleton.fixedPointDualRows_extinctionVector`,
  `CountableSkeleton.ProperLaw.fixedPointConditionedLaw_extinctionVector` — at the tree total
  they are the conditioned rows and the conditioned law.

## Modeling decisions

* **Sums over finite derivations.** `L_x` and the expected charge of the classes FC and IC are sums
  over the finite derivations under the masses `CountableSkeleton.derivMass`, in `[0, ∞]`; no law
  on infinite derivations is used. Where `q_R = 1` they are expectations under the law of the
  derivation.
* **`x ∈ [0, ∞]`** with the real power `x^{Γ}` of `ENNReal` (`Γ` is finite for a finite derivation);
  the charge tilt is meant at `0 < x < 1`; the law `CountableSkeleton.ProperLaw.chargeTiltLaw` is
  formed at `x ≤ 1`.
* **Total rows.** The charge tilt and the conditioned rows are defined at every rule with `[0, ∞]`
  division; they are probability rows under the hypotheses of `tsum_chargeTiltRows` and
  `tsum_fixedPointDualRows`, and the laws carry positivity of `L_x` or of the fixed point at every
  rule.
* **Rows are read, never installed.** The charge tilt and the conditioned law are readings of `Q`;
  nothing here prices them.

## Scope

Nothing here proves that `L_x` is positive, that the charge tilt finishes or bounds its expected
charge, that the tilted chart reads `Q` off, or that fixed points of the tree system are
multiplicative functionals; those are statements about these objects.

## Tags

countable skeleton, charge tilt, Esscher tilt, Laplace transform, finishing, tree system, fixed
point, conditioned law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The charge transform** `L_x(R) = Σ_τ Q(τ)·x^{Γ(τ)}` over the finite derivations from `R`:
for a law and `0 < x < 1`, `𝔼_Q[x^Γ; the derivation is finite]`. -/
def chargeTransform (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) (x : ℝ≥0∞)
    (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R, G.derivMass Q τ * x ^ (τ.accumulatedCharge γ).toReal

/-- **The charge tilt** `Q^{(x)}(p|R) = Q(p|R)·x^{γ(p)}·Π_S L_x(S)^{c_p(S)}/L_x(R)`, as rows.
The quotient is in `[0, ∞]`: `0/0` and `a/∞` read `0`. -/
def chargeTiltRows (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (x : ℝ≥0∞) : ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => Q R p * x ^ (γ R p : ℝ) *
    ((G.mult R p).prod fun S k => G.chargeTransform γ Q x S ^ k) / G.chargeTransform γ Q x R

/-- **FC** at a rule: the derivation from `R` finishes with probability one, at finite expected
charge. -/
def IsFiniteChargeFinishing (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (R : V) : Prop :=
  G.extinctionVector Q R = 1 ∧ ∑' τ : G.Derivation R, G.derivMass Q τ * τ.accumulatedCharge γ ≠ ⊤

/-- **IC** at a rule: the derivation from `R` finishes with probability one, at infinite expected
charge. -/
def IsInfiniteChargeFinishing (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (R : V) : Prop :=
  G.extinctionVector Q R = 1 ∧ ∑' τ : G.Derivation R, G.derivMass Q τ * τ.accumulatedCharge γ = ⊤

/-- **SV** at a rule: the derivation from `R` survives with positive probability, `q_R < 1`. -/
def IsSurviving (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) : Prop := G.extinctionVector Q R < 1

/-- **A fixed point of the tree system** in `[0, 1]^V`. -/
def IsTreeSystemFixedPoint (Q : ∀ R, G.Production R → ℝ≥0∞) (fx : V → ℝ≥0∞) : Prop :=
  fx ≤ 1 ∧ G.generatingMap Q fx = fx

/-- **The rows conditioned by a vector** `fx`: `Q(p|R)·Π_S fx(S)^{c_p(S)}/fx(R)`; at a fixed point
of the tree system positive and finite at `R`, a probability row there. The quotient is in
`[0, ∞]`: `0/0` and `a/∞` read `0`. -/
def fixedPointDualRows (Q : ∀ R, G.Production R → ℝ≥0∞) (fx : V → ℝ≥0∞) :
    ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => Q R p * ((G.mult R p).prod fun S k => fx S ^ k) / fx R

variable {G}

/-! ### The charge transform -/

theorem chargeTransform_apply (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (x : ℝ≥0∞) (R : V) :
    G.chargeTransform γ Q x R =
      ∑' τ : G.Derivation R, G.derivMass Q τ * x ^ (τ.accumulatedCharge γ).toReal := rfl

/-- **The mass under the charge table**: the mass of a derivation under `Q(p|R)·x^{γ(p)}` is its
mass under `Q` times `x^{Γ}`. -/
theorem derivMass_chargeTable (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (x : ℝ≥0∞) {R : V} (τ : G.Derivation R) :
    G.derivMass (fun R p => Q R p * x ^ (γ R p : ℝ)) τ =
      G.derivMass Q τ * x ^ (τ.accumulatedCharge γ).toReal := by
  induction τ with
  | node p ch ih =>
    have hfin : ∀ S i, (ch S i).accumulatedCharge γ ≠ ⊤ := fun S i =>
      Derivation.accumulatedCharge_ne_top γ _
    have hnn : ∀ S, 0 ≤ ∑ i, ((ch S i).accumulatedCharge γ).toReal := fun S =>
      Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
    rw [derivMass_node, derivMass_node, Derivation.accumulatedCharge_node,
      ENNReal.toReal_add ENNReal.coe_ne_top
        (ENNReal.sum_ne_top.mpr fun S _ => ENNReal.sum_ne_top.mpr fun i _ => hfin S i),
      ENNReal.toReal_sum fun S _ => ENNReal.sum_ne_top.mpr fun i _ => hfin S i, ENNReal.coe_toReal]
    simp_rw [ENNReal.toReal_sum fun i _ => hfin _ i]
    rw [ENNReal.rpow_add_of_nonneg _ _ NNReal.zero_le_coe (Finset.sum_nonneg fun S _ => hnn S),
      ENNReal.rpow_sum_of_nonneg _ _ _ hnn,
      Finset.prod_congr rfl fun S _ =>
        ENNReal.rpow_sum_of_nonneg x Finset.univ _ fun _ => ENNReal.toReal_nonneg]
    simp_rw [ih]
    simp only [Finset.prod_mul_distrib]
    ring

/-- **The charge transform is the tree total of the charge table** `Q(p|R)·x^{γ(p)}`. -/
theorem chargeTransform_eq_extinctionVector (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (x : ℝ≥0∞) :
    G.chargeTransform γ Q x = G.extinctionVector fun R p => Q R p * x ^ (γ R p : ℝ) := by
  funext R
  rw [← tsum_derivMass, chargeTransform_apply]
  exact tsum_congr fun τ => (derivMass_chargeTable γ Q x τ).symm

/-- **At `x ≤ 1` the charge transform lies below the tree total.** -/
theorem chargeTransform_le_extinctionVector (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {x : ℝ≥0∞} (hx : x ≤ 1) :
    G.chargeTransform γ Q x ≤ G.extinctionVector Q := fun R => by
  rw [← tsum_derivMass, chargeTransform_apply]
  exact ENNReal.tsum_le_tsum fun τ =>
    mul_le_of_le_one_right' (ENNReal.rpow_le_one hx ENNReal.toReal_nonneg)

/-! ### The conditioned rows of a fixed point, and the charge tilt -/

theorem fixedPointDualRows_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (fx : V → ℝ≥0∞) (R : V)
    (p : G.Production R) :
    G.fixedPointDualRows Q fx R p = Q R p * ((G.mult R p).prod fun S k => fx S ^ k) / fx R :=
  rfl

/-- At the tree total the rows conditioned by a fixed point are the conditioned rows. -/
theorem fixedPointDualRows_extinctionVector (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.fixedPointDualRows Q (G.extinctionVector Q) = G.extinctionDualRows Q := rfl

/-- For a law the finishing probabilities are a fixed point of the tree system in `[0, 1]^V`. -/
theorem isTreeSystemFixedPoint_extinctionVector (Q : G.ProperLaw) :
    G.IsTreeSystemFixedPoint Q.rows (G.extinctionVector Q.rows) :=
  ⟨extinctionVector_le_one Q, generatingMap_extinctionVector _⟩

/-- **The rows conditioned by a fixed point are a probability row** at a rule where it is positive
and finite. -/
theorem tsum_fixedPointDualRows {Q : ∀ R, G.Production R → ℝ≥0∞} {fx : V → ℝ≥0∞}
    (hfx : G.generatingMap Q fx = fx) {R : V} (h0 : fx R ≠ 0) (htop : fx R ≠ ⊤) :
    ∑' p, G.fixedPointDualRows Q fx R p = 1 := by
  simp only [fixedPointDualRows_apply, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  have h := congrFun hfx R
  rw [generatingMap_apply] at h
  rw [h, ENNReal.mul_inv_cancel h0 htop]

/-- **The conditioned law of a fixed point** `Q_fx` of the tree system in `[0, 1]^V`, positive at
every rule. -/
def ProperLaw.fixedPointConditionedLaw (Q : G.ProperLaw) (fx : V → ℝ≥0∞)
    (hfx : G.IsTreeSystemFixedPoint Q.rows fx) (hpos : ∀ R, 0 < fx R) : G.ProperLaw where
  productionLaw R := ⟨G.fixedPointDualRows Q.rows fx R, ENNReal.summable.hasSum_iff.mpr
    (tsum_fixedPointDualRows hfx.2 (hpos R).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hfx.1 R)))⟩

@[simp]
theorem ProperLaw.fixedPointConditionedLaw_rows (Q : G.ProperLaw) (fx : V → ℝ≥0∞)
    (hfx : G.IsTreeSystemFixedPoint Q.rows fx) (hpos : ∀ R, 0 < fx R) :
    (Q.fixedPointConditionedLaw fx hfx hpos).rows = G.fixedPointDualRows Q.rows fx := rfl

/-- **At the finishing probabilities the conditioned law of a fixed point is the conditioned law.**
Here the finishing probabilities are positive at every rule. -/
theorem ProperLaw.fixedPointConditionedLaw_extinctionVector (Q : G.ProperLaw)
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) :
    Q.fixedPointConditionedLaw _ (isTreeSystemFixedPoint_extinctionVector Q) hq =
      Q.conditionedLaw hq := rfl

theorem chargeTiltRows_apply (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (x : ℝ≥0∞) (R : V) (p : G.Production R) :
    G.chargeTiltRows γ Q x R p = Q R p * x ^ (γ R p : ℝ) *
      ((G.mult R p).prod fun S k => G.chargeTransform γ Q x S ^ k) /
        G.chargeTransform γ Q x R := rfl

/-- **The charge tilt is the conditioned rows of the charge table** at its tree total. -/
theorem chargeTiltRows_eq_extinctionDualRows (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (x : ℝ≥0∞) :
    G.chargeTiltRows γ Q x = G.extinctionDualRows fun R p => Q R p * x ^ (γ R p : ℝ) := by
  funext R p
  rw [chargeTiltRows_apply, extinctionDualRows_apply, chargeTransform_eq_extinctionVector]

/-- **The charge tilt is a probability row** at a rule where `L_x` is positive and finite. -/
theorem tsum_chargeTiltRows (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞)
    {x : ℝ≥0∞} {R : V} (h0 : G.chargeTransform γ Q x R ≠ 0)
    (htop : G.chargeTransform γ Q x R ≠ ⊤) : ∑' p, G.chargeTiltRows γ Q x R p = 1 := by
  rw [chargeTransform_eq_extinctionVector] at h0 htop
  rw [chargeTiltRows_eq_extinctionDualRows]
  exact tsum_extinctionDualRows h0 htop

/-- **The charge tilt of a law** at `x ≤ 1`, as a law, where `L_x` is positive at every rule. -/
def ProperLaw.chargeTiltLaw (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) {x : ℝ≥0∞}
    (hx : x ≤ 1) (hL : ∀ R, 0 < G.chargeTransform γ Q.rows x R) : G.ProperLaw where
  productionLaw R := ⟨G.chargeTiltRows γ Q.rows x R, ENNReal.summable.hasSum_iff.mpr
    (tsum_chargeTiltRows γ Q.rows (hL R).ne'
      (ne_top_of_le_ne_top (extinctionVector_ne_top Q R)
        (chargeTransform_le_extinctionVector γ Q.rows hx R)))⟩

@[simp]
theorem ProperLaw.chargeTiltLaw_rows (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    {x : ℝ≥0∞} (hx : x ≤ 1) (hL : ∀ R, 0 < G.chargeTransform γ Q.rows x R) :
    (Q.chargeTiltLaw γ hx hL).rows = G.chargeTiltRows γ Q.rows x := rfl

end CountableSkeleton

end PricedGrammars

end
