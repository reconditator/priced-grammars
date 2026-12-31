/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.NamedLawDoor
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealCoordinateSums
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.AffineNeumann
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase

/-!
# The charge transform: the Laplace transform of the total charge of a derivation

At a proper law `Q` and a nonnegative charge `ζ` the charge transform at a rule `R` is
`φ_R(t) = Σ_τ Q(τ) e^{−t Γ^ζ(τ)}`, the sum over the derivations from `R`, `Γ^ζ(τ)` the total charge
of `τ`. It is the tree total, the sum of the weights of the derivations, of the weighted grammar
with the weights `Q(p|R) e^{−t ζ(p)}`. At the unit charge the law these weights name is the size
tilt at `x = e^{−t}`. The weighted transform is the same sum with a second total charge `Γ^η(τ)` as
a factor. For `t > 0`, `ζ` positive on the productions of positive probability and `η` nonnegative,
the expected charge at `η` of the law the weights name is the weighted transform over the charge
transform.

## Main definitions

* `PricedGrammars.NamedLaw.chargeTotal` — the sum of the weights of the derivations times their
  total charges, in `[0, ∞]`.
* `PricedGrammars.Skeleton.chargeTiltWeights` — the weights `Q(p|R) e^{−t ζ(p)}`.
* `PricedGrammars.Skeleton.chargeTransform` — the charge transform `φ_R(t)`.
* `PricedGrammars.Skeleton.weightedTransform` — the weighted transform.

## Main results

* `PricedGrammars.Skeleton.chargeTransform_eq`, `PricedGrammars.Skeleton.weightedTransform_eq` — the
  root splits of the two transforms.
* `PricedGrammars.Skeleton.expectedCharge_namedRows` — the expected charges of the law named by any
  nonnegative weights with finite sums, at a nonnegative charge.
* `PricedGrammars.Skeleton.expectedCharge_namedRows_chargeTiltWeights` — the expected charge at `η`
  of the law named by the charge tilt weights is the ratio of the two transforms, at `t > 0` and a
  charge `ζ` positive on the productions of positive probability.
* `PricedGrammars.Skeleton.sizeTiltRows_exp_eq` — at the unit charge that law is the size tilt.

## Modeling decisions

* The transforms are real sums over all finite derivations; the probability that a derivation never
  finishes is not in them.
* The charge tilt weights are the weights of a weighted grammar, computed from the rows `Q` and the
  charge `ζ`; they are not the pricing output of a charge and a share vector.

## Scope

* No asymptotic statement as `t ↓ 0` is made here, and the weighted transform is not treated at
  `t = 0`, where its sum may diverge.

## Tags

grammar, derivation, Laplace transform, charge tilt, size tilt, expected charge
-/

@[expose] public section

open Matrix PricedGrammars.DerivationLaw PricedGrammars.NamedLaw
open scoped ENNReal

noncomputable section

namespace PricedGrammars.NamedLaw

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Weighted sums over derivations -/

/-- The sum over the derivations from `R` of the weight of the derivation times its total charge at
`η`, in `[0, ∞]`. -/
def chargeTotal (ω η : G.ProdFun) (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob ω) * ENNReal.ofReal (τ.pathStat η)

/-- **The root split of a charge-weighted sum.** Here the weights `ω` and the charge `η` are
nonnegative. -/
theorem chargeTotal_node {ω η : G.ProdFun} (hω : ∀ R p, 0 ≤ ω R p) (hη : ∀ R p, 0 ≤ η R p)
    [DecidableEq V] (R : V) :
    chargeTotal ω η R = ∑ p : G.Production R, ENNReal.ofReal (ω R p) *
      (ENNReal.ofReal (η R p) * ∏ S, treeTotal ω S ^ G.mult R p S +
        ∑ x : Σ S : V, Fin (G.mult R p S), chargeTotal ω η x.1 *
          ∏ y ∈ Finset.univ.erase x, treeTotal ω y.1) := by
  unfold chargeTotal
  rw [tsum_derivation_offspring _ (fun p c => ENNReal.ofReal (ω R p) *
    (ENNReal.ofReal (η R p) * ∏ x, ENNReal.ofReal ((c x).prob ω) +
      (∏ x, ENNReal.ofReal ((c x).prob ω)) * ∑ x, ENNReal.ofReal ((c x).pathStat η)))]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    congr 2
    · congr 1
      rw [ENNReal.tsum_pi_prod (β := fun c : Σ S : V, Fin (G.mult R p S) => G.Derivation c.1)
        (fun c w => ENNReal.ofReal (w.prob ω)), Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun S _ => by
        simp [NamedLaw.treeTotal, TreeSystem.tsum_ofReal_prob_eq_treeTotal ω hω]
    · rw [ENNReal.tsum_pi_prod_mul_sum_eq
        (β := fun c : Σ S : V, Fin (G.mult R p S) => G.Derivation c.1)
        (fun c w => ENNReal.ofReal (w.prob ω)) (fun c w => ENNReal.ofReal (w.pathStat η))]
      simp only [NamedLaw.treeTotal, TreeSystem.tsum_ofReal_prob_eq_treeTotal ω hω]
  · intro p ch
    rw [Derivation.prob_node, Derivation.pathStat_node, ENNReal.ofReal_mul (hω R p),
      ENNReal.ofReal_prod_of_nonneg fun c _ => Derivation.prob_nonneg hω _,
      ENNReal.ofReal_add (hη R p)
        (Finset.sum_nonneg fun c _ => ChargeStatistic.pathStat_nonneg hη _),
      ENNReal.ofReal_sum_of_nonneg fun c _ => ChargeStatistic.pathStat_nonneg hη _]
    ring

/-- **The root split of a charge-weighted sum, as a ratio**: for nonnegative weights and charges,
with finite tree totals `z` and finite charge-weighted sums `e`,
`e_R = Σ_p ω(p) Π_S z_S ^ {c_p(S)} (η(p) + Σ_S c_p(S) e_S / z_S)`. -/
theorem toReal_chargeTotal_eq {ω η : G.ProdFun} (hω : ∀ R p, 0 ≤ ω R p) (hη : ∀ R p, 0 ≤ η R p)
    (hz : ∀ R, treeTotal ω R ≠ ⊤) (he : ∀ R, chargeTotal ω η R ≠ ⊤) (R : V) :
    (chargeTotal ω η R).toReal = ∑ p : G.Production R, ω R p *
      (∏ S, (treeTotal ω S).toReal ^ G.mult R p S) *
        (η R p + ∑ S, (G.mult R p S : ℝ) *
          ((chargeTotal ω η S).toReal / (treeTotal ω S).toReal)) := by
  classical
  have hzero : ∀ S, treeTotal ω S = 0 → chargeTotal ω η S = 0 := fun S hS => by
    rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal ω hω,
      ENNReal.tsum_eq_zero] at hS
    rw [chargeTotal, ENNReal.tsum_eq_zero]
    exact fun τ => by rw [hS τ, zero_mul]
  have hfin : ∀ (p : G.Production R) (x : Σ S : V, Fin (G.mult R p S)), chargeTotal ω η x.1 *
      ∏ y ∈ Finset.univ.erase x, treeTotal ω y.1 ≠ ⊤ := fun p x =>
    ENNReal.mul_ne_top (he _) (ENNReal.prod_ne_top fun y _ => hz _)
  have hfin' : ∀ p : G.Production R, ENNReal.ofReal (η R p) *
      ∏ S, treeTotal ω S ^ G.mult R p S ≠ ⊤ := fun p =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.prod_ne_top fun S _ =>
      ENNReal.pow_ne_top (hz S))
  rw [chargeTotal_node hω hη, ENNReal.toReal_sum fun p _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨hfin' p, ENNReal.sum_ne_top.2 fun x _ => hfin p x⟩)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hω R p), mul_assoc,
    ENNReal.toReal_add (hfin' p) (ENNReal.sum_ne_top.2 fun x _ => hfin p x),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (hη R p), ENNReal.toReal_prod,
    ENNReal.toReal_sum fun x _ => hfin p x, mul_add (∏ S, (treeTotal ω S).toReal ^ G.mult R p S)]
  simp only [ENNReal.toReal_pow]
  rw [mul_comm (η R p)]
  congr 2
  · have h1 : ∏ S, (treeTotal ω S).toReal ^ G.mult R p S =
        ∏ y : Σ S : V, Fin (G.mult R p S), (treeTotal ω y.1).toReal := by
      rw [Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun S _ => by simp
    have h2 : ∑ S, (G.mult R p S : ℝ) *
        ((chargeTotal ω η S).toReal / (treeTotal ω S).toReal) =
        ∑ x : Σ S : V, Fin (G.mult R p S),
          (chargeTotal ω η x.1).toReal / (treeTotal ω x.1).toReal := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun S _ => by simp
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
    by_cases hx : treeTotal ω x.1 = 0
    · simp [hzero _ hx]
    · have : (treeTotal ω x.1).toReal ≠ 0 := (ENNReal.toReal_pos hx (hz _)).ne'
      field_simp

/-- **The root split of a tree total**, on the reals. Here the weights are nonnegative and the tree
totals finite. -/
theorem toReal_treeTotal_eq {ω : G.ProdFun} (hω : ∀ R p, 0 ≤ ω R p)
    (hz : ∀ R, treeTotal ω R ≠ ⊤) (R : V) :
    (treeTotal ω R).toReal = ∑ p : G.Production R, ω R p *
      ∏ S, (treeTotal ω S).toReal ^ G.mult R p S := by
  have hz' : ∀ S, BranchingGap.sizeTransform G ω 1 S ≠ ⊤ := fun S => by
    rw [← treeTotal_eq_sizeTransform ω hω]; exact hz S
  rw [treeTotal_eq_sizeTransform ω hω, BranchingGap.sizeTransform_node hω, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.ofReal_one, one_mul, ENNReal.toReal_ofReal (hω R p),
      ENNReal.toReal_prod]
    simp only [ENNReal.toReal_pow, treeTotal_eq_sizeTransform ω hω]
  · exact fun p _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) (ENNReal.prod_ne_top fun S _ => ENNReal.pow_ne_top (hz' S))

end PricedGrammars.NamedLaw

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The expected charges of a named law -/

/-- **The expected charges of the law named by nonnegative weights** are the ratios of the
charge-weighted sums to the tree totals, at every rule, where the tree totals and the
charge-weighted sums at `η` and at the unit charge are finite. Both sides are zero at a rule of tree
total zero. Here the charge `η` is nonnegative. -/
theorem expectedCharge_namedRows [DecidableEq V] {ω η : G.ProdFun} (hω : ∀ R p, 0 ≤ ω R p)
    (hη : ∀ R p, 0 ≤ η R p) (hz : ∀ R, treeTotal ω R ≠ ⊤) (hs : ∀ R, chargeTotal ω 1 R ≠ ⊤)
    (he : ∀ R, chargeTotal ω η R ≠ ⊤) (R : V) :
    G.expectedCharge η (G.namedRows ω) R =
      (chargeTotal ω η R).toReal / (treeTotal ω R).toReal := by
  have hN : ∀ (R : V) (p : G.Production R), G.namedRows ω R p =
      ω R p * (∏ S, (treeTotal ω S).toReal ^ G.mult R p S) / (treeTotal ω R).toReal := fun R p => by
    rw [namedRows_apply]
    simp only [treeTotal_eq_sizeTransform ω hω]
  have key : ∀ (f : G.ProdFun), (∀ R p, 0 ≤ f R p) → (∀ R, chargeTotal ω f R ≠ ⊤) →
      (fun R => (chargeTotal ω f R).toReal / (treeTotal ω R).toReal) =
        G.chargePerNode f (G.namedRows ω) + G.meanMatrix (G.namedRows ω) *ᵥ
          fun R => (chargeTotal ω f R).toReal / (treeTotal ω R).toReal := fun f hf hfin => by
    funext R
    rw [toReal_chargeTotal_eq hω hf hz hfin R, Pi.add_apply, mulVec, dotProduct,
      chargePerNode_apply, Finset.sum_div]
    simp only [meanMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hN R p, mul_add, add_div, Finset.mul_sum, Finset.sum_div]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun S _ => by ring
  have hN0 : ∀ (R : V) (p : G.Production R), 0 ≤ G.namedRows ω R p := fun R p => by
    rw [hN]
    exact div_nonneg (mul_nonneg (hω R p) (Finset.prod_nonneg fun S _ =>
      pow_nonneg ENNReal.toReal_nonneg _)) ENNReal.toReal_nonneg
  have : Nonempty V := ⟨R⟩
  have hM0 : ∀ R S, 0 ≤ G.meanMatrix (G.namedRows ω) R S := fun R S => by
    rw [meanMatrix_apply]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hN0 R p) (Nat.cast_nonneg _)
  have hrow : ∀ R, treeTotal ω R ≠ 0 → G.chargePerNode 1 (G.namedRows ω) R = 1 := fun R hR => by
    rw [chargePerNode_apply]
    simp only [Pi.one_apply, mul_one, hN]
    rw [← Finset.sum_div, ← toReal_treeTotal_eq hω hz, div_self (ENNReal.toReal_pos hR (hz R)).ne']
  have hrow0 : ∀ R, treeTotal ω R = 0 → ∀ p, G.namedRows ω R p = 0 := fun R hR p => by
    rw [hN, hR, ENNReal.toReal_zero, div_zero]
  have hone : (fun R => (chargeTotal ω 1 R).toReal / (treeTotal ω R).toReal) =
      G.chargePerNode 1 (G.namedRows ω) + G.meanMatrix (G.namedRows ω) *ᵥ
        fun R => (chargeTotal ω 1 R).toReal / (treeTotal ω R).toReal :=
    key 1 (fun _ _ => zero_le_one) hs
  have hd : ∀ R, treeTotal ω R = 0 → G.chargePerNode 1 (G.namedRows ω) R = 0 := fun R hR => by
    rw [chargePerNode_apply]
    exact Finset.sum_eq_zero fun p _ => by rw [hrow0 R hR p, zero_mul]
  have hrad : spectralRadius ℂ ((G.meanMatrix (G.namedRows ω)).map Complex.ofReal) < 1 := by
    refine spectralRadius_lt_one_of_affine_gap (d := G.chargePerNode 1 (G.namedRows ω)) hM0
      (fun R => ?_) (fun R => ?_) (fun R hR S => ?_)
      (fun R => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hone
    · rw [chargePerNode_apply]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (hN0 R p) zero_le_one
    · rcases eq_or_ne (treeTotal ω R) 0 with h | h
      exacts [Or.inl (hd R h), Or.inr (hrow R h).ge]
    · have h : treeTotal ω R = 0 := by
        by_contra h
        rw [hrow R h] at hR
        exact one_ne_zero hR
      rw [meanMatrix_apply]
      exact Finset.sum_eq_zero fun p _ => by rw [hrow0 R h p, zero_mul]
  exact (congrFun (eq_neumannSolve_of_spectralRadius_lt_one hrad (key η hη he)) R).symm

/-! ### The charge tilt weights -/

/-- The **charge tilt weights** `Q(p|R) e^{−t ζ(p)}` of a law `Q` at a charge `ζ`. They name a
law (`PricedGrammars.Skeleton.namedRows`); they are not themselves the rows of one. -/
def chargeTiltWeights (G : Skeleton V) (Q ζ : G.ProdFun) (t : ℝ) : G.ProdFun :=
  fun R p => Q R p * Real.exp (-(t * ζ R p))

/-- The **charge transform** `φ_R(t) = Σ_τ Q(τ) e^{−t Γ^ζ(τ)}` over the derivations from `R`. -/
def chargeTransform (G : Skeleton V) (Q ζ : G.ProdFun) (t : ℝ) (R : V) : ℝ :=
  ∑' τ : G.Derivation R, τ.prob Q * Real.exp (-(t * τ.pathStat ζ))

/-- The **weighted transform** `Σ_τ Q(τ) e^{−t Γ^ζ(τ)} Γ^η(τ)` over the derivations from `R`. -/
def weightedTransform (G : Skeleton V) (Q ζ η : G.ProdFun) (t : ℝ) (R : V) : ℝ :=
  ∑' τ : G.Derivation R, τ.prob Q * Real.exp (-(t * τ.pathStat ζ)) * τ.pathStat η

variable {Q ζ η : G.ProdFun} {t : ℝ}

/-- The charge tilt weights are nonnegative. Here the rows `Q` are nonnegative. -/
theorem chargeTiltWeights_nonneg (hQ : ∀ R p, 0 ≤ Q R p) (t : ℝ) (R : V) (p : G.Production R) :
    0 ≤ G.chargeTiltWeights Q ζ t R p := mul_nonneg (hQ R p) (Real.exp_pos _).le

/-- The weight of a derivation under the charge tilt weights. -/
theorem prob_chargeTiltWeights (t : ℝ) {R : V} (τ : G.Derivation R) :
    τ.prob (G.chargeTiltWeights Q ζ t) = τ.prob Q * Real.exp (-(t * τ.pathStat ζ)) := by
  have h : ∀ s : Multiset (Σ T : V, G.Production T),
      (s.map fun q => Q q.1 q.2 * Real.exp (-(t * ζ q.1 q.2))).prod =
        (s.map fun q => Q q.1 q.2).prod *
          Real.exp (-(t * (s.map fun q => ζ q.1 q.2).sum)) := fun s => by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_cons, Multiset.sum_cons, mul_add, neg_add, Real.exp_add]
      ring
  exact h τ.uses

/-- The charge transform is the tree total of the charge tilt weights. Here the rows `Q` are
nonnegative. -/
theorem chargeTransform_eq_toReal (hQ : ∀ R p, 0 ≤ Q R p) (t : ℝ) (R : V) :
    G.chargeTransform Q ζ t R = (treeTotal (G.chargeTiltWeights Q ζ t) R).toReal := by
  rw [NamedLaw.treeTotal,
    ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ (chargeTiltWeights_nonneg hQ t), chargeTransform,
    ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  refine tsum_congr fun τ => ?_
  rw [ENNReal.toReal_ofReal (Derivation.prob_nonneg (chargeTiltWeights_nonneg hQ t) τ),
    prob_chargeTiltWeights]

/-- The weighted transform is the charge-weighted sum of the charge tilt weights. Here the rows `Q`
and the charge `η` are nonnegative. -/
theorem weightedTransform_eq_toReal (hQ : ∀ R p, 0 ≤ Q R p) (hη : ∀ R p, 0 ≤ η R p) (t : ℝ)
    (R : V) :
    G.weightedTransform Q ζ η t R = (chargeTotal (G.chargeTiltWeights Q ζ t) η R).toReal := by
  rw [chargeTotal, weightedTransform, ENNReal.tsum_toReal_eq fun _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  refine tsum_congr fun τ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (Derivation.prob_nonneg (chargeTiltWeights_nonneg hQ t) τ),
    ENNReal.toReal_ofReal (ChargeStatistic.pathStat_nonneg hη τ), prob_chargeTiltWeights]

/-- The charge tilt weights of a proper law at a nonnegative charge have finite tree totals, at
every `t ≥ 0`. -/
theorem treeTotal_chargeTiltWeights_ne_top (hQ : G.IsProperLaw Q) (hζ : ∀ R p, 0 ≤ ζ R p)
    (ht : 0 ≤ t) (R : V) : treeTotal (G.chargeTiltWeights Q ζ t) R ≠ ⊤ := by
  rw [NamedLaw.treeTotal,
    ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ (chargeTiltWeights_nonneg hQ.1 t)]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (G.extinctionVector Q R))
    ENNReal.ofReal_ne_top ?_
  rw [← tsum_ofReal_prob_eq_ofReal_extinctionVector hQ R]
  refine ENNReal.tsum_le_tsum fun τ => ENNReal.ofReal_le_ofReal ?_
  rw [prob_chargeTiltWeights]
  exact mul_le_of_le_one_right (Derivation.prob_nonneg hQ.1 τ) (Real.exp_le_one_iff.2
    (neg_nonpos.2 (mul_nonneg ht (ChargeStatistic.pathStat_nonneg hζ τ))))

/-- **The root split of the charge transform.** Here `Q` is a proper law, `ζ` a nonnegative charge
and `t ≥ 0`. -/
theorem chargeTransform_eq (hQ : G.IsProperLaw Q) (hζ : ∀ R p, 0 ≤ ζ R p) (ht : 0 ≤ t) (R : V) :
    G.chargeTransform Q ζ t R = ∑ p : G.Production R, Q R p * Real.exp (-(t * ζ R p)) *
      ∏ S, G.chargeTransform Q ζ t S ^ G.mult R p S := by
  simp only [chargeTransform_eq_toReal hQ.1]
  exact toReal_treeTotal_eq (chargeTiltWeights_nonneg hQ.1 t)
    (treeTotal_chargeTiltWeights_ne_top hQ hζ ht) R

/-! ### Bounds by the size -/

/-- On a derivation of positive probability the total charge is at least the size times a lower
bound of the charge on the productions of positive probability. Here the rows `Q` are nonnegative.
-/
theorem Derivation.mul_nodeCount_le_pathStat_of_prob_ne_zero (hQ : ∀ R p, 0 ≤ Q R p) {κ : ℝ}
    (hκ : ∀ R p, 0 < Q R p → κ ≤ ζ R p) {R : V} (τ : G.Derivation R) (hτ : τ.prob Q ≠ 0) :
    κ * nodeCount τ ≤ τ.pathStat ζ :=
  τ.mul_nodeCount_le_pathStat fun u hu =>
    hκ _ _ ((hQ _ _).lt_of_ne' (Derivation.row_ne_zero_of_prob_ne_zero hτ u hu))

/-- On a derivation of positive probability the total charge is at most the size times an upper
bound of the charge on the productions of positive probability. Here the rows `Q` are nonnegative.
-/
theorem Derivation.pathStat_le_mul_nodeCount_of_prob_ne_zero (hQ : ∀ R p, 0 ≤ Q R p) {K : ℝ}
    (hK : ∀ R p, 0 < Q R p → ζ R p ≤ K) {R : V} (τ : G.Derivation R) (hτ : τ.prob Q ≠ 0) :
    τ.pathStat ζ ≤ K * nodeCount τ :=
  τ.pathStat_le_mul_nodeCount fun u hu =>
    hK _ _ ((hQ _ _).lt_of_ne' (Derivation.row_ne_zero_of_prob_ne_zero hτ u hu))

/-- A charge is bounded, on the finitely many productions of the grammar. -/
theorem exists_charge_le (ζ : G.ProdFun) : ∃ K : ℝ, 0 < K ∧ ∀ R p, ζ R p ≤ K := by
  refine ⟨1 + ∑ R, ∑ p, |ζ R p|, by positivity, fun R p => ?_⟩
  have h1 := Finset.single_le_sum (f := fun p => |ζ R p|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ p)
  have h2 := Finset.single_le_sum (f := fun R => ∑ p, |ζ R p|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ R)
  linarith [le_abs_self (ζ R p)]

/-- A charge positive on the productions of positive probability is bounded below there by a
positive number. -/
theorem exists_pos_le_charge (hζ : ∀ R p, 0 < Q R p → 0 < ζ R p) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ R p, 0 < Q R p → κ ≤ ζ R p := by
  classical
  let s : Finset (Σ R : V, G.Production R) := Finset.univ.filter fun q => 0 < Q q.1 q.2
  rcases s.eq_empty_or_nonempty with hs | hs
  · refine ⟨1, one_pos, fun R p hp => ?_⟩
    have : (⟨R, p⟩ : Σ R : V, G.Production R) ∈ s := by simpa [s] using hp
    rw [hs] at this
    exact absurd this (Finset.notMem_empty _)
  · obtain ⟨q, hq, hmin⟩ := s.exists_min_image (fun q => ζ q.1 q.2) hs
    refine ⟨ζ q.1 q.2, hζ _ _ (Finset.mem_filter.1 hq).2, fun R p hp => hmin ⟨R, p⟩ ?_⟩
    simpa [s] using hp

/-- **The weighted transform at `t > 0` is bounded through the size**: its sum converges, and
`t κ Σ_τ Q(τ) e^{−t Γ^ζ(τ)} Γ^η(τ) ≤ K Σ_τ Q(τ) (1 − e^{−t κ |τ|})`, for `ζ ≥ κ > 0` and `η ≤ K` on
the productions of positive probability. Here `Q` is a proper law, `η` is nonnegative and `K ≥ 0`.
-/
theorem weightedTransform_le (hQ : G.IsProperLaw Q) (hη : ∀ R p, 0 ≤ η R p) {κ K : ℝ} (hκ : 0 < κ)
    (hK : 0 ≤ K) (h1 : ∀ R p, 0 < Q R p → κ ≤ ζ R p) (h2 : ∀ R p, 0 < Q R p → η R p ≤ K)
    (ht : 0 < t) (R : V) :
    Summable (fun τ : G.Derivation R =>
      τ.prob Q * Real.exp (-(t * τ.pathStat ζ)) * τ.pathStat η) ∧
    t * κ * G.weightedTransform Q ζ η t R ≤
      K * ∑' τ : G.Derivation R, τ.prob Q * (1 - Real.exp (-(t * κ)) ^ nodeCount τ) := by
  have hsum : Summable fun τ : G.Derivation R => τ.prob Q :=
    (ENNReal.summable_toReal (f := fun τ : G.Derivation R => ENNReal.ofReal (τ.prob Q)) (by
      rw [tsum_ofReal_prob_eq_ofReal_extinctionVector hQ R]; exact ENNReal.ofReal_ne_top)).congr
      fun τ => ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 τ)
  have hx : Real.exp (-(t * κ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hsum' : Summable fun τ : G.Derivation R =>
      τ.prob Q * (1 - Real.exp (-(t * κ)) ^ nodeCount τ) := by
    refine hsum.of_nonneg_of_le (fun τ => mul_nonneg (Derivation.prob_nonneg hQ.1 τ)
      (sub_nonneg.2 (pow_le_one₀ (Real.exp_pos _).le hx))) fun τ => ?_
    exact mul_le_of_le_one_right (Derivation.prob_nonneg hQ.1 τ)
      (sub_le_self _ (pow_nonneg (Real.exp_pos _).le _))
  have hle : ∀ τ : G.Derivation R,
      t * κ * (τ.prob Q * Real.exp (-(t * τ.pathStat ζ)) * τ.pathStat η) ≤
        K * (τ.prob Q * (1 - Real.exp (-(t * κ)) ^ nodeCount τ)) := fun τ => by
    rcases eq_or_ne (τ.prob Q) 0 with h0 | h0
    · simp [h0]
    have hp := Derivation.prob_nonneg hQ.1 τ
    have a1 := τ.mul_nodeCount_le_pathStat_of_prob_ne_zero hQ.1 h1 h0
    have a2 := τ.pathStat_le_mul_nodeCount_of_prob_ne_zero hQ.1 h2 h0
    have hn : (0 : ℝ) ≤ nodeCount τ := Nat.cast_nonneg _
    set u : ℝ := t * κ * nodeCount τ with hu
    have hu0 : 0 ≤ u := by positivity
    have b1 : Real.exp (-(t * τ.pathStat ζ)) ≤ Real.exp (-u) :=
      Real.exp_le_exp.2 (by rw [hu]; nlinarith)
    have b2 : u * Real.exp (-u) ≤ 1 - Real.exp (-u) := by
      have h3 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.add_one_le_exp u, Real.exp_pos (-u)]
    have b3 : Real.exp (-(t * κ)) ^ nodeCount τ = Real.exp (-u) := by
      rw [← Real.exp_nat_mul]
      congr 1
      rw [hu]
      ring
    rw [b3]
    calc t * κ * (τ.prob Q * Real.exp (-(t * τ.pathStat ζ)) * τ.pathStat η)
        ≤ t * κ * (τ.prob Q * Real.exp (-u) * (K * nodeCount τ)) := by
          have := mul_le_mul b1 a2 (ChargeStatistic.pathStat_nonneg hη τ) (Real.exp_pos _).le
          have h3 := mul_le_mul_of_nonneg_left this (mul_nonneg (mul_nonneg ht.le hκ.le) hp)
          linarith
      _ = K * (τ.prob Q * (u * Real.exp (-u))) := by rw [hu]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2 hp) hK
  have hs : Summable fun τ : G.Derivation R =>
      τ.prob Q * Real.exp (-(t * τ.pathStat ζ)) * τ.pathStat η := by
    have h3 : Summable fun τ : G.Derivation R =>
        t * κ * (τ.prob Q * Real.exp (-(t * τ.pathStat ζ)) * τ.pathStat η) :=
      (hsum'.mul_left K).of_nonneg_of_le (fun τ => mul_nonneg (mul_nonneg ht.le hκ.le)
        (mul_nonneg (mul_nonneg (Derivation.prob_nonneg hQ.1 τ) (Real.exp_pos _).le)
          (ChargeStatistic.pathStat_nonneg hη τ))) hle
    exact (summable_mul_left_iff (mul_pos ht hκ).ne').1 h3
  refine ⟨hs, ?_⟩
  rw [weightedTransform, ← tsum_mul_left, ← tsum_mul_left]
  exact (hs.mul_left _).tsum_le_tsum hle (hsum'.mul_left K)

/-- The charge-weighted sums of the charge tilt weights are finite at `t > 0`, for a charge `ζ`
positive on the productions of positive probability. Here `Q` is a proper law and `η` is
nonnegative. -/
theorem chargeTotal_chargeTiltWeights_ne_top (hQ : G.IsProperLaw Q) (hη : ∀ R p, 0 ≤ η R p)
    (hζ : ∀ R p, 0 < Q R p → 0 < ζ R p) (ht : 0 < t) (R : V) :
    chargeTotal (G.chargeTiltWeights Q ζ t) η R ≠ ⊤ := by
  obtain ⟨κ, hκ, h1⟩ := exists_pos_le_charge hζ
  obtain ⟨K, hK, h2⟩ := exists_charge_le η
  have h := (weightedTransform_le hQ hη hκ hK.le h1 (fun R p _ => h2 R p) ht R).1
  have hn := chargeTiltWeights_nonneg (ζ := ζ) hQ.1 t
  refine ne_top_of_le_ne_top h.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun τ => ?_)
  rw [← ENNReal.ofReal_mul (Derivation.prob_nonneg hn τ), prob_chargeTiltWeights]

/-- **The root split of the weighted transform.** Here `Q` is a proper law, `ζ` and `η` are
nonnegative, `ζ` is positive on the productions of positive probability and `t > 0`. -/
theorem weightedTransform_eq (hQ : G.IsProperLaw Q) (hζ0 : ∀ R p, 0 ≤ ζ R p)
    (hζ : ∀ R p, 0 < Q R p → 0 < ζ R p) (hη : ∀ R p, 0 ≤ η R p) (ht : 0 < t) (R : V) :
    G.weightedTransform Q ζ η t R = ∑ p : G.Production R, Q R p * Real.exp (-(t * ζ R p)) *
      (∏ S, G.chargeTransform Q ζ t S ^ G.mult R p S) * (η R p + ∑ S, (G.mult R p S : ℝ) *
        (G.weightedTransform Q ζ η t S / G.chargeTransform Q ζ t S)) := by
  simp only [weightedTransform_eq_toReal hQ.1 hη, chargeTransform_eq_toReal hQ.1]
  exact toReal_chargeTotal_eq (chargeTiltWeights_nonneg hQ.1 t) hη
    (treeTotal_chargeTiltWeights_ne_top hQ hζ0 ht.le)
    (chargeTotal_chargeTiltWeights_ne_top hQ hη hζ ht) R

/-- **The expected charges along the tilt by a charge.** At a proper law `Q`, a charge `ζ` positive
on the productions of positive probability, and `t > 0`, the expected charge at `η` of the law named
by the charge tilt weights is `Σ_τ Q(τ) e^{−t Γ^ζ(τ)} Γ^η(τ) / Σ_τ Q(τ) e^{−t Γ^ζ(τ)}`. Here `ζ` and
`η` are nonnegative. -/
theorem expectedCharge_namedRows_chargeTiltWeights [DecidableEq V] (hQ : G.IsProperLaw Q)
    (hζ0 : ∀ R p, 0 ≤ ζ R p) (hζ : ∀ R p, 0 < Q R p → 0 < ζ R p) (hη : ∀ R p, 0 ≤ η R p)
    (ht : 0 < t) (R : V) :
    G.expectedCharge η (G.namedRows (G.chargeTiltWeights Q ζ t)) R =
      G.weightedTransform Q ζ η t R / G.chargeTransform Q ζ t R := by
  rw [expectedCharge_namedRows (chargeTiltWeights_nonneg hQ.1 t) hη
    (treeTotal_chargeTiltWeights_ne_top hQ hζ0 ht.le)
    (chargeTotal_chargeTiltWeights_ne_top hQ (fun _ _ => zero_le_one) hζ ht)
    (chargeTotal_chargeTiltWeights_ne_top hQ hη hζ ht), weightedTransform_eq_toReal hQ.1 hη,
    chargeTransform_eq_toReal hQ.1]

/-- **At the unit charge the charge tilt weights name the size tilt** at `x = e^{−t}`. -/
theorem sizeTiltRows_exp_eq (Q : G.ProdFun) (t : ℝ) :
    G.sizeTiltRows Q (Real.exp (-t)) = G.namedRows (G.chargeTiltWeights Q 1 t) := by
  rw [sizeTiltRows_eq_namedRows Q (Real.exp_pos _).le]
  congr 1
  funext R p
  simp [chargeTiltWeights, mul_comm]

end PricedGrammars.Skeleton
