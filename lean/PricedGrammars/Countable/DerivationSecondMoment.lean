/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw
import PricedGrammars.Classical.Analysis.ENNRealCoordinateSums
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.Countable.Finishing

/-!
# The second moment of the accumulated charge over the finite derivations

For a law `Q` on a countable skeleton, a charge `γ` and a rule `R` from which the law finishes, the
mean square of the accumulated charge `Γ(τ) = Σ_{u ∈ τ} γ(p_u)` over the finite derivations from
`R` is the potential under the mean matrix of a second-moment source:
`Σ_τ Q(τ)·Γ(τ)² = Σ_n (M_Q^n s₂)(R)`, with `s₂ = chargeSqPerNode γ Q Γ̄^γ_Q` built from the
expected charges. At a node with production `p` the source collects `γ(p)²`, twice `γ(p)` times
the children's expected charges, and the products of the expected charges over the ordered pairs of
distinct children. The theorem mirrors the first-moment theorem
`CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_eq`.

## Main definitions

* `CountableSkeleton.chargeSqPerNode` — the second-moment source at a vector of first moments.

## Main results

* `CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_sq_eq` — the equality where the law
  finishes (`q(R) = 1`); any charge.
* `CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_sq_le` — the inequality at every rule.
* `CountableSkeleton.tsum_prod_mul_accumulatedCharge_sq_node` — the node expansion under a product
  weight on the children.
* `CountableSkeleton.sum_ref_offDiag` — ordered pairs of distinct references as counts.

## Modeling decisions

* Values lie in `[0, ∞]`; nothing is asserted finite. The source takes the first moments as a
  parameter `y`; the theorem uses `y = Γ̄^γ_Q` (`CountableSkeleton.expectedCharge`).
* Pairs of distinct children are counted as ordered pairs, `c_p(S)(c_p(S') - [S = S'])` for the
  rules `S, S'`.

## Scope

* The equality is stated only from a rule where the law finishes; elsewhere only the inequality.
* Higher moments are not treated.

## Tags

countable skeleton, derivation, accumulated charge, second moment, potential, mean matrix
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

open Classical in
/-- **Ordered pairs of distinct references**: the sum over the ordered pairs of distinct references
of a production of `g` at both types is `Σ_{S, S'} c_p(S)(c_p(S') - [S = S'])·g(S)·g(S')`. -/
theorem sum_ref_offDiag {R : V} (p : G.Production R) (g : V → ℝ≥0∞) :
    ∑ x : (Σ S : (G.mult R p).support, Fin (G.mult R p S)),
        ∑ y ∈ Finset.univ.erase x, g x.1 * g y.1 =
      ∑ S ∈ (G.mult R p).support, ∑ S' ∈ (G.mult R p).support,
        ((G.mult R p S * (G.mult R p S' - if S = S' then 1 else 0) : ℕ) : ℝ≥0∞) * g S * g S' := by
  have h1 : ∀ x : (Σ S : (G.mult R p).support, Fin (G.mult R p S)),
      ∑ y ∈ Finset.univ.erase x, g x.1 * g y.1 =
        ∑ y, if y = x then 0 else g x.1 * g y.1 := by
    intro x
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), if_pos rfl, add_zero]
    exact Finset.sum_congr rfl fun y hy => (if_neg (Finset.ne_of_mem_erase hy)).symm
  simp_rw [h1]
  rw [← Finset.sum_coe_sort (G.mult R p).support]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_coe_sort (G.mult R p).support]
  simp_rw [Fintype.sum_sigma]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S' _ => ?_
  by_cases hSS : S = S'
  · subst hSS
    simp only [if_true]
    have : ∀ i : Fin (G.mult R p S), ∑ j : Fin (G.mult R p S),
        (if (⟨S, j⟩ : Σ S : (G.mult R p).support, Fin (G.mult R p S)) = ⟨S, i⟩ then 0
          else g S * g S) = ((G.mult R p S - 1 : ℕ) : ℝ≥0∞) * (g S * g S) := by
      intro i
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      congr 2
      rw [Finset.filter_ne' Finset.univ i, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun i _ => this i]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · have hne : ∀ (i : Fin (G.mult R p S)) (j : Fin (G.mult R p S')),
        (⟨S', j⟩ : Σ S : (G.mult R p).support, Fin (G.mult R p S)) ≠ ⟨S, i⟩ := by
      intro i j h
      exact hSS (congrArg Sigma.fst h).symm
    simp only [hne, if_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Subtype.coe_ne_coe.2 hSS, if_false, Nat.sub_zero]
    push_cast
    ring

open Classical in
/-- **The second-moment source** of a charge `γ` at a row function `Q` and a vector `y`: at `R`,
the row average over the drawn production `p` of
`γ(p)² + 2γ(p)·Σ_S c_p(S) y(S) + Σ_{S, S'} c_p(S)(c_p(S') - [S = S'])·y(S)·y(S')`, the part of the
mean squared accumulated charge contributed at the root when the children carry first moments
`y`. -/
def chargeSqPerNode (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (y : V → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' p, Q R p * ((γ R p : ℝ≥0∞) ^ 2 +
    2 * γ R p * ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * y S +
    ∑ S ∈ (G.mult R p).support, ∑ S' ∈ (G.mult R p).support,
      ((G.mult R p S * (G.mult R p S' - if S = S' then 1 else 0) : ℕ) : ℝ≥0∞) * y S * y S')

open Classical in
/-- **The node expansion of the squared accumulated charge** under a product weight on the
children: an identity for every weight `w`. -/
theorem tsum_prod_mul_accumulatedCharge_sq_node (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    (p : G.Production R) (w : ∀ S, G.Derivation S → ℝ≥0∞) :
    ∑' c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S), G.Derivation x.1.1),
        (∏ x, w x.1.1 (c x)) *
          (Derivation.node p ((G.childrenEquiv p).symm c)).accumulatedCharge γ ^ 2 =
      (∑' c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S), G.Derivation x.1.1),
          ∏ x, w x.1.1 (c x)) * (γ R p : ℝ≥0∞) ^ 2 +
        2 * γ R p * ∑' c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S),
          G.Derivation x.1.1), (∏ x, w x.1.1 (c x)) * ∑ x, (c x).accumulatedCharge γ +
        ∑' c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S), G.Derivation x.1.1),
          (∏ x, w x.1.1 (c x)) * ∑ x, (c x).accumulatedCharge γ ^ 2 +
        ∑' c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S), G.Derivation x.1.1),
          (∏ x, w x.1.1 (c x)) * ∑ x, ∑ y ∈ Finset.univ.erase x,
            (c x).accumulatedCharge γ * (c y).accumulatedCharge γ := by
  simp_rw [Derivation.accumulatedCharge_node_eq_sum_ref, Equiv.apply_symm_apply,
    ENNReal.add_sum_sq_eq, mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right]
  congr 2
  rw [← ENNReal.tsum_mul_left]
  congr 1
  exact tsum_congr fun c => by ring

open Classical in
/-- The second-moment source at `z` plus the mean matrix acting on `y`, as one row average. -/
theorem chargeSqPerNode_add_meanMatrix_smul_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (z y : V → ℝ≥0∞) (R : V) :
    G.chargeSqPerNode γ Q z R + (G.meanMatrix Q • y) R =
      ∑' p, Q R p * (((γ R p : ℝ≥0∞) ^ 2 +
        2 * γ R p * ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * z S +
        ∑ S ∈ (G.mult R p).support, ∑ S' ∈ (G.mult R p).support,
          ((G.mult R p S * (G.mult R p S' - if S = S' then 1 else 0) : ℕ) : ℝ≥0∞) * z S * z S') +
        ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * y S) := by
  rw [chargeSqPerNode, meanMatrix_smul_apply, ← ENNReal.tsum_add]
  simp only [mul_add]

open Classical in
/-- **The mean squared accumulated charge over the finite derivations is at most the potential of
the second-moment source**, for a law, every charge and every rule. -/
theorem tsum_derivMass_mul_accumulatedCharge_sq_le (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) (R : V) :
    ∑' τ : G.Derivation R, G.derivMass Q.rows τ * τ.accumulatedCharge γ ^ 2 ≤
      (G.meanMatrix Q.rows).potential
        (G.chargeSqPerNode γ Q.rows (G.expectedCharge γ Q.rows)) R := by
  set Γ := G.expectedCharge γ Q.rows with hΓ
  set Pot := (G.meanMatrix Q.rows).potential (G.chargeSqPerNode γ Q.rows Γ) with hPotdef
  have hPot : ∀ S, Pot S = G.chargeSqPerNode γ Q.rows Γ S + (G.meanMatrix Q.rows • Pot) S :=
    fun S => congrFun (NonnegKernel.potential_eq _ _) S
  have key : ∀ (n : ℕ) (S : V), ∑' τ : G.Derivation S,
      (if τ.height ≤ n then G.derivMass Q.rows τ * τ.accumulatedCharge γ ^ 2 else 0) ≤ Pot S := by
    intro n
    induction n with
    | zero =>
      intro S
      rw [ENNReal.tsum_eq_zero.mpr fun τ => if_neg (Nat.not_le.mpr τ.one_le_height)]
      exact zero_le
    | succ n ih =>
      intro S
      set w : ∀ T, G.Derivation T → ℝ≥0∞ :=
        fun T τ => if τ.height ≤ n then G.derivMass Q.rows τ else 0 with hw
      have hw1 : ∀ T, ∑' τ, w T τ ≤ 1 := fun T => by
        rw [hw, tsum_ite_height_le_derivMass]
        exact (iterate_generatingMap_zero_le Q.rows n T).trans (extinctionVector_le_one Q T)
      have hwF : ∀ T, ∑' τ, w T τ * τ.accumulatedCharge γ ≤ Γ T := fun T =>
        (ENNReal.tsum_le_tsum fun τ => by
          simp only [hw]; split_ifs <;> simp).trans
          (tsum_derivMass_mul_accumulatedCharge_le γ (extinctionVector_le_one Q) T)
      have hwK : ∀ T, ∑' τ, w T τ * τ.accumulatedCharge γ ^ 2 ≤ Pot T := fun T =>
        le_trans (le_of_eq (tsum_congr fun τ => by simp only [hw]; split_ifs <;> simp)) (ih T)
      rw [tsum_derivation_eq, hPot S, chargeSqPerNode_add_meanMatrix_smul_apply]
      refine ENNReal.tsum_le_tsum fun p => ?_
      have hterm : ∀ c : (∀ x : Σ T : (G.mult S p).support, Fin (G.mult S p T),
          G.Derivation x.1.1),
          (if (Derivation.node p ((G.childrenEquiv p).symm c)).height ≤ n + 1 then
            G.derivMass Q.rows (.node p ((G.childrenEquiv p).symm c)) *
              (Derivation.node p ((G.childrenEquiv p).symm c)).accumulatedCharge γ ^ 2
            else 0) =
          Q.rows S p * ((∏ x, w x.1.1 (c x)) *
            (Derivation.node p ((G.childrenEquiv p).symm c)).accumulatedCharge γ ^ 2) := by
        intro c
        rw [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply, mul_assoc]
        by_cases h : ∀ x, (c x).height ≤ n
        · rw [if_pos ((height_node_le_succ_iff p _ n).mpr (by simpa using h))]
          congr 2
          exact Finset.prod_congr rfl fun x _ => (if_pos (h x)).symm
        · obtain ⟨x, hx⟩ := not_forall.mp h
          rw [if_neg fun hle => hx (by simpa using (height_node_le_succ_iff p _ n).mp hle x),
            Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx), zero_mul, mul_zero]
      simp only [hterm]
      rw [ENNReal.tsum_mul_left]
      refine mul_le_mul' le_rfl ?_
      rw [tsum_prod_mul_accumulatedCharge_sq_node]
      have h0 : (∑' c : (∀ x : Σ T : (G.mult S p).support, Fin (G.mult S p T),
          G.Derivation x.1.1), ∏ x, w x.1.1 (c x)) ≤ 1 :=
        (ENNReal.tsum_pi_prod_le (β := fun x : Σ T : (G.mult S p).support,
          Fin (G.mult S p T) => G.Derivation x.1.1) fun x τ => w x.1.1 τ).trans
          (Finset.prod_le_one' fun x _ => hw1 x.1.1)
      have h1 := (ENNReal.tsum_pi_prod_mul_sum_le (β := fun x : Σ T : (G.mult S p).support,
          Fin (G.mult S p T) => G.Derivation x.1.1) (fun x τ => w x.1.1 τ)
          (fun _ τ => τ.accumulatedCharge γ) fun x => hw1 x.1.1).trans
        (Finset.sum_le_sum fun x _ => hwF x.1.1)
      have h2 := (ENNReal.tsum_pi_prod_mul_sum_le (β := fun x : Σ T : (G.mult S p).support,
          Fin (G.mult S p T) => G.Derivation x.1.1) (fun x τ => w x.1.1 τ)
          (fun _ τ => τ.accumulatedCharge γ ^ 2) fun x => hw1 x.1.1).trans
        (Finset.sum_le_sum fun x _ => hwK x.1.1)
      have h3 := (ENNReal.tsum_pi_prod_mul_sum_offDiag_le (β := fun x : Σ T : (G.mult S p).support,
          Fin (G.mult S p T) => G.Derivation x.1.1) (fun x τ => w x.1.1 τ)
          (fun _ τ => τ.accumulatedCharge γ) (fun _ τ => τ.accumulatedCharge γ)
          fun x => hw1 x.1.1).trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            mul_le_mul' (hwF x.1.1) (hwF y.1.1))
      rw [sum_ref p Γ] at h1
      rw [sum_ref p Pot] at h2
      rw [sum_ref_offDiag p Γ] at h3
      calc _ ≤ 1 * (γ S p : ℝ≥0∞) ^ 2 +
            2 * γ S p * ∑ T ∈ (G.mult S p).support, (G.mult S p T : ℝ≥0∞) * Γ T +
            ∑ T ∈ (G.mult S p).support, (G.mult S p T : ℝ≥0∞) * Pot T +
            ∑ T ∈ (G.mult S p).support, ∑ T' ∈ (G.mult S p).support,
              ((G.mult S p T * (G.mult S p T' - if T = T' then 1 else 0) : ℕ) : ℝ≥0∞) *
                Γ T * Γ T' := by gcongr
        _ = _ := by ring
  rw [tsum_eq_iSup_tsum_ite_height_le]
  exact iSup_le fun n => key n R

open Classical in
/-- **Where the law finishes, the mean squared accumulated charge over the finite derivations is
the potential of the second-moment source**: for a law, a rule `R` with `q(R) = 1` and every
charge, `Σ_τ mass(τ)·Γ(τ)² = Σ_n (M_Q^n s₂)(R)`, where `s₂` is `chargeSqPerNode` at the expected
charges `Γ̄^γ_Q`. -/
theorem tsum_derivMass_mul_accumulatedCharge_sq_eq (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) {R : V} (hR : G.extinctionVector Q.rows R = 1) :
    ∑' τ : G.Derivation R, G.derivMass Q.rows τ * τ.accumulatedCharge γ ^ 2 =
      (G.meanMatrix Q.rows).potential
        (G.chargeSqPerNode γ Q.rows (G.expectedCharge γ Q.rows)) R := by
  set Γ := G.expectedCharge γ Q.rows with hΓ
  set Pot := (G.meanMatrix Q.rows).potential (G.chargeSqPerNode γ Q.rows Γ) with hPotdef
  set q := G.extinctionVector Q.rows with hq
  set K : V → ℝ≥0∞ := fun S => ∑' τ : G.Derivation S,
    G.derivMass Q.rows τ * τ.accumulatedCharge γ ^ 2 with hK
  have hKP : K ≤ Pot := fun S => tsum_derivMass_mul_accumulatedCharge_sq_le γ Q S
  -- the exact recursion at a finishing rule
  have hrec : ∀ S, q S = 1 →
      G.chargeSqPerNode γ Q.rows Γ S + (G.meanMatrix Q.rows • K) S = K S := by
    intro S hS
    rw [chargeSqPerNode_add_meanMatrix_smul_apply, hK]
    dsimp only
    rw [tsum_derivation_eq (G := G) S]
    refine tsum_congr fun p => ?_
    by_cases hp : Q.rows S p = 0
    · simp only [derivMass_node_eq_prod_ref, hp, zero_mul, tsum_zero]
    have hone : ∀ x : Σ T : (G.mult S p).support, Fin (G.mult S p T),
        ∑' τ : G.Derivation x.1.1, G.derivMass Q.rows τ = 1 := fun x => by
      rw [tsum_derivMass]
      exact extinctionVector_eq_one_of_mem_support Q hS hp x.1.2
    have hfin : ∀ T ∈ (G.mult S p).support, q T = 1 := fun T hT =>
      extinctionVector_eq_one_of_mem_support Q hS hp hT
    simp only [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply, mul_assoc]
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [tsum_prod_mul_accumulatedCharge_sq_node]
    have h0 : (∑' c : (∀ x : Σ T : (G.mult S p).support, Fin (G.mult S p T),
        G.Derivation x.1.1), ∏ x, G.derivMass Q.rows (c x)) = 1 := by
      rw [ENNReal.tsum_pi_prod (β := fun x : Σ T : (G.mult S p).support,
        Fin (G.mult S p T) => G.Derivation x.1.1) fun x τ => G.derivMass Q.rows τ]
      exact Finset.prod_eq_one fun x _ => hone x
    have hF : ∀ x : Σ T : (G.mult S p).support, Fin (G.mult S p T),
        ∑' τ : G.Derivation x.1.1, G.derivMass Q.rows τ * τ.accumulatedCharge γ = Γ x.1.1 :=
      fun x => tsum_derivMass_mul_accumulatedCharge_eq γ Q (hfin _ x.1.2)
    have h1 := ENNReal.tsum_pi_prod_mul_sum (β := fun x : Σ T : (G.mult S p).support,
      Fin (G.mult S p T) => G.Derivation x.1.1) (fun x τ => G.derivMass Q.rows τ)
      (fun _ τ => τ.accumulatedCharge γ) hone
    have h2 := ENNReal.tsum_pi_prod_mul_sum (β := fun x : Σ T : (G.mult S p).support,
      Fin (G.mult S p T) => G.Derivation x.1.1) (fun x τ => G.derivMass Q.rows τ)
      (fun _ τ => τ.accumulatedCharge γ ^ 2) hone
    have h3 := ENNReal.tsum_pi_prod_mul_sum_offDiag (β := fun x : Σ T : (G.mult S p).support,
      Fin (G.mult S p T) => G.Derivation x.1.1) (fun x τ => G.derivMass Q.rows τ)
      (fun _ τ => τ.accumulatedCharge γ) (fun _ τ => τ.accumulatedCharge γ) hone
    simp only [hF] at h1 h3
    rw [h0, h1, h2, h3, sum_ref p Γ, sum_ref_offDiag p Γ,
      sum_ref p (fun T => ∑' τ : G.Derivation T, G.derivMass Q.rows τ *
        τ.accumulatedCharge γ ^ 2)]
    simp only [mul_assoc, one_mul]
    ring
  -- the comparison vector
  set y : V → ℝ≥0∞ := fun S => if q S = 1 then K S else Pot S with hy
  have hyP : y ≤ Pot := fun S => by
    simp only [hy]
    split_ifs
    · exact hKP S
    · exact le_rfl
  have hsup : G.chargeSqPerNode γ Q.rows Γ + G.meanMatrix Q.rows • y ≤ y := by
    intro S
    by_cases hS : q S = 1
    · have hyS : y S = K S := if_pos hS
      rw [Pi.add_apply, hyS, ← hrec S hS, chargeSqPerNode_add_meanMatrix_smul_apply,
        chargeSqPerNode_add_meanMatrix_smul_apply]
      refine le_of_eq (tsum_congr fun p => ?_)
      by_cases hp : Q.rows S p = 0
      · rw [hp, zero_mul, zero_mul]
      · congr 2
        refine Finset.sum_congr rfl fun T hT => ?_
        simp only [hy]
        rw [if_pos (extinctionVector_eq_one_of_mem_support Q hS hp hT)]
    · have hyS : y S = Pot S := if_neg hS
      rw [hyS]
      calc (G.chargeSqPerNode γ Q.rows Γ + G.meanMatrix Q.rows • y) S
          ≤ (G.chargeSqPerNode γ Q.rows Γ + G.meanMatrix Q.rows • Pot) S :=
            add_le_add le_rfl (NonnegKernel.smul_mono_right _ hyP S)
        _ = Pot S := (congrFun (NonnegKernel.potential_eq _ _) S).symm
  refine le_antisymm (hKP R) ?_
  have h := NonnegKernel.potential_le_of_le _ hsup R
  simp only [hy, if_pos hR] at h
  exact h

end CountableSkeleton

end PricedGrammars

end
