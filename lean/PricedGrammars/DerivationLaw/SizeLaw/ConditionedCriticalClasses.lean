/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.ResidueCopy
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
import PricedGrammars.Classical.NonnegMatrix.Lumping
import PricedGrammars.Classical.NonnegMatrix.WalkDecomposition
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassBranching
import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassesMatrixComparison

/-!
# The critical classes that survive conditioning on finishing

At the modulus `1` the residue copy of a probabilistic polynomial system `𝔉` is `𝔉` conditioned on
finishing: above each `R` there is one pair `(R, j)`, its mass is the extinction probability `q_R`,
and where `q_R > 0` the monomial `k` has the coefficient `c_k Π_S q_S ^ e_k(S) / q_R`. Its critical
classes are exactly the critical classes of `𝔉` on which `q = 1`. At a rule with `q_R = 1` nothing
changes: the monomials of positive coefficient, their coefficients and the row of the mean matrix
are those of `𝔉`, and so are the rules it reaches.

## Main results

All for a probabilistic system.

* `MonotonePolySystem.isCriticalClass_residueCopy_one_iff` — `C` is critical for the residue copy at
  the modulus `1` exactly when it is critical for `𝔉` and `q = 1` on `C`.
* `MonotonePolySystem.extinctionProb_eq_one_of_reachable` — every rule reached from a rule with
  `q = 1` has `q = 1`.
* `MonotonePolySystem.meanMatrix_residueCopy_one_of_eq_one`,
  `MonotonePolySystem.reachable_residueCopy_one_iff` — the row of a rule with `q = 1`, and the rules
  it reaches, are unchanged.

## Modeling decisions

* The residue copy at the modulus `1` lives on `V × ZMod 1`. A set of rules `C : Set V` is read as
  `Prod.fst ⁻¹' C`; every set of pairs has this form (`Set.exists_eq_preimage_fst_zmod_one`).
* The residue of a pair is a variable `j : ZMod 1`, so that no statement depends on how the one
  element of `ZMod 1` is written.
* No extinction probability is asked to be positive.

## Scope

* The classes of the residue copy that are not critical are not described.
* The residue copy at other moduli is not treated here.

## Tags

polynomial system, extinction probability, conditioning on extinction, critical class
-/

@[expose] public section

open Matrix PricedGrammars PricedGrammars.DepthTail

noncomputable section

namespace Matrix

/-- Let `A`, `B` be nonnegative matrices, `f` a map of their indices and `P` a property such that
every positive entry `A a b` with `P a` has `P b` and a positive entry `B (f a) (f b)`. If `x` has
`P` and reaches `y` along `A`, then `y` has `P` and `f x` reaches `f y` along `B`. -/
theorem Reachable.map_of_forall_apply_pos {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j) (f : m → n) {P : m → Prop}
    (h : ∀ a b, P a → 0 < A a b → P b ∧ 0 < B (f a) (f b)) {x y : m} (hx : P x)
    (hxy : Reachable A x y) : P y ∧ Reachable B (f x) (f y) := by
  obtain ⟨k, hk, hk'⟩ := hxy
  obtain ⟨b, h0, hm, hb⟩ := exists_walk hA k x y hk'
  have hP : ∀ i ≤ k, P (b i) := fun i => by
    induction i with
    | zero => exact fun _ => h0 ▸ hx
    | succ i ih => exact fun hi => (h _ _ (ih (by omega)) (hb i (by omega))).1
  have h1 := pow_apply_pos_of_walk (w := fun i => f (b i)) hB
    (fun i hi => (h _ _ (hP i (Nat.le_of_lt hi)) (hb i hi)).2) k 0 (Nat.zero_add k).le
  rw [Nat.zero_add] at h1
  exact ⟨hm ▸ hP k le_rfl, k, hk, by simpa only [h0, hm] using h1⟩

end Matrix

namespace MonotonePolySystem

universe u v

variable {V : Type u} [Fintype V] {F : MonotonePolySystem.{u, v} V}

omit [Fintype V] in
/-- A set of pairs over the one residue modulo `1` is the preimage of a set of rules. -/
theorem _root_.Set.exists_eq_preimage_fst_zmod_one (E : Set (V × ZMod 1)) :
    ∃ C : Set V, E = Prod.fst ⁻¹' C := by
  refine ⟨Prod.fst '' E, Set.ext fun x => ⟨fun h => ⟨x, h, rfl⟩, ?_⟩⟩
  rintro ⟨y, hy, h⟩
  rwa [show x = y from Prod.ext h.symm (Subsingleton.elim _ _)]

/-! ### The residue copy at the modulus one -/

/-- For a probabilistic system the mass at the modulus `1` is the extinction probability. -/
theorem residueMass_one (hF : F.IsProbabilistic) (R : V) (j : ZMod 1) :
    F.residueMass 1 R j = F.extinctionProb R := by
  rw [← tsum_treeCoeff_eq_extinctionProb hF, residueMass]
  exact tsum_congr fun n => if_pos (Subsingleton.elim _ _)

/-- The coefficients of the residue copy at the modulus `1`: for a probabilistic system the monomial
`k` has the coefficient `c_k Π_S q_S ^ e_k(S) / q_R`, which is `0` at `q_R = 0`. -/
theorem coeff_residueCopy_one (hF : F.IsProbabilistic) (R : V) (k : F.Monomial R)
    (α : F.Slot R k → ZMod 1) (j : ZMod 1) (h : 1 + ∑ z, α z = j) :
    (F.residueCopy 1).coeff (R, j) (some ⟨⟨k, α⟩, h⟩) =
      F.coeff R k * (∏ S, F.extinctionProb S ^ F.exponent R k S) / F.extinctionProb R := by
  rw [coeff_residueCopy_some, residueMass_one hF, prod_pow_exponent_eq_prod_slot]
  simp only [residueMass_one hF]

/-- The exponents of the residue copy at the modulus `1` are those of the system. -/
theorem exponent_residueCopy_one (R : V) (k : F.Monomial R) (α : F.Slot R k → ZMod 1) (j : ZMod 1)
    (h : 1 + ∑ z, α z = j) (S : V) (i : ZMod 1) :
    (F.residueCopy 1).exponent (R, j) (some ⟨⟨k, α⟩, h⟩) (S, i) = F.exponent R k S := by
  classical
  have hi : ∀ z, α z = i := fun z => Subsingleton.elim _ _
  simp only [residueCopy, Prod.mk.injEq, hi, and_true, Fintype.sum_sigma]
  simp [apply_ite Finset.card]

/-- The product of the extinction probabilities over a monomial is nonnegative. -/
theorem prod_extinctionProb_pow_nonneg (F : MonotonePolySystem.{u, v} V) (R : V)
    (k : F.Monomial R) : 0 ≤ ∏ S, F.extinctionProb S ^ F.exponent R k S :=
  Finset.prod_nonneg fun S _ => pow_nonneg (F.extinctionProb_nonneg S) _

/-- For a probabilistic system the product of the extinction probabilities over a monomial is at
most one. -/
theorem prod_extinctionProb_pow_le_one (F : MonotonePolySystem.{u, v} V) (hF : F.IsProbabilistic)
    (R : V) (k : F.Monomial R) : ∏ S, F.extinctionProb S ^ F.exponent R k S ≤ 1 :=
  Finset.prod_le_one (fun S _ => pow_nonneg (F.extinctionProb_nonneg S) _) fun S _ =>
    pow_le_one₀ (F.extinctionProb_nonneg S) (F.extinctionProb_le_one hF S)

/-- The mean matrix `M` of the residue copy at the modulus `1` of a probabilistic system:
`q_R M(R, S) = Σ_k c_k e_k(S) Π_T q_T ^ e_k(T)`. -/
theorem extinctionProb_mul_meanMatrix_residueCopy_one (hF : F.IsProbabilistic) (R S : V)
    (j i : ZMod 1) :
    F.extinctionProb R * (F.residueCopy 1).meanMatrix (R, j) (S, i) =
      ∑ k, F.coeff R k * F.exponent R k S * ∏ T, F.extinctionProb T ^ F.exponent R k T := by
  have hP := F.evalReal_extinctionProb hF
  have hsum : (F.residueCopy 1).meanMatrix (R, j) (S, i) =
      ∑ k, F.coeff R k * (∏ T, F.extinctionProb T ^ F.exponent R k T) / F.extinctionProb R *
        F.exponent R k S := by
    simp only [meanMatrix, of_apply]
    have hmem : ∀ κ : (F.residueCopy 1).Monomial (R, j), κ ∈ Finset.univ := Finset.mem_univ
    refine (Finset.sum_of_injOn (fun k => some ⟨⟨k, fun _ => 0⟩, Subsingleton.elim _ _⟩)
      (fun k _ k' _ h => congrArg (fun a => a.1.1) (Option.some.inj h))
      (fun _ _ => Finset.mem_coe.2 (hmem _)) (fun κ _ hκ => ?_) fun k _ => ?_).symm
    · rcases κ with _ | ⟨⟨k, α⟩, hα⟩
      · rw [exponent_residueCopy_none, Nat.cast_zero, mul_zero]
      · refine absurd ⟨k, Finset.mem_coe.2 (Finset.mem_univ k), ?_⟩ hκ
        exact congrArg some (Subtype.ext (Sigma.ext rfl
          (heq_of_eq (funext fun _ => Subsingleton.elim _ _))))
    · rw [coeff_residueCopy_one hF, exponent_residueCopy_one]
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases (F.extinctionProb_nonneg R).eq_or_lt with h0 | h0
  · have h1 : ∑ k, F.coeff R k * ∏ T, F.extinctionProb T ^ F.exponent R k T = 0 :=
      (congrFun hP R).trans h0.symm
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (F.coeff_nonneg R k)
      (F.prod_extinctionProb_pow_nonneg R k)).1 h1 k (Finset.mem_univ k)
    rw [← h0, zero_mul, mul_right_comm, h2, zero_mul]
  · field_simp

/-- For a probabilistic system a reference of the residue copy at the modulus `1` is a reference of
the system. -/
theorem meanMatrix_pos_of_meanMatrix_residueCopy_one_pos (hF : F.IsProbabilistic) {R S : V}
    {j i : ZMod 1} (h : 0 < (F.residueCopy 1).meanMatrix (R, j) (S, i)) :
    0 < F.meanMatrix R S := by
  obtain ⟨κ, hκ, he⟩ := (meanMatrix_pos_iff _ _ _).1 h
  rcases κ with _ | ⟨⟨k, α⟩, hα⟩
  · rw [exponent_residueCopy_none] at he
    exact absurd he (lt_irrefl 0)
  · rw [exponent_residueCopy_one] at he
    rw [coeff_residueCopy_one hF] at hκ
    refine (F.meanMatrix_pos_iff R S).2 ⟨k, (F.coeff_nonneg R k).lt_of_ne fun h0 => ?_, he⟩
    rw [← h0, zero_mul, zero_div] at hκ
    exact lt_irrefl 0 hκ

/-! ### Rules that finish with probability one -/

/-- For a probabilistic system, at a rule with `q_R = 1` every monomial of positive coefficient
refers only to rules with `q = 1`: the product of their extinction probabilities is one. -/
theorem prod_extinctionProb_pow_eq_one (hF : F.IsProbabilistic) {R : V}
    (hR : F.extinctionProb R = 1) {k : F.Monomial R} (hk : 0 < F.coeff R k) :
    ∏ S, F.extinctionProb S ^ F.exponent R k S = 1 := by
  have h1 : ∑ k, F.coeff R k * (1 - ∏ T, F.extinctionProb T ^ F.exponent R k T) = 0 := by
    have h2 : ∑ k, F.coeff R k * ∏ T, F.extinctionProb T ^ F.exponent R k T = 1 :=
      (congrFun (F.evalReal_extinctionProb hF) R).trans hR
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h2, F.isProbabilistic_iff.1 hF R, sub_self]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (F.coeff_nonneg R k)
    (sub_nonneg.2 (F.prod_extinctionProb_pow_le_one hF R k))).1 h1 k (Finset.mem_univ k)
  linarith [(mul_eq_zero.1 h3).resolve_left hk.ne']

/-- For a probabilistic system a rule referenced by a rule with `q = 1` has `q = 1`. -/
theorem extinctionProb_eq_one_of_meanMatrix_pos (hF : F.IsProbabilistic) {R S : V}
    (hR : F.extinctionProb R = 1) (h : 0 < F.meanMatrix R S) : F.extinctionProb S = 1 := by
  classical
  obtain ⟨k, hk, he⟩ := (F.meanMatrix_pos_iff R S).1 h
  have h1 := prod_extinctionProb_pow_eq_one hF hR hk
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ S)] at h1
  have h2 : F.extinctionProb S ^ F.exponent R k S ≤ F.extinctionProb S :=
    pow_le_of_le_one (F.extinctionProb_nonneg S) (F.extinctionProb_le_one hF S) he.ne'
  have h3 : ∏ T ∈ Finset.univ.erase S, F.extinctionProb T ^ F.exponent R k T ≤ 1 :=
    Finset.prod_le_one (fun T _ => pow_nonneg (F.extinctionProb_nonneg T) _) fun T _ =>
      pow_le_one₀ (F.extinctionProb_nonneg T) (F.extinctionProb_le_one hF T)
  have h4 := mul_le_of_le_one_right (pow_nonneg (F.extinctionProb_nonneg S) (F.exponent R k S)) h3
  exact le_antisymm (F.extinctionProb_le_one hF S) (h1 ▸ h4.trans h2)

/-- For a probabilistic system, at a rule with `q_R = 1` every monomial keeps its coefficient in the
residue copy at the modulus `1`; so the monomials of positive coefficient are the same. -/
theorem coeff_residueCopy_one_of_eq_one (hF : F.IsProbabilistic) {R : V}
    (hR : F.extinctionProb R = 1) (k : F.Monomial R) (α : F.Slot R k → ZMod 1) (j : ZMod 1)
    (h : 1 + ∑ z, α z = j) :
    (F.residueCopy 1).coeff (R, j) (some ⟨⟨k, α⟩, h⟩) = F.coeff R k := by
  rw [coeff_residueCopy_one hF, hR, div_one]
  rcases (F.coeff_nonneg R k).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  · rw [prod_extinctionProb_pow_eq_one hF hR h0, mul_one]

/-- For a probabilistic system, at a rule with `q_R = 1` the dummy monomial of the residue copy at
the modulus `1` has coefficient zero. -/
theorem coeff_residueCopy_one_none_of_eq_one (hF : F.IsProbabilistic) {R : V}
    (hR : F.extinctionProb R = 1) (j : ZMod 1) :
    (F.residueCopy 1).coeff (R, j) none = 0 := by
  rw [coeff_residueCopy_none, residueMass_one hF, hR, if_neg one_ne_zero]

/-- For a probabilistic system the row of a rule with `q_R = 1` in the mean matrix is unchanged in
the residue copy at the modulus `1`. -/
theorem meanMatrix_residueCopy_one_of_eq_one (hF : F.IsProbabilistic) {R : V}
    (hR : F.extinctionProb R = 1) (S : V) (j i : ZMod 1) :
    (F.residueCopy 1).meanMatrix (R, j) (S, i) = F.meanMatrix R S := by
  have h := extinctionProb_mul_meanMatrix_residueCopy_one hF R S j i
  rw [hR, one_mul] at h
  rw [h]
  simp only [meanMatrix, of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases (F.coeff_nonneg R k).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · rw [prod_extinctionProb_pow_eq_one hF hR h0, mul_one]

variable [DecidableEq V]

/-- For a probabilistic system every rule reached from a rule with `q = 1` has `q = 1`. -/
theorem extinctionProb_eq_one_of_reachable (hF : F.IsProbabilistic) {R S : V}
    (hR : F.extinctionProb R = 1) (h : Reachable F.meanMatrix R S) : F.extinctionProb S = 1 := by
  exact (h.map_of_forall_apply_pos F.meanMatrix_nonneg F.meanMatrix_nonneg id
    (P := fun S => F.extinctionProb S = 1)
    (fun _ _ ha hab => ⟨extinctionProb_eq_one_of_meanMatrix_pos hF ha hab, hab⟩) hR).1

/-- For a probabilistic system a path of the residue copy at the modulus `1` is a path of the
system. -/
theorem reachable_of_reachable_residueCopy_one (hF : F.IsProbabilistic) {R S : V} {j i : ZMod 1}
    (h : Reachable (F.residueCopy 1).meanMatrix (R, j) (S, i)) : Reachable F.meanMatrix R S := by
  exact (h.map_of_forall_apply_pos (meanMatrix_nonneg _) F.meanMatrix_nonneg Prod.fst
    (P := fun _ => True)
    (fun _ _ _ hab => ⟨trivial, meanMatrix_pos_of_meanMatrix_residueCopy_one_pos hF hab⟩)
    trivial).2

/-- For a probabilistic system a rule with `q_R = 1` reaches the same rules in the residue copy at
the modulus `1` as in the system. -/
theorem reachable_residueCopy_one_iff (hF : F.IsProbabilistic) {R S : V}
    (hR : F.extinctionProb R = 1) (j i : ZMod 1) :
    Reachable (F.residueCopy 1).meanMatrix (R, j) (S, i) ↔ Reachable F.meanMatrix R S := by
  refine ⟨reachable_of_reachable_residueCopy_one hF, fun h => ?_⟩
  have h1 := (h.map_of_forall_apply_pos F.meanMatrix_nonneg (F.residueCopy 1).meanMatrix_nonneg
    (fun S => (S, j)) (P := fun S => F.extinctionProb S = 1) (fun _ _ ha hab =>
      ⟨extinctionProb_eq_one_of_meanMatrix_pos hF ha hab, by
        rwa [meanMatrix_residueCopy_one_of_eq_one hF ha]⟩) hR).2
  rwa [Subsingleton.elim i j]

/-! ### The critical classes -/

omit [DecidableEq V] in
/-- For `x ≥ 0` a monomial at `1 + x` is at least one plus the sum of `x` over its slots plus the
product of the two values of `x` at two different slots. -/
theorem one_add_sum_add_mul_le_prod_pow {x : V → ℝ} (hx0 : ∀ S, 0 ≤ x S) {R : V}
    (k : F.Monomial R) {z₁ z₂ : F.Slot R k} (hz : z₁ ≠ z₂) :
    1 + ∑ S, F.exponent R k S * x S + x z₁.1 * x z₂.1 ≤ ∏ S, (1 + x S) ^ F.exponent R k S := by
  classical
  have hs : ∑ S, F.exponent R k S * x S = ∑ z : F.Slot R k, x z.1 := by
    simp [Fintype.sum_sigma]
  have hz2 : z₂ ∈ Finset.univ.erase z₁ := Finset.mem_erase.2 ⟨hz.symm, Finset.mem_univ _⟩
  rw [hs, prod_pow_exponent_eq_prod_slot F R k fun S => 1 + x S,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ z₁), ← Finset.add_sum_erase _ _ hz2,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ z₁), ← Finset.mul_prod_erase _ _ hz2]
  have h1 := Finset.one_add_sum_le_prod ((Finset.univ.erase z₁).erase z₂)
    (a := fun z : F.Slot R k => x z.1) fun z _ => hx0 z.1
  have h2 := Finset.sum_nonneg fun z (_ : z ∈ (Finset.univ.erase z₁).erase z₂) => hx0 z.1
  have h3 := mul_le_mul_of_nonneg_left h1
    (mul_nonneg (add_nonneg zero_le_one (hx0 z₁.1)) (add_nonneg zero_le_one (hx0 z₂.1)))
  nlinarith [mul_nonneg (hx0 z₁.1) h2, mul_nonneg (hx0 z₂.1) h2,
    mul_nonneg (mul_nonneg (hx0 z₁.1) (hx0 z₂.1)) h2]

omit [DecidableEq V] in
/-- The defect of a monomial, its coefficient times the product of its extinction probabilities
times the excess of its value at `1 + x` over the affine part, is nonnegative for `x ≥ 0`. -/
theorem coeff_mul_prod_mul_sub_one_add_sum_nonneg {x : V → ℝ} (hx0 : ∀ S, 0 ≤ x S) (R : V)
    (k : F.Monomial R) :
    0 ≤ F.coeff R k * (∏ S, F.extinctionProb S ^ F.exponent R k S) *
      (∏ S, (1 + x S) ^ F.exponent R k S - (1 + ∑ S, F.exponent R k S * x S)) :=
  mul_nonneg (mul_nonneg (F.coeff_nonneg R k) (F.prod_extinctionProb_pow_nonneg R k))
    (sub_nonneg.2 (Finset.one_add_sum_mul_le_prod_pow hx0 _))

omit [DecidableEq V] in
/-- For a probabilistic system let `x ≥ 0` with `q_S (1 + x_S) ≤ 1` at every rule, and let `M` be
the mean matrix of the residue copy at the modulus `1`. Then `q_R (1 + (M x)_R)` plus the sum of the
defects of the monomials of `R` is at most one. -/
theorem extinctionProb_mul_one_add_mulVec_add_sum_le (hF : F.IsProbabilistic) {x : V → ℝ}
    (hx0 : ∀ S, 0 ≤ x S) (hx1 : ∀ S, F.extinctionProb S * (1 + x S) ≤ 1) (R : V) (j : ZMod 1) :
    F.extinctionProb R * (1 + ((F.residueCopy 1).meanMatrix *ᵥ fun p => x p.1) (R, j)) +
      ∑ k, F.coeff R k * (∏ S, F.extinctionProb S ^ F.exponent R k S) *
        (∏ S, (1 + x S) ^ F.exponent R k S - (1 + ∑ S, F.exponent R k S * x S)) ≤ 1 := by
  have hq : F.extinctionProb R =
      ∑ k, F.coeff R k * ∏ T, F.extinctionProb T ^ F.exponent R k T :=
    (congrFun (F.evalReal_extinctionProb hF) R).symm
  have hM : F.extinctionProb R * ((F.residueCopy 1).meanMatrix *ᵥ fun p => x p.1) (R, j) =
      ∑ k, F.coeff R k * (∏ T, F.extinctionProb T ^ F.exponent R k T) *
        ∑ S, F.exponent R k S * x S := by
    have h1 : ((F.residueCopy 1).meanMatrix *ᵥ fun p => x p.1) (R, j) =
        ∑ S, (F.residueCopy 1).meanMatrix (R, j) (S, j) * x S :=
      (Fintype.sum_prod_type _).trans
        (Finset.sum_congr rfl fun S _ => Fintype.sum_subsingleton _ j)
    simp_rw [h1, Finset.mul_sum, ← mul_assoc, extinctionProb_mul_meanMatrix_residueCopy_one hF,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S _ => by ring
  have hk : ∀ k ∈ Finset.univ, F.coeff R k * (∏ S, F.extinctionProb S ^ F.exponent R k S) *
      ∏ S, (1 + x S) ^ F.exponent R k S ≤ F.coeff R k := fun k _ => by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_le_of_le_one_right (F.coeff_nonneg R k) (Finset.prod_le_one (fun S _ => ?_)
      fun S _ => ?_)
    · exact mul_nonneg (pow_nonneg (F.extinctionProb_nonneg S) _)
        (pow_nonneg (add_nonneg zero_le_one (hx0 S)) _)
    · rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (F.extinctionProb_nonneg S)
        (add_nonneg zero_le_one (hx0 S))) (hx1 S)
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum hk).trans (F.isProbabilistic_iff.1 hF R).le)
  rw [mul_add, mul_one, hM]
  nth_rewrite 1 [hq]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A critical class of the residue copy at the modulus `1` of a probabilistic system has a rule
with a monomial of positive coefficient, all of whose references have positive extinction
probability, with two different slots in the class. -/
theorem exists_slot_ne_slot_of_isCriticalClass_residueCopy_one (hF : F.IsProbabilistic) {C : Set V}
    (hC : IsCriticalClass (F.residueCopy 1).meanMatrix (Prod.fst ⁻¹' C)) :
    ∃ x : V × ZMod 1, x.1 ∈ C ∧ ∃ k : F.Monomial x.1, 0 < F.coeff x.1 k ∧
      0 < ∏ S, F.extinctionProb S ^ F.exponent x.1 k S ∧
        ∃ z₁ z₂ : F.Slot x.1 k, z₁ ≠ z₂ ∧ z₁.1 ∈ C ∧ z₂.1 ∈ C := by
  obtain ⟨⟨R, j⟩, hR, κ, hκ, z₁, z₂, hz, h₁, h₂⟩ :=
    exists_slot_ne_slot_of_leastSolution_eq_one (leastSolution_residueCopy 1 hF) hC
  rcases κ with _ | ⟨⟨k, α⟩, hα⟩
  · exact absurd z₁.2.2 (Nat.not_lt_zero _)
  · rw [coeff_residueCopy_one hF] at hκ
    have hP := F.prod_extinctionProb_pow_nonneg R k
    have hne : F.coeff R k * ∏ S, F.extinctionProb S ^ F.exponent R k S ≠ 0 := fun h0 => by
      rw [h0, zero_div] at hκ
      exact lt_irrefl 0 hκ
    have he := exponent_residueCopy_one R k α j hα
    refine ⟨(R, j), hR, k, (F.coeff_nonneg R k).lt_of_ne' (left_ne_zero_of_mul hne),
      hP.lt_of_ne' (right_ne_zero_of_mul hne), ⟨z₁.1.1, Fin.cast (he _ _) z₁.2⟩,
      ⟨z₂.1.1, Fin.cast (he _ _) z₂.2⟩, fun h => hz ?_, h₁, h₂⟩
    obtain ⟨⟨S₁, i₁⟩, a₁⟩ := z₁
    obtain ⟨⟨S₂, i₂⟩, a₂⟩ := z₂
    obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simpa [Fin.ext_iff] using h

/-- A critical class of the residue copy at the modulus `1` of a probabilistic system consists of
rules with `q = 1`. -/
theorem extinctionProb_eq_one_of_isCriticalClass_residueCopy_one (hF : F.IsProbabilistic)
    {C : Set V} (hC : IsCriticalClass (F.residueCopy 1).meanMatrix (Prod.fst ⁻¹' C)) :
    ∀ R ∈ C, F.extinctionProb R = 1 := by
  classical
  have hlive : ∀ R ∈ C, 0 < F.extinctionProb R := fun R hR => by
    have := residueMass_pos_of_mem_isClass 1 hC.1 (x := (R, 0)) hR
    rwa [residueMass_one hF] at this
  set x : V → ℝ := fun S => if S ∈ C then 1 / F.extinctionProb S - 1 else 0 with hxdef
  have hxC : ∀ S ∈ C, F.extinctionProb S * (1 + x S) = 1 := fun S hS => by
    have := (hlive S hS).ne'
    simp only [hxdef, if_pos hS]
    field_simp
    ring
  have hx0 : ∀ S, 0 ≤ x S := fun S => by
    by_cases hS : S ∈ C
    · simp only [hxdef, if_pos hS, sub_nonneg]
      exact (one_le_div (hlive S hS)).2 (F.extinctionProb_le_one hF S)
    · simp only [hxdef, if_neg hS, le_refl]
  have hx1 : ∀ S, F.extinctionProb S * (1 + x S) ≤ 1 := fun S => by
    by_cases hS : S ∈ C
    · exact (hxC S hS).le
    · simpa only [hxdef, if_neg hS, add_zero, mul_one] using F.extinctionProb_le_one hF S
  have hle : ∀ p ∈ (Prod.fst ⁻¹' C : Set (V × ZMod 1)),
      ((F.residueCopy 1).meanMatrix *ᵥ fun p => x p.1) p ≤ x p.1 := fun p hp => by
    have h1 := extinctionProb_mul_one_add_mulVec_add_sum_le hF hx0 hx1 p.1 p.2
    have h2 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) =>
      coeff_mul_prod_mul_sub_one_add_sum_nonneg (F := F) hx0 p.1 k
    have h3 := hxC p.1 hp
    have h4 : F.extinctionProb p.1 * (1 + ((F.residueCopy 1).meanMatrix *ᵥ fun p => x p.1) p) ≤
        F.extinctionProb p.1 * (1 + x p.1) := by linarith
    linarith [le_of_mul_le_mul_left h4 (hlive p.1 hp)]
  have heq : ∀ p ∈ (Prod.fst ⁻¹' C : Set (V × ZMod 1)),
      ((F.residueCopy 1).meanMatrix *ᵥ fun p => x p.1) p = x p.1 := fun p hp => by
    have h := eq_mulVec_of_isCriticalClass (meanMatrix_nonneg _) hC (d := -fun p => x p.1)
      (fun p hp => by simp only [Pi.neg_apply, hxdef, if_neg (show p.1 ∉ C from hp), neg_zero])
      (fun p hp => by
        rw [Matrix.mulVec_neg]
        exact neg_le_neg (hle p hp)) p hp
    rw [Matrix.mulVec_neg] at h
    exact (neg_inj.1 h).symm
  obtain ⟨T, hT, hqT⟩ : ∃ T ∈ C, F.extinctionProb T = 1 := by
    obtain ⟨⟨R, j⟩, hR, k, hk, hP, z₁, z₂, hz, h₁, h₂⟩ :=
      exists_slot_ne_slot_of_isCriticalClass_residueCopy_one hF hC
    have h1 := extinctionProb_mul_one_add_mulVec_add_sum_le hF hx0 hx1 R j
    rw [heq (R, j) hR, hxC R hR] at h1
    have h2 := (Finset.single_le_sum
      (fun k _ => coeff_mul_prod_mul_sub_one_add_sum_nonneg (F := F) hx0 R k)
      (Finset.mem_univ k)).trans (by linarith : _ ≤ (0 : ℝ))
    have h3 := one_add_sum_add_mul_le_prod_pow hx0 k hz
    have h4 : x z₁.1 * x z₂.1 ≤ 0 := by
      by_contra h
      exact absurd h2 (not_le.2 (mul_pos (mul_pos hk hP) (by linarith [not_le.1 h])))
    rcases mul_eq_zero.1 (le_antisymm h4 (mul_nonneg (hx0 _) (hx0 _))) with h | h
    · exact ⟨_, h₁, by simpa [h] using hxC _ h₁⟩
    · exact ⟨_, h₂, by simpa [h] using hxC _ h₂⟩
  exact fun R hR => extinctionProb_eq_one_of_reachable hF hqT
    (reachable_of_reachable_residueCopy_one hF (hC.1.connected (T, 0) hT (R, 0) hR))

/-- For a probabilistic system let `q = 1` on `C`. Then the blocks on `C` of the mean matrices of
the system and of its residue copy at the modulus `1` have the same spectral radius. -/
theorem spectralRadius_blockOn_residueCopy_one (hF : F.IsProbabilistic) {C : Set V}
    (hq : ∀ R ∈ C, F.extinctionProb R = 1) :
    spectralRadius ℂ ((blockOn (F.residueCopy 1).meanMatrix (Prod.fst ⁻¹' C)).map
      Complex.ofReal) = spectralRadius ℂ ((blockOn F.meanMatrix C).map Complex.ofReal) := by
  refine spectralRadius_eq_of_lumping (ψ := Prod.fst) (fun R => ⟨(R, 0), rfl⟩)
    (blockOn_nonneg (meanMatrix_nonneg _) _) ?_
  ext ⟨R, j⟩ S
  have hS : Finset.univ.filter (fun p : V × ZMod 1 => p.1 = S) = {(S, j)} := by
    ext ⟨T, i⟩
    simp [Prod.ext_iff, Subsingleton.elim i j]
  rw [mul_one_submatrix_apply, one_submatrix_mul_apply, hS, Finset.sum_singleton]
  by_cases hR : R ∈ C
  · by_cases hS : S ∈ C
    · rw [blockOn_of_mem hR hS, blockOn_of_mem (show (R, j) ∈ Prod.fst ⁻¹' C from hR)
        (show (S, j) ∈ Prod.fst ⁻¹' C from hS), meanMatrix_residueCopy_one_of_eq_one hF (hq R hR)]
    · rw [blockOn_of_notMem_right hS,
        blockOn_of_notMem_right (show (S, j) ∉ Prod.fst ⁻¹' C from hS)]
  · rw [blockOn_of_notMem_left hR,
      blockOn_of_notMem_left (show (R, j) ∉ Prod.fst ⁻¹' C from hR)]

/-- **The critical classes of the system conditioned on finishing** are the critical classes of the
system on which every rule finishes with probability one: for a probabilistic system, `C` is
critical for the residue copy at the modulus `1` exactly when it is critical for `𝔉` and `q = 1` on
`C`. -/
theorem isCriticalClass_residueCopy_one_iff (hF : F.IsProbabilistic) {C : Set V} :
    IsCriticalClass (F.residueCopy 1).meanMatrix (Prod.fst ⁻¹' C) ↔
      IsCriticalClass F.meanMatrix C ∧ ∀ R ∈ C, F.extinctionProb R = 1 := by
  have key : (∀ R ∈ C, F.extinctionProb R = 1) →
      (IsCriticalClass (F.residueCopy 1).meanMatrix (Prod.fst ⁻¹' C) ↔
        IsCriticalClass F.meanMatrix C) := fun hq => by
    refine and_congr ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_⟩⟩
      (by rw [spectralRadius_blockOn_residueCopy_one hF hq])
    · obtain ⟨p, hp⟩ := h.nonempty
      exact ⟨p.1, hp⟩
    · exact fun R hR S hS =>
        reachable_of_reachable_residueCopy_one hF (h.connected (R, 0) hR (S, 0) hS)
    · rintro v ⟨c, hc, hvc⟩ ⟨c', hc', hcv⟩
      have hv := extinctionProb_eq_one_of_reachable hF (hq c' hc') hcv
      exact h.maximal (v, 0) ⟨(c, 0), hc, (reachable_residueCopy_one_iff hF hv 0 0).2 hvc⟩
        ⟨(c', 0), hc', (reachable_residueCopy_one_iff hF (hq c' hc') 0 0).2 hcv⟩
    · obtain ⟨c, hc⟩ := h.nonempty
      exact ⟨(c, 0), hc⟩
    · exact fun p hp p' hp' => (reachable_residueCopy_one_iff hF (hq p.1 hp) p.2 p'.2).2
        (h.connected p.1 hp p'.1 hp')
    · rintro v ⟨c, hc, hvc⟩ ⟨c', hc', hcv⟩
      exact h.maximal v.1 ⟨c.1, hc, reachable_of_reachable_residueCopy_one hF hvc⟩
        ⟨c'.1, hc', reachable_of_reachable_residueCopy_one hF hcv⟩
  refine ⟨fun h => ?_, fun h => (key h.2).2 h.1⟩
  have hq := extinctionProb_eq_one_of_isCriticalClass_residueCopy_one hF h
  exact ⟨(key hq).1 h, hq⟩

end MonotonePolySystem
