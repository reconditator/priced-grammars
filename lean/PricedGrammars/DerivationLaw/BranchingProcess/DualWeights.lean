/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Order.MonomialBounds
public import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMass
public import PricedGrammars.DerivationLaw.BranchingProcess.RealTransfer
import PricedGrammars.DerivationLaw.Moments.VarianceReal

/-!
# The dual weights of an offspring law and their Weierstrass certificate

Conditioning a branching law on extinction gives the dual weights
`P̃(p|R) = P(p|R)·Π_S q_S^{c_p(S)} / q_R`, with `q` the extinction vector and `c_p(S)` the number of
references of `p` to `S`. This module defines those weights over the reals for an arbitrary row `P`
and vector `q`, together with the certificate vector `v_S = 1/q_S − 1`, and proves the
per-production inequalities from which the subinvariance of `v` for the dual mean matrix would
follow (it is not proved here): Weierstrass's product inequality, multiplied by the dual weight,
bounds the dual weight times `Σ_S c_p(S)·v_S` by `(P(p|R) − P(p|R)·Π_S q_S^{c_p(S)})/q_R`, and
keeping the second Weierstrass term adds a branching surplus `v_{S₁}·v_{S₂}` on the left. It also
supplies the real extinction vector of a `ProperLaw` and its fixed-point equation.

## Main definitions

* `dualProb`, `zvec` — the real dual weights `P(p|R)·Π_S q_S^{c_p(S)} / q_R` and the certificate
  vector `v_S = 1/q_S − 1`, for an arbitrary real row `P` and vector `q`.
* `massReal` — the real extinction vector `(mass L ·).toReal`.

## Main results

* `dualProb_mul_sum_mult_le` — for a nonnegative row and `q` in `(0, 1]`, the per-production
  bound `P̃(p|R)·Σ_S c_p(S)·v_S ≤ (P(p|R) − P(p|R)·Π_S q_S^{c_p(S)})/q_R`.
* `dualProb_mul_sum_mult_add_le` — the same bound with the surplus `P̃(p|R)·v_{S₁}·v_{S₂}` added
  on the left, at a production carrying the two references `S₁, S₂`.
* `sum_assign_mul_sum_mult` — summing a row against multiplicities is the action of the mean
  matrix `Skeleton.meanMatrix` of `Moments`.
* `meanMatrix_dual_nonneg` — the dual mean matrix is entrywise nonnegative, for a nonnegative row
  and positive `q`.
* `zvec_nonneg`, `zvec_pos`, `prod_one_add_zvec` — the certificate vector is nonnegative on
  `(0, 1]`, positive where `q < 1`, and its height product is the reciprocal of that of `q`.
* `massReal_pos`, `massReal_le_one`, `sum_prodProb`, `massReal_fix` — the real extinction vector of
  a `ProperLaw` lies in `(0, 1]` when every extinction probability is positive, and satisfies the
  extinction fixed-point equation `q_R = Σ_p P(p|R)·Π_S q_S^{c_p(S)}`.

## Modeling decisions

* The core statements are about an arbitrary real row `P : ∀ R, G.Production R → ℝ` and an arbitrary
  real vector `q`, with the extinction-vector properties as explicit hypotheses (positivity,
  `q ≤ 1`); the bridge to `ProperLaw` is `massReal`, with `massReal_fix` the `toReal` image
  of `mass_recursion`.
* `dualProb` is computed from the input probability row and the extinction vector (the
  classical conditioning-on-extinction construction); it is not the pricing output of a charge
  and a share vector.

## Scope

* The per-production inequalities are the ingredients of a subinvariance certificate; this
  module does not sum them into `M̃·v ≤ v`, and makes no spectral statement about the dual mean
  matrix.
* `massReal_pos` assumes positive extinction probability at every rule; it is not derived.
* Nothing here shows that `dualProb` at `massReal` is the dual offspring law's row.

## Implementation notes

Take the test vector `v_S := (1 − q_S)/q_S ≥ 0`, with `q` the extinction vector, and write
`c_p` for the reference multiset of the production `p`. The Weierstrass inequality
`Finset.one_add_sum_mul_le_prod_pow` at `z_S = 1/q_S − 1` has height product exactly
`1 / Π_T q_T^{c_p(T)}`, so

    `Σ_S c_p(S)·v_S ≤ 1/Π q^{c_p} − 1`,

and multiplying by the dual weight gives `dualProb_mul_sum_mult_le`. The second Weierstrass
term (`Finset.add_mul_le_prod_pow`) gives `dualProb_mul_sum_mult_add_le`.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972

## Tags

dual assignment, extinction probability, Weierstrass inequality, subinvariance
-/

@[expose] public section

open scoped BigOperators Topology ENNReal NNReal

open Matrix

open PricedGrammars PricedGrammars.Skeleton

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace DualWeights

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Regrouping an assignment row against its mean matrix -/

omit [DecidableEq V] in
/-- Summing a row against the multiplicities of its productions is the action of its mean
matrix `meanMatrix`. -/
theorem sum_assign_mul_sum_mult (P : ∀ R : V, G.Production R → ℝ) (x : V → ℝ) (R : V) :
    (∑ p : G.Production R, P R p * (∑ S, (G.mult R p S : ℝ) * x S))
      = (G.meanMatrix P *ᵥ x) R := by
  calc ∑ p : G.Production R, P R p * (∑ S, (G.mult R p S : ℝ) * x S)
      = ∑ p : G.Production R, ∑ S, P R p * ((G.mult R p S : ℝ) * x S) :=
        Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    _ = ∑ S, ∑ p : G.Production R, P R p * ((G.mult R p S : ℝ) * x S) := Finset.sum_comm
    _ = ∑ S, (∑ p : G.Production R, P R p * (G.mult R p S : ℝ)) * x S :=
        Finset.sum_congr rfl fun S _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ => by ring
    _ = (G.meanMatrix P *ᵥ x) R := by
        rw [Matrix.mulVec_apply_eq_sum]
        exact Finset.sum_congr rfl fun S _ => by rw [G.meanMatrix_apply P R S]

/-! ### The dual weights and the certificate vector, over the reals -/

/-- **The dual production weight over the reals**: `P̃(p|R) = P(p|R)·Π_S q_S^{c_p(S)} / q_R`,
`c_p(S)` the number of references of `p` to `S`. JUNK VALUE: `0` where `q_R = 0`. -/
noncomputable def dualProb (P : ∀ R : V, G.Production R → ℝ) (q : V → ℝ) (R : V)
    (p : G.Production R) : ℝ :=
  P R p * (∏ S, (q S) ^ (G.mult R p S)) / q R

/-- **The certificate vector** `v_S = (1 − q_S)/q_S = 1/q_S − 1`. JUNK VALUE: `-1` at `q_S = 0`. -/
noncomputable def zvec (q : V → ℝ) (S : V) : ℝ := 1 / q S - 1

omit [Fintype V] [DecidableEq V] in
/-- The certificate vector is nonnegative on an extinction vector in `(0, 1]`. -/
theorem zvec_nonneg {q : V → ℝ} (hq0 : ∀ S, 0 < q S) (hq1 : ∀ S, q S ≤ 1) (S : V) :
    0 ≤ zvec q S := by
  rw [zvec, sub_nonneg, le_div_iff₀ (hq0 S), one_mul]
  exact hq1 S

omit [Fintype V] [DecidableEq V] in
/-- The certificate vector is strictly positive at a rule `S` with `0 < q S < 1`. -/
theorem zvec_pos {q : V → ℝ} {S : V} (hq0 : 0 < q S) (hq1 : q S < 1) :
    0 < zvec q S := by
  rw [zvec, sub_pos, lt_div_iff₀ hq0, one_mul]
  exact hq1

omit [Fintype V] [DecidableEq V] in
/-- `1 + v_S = 1/q_S`, the substitution that makes the Weierstrass bound apply. -/
theorem one_add_zvec (q : V → ℝ) (S : V) : 1 + zvec q S = 1 / q S := by
  rw [zvec]; ring

omit [Fintype V] [DecidableEq V] in
/-- The certificate vector, in `(1 − q)/q` form, at a rule `R` with `0 < q R`. -/
theorem zvec_eq {q : V → ℝ} {R : V} (hq0 : 0 < q R) :
    (1 - q R) / q R = zvec q R := by
  rw [zvec, sub_div, div_self hq0.ne']

omit [DecidableEq V] in
/-- The height product of `1 + v` is the reciprocal of the height product of
`q` — the identity that makes Weierstrass land exactly on the dual weight. -/
theorem prod_one_add_zvec (q : V → ℝ) (c : V → ℕ) :
    (∏ S, (1 + zvec q S) ^ (c S)) = (∏ S, (q S) ^ (c S))⁻¹ := by
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun S _ => by
    rw [one_add_zvec q S, one_div, inv_pow]

omit [DecidableEq V] in
/-- The monomial `Π_S q_S^{c(S)}` is positive at a positive extinction vector. -/
theorem prod_q_pos {q : V → ℝ} (hq0 : ∀ S, 0 < q S) (c : V → ℕ) :
    0 < ∏ S, (q S) ^ (c S) :=
  Finset.prod_pos fun S _ => pow_pos (hq0 S) _

/-! ### The per-production bound -/

omit [DecidableEq V] in
/-- **The per-production bound.** Weierstrass, multiplied by the dual weight, turns the height
product into the plain probability row. Here the row `P` is nonnegative and `q` takes values in
`(0, 1]`. -/
theorem dualProb_mul_sum_mult_le {P : ∀ R : V, G.Production R → ℝ} {q : V → ℝ}
    (hP0 : ∀ R p, 0 ≤ P R p) (hq0 : ∀ S, 0 < q S) (hq1 : ∀ S, q S ≤ 1)
    (R : V) (p : G.Production R) :
    dualProb P q R p * (∑ S, (G.mult R p S : ℝ) * zvec q S)
      ≤ (P R p - P R p * ∏ S, (q S) ^ (G.mult R p S)) / q R := by
  set Q₀ : ℝ := ∏ S, (q S) ^ (G.mult R p S) with hQ
  have hQpos : 0 < Q₀ := prod_q_pos hq0 _
  have hW := Finset.one_add_sum_mul_le_prod_pow (zvec_nonneg hq0 hq1) (G.mult R p)
  rw [prod_one_add_zvec q (G.mult R p)] at hW
  have hsum : (∑ S, (G.mult R p S : ℝ) * zvec q S) ≤ Q₀⁻¹ - 1 := by
    rw [hQ]; linarith
  have hfac : 0 ≤ P R p * Q₀ / q R :=
    div_nonneg (mul_nonneg (hP0 R p) hQpos.le) (hq0 R).le
  have hmul : dualProb P q R p * (∑ S, (G.mult R p S : ℝ) * zvec q S)
      ≤ (P R p * Q₀ / q R) * (Q₀⁻¹ - 1) := by
    rw [dualProb, ← hQ]
    exact mul_le_mul_of_nonneg_left hsum hfac
  refine hmul.trans (le_of_eq ?_)
  field_simp

/-- **The per-production bound with the branching surplus kept.** Here the row `P` is nonnegative,
`q` takes values in `(0, 1]`, and the production has the two references `S₁`, `S₂` (two occurrences
when `S₁ = S₂`). -/
theorem dualProb_mul_sum_mult_add_le {P : ∀ R : V, G.Production R → ℝ} {q : V → ℝ}
    (hP0 : ∀ R p, 0 ≤ P R p) (hq0 : ∀ S, 0 < q S) (hq1 : ∀ S, q S ≤ 1)
    (R : V) (p : G.Production R) (S₁ S₂ : V)
    (hec : ∀ i, Finset.twoSlot S₁ S₂ i ≤ G.mult R p i) :
    dualProb P q R p * (∑ S, (G.mult R p S : ℝ) * zvec q S)
        + dualProb P q R p * (zvec q S₁ * zvec q S₂)
      ≤ (P R p - P R p * ∏ S, (q S) ^ (G.mult R p S)) / q R := by
  set Q₀ : ℝ := ∏ S, (q S) ^ (G.mult R p S) with hQ
  have hQpos : 0 < Q₀ := prod_q_pos hq0 _
  have hW := Finset.add_mul_le_prod_pow (zvec_nonneg hq0 hq1) (G.mult R p) S₁ S₂ hec
  rw [prod_one_add_zvec q (G.mult R p)] at hW
  have hsum : (∑ S, (G.mult R p S : ℝ) * zvec q S) + zvec q S₁ * zvec q S₂
      ≤ Q₀⁻¹ - 1 := by
    rw [hQ]; linarith
  have hfac : 0 ≤ P R p * Q₀ / q R :=
    div_nonneg (mul_nonneg (hP0 R p) hQpos.le) (hq0 R).le
  have hmul : (P R p * Q₀ / q R)
        * ((∑ S, (G.mult R p S : ℝ) * zvec q S) + zvec q S₁ * zvec q S₂)
      ≤ (P R p * Q₀ / q R) * (Q₀⁻¹ - 1) := mul_le_mul_of_nonneg_left hsum hfac
  have hleft : dualProb P q R p * (∑ S, (G.mult R p S : ℝ) * zvec q S)
      + dualProb P q R p * (zvec q S₁ * zvec q S₂)
      = (P R p * Q₀ / q R)
        * ((∑ S, (G.mult R p S : ℝ) * zvec q S) + zvec q S₁ * zvec q S₂) := by
    rw [dualProb, ← hQ]; ring
  rw [hleft]
  refine hmul.trans (le_of_eq ?_)
  field_simp

omit [DecidableEq V] in
/-- The dual mean matrix is entrywise nonnegative, for a nonnegative row `P` and positive `q`. -/
theorem meanMatrix_dual_nonneg {P : ∀ R : V, G.Production R → ℝ} {q : V → ℝ}
    (hP0 : ∀ R p, 0 ≤ P R p) (hq0 : ∀ S, 0 < q S) (i j : V) :
    0 ≤ G.meanMatrix (dualProb P q) i j := by
  rw [G.meanMatrix_apply]
  refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (Nat.cast_nonneg _)
  exact div_nonneg (mul_nonneg (hP0 i p) (prod_q_pos hq0 _).le) (hq0 i).le

/-! ### The bridge: the dual assignment -/

/-- The extinction vector as a real vector. -/
noncomputable def massReal (L : ProperLaw G) (R : V) : ℝ := (mass L R).toReal

omit [DecidableEq V] in
/-- The real extinction vector is strictly positive where every rule has positive extinction
probability. -/
theorem massReal_pos (L : ProperLaw G) (hpos : ∀ R, mass L R ≠ 0) (R : V) :
    0 < massReal L R := by
  have htop : mass L R ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one L R)
  exact ENNReal.toReal_pos (hpos R) htop

omit [DecidableEq V] in
/-- The real extinction vector is at most `1`. -/
theorem massReal_le_one (L : ProperLaw G) (R : V) : massReal L R ≤ 1 := by
  rw [massReal, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (mass_le_one L R)

omit [DecidableEq V] in
/-- The real production probabilities of an offspring law sum to one at every rule. -/
theorem sum_prodProb (L : ProperLaw G) {R : V} :
    ∑ p : G.Production R, prodProb L R p = 1 := by
  have hsum : ∑ p : G.Production R, (L.productionLaw R) p = 1 :=
    (hasSum_fintype (fun p : G.Production R => (L.productionLaw R) p)).unique
      (L.productionLaw R).hasSum_coe_one
  have hfin : ∀ p : G.Production R, ((L.productionLaw R) p) ≠ ⊤ := fun p => PMF.apply_ne_top _ _
  have hT := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum (fun p _ => hfin p), ENNReal.toReal_one] at hT
  rw [← hT]
  exact Finset.sum_congr rfl fun p _ => by rw [prodProb]

omit [DecidableEq V] in
/-- **The extinction fixed point over the reals** — the `toReal` image of
`mass_recursion`. -/
theorem massReal_fix (L : ProperLaw G) {R : V} :
    massReal L R
      = ∑ p : G.Production R, prodProb L R p * ∏ S, (massReal L S) ^ (G.mult R p S) := by
  have hfin : ∀ p : G.Production R,
      L.productionLaw R p * (∏ S : V, (mass L S) ^ (G.mult R p S)) ≠ ⊤ := by
    intro p
    refine ENNReal.mul_ne_top ?_ ?_
    · exact PMF.apply_ne_top _ _
    · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      refine Finset.prod_le_one' fun S _ => ?_
      exact pow_le_one' (mass_le_one L S) _
  rw [massReal, mass_recursion L, ENNReal.toReal_sum (fun p _ => hfin p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.toReal_mul, ← prodProb_eq_toReal, ENNReal.toReal_prod]
  exact congrArg _ (Finset.prod_congr rfl fun S _ => by rw [ENNReal.toReal_pow, massReal])

end DualWeights

end PricedGrammars
