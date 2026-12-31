/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteRuleShareScale
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.WalkSkeleton

/-!
# The discounted expected charge and the read-off at a share scale for one mean number of references

The discounted expected charge `y = Γ̄^{γ,𝔰}_Q` solves `𝔰·y = d^γ_Q + M_Q y` at every share scale
`𝔰 ∈ (0, ∞)`, on every countable skeleton and for every row function. When a law has the same mean
number of references `r` at every rule and the charge is a constant `c > 0` on every production, the
discounted expected charge is the constant `c/(𝔰 − r)` above `r`, and the read-off at share scale
`𝔰` is `Q(p|R)·(𝔰 − r + |p|)/𝔰`: it depends on the production only through its law and its number
of references.

## Main results

* `CountableSkeleton.smul_discountedExpectedCharge_eq` — `𝔰·Γ̄^{γ,𝔰}_Q = d^γ_Q + M_Q Γ̄^{γ,𝔰}_Q`
  for `𝔰 ≠ 0`, `𝔰 ≠ ∞`; any charge, any row function.
* `CountableSkeleton.discountedExpectedCharge_eq_of_tsum_mul_refCount_eq` — mean number of
  references `r` at every rule and a charge per node `a` at every rule: `Γ̄^{γ,𝔰}_Q = a/(𝔰 − r)` for
  `r < 𝔰 < ∞`.
* `CountableSkeleton.discountedExpectedCharge_mem_Icc_of_tsum_mul_refCount_eq` — the same with a
  charge per node between `a` and `b`: the discounted expected charge lies between `a/(𝔰 − r)` and
  `b/(𝔰 − r)`; a law.
* `CountableSkeleton.shareScaleReadOff_eq_of_tsum_mul_refCount_eq` — mean number of references `r`
  at every rule and a constant charge `c ≠ 0`: the read-off at share scale `𝔰 ∈ (r, ∞)` is
  `Q(p|R)·(𝔰 − r + |p|)/𝔰`; a law.

## Modeling decisions

* Values in `[0, ∞]`; the share scale is an element of `[0, ∞]` with `𝔰 ≠ ⊤` and `r < 𝔰` where the
  closed forms are read.
* "One mean number of references" is the hypothesis `Σ_p Q(p|R)·|p| = r` at every rule, as in
  `CountableSkeleton.meanMatrix_pow_smul_const`; no quotient grammar is built.

## Scope

* The closed forms are stated at a constant charge (for the read-off) or a constant charge per node
  (for the expected charge); at a non-constant charge only the equation `𝔰·y = d + M y` is stated
  here.
* At `𝔰 ≤ r` no closed form is stated, for the discounted expected charge or for the read-off.

## Tags

countable skeleton, share scale, discounted expected charge, read-off, one class, lumpable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The equation of the discounted expected charge**: `𝔰·Γ̄^{γ,𝔰}_Q = d^γ_Q + M_Q Γ̄^{γ,𝔰}_Q` at
every share scale `𝔰 ∈ (0, ∞)`; any charge, any row function. -/
theorem smul_discountedExpectedCharge_eq (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) :
    s • G.discountedExpectedCharge γ Q s =
      G.chargePerNode γ Q + G.meanMatrix Q • G.discountedExpectedCharge γ Q s := by
  have h := NonnegKernel.potential_eq (s⁻¹ • G.meanMatrix Q) (s⁻¹ • G.chargePerNode γ Q)
  rw [← discountedExpectedCharge, smul_assoc, ← smul_add] at h
  conv_lhs => rw [h, smul_smul, ENNReal.mul_inv_cancel hs0 hs, one_smul]

/-- **One mean number of references and one charge per node**: if `Σ_p Q(p|R)·|p| = r` and `d^γ_Q(R)
= a` at every rule, the discounted expected charge at a share scale `𝔰 ∈ (r, ∞)` is the constant
`a/(𝔰 − r)`. -/
theorem discountedExpectedCharge_eq_of_tsum_mul_refCount_eq {γ : ∀ R, G.Production R → ℝ≥0}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {r a : ℝ≥0∞}
    (hr : ∀ R, ∑' p, Q R p * G.refCount p = r) (ha : ∀ R, G.chargePerNode γ Q R = a)
    {s : ℝ≥0∞} (hrs : r < s) (hs : s ≠ ⊤) :
    G.discountedExpectedCharge γ Q s = fun _ => a / (s - r) := by
  have hs0 : s ≠ 0 := (lt_of_le_of_lt zero_le hrs).ne'
  funext R
  rw [discountedExpectedCharge_apply, show G.chargePerNode γ Q = fun _ => a from funext ha]
  simp only [meanMatrix_pow_smul_const hr]
  have hsub : s * (1 - s⁻¹ * r) = s - r := by
    rw [ENNReal.mul_sub fun _ _ => hs, mul_one, ← mul_assoc, ENNReal.mul_inv_cancel hs0 hs, one_mul]
  have hinv : s⁻¹ * (1 - s⁻¹ * r)⁻¹ = (s - r)⁻¹ := by
    rw [← hsub, ENNReal.mul_inv (Or.inl hs0) (Or.inl hs)]
  calc ∑' n : ℕ, s⁻¹ ^ (n + 1) * (r ^ n * a) = ∑' n : ℕ, s⁻¹ * a * (s⁻¹ * r) ^ n := by
        refine tsum_congr fun n => ?_
        rw [pow_succ, mul_pow]
        ring
    _ = a / (s - r) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_comm s⁻¹ a, mul_assoc, hinv,
          div_eq_mul_inv]

/-- **Bounds by the charge per node for one mean number of references**: for a law with `Σ_p
Q(p|R)·|p| = r` at every rule and a charge per node `a ≤ d^γ_Q ≤ b`, the discounted expected charge
at `𝔰 ∈ (r, ∞)` lies between `a/(𝔰 − r)` and `b/(𝔰 − r)` at every rule. -/
theorem discountedExpectedCharge_mem_Icc_of_tsum_mul_refCount_eq (Q : G.ProperLaw)
    {γ : ∀ R, G.Production R → ℝ≥0} {r a b : ℝ≥0∞}
    (hr : ∀ R, ∑' p, Q.rows R p * G.refCount p = r) (ha : ∀ R, a ≤ G.chargePerNode γ Q.rows R)
    (hb : ∀ R, G.chargePerNode γ Q.rows R ≤ b) {s : ℝ≥0∞} (hrs : r < s) (hs : s ≠ ⊤) (R : V) :
    G.discountedExpectedCharge γ Q.rows s R ∈ Set.Icc (a / (s - r)) (b / (s - r)) := by
  have hu : G.discountedExpectedCharge G.unitCharge Q.rows s R = 1 / (s - r) :=
    congrFun (discountedExpectedCharge_eq_of_tsum_mul_refCount_eq (a := 1) hr
      (fun R => by rw [chargePerNode_unitCharge]; rfl) hrs hs) R
  have hlo := mul_discountedExpectedCharge_le_of_mul_chargePerNode_le (γ := γ)
    (γ' := G.unitCharge) s (c := a)
    (fun R => by rw [chargePerNode_unitCharge, Pi.one_apply, mul_one]; exact ha R) R
  have hhi := discountedExpectedCharge_le_mul_of_chargePerNode_le (γ := γ)
    (γ' := G.unitCharge) s (c := b)
    (fun R => by rw [chargePerNode_unitCharge, Pi.one_apply, mul_one]; exact hb R) R
  rw [hu, ← mul_div_assoc, mul_one] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- **The read-off at a share scale for one mean number of references**: for a proper law `Q`, if
`Σ_p Q(p|R)·|p| = r` at every rule and the charge is a constant `c ≠ 0`, the read-off at share scale
`𝔰 ∈ (r, ∞)` is `Q(p|R)·(𝔰 − r + |p|)/𝔰`. -/
theorem shareScaleReadOff_eq_of_tsum_mul_refCount_eq (Q : G.ProperLaw) {r : ℝ≥0∞}
    (hr : ∀ R, ∑' p, Q.rows R p * G.refCount p = r) {c : ℝ≥0} (hc : c ≠ 0) {s : ℝ≥0∞}
    (hrs : r < s) (hs : s ≠ ⊤) (R : V) (p : G.Production R) :
    G.shareScaleReadOff (fun _ _ => c) s Q R p = Q.rows R p * (s - r + G.refCount p) / s := by
  have ha : ∀ R, G.chargePerNode (fun _ _ => c) Q.rows R = c := fun R => by
    rw [chargePerNode_apply, ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
  have hy := discountedExpectedCharge_eq_of_tsum_mul_refCount_eq hr ha hrs hs
  have hsr0 : s - r ≠ 0 := (tsub_pos_of_lt hrs).ne'
  have hsrt : s - r ≠ ⊤ := ENNReal.sub_ne_top hs
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc
  have hY0 : (c : ℝ≥0∞) / (s - r) ≠ 0 := ENNReal.div_ne_zero.2 ⟨hc0, hsrt⟩
  have hYt : (c : ℝ≥0∞) / (s - r) ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top hsr0
  have hprod : G.prodCharge (fun _ _ => c) (fun _ => (c : ℝ≥0∞) / (s - r)) p =
      c + G.refCount p * ((c : ℝ≥0∞) / (s - r)) := by
    rw [prodCharge, ← Finset.sum_mul, refCount, Finsupp.degree_apply, Nat.cast_sum]
  rw [shareScaleReadOff, lawFamily_apply, hy, hprod, mul_div_assoc, ENNReal.add_div,
    ENNReal.mul_div_cancel_right hY0 hYt, ENNReal.div_div_cancel hc0 ENNReal.coe_ne_top]
  rfl

end CountableSkeleton

end PricedGrammars
