/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeights
public import PricedGrammars.DerivationLaw.TotalCharge.ChargeTransform
public import PricedGrammars.DerivationLaw.TotalCharge.TransformDeficitLimit
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.SizeLaw.ConditionedCriticalClasses
import PricedGrammars.DerivationLaw.SizeLaw.SizeConstantOnLaw
import PricedGrammars.DerivationLaw.SizeLaw.TreeSystemSizeTail
import PricedGrammars.Estimation.ConditionedLawSafe
import PricedGrammars.Pricing.ConditionedSkeleton

/-!
# The charge constant of a law

At a proper law `Q` with finishing probabilities `q`, and a nonnegative charge `γ`, the charge
transform `φ_R(t) = Σ_τ Q(τ) e^{−t Γ^γ(τ)}` satisfies, at every rule `R` that may finish
(`q_R > 0`),

`(1 − φ_R(t) / q_R) / t ^ {2^{−h(R)}} → c^γ(R)` as `t ↓ 0`,

`h(R)` the critical height. The charge constant `c^γ` is defined by the recursion of the size
constant with another charge source: where the recursion of the size constant has `1`, that of `c^γ`
has the mean charge `Σ_p Q̂(p|R) γ(p)` of the production used at `R`, `Q̂` the rows conditioned on
finishing. At the unit charge it is the size constant.

## Main definitions

* `PricedGrammars.Skeleton.chargeSource` — the charge source: the mean charge of the production used
  at `R` under the law conditioned on finishing.
* `PricedGrammars.Skeleton.conditionedSystemCharge` — the charge on the monomials of the conditioned
  system, the polynomial system of the law conditioned on finishing.
* `PricedGrammars.Skeleton.chargeConstant` — the charge constant `c^γ(R)`.
* `PricedGrammars.Skeleton.transformDeficit` — the transform deficit `1 − φ_R(t) / q_R`.

## Main results

* `PricedGrammars.Skeleton.tendsto_one_sub_chargeTransform_div_rpow` — the limit above, at every
  nonnegative charge and every rule that may finish.
* `PricedGrammars.Skeleton.tendsto_chargeTransform` — `φ_R(t) → q_R` as `t ↓ 0`, at every rule.
* `PricedGrammars.Skeleton.chargeConstant_unitCharge` — at the unit charge the charge constant is
  the size constant.
* `PricedGrammars.Skeleton.chargeConstant_pos` — positivity at a charge positive on the productions
  of positive probability.

## Modeling decisions

* The limit is taken along the reals `t ↓ 0`.
* At a rule that never finishes the conditioned system has one constant monomial, and its charge is
  put to `1`; so the charge source there is `1`, and the identity
  `PricedGrammars.Skeleton.chargeConstant_unitCharge` holds at every rule. No statement on the
  charge constant as a limit of the charge transform is made at such a rule.

## Scope

* The law is any proper law on a finite grammar, critical, subcritical or supercritical, with any
  number of critical classes; the charge is any nonnegative charge.
* No rate of convergence is given, and the charge constant is not computed in closed form.

## Tags

charge, Laplace transform, critical class, critical height, finishing probability
-/

@[expose] public section

open Filter Matrix Topology PricedGrammars.DepthTail PricedGrammars.DerivationLaw
open scoped ENNReal

noncomputable section

/-- **A sum over the monomials of the residue copy at the modulus `1`**: the constant monomial
counts at a rule of extinction probability zero, and the monomials of the system carry the
coefficients conditioned on extinction. Here `F` is probabilistic and the summand at a monomial of
the copy depends on its monomial of `F` only. -/
theorem _root_.MonotonePolySystem.sum_coeff_residueCopy_one {V : Type*} [Fintype V]
    {F : MonotonePolySystem V} (hF : F.IsProbabilistic) (R : V) (j : ZMod 1)
    (f : (F.residueCopy 1).Monomial (R, j) → ℝ) (g : F.Monomial R → ℝ)
    (h : ∀ b, f (some b) = g b.1.1) :
    ∑ k, (F.residueCopy 1).coeff (R, j) k * f k =
      (if F.extinctionProb R = 0 then 1 else 0) * f none +
        ∑ k, F.coeff R k * (∏ S, F.extinctionProb S ^ F.exponent R k S) / F.extinctionProb R *
          g k := by
  let e : (F.residueCopy 1).Monomial (R, j) ≃ Option (F.Monomial R) :=
    { toFun := fun x => match x with
        | none => none
        | some b => some b.1.1
      invFun := fun x => match x with
        | none => none
        | some p => some ⟨⟨p, fun _ => 0⟩, Subsingleton.elim _ _⟩
      left_inv := fun x => match x with
        | none => rfl
        | some ⟨⟨p, α⟩, h⟩ => congrArg some (Subtype.ext (Sigma.ext rfl
            (heq_of_eq (funext fun _ => Subsingleton.elim _ _))))
      right_inv := fun x => match x with
        | none => rfl
        | some _ => rfl }
  rw [← e.symm.sum_comp, Fintype.sum_option]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun p _ => ?_)
  · rw [show e.symm none = none from rfl, MonotonePolySystem.coeff_residueCopy_none,
      MonotonePolySystem.residueMass_one hF]
  · rw [show e.symm (some p) = some ⟨⟨p, fun _ => 0⟩, Subsingleton.elim _ _⟩ from rfl, h,
      MonotonePolySystem.coeff_residueCopy_one hF]

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun}

/-! ### Charges on the monomials of the conditioned system -/

/-- The **charge source** at the rule `R`: the mean charge of the production used at `R` under the
law conditioned on finishing, `Σ_p Q(p|R) Π_S q_S ^ {c_p(S)} γ(p) / q_R`. JUNK VALUE: `1` at a rule
that never finishes. -/
def chargeSource (G : Skeleton V) (Q γ : G.ProdFun) (R : V) : ℝ :=
  if G.extinctionVector Q R = 0 then 1 else ∑ p, G.extinctionDualRows Q R p * γ R p

/-- A charge read on the monomials of the conditioned system: the charge of the production, and `1`
at the constant monomial of a rule that never finishes. -/
def conditionedSystemCharge (hQ : G.IsProperLaw Q) (γ : G.ProdFun) (x : V × ZMod 1) :
    (G.conditionedSystem Q hQ).Monomial x → ℝ
  | none => 1
  | some a => γ x.1 a.1.1

/-- The charge on the conditioned system of a law is nonnegative. Here `Q` is a proper law and the
charge is nonnegative. -/
theorem conditionedSystemCharge_nonneg (hQ : G.IsProperLaw Q) {γ : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p)
    (x : V × ZMod 1) (k : (G.conditionedSystem Q hQ).Monomial x) : 0 ≤ conditionedSystemCharge hQ γ
        x k := by
  rcases k with _ | a
  exacts [zero_le_one, hγ _ _]

/-- **A sum over the monomials of the conditioned system** against functions of the production: the
constant monomial counts at a rule that never finishes, the productions elsewhere. Here `Q` is a
proper law. -/
theorem sum_coeff_conditionedSystem (hQ : G.IsProperLaw Q) (R : V) (j : ZMod 1)
    (f : (G.conditionedSystem Q hQ).Monomial (R, j) → ℝ) (a : ℝ) (g : G.Production R → ℝ)
    (h0 : f none = a)
    (h1 : ∀ b, f (some b) = g b.1.1) :
    ∑ k, (G.conditionedSystem Q hQ).coeff (R, j) k * f k =
      if G.extinctionVector Q R = 0 then a else ∑ p, G.extinctionDualRows Q R p * g p := by
  refine (MonotonePolySystem.sum_coeff_residueCopy_one (isProbabilistic_offspringSystem hQ) R j f g
    h1).trans ?_
  rw [extinctionProb_offspringSystem hQ, h0]
  have h2 : ∀ p : G.Production R, (G.offspringSystem Q hQ.1).coeff R p *
      (∏ S, G.extinctionVector Q S ^ (G.offspringSystem Q hQ.1).exponent R p S) /
        G.extinctionVector Q R = G.extinctionDualRows Q R p := fun _ => rfl
  split_ifs with hR
  · rw [one_mul, add_eq_left]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [hR, div_zero, zero_mul]
  · rw [zero_mul, zero_add]
    exact Finset.sum_congr rfl fun p _ => congrArg (· * g p) (h2 p)

/-- The exponents of the conditioned system are the reference counts. Here `Q` is a proper law. -/
theorem exponent_conditionedSystem (hQ : G.IsProperLaw Q) (R : V) (j : ZMod 1)
    (b : {a : Σ k : (G.offspringSystem Q hQ.1).Monomial R,
      ((G.offspringSystem Q hQ.1).Slot R k → ZMod 1) // 1 + ∑ z, a.2 z = j}) (S : V)
    (i : ZMod 1) :
    (G.conditionedSystem Q hQ).exponent (R, j) (some b) (S, i) = G.mult R b.1.1 S :=
  MonotonePolySystem.exponent_residueCopy_one R b.1.1 b.1.2 j b.2 S i

/-- On the conditioned system the mean of the charge over the monomials of a rule is the charge
source. Here `Q` is a proper law. -/
theorem sum_coeff_mul_conditionedSystemCharge (hQ : G.IsProperLaw Q) (γ : G.ProdFun) :
    (fun x => ∑ k, (G.conditionedSystem Q hQ).coeff x k * conditionedSystemCharge hQ γ x k) =
      fun x => G.chargeSource Q γ x.1 :=
  funext fun x => sum_coeff_conditionedSystem hQ x.1 x.2 _ _ (γ x.1) rfl fun _ => rfl

/-- The charge source is nonnegative at a nonnegative charge. Here `Q` is a proper law. -/
theorem chargeSource_nonneg (hQ : G.IsProperLaw Q) {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p)
    (R : V) : 0 ≤ G.chargeSource Q γ R := by
  rw [chargeSource]
  split_ifs
  exacts [zero_le_one, Finset.sum_nonneg fun p _ =>
    mul_nonneg (extinctionDualRows_nonneg hQ R p) (hγ R p)]

/-! ### The charge constant -/

variable [DecidableEq V]

/-- The **charge constant** `c^γ(R)` of a proper law `Q` at a charge `γ`: that of its conditioned
system at the charge source of `γ`. At a nonnegative charge and a rule that may finish it is the
limit of the transform deficit over its order,
`PricedGrammars.Skeleton.tendsto_one_sub_chargeTransform_div_rpow`. -/
def chargeConstant (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (γ : G.ProdFun)
    (R : V) : ℝ :=
  (G.conditionedSystem Q hQ).chargeConstant (fun x => G.chargeSource Q γ x.1) (R, 0)

variable (hQ : G.IsProperLaw Q)
include hQ

/-- The charge constant is nonnegative at a nonnegative charge. Here `Q` is a proper law. -/
theorem chargeConstant_nonneg {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) (R : V) :
    0 ≤ G.chargeConstant Q hQ γ R :=
  MonotonePolySystem.chargeConstant_nonneg (leastSolution_conditionedSystem hQ)
    (fun x => chargeSource_nonneg hQ hγ x.1) (R, 0)

omit [DecidableEq V] in
/-- The charge source of a charge positive on the productions of positive probability is positive.
Here `Q` is a proper law and the charge is nonnegative. -/
theorem chargeSource_pos {γ : G.ProdFun} (hγ0 : ∀ R p, 0 ≤ γ R p)
    (hγ : ∀ R p, 0 < Q R p → 0 < γ R p) (R : V) : 0 < G.chargeSource Q γ R := by
  rw [chargeSource]
  split_ifs with hR
  · exact one_pos
  have hs := sum_extinctionDualRows hQ ((extinctionVector_nonneg_of_isProperLaw hQ _).lt_of_ne' hR)
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  have hp' := (extinctionDualRows_nonneg hQ R p).lt_of_ne' hp
  refine Finset.sum_pos' (fun p _ => mul_nonneg (extinctionDualRows_nonneg hQ R p) (hγ0 R p))
    ⟨p, Finset.mem_univ p, mul_pos hp' (hγ R p ((hQ.1 R p).lt_of_ne' fun h => hp ?_))⟩
  rw [extinctionDualRows_apply, h, zero_mul, zero_div]

/-- **The charge constant is positive** at a charge positive on the productions of positive
probability. Here `Q` is a proper law and the charge is nonnegative. -/
theorem chargeConstant_pos {γ : G.ProdFun} (hγ0 : ∀ R p, 0 ≤ γ R p)
    (hγ : ∀ R p, 0 < Q R p → 0 < γ R p) (R : V) : 0 < G.chargeConstant Q hQ γ R := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily (G.conditionedSystem Q hQ).meanMatrix_nonneg
  exact (MonotonePolySystem.isChargeConstant_chargeConstant (leastSolution_conditionedSystem hQ) huv
    fun x => chargeSource_nonneg hQ hγ0 x.1).pos (leastSolution_conditionedSystem hQ) huv
    (fun x => chargeSource_pos hQ hγ0 hγ x.1) (R, 0)

/-- **At the unit charge the charge constant is the size constant.** Here `Q` is a proper law. -/
theorem chargeConstant_unitCharge : G.chargeConstant Q hQ G.unitCharge = G.sizeConstant Q hQ := by
  have hd : (fun x : V × ZMod 1 => G.chargeSource Q G.unitCharge x.1) = fun _ => 1 := by
    funext x
    rw [chargeSource]
    split_ifs with hR
    · rfl
    · simpa [unitCharge] using sum_extinctionDualRows hQ
        ((extinctionVector_nonneg_of_isProperLaw hQ x.1).lt_of_ne' hR)
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily (G.conditionedSystem Q hQ).meanMatrix_nonneg
  have h := isSizeConstant_iff_isChargeConstant.1
    (MonotonePolySystem.isSizeConstant_sizeConstant (leastSolution_conditionedSystem hQ) huv)
  have h2 := MonotonePolySystem.eq_chargeConstant (leastSolution_conditionedSystem hQ) huv
    (fun _ => zero_le_one) h
  funext R
  rw [chargeConstant, hd, ← h2, sizeConstant]

/-! ### The transform deficit -/

omit [DecidableEq V] hQ in
/-- The **transform deficit** `1 − φ_R(t) / q_R`: one minus the charge transform under the law
conditioned on finishing, read on the rules of the conditioned system. JUNK VALUE: `1 − e^{−t}` at a
rule that never finishes, the transform deficit of a constant monomial of charge `1`. -/
def transformDeficit (G : Skeleton V) (Q ζ : G.ProdFun) (t : ℝ) (x : V × ZMod 1) : ℝ :=
  if G.extinctionVector Q x.1 = 0 then 1 - Real.exp (-t)
  else 1 - G.chargeTransform Q ζ t x.1 / G.extinctionVector Q x.1

omit [DecidableEq V] in
/-- The sum of the charge transform converges, at a nonnegative charge and `t ≥ 0`. Here `Q` is a
proper law. -/
theorem summable_prob_mul_exp {ζ : G.ProdFun} (hζ : ∀ R p, 0 ≤ ζ R p) {t : ℝ} (ht : 0 ≤ t)
    (R : V) : Summable fun τ : G.Derivation R => τ.prob Q * Real.exp (-(t * τ.pathStat ζ)) :=
  (summable_prob hQ R).of_nonneg_of_le
    (fun τ => mul_nonneg (Derivation.prob_nonneg hQ.1 τ) (Real.exp_pos _).le) fun τ =>
      mul_le_of_le_one_right (Derivation.prob_nonneg hQ.1 τ) (Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg ht (ChargeStatistic.pathStat_nonneg hζ τ))))

omit [DecidableEq V] in
/-- The charge transform is nonnegative. Here `Q` is a proper law. -/
theorem chargeTransform_nonneg {ζ : G.ProdFun} (t : ℝ) (R : V) :
    0 ≤ G.chargeTransform Q ζ t R :=
  tsum_nonneg fun τ => mul_nonneg (Derivation.prob_nonneg hQ.1 τ) (Real.exp_pos _).le

omit [DecidableEq V] in
/-- At a nonnegative charge and `t ≥ 0` the charge transform is at most the finishing probability.
Here `Q` is a proper law. -/
theorem chargeTransform_le {ζ : G.ProdFun} (hζ : ∀ R p, 0 ≤ ζ R p) {t : ℝ} (ht : 0 ≤ t) (R : V) :
    G.chargeTransform Q ζ t R ≤ G.extinctionVector Q R := by
  rw [← tsum_prob hQ R]
  exact (summable_prob_mul_exp hQ hζ ht R).tsum_le_tsum (fun τ =>
    mul_le_of_le_one_right (Derivation.prob_nonneg hQ.1 τ) (Real.exp_le_one_iff.2
      (neg_nonpos.2 (mul_nonneg ht (ChargeStatistic.pathStat_nonneg hζ τ))))) (summable_prob hQ R)

omit [DecidableEq V] in
/-- At a rule that may finish the charge transform is positive. Here `Q` is a proper law, the charge
is nonnegative and `t ≥ 0`. -/
theorem chargeTransform_pos {ζ : G.ProdFun} (hζ : ∀ R p, 0 ≤ ζ R p) {t : ℝ} (ht : 0 ≤ t) {R : V}
    (hR : G.extinctionVector Q R ≠ 0) : 0 < G.chargeTransform Q ζ t R := by
  have h : ∃ τ : G.Derivation R, τ.prob Q ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hR (by rw [← tsum_prob hQ R]; simp [hne])
  obtain ⟨τ, hτ⟩ := h
  exact (summable_prob_mul_exp hQ hζ ht R).tsum_pos
    (fun τ => mul_nonneg (Derivation.prob_nonneg hQ.1 τ) (Real.exp_pos _).le) τ
    (mul_pos ((Derivation.prob_nonneg hQ.1 τ).lt_of_ne' hτ) (Real.exp_pos _))

omit [DecidableEq V] in
/-- The charge transform at a rule is the finishing probability times one minus the transform
deficit. Here `Q` is a proper law, the charge is nonnegative and `t ≥ 0`. -/
theorem extinctionVector_mul_one_sub_transformDeficit {ζ : G.ProdFun} (hζ : ∀ R p, 0 ≤ ζ R p)
    {t : ℝ} (ht : 0 ≤ t) (S : V) (i : ZMod 1) :
    G.extinctionVector Q S * (1 - G.transformDeficit Q ζ t (S, i)) =
      G.chargeTransform Q ζ t S := by
  rw [transformDeficit]
  split_ifs with h
  · have h0 : G.extinctionVector Q S = 0 := h
    rw [h0, zero_mul]
    exact (le_antisymm (h0 ▸ chargeTransform_le hQ hζ ht S) (chargeTransform_nonneg hQ t S)).symm
  · have h0 : G.extinctionVector Q S ≠ 0 := h
    rw [sub_sub_cancel, mul_div_cancel₀ _ h0]

omit [DecidableEq V] in
/-- The transform deficit is nonnegative. Here `Q` is a proper law, the charge is nonnegative and
`t ≥ 0`. -/
theorem transformDeficit_nonneg {ζ : G.ProdFun} (hζ : ∀ R p, 0 ≤ ζ R p) {t : ℝ} (ht : 0 ≤ t)
    (x : V × ZMod 1) : 0 ≤ G.transformDeficit Q ζ t x := by
  rw [transformDeficit]
  split_ifs with h
  · exact sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))
  · exact sub_nonneg.2 (div_le_one_of_le₀ (chargeTransform_le hQ hζ ht _)
      (extinctionVector_nonneg_of_isProperLaw hQ _))

omit [DecidableEq V] in
/-- The transform deficit is at most one. Here `Q` is a proper law. -/
theorem transformDeficit_le_one {ζ : G.ProdFun} (t : ℝ) (x : V × ZMod 1) :
    G.transformDeficit Q ζ t x ≤ 1 := by
  rw [transformDeficit]
  split_ifs with h
  · exact sub_le_self _ (Real.exp_pos _).le
  · exact sub_le_self _ (div_nonneg (chargeTransform_nonneg hQ t _)
      (extinctionVector_nonneg_of_isProperLaw hQ _))

omit [DecidableEq V] in
/-- **The transform deficits of a law solve the equations of the conditioned system**, at a
nonnegative charge and `t ≥ 0`. Here `Q` is a proper law. -/
theorem isTransformDeficit_transformDeficit {ζ : G.ProdFun} (hζ : ∀ R p, 0 ≤ ζ R p) {t : ℝ}
    (ht : 0 ≤ t) :
    IsTransformDeficit (G.conditionedSystem Q hQ) (conditionedSystemCharge hQ ζ) t
        (G.transformDeficit Q ζ t)
        := by
  rintro ⟨R, j⟩
  rw [sum_coeff_conditionedSystem hQ R j _ (1 - Real.exp (-t))
      (fun p => 1 - Real.exp (-(t * ζ R p)) *
    ∏ S, (1 - G.transformDeficit Q ζ t (S, 0)) ^ G.mult R p S)
    (by
      rw [show conditionedSystemCharge hQ ζ (R, j) none = 1 from rfl, mul_one,
        Finset.prod_eq_one fun x _ => by
          rw [show (G.conditionedSystem Q hQ).exponent (R, j) none x = 0 from rfl, pow_zero],
              mul_one])
    (fun b => by simp only [Fintype.prod_prod_zmod_one, exponent_conditionedSystem hQ,
        conditionedSystemCharge])]
  rw [transformDeficit]
  split_ifs with hR
  · rfl
  have hR' : 0 < G.extinctionVector Q R :=
    (extinctionVector_nonneg_of_isProperLaw hQ _).lt_of_ne' hR
  refine (congrArg (· - _) (sum_extinctionDualRows hQ hR').symm).trans ?_
  rw [chargeTransform_eq hQ hζ ht, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_sub, mul_one, extinctionDualRows_apply]
  simp only [← extinctionVector_mul_one_sub_transformDeficit hQ hζ ht _ 0, mul_pow,
    Finset.prod_mul_distrib]
  ring

/-! ### The order of the transform deficit -/

omit [DecidableEq V] in
/-- The generating function of the size is the finishing probability times the tree function of the
conditioned system. Here `Q` is a proper law and `s ≥ 0` is the argument of the generating function.
-/
theorem tsum_prob_mul_pow_nodeCount (R : V) (j : ZMod 1) {s : ℝ} (hs0 : 0 ≤ s) :
    ∑' τ : G.Derivation R, τ.prob Q * s ^ nodeCount τ =
      G.extinctionVector Q R * ∑' n, (G.conditionedSystem Q hQ).treeCoeff (R, j) n * s ^ n := by
  have h := congrArg ENNReal.toReal (BranchingGap.sizeTransform_eq_tsum_strataSum Q s R)
  rw [BranchingGap.sizeTransform, ENNReal.tsum_toReal_eq fun τ => ENNReal.mul_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top,
    ENNReal.tsum_toReal_eq fun n => ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (by rw [strataSum_eq_ofReal_mul_treeCoeff_conditionedSystem hQ R j]; exact
          ENNReal.ofReal_ne_top)] at h
  rw [← tsum_mul_left]
  refine (tsum_congr fun τ => ?_).trans (h.trans (tsum_congr fun n => ?_))
  · rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs0,
      ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 τ), mul_comm]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs0,
      toReal_strataSum_eq_mul_treeCoeff_conditionedSystem hQ R j]
    ring

omit [DecidableEq V] in
/-- The transform deficit is at most one minus the tree function of the conditioned system at
`e^{−t K}`, for a charge at most `K`. Here `Q` is a proper law, the charge is nonnegative, `t ≥ 0`
and `R` is a rule that may finish. -/
theorem transformDeficit_le {ζ : G.ProdFun} (hζ : ∀ R p, 0 ≤ ζ R p) {K : ℝ}
    (hK : ∀ R p, ζ R p ≤ K) {t : ℝ} (ht : 0 ≤ t) {R : V} (hR : 0 < G.extinctionVector Q R)
    (j : ZMod 1) :
    G.transformDeficit Q ζ t (R, j) ≤
      1 - ∑' n, (G.conditionedSystem Q hQ).treeCoeff (R, j) n * Real.exp (-(t * K)) ^ n := by
  rw [transformDeficit, if_neg (show ¬G.extinctionVector Q (R, j).1 = 0 from hR.ne')]
  refine sub_le_sub_left ((le_div_iff₀ hR).2 ?_) 1
  rw [mul_comm, ← tsum_prob_mul_pow_nodeCount hQ R j (Real.exp_pos _).le]
  have hle : ∀ τ : G.Derivation R, τ.prob Q * Real.exp (-(t * K)) ^ nodeCount τ ≤
      τ.prob Q * Real.exp (-(t * τ.pathStat ζ)) := fun τ => by
    refine mul_le_mul_of_nonneg_left ?_ (Derivation.prob_nonneg hQ.1 τ)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have := τ.pathStat_le_mul_nodeCount fun u _ => hK u.1 u.2
    nlinarith
  exact ((summable_prob_mul_exp hQ hζ ht R).of_nonneg_of_le (fun τ => mul_nonneg
    (Derivation.prob_nonneg hQ.1 τ) (pow_nonneg (Real.exp_pos _).le _)) hle).tsum_le_tsum hle
    (summable_prob_mul_exp hQ hζ ht R)

/-- **The transform deficit is at most of order `t ^ {2^{−h(R)}}` as `t ↓ 0`**, at every nonnegative
charge. Here `Q` is a proper law and `h(R)` the critical height on the conditioned system. -/
theorem exists_transformDeficit_le_mul_rpow {ζ : G.ProdFun} (hζ : ∀ R p, 0 ≤ ζ R p) :
    ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, G.transformDeficit Q ζ t x ≤
      K * t ^ ((2 : ℝ) ^ ruleHeight (G.conditionedSystem Q hQ).meanMatrix x)⁻¹ := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily (G.conditionedSystem Q hQ).meanMatrix_nonneg
  obtain ⟨B, hB, hζB⟩ := exists_charge_le ζ
  have key : ∀ x : V × ZMod 1, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      G.transformDeficit Q ζ t x ≤
        K * t ^ ((2 : ℝ) ^ ruleHeight (G.conditionedSystem Q hQ).meanMatrix x)⁻¹ := by
    rintro ⟨R, j⟩
    set a := ((2 : ℝ) ^ ruleHeight (G.conditionedSystem Q hQ).meanMatrix (R, j))⁻¹ with ha
    have ha0 : 0 < a := by positivity
    have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    by_cases hR : G.extinctionVector Q R = 0
    · refine ⟨1, zero_le_one, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      rw [transformDeficit, if_pos (show G.extinctionVector Q (R, j).1 = 0 from hR), one_mul]
      have h1 := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le ha1
      rw [Real.rpow_one] at h1
      linarith [Real.add_one_le_exp (-t)]
    have hR' := (extinctionVector_nonneg_of_isProperLaw hQ R).lt_of_ne' hR
    have hlim := MonotonePolySystem.tendsto_one_sub_tsum_div_rpow (leastSolution_conditionedSystem
        hQ) huv
      (MonotonePolySystem.isSizeConstant_sizeConstant (leastSolution_conditionedSystem hQ) huv) (R,
          j)
    set c := (G.conditionedSystem Q hQ).sizeConstant (R, j)
    have hc : 0 ≤ c := (MonotonePolySystem.sizeConstant_pos (leastSolution_conditionedSystem hQ) (R,
        j)).le
    have hs : Tendsto (fun t : ℝ => Real.exp (-(t * B))) (𝓝[>] 0) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun t : ℝ => Real.exp (-(t * B))) 0 := by fun_prop
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos ht hB))
    refine ⟨(c + 1) * B ^ a, by positivity, ?_⟩
    filter_upwards [(hlim.comp hs).eventually_lt_const (lt_add_one c), self_mem_nhdsWithin]
      with t h1 ht
    have ht0 : 0 < t := ht
    have hs1 : 0 < 1 - Real.exp (-(t * B)) :=
      sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos ht0 hB)))
    have h2 := (div_lt_iff₀ (Real.rpow_pos_of_pos hs1 a)).1 h1
    have h3 : (1 - Real.exp (-(t * B))) ^ a ≤ (t * B) ^ a :=
      Real.rpow_le_rpow hs1.le (by linarith [Real.add_one_le_exp (-(t * B))]) ha0.le
    calc G.transformDeficit Q ζ t (R, j) ≤ _ := transformDeficit_le hQ hζ hζB ht0.le hR' j
      _ ≤ (c + 1) * (1 - Real.exp (-(t * B))) ^ a := h2.le
      _ ≤ (c + 1) * (t * B) ^ a := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = _ := by rw [Real.mul_rpow ht0.le hB.le]; ring
  choose K hK0 hK using key
  refine ⟨∑ x, K x, ?_⟩
  filter_upwards [eventually_all.2 hK, self_mem_nhdsWithin] with t h ht x
  exact (h x).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun y _ => hK0 y) (Finset.mem_univ x))
    (Real.rpow_nonneg (le_of_lt ht) _))

/-! ### The first order of the charge transform -/

/-- The first order of the transform deficit, on the conditioned system: over `t ^ {2^{−h}}`, `h`
the critical height there, it tends to the charge constant of the system. Here `Q` is a proper law
and the charge is nonnegative. -/
theorem tendsto_transformDeficit_div_rpow {ζ : G.ProdFun} (hζ : ∀ R p, 0 ≤ ζ R p)
    (x : V × ZMod 1) :
    Tendsto (fun t => G.transformDeficit Q ζ t x /
      t ^ ((2 : ℝ) ^ ruleHeight (G.conditionedSystem Q hQ).meanMatrix x)⁻¹) (𝓝[>] 0)
      (𝓝 ((G.conditionedSystem Q hQ).chargeConstant (fun x => G.chargeSource Q ζ x.1) x)) := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily (G.conditionedSystem Q hQ).meanMatrix_nonneg
  obtain ⟨K, hK⟩ := exists_transformDeficit_le_mul_rpow hQ hζ
  have hc := MonotonePolySystem.isChargeConstant_chargeConstant (leastSolution_conditionedSystem hQ)
      huv
    fun x : V × ZMod 1 => chargeSource_nonneg hQ hζ x.1
  rw [← sum_coeff_mul_conditionedSystemCharge hQ ζ] at hc ⊢
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t := by
    filter_upwards [self_mem_nhdsWithin] with t ht using le_of_lt ht
  exact tendsto_div_rpow_of_isChargeConstant (leastSolution_conditionedSystem hQ) huv
    (conditionedSystemCharge_nonneg hQ hζ) hc tendsto_id
    (hpos.mono fun t ht => transformDeficit_nonneg hQ hζ ht)
    (Eventually.of_forall fun t => transformDeficit_le_one hQ t)
    (hpos.mono fun t ht => isTransformDeficit_transformDeficit hQ hζ ht) hK x

omit [DecidableEq V] in
/-- As `t ↓ 0` the charge transform tends to the finishing probability. Here `Q` is a proper law and
the charge is nonnegative. -/
theorem tendsto_chargeTransform {ζ : G.ProdFun} (hζ : ∀ R p, 0 ≤ ζ R p) (R : V) :
    Tendsto (fun t => G.chargeTransform Q ζ t R) (𝓝[>] 0) (𝓝 (G.extinctionVector Q R)) := by
  classical
  have ha : (0 : ℝ) < ((2 : ℝ) ^ ruleHeight (G.conditionedSystem Q hQ).meanMatrix (R, 0))⁻¹ := by
      positivity
  have h1 : Tendsto (fun t : ℝ => t ^ ((2 : ℝ) ^
      ruleHeight (G.conditionedSystem Q hQ).meanMatrix (R, 0))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 _ (Or.inr ha.le)).tendsto
    rw [Real.zero_rpow ha.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (((tendsto_transformDeficit_div_rpow hQ hζ (R, 0)).mul h1).const_sub 1).const_mul
    (G.extinctionVector Q R)
  rw [mul_zero, sub_zero, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne',
    extinctionVector_mul_one_sub_transformDeficit hQ hζ (le_of_lt ht)]

/-- **The first order of the charge transform.** At every proper law and every nonnegative charge
`γ`, at a rule that may finish, `(1 − φ_R(t) / q_R) / t ^ {2^{−h(R)}} → c^γ(R)` as `t ↓ 0`. Here
`q_R` is the finishing probability of `R`, `h(R)` its critical height, `φ_R` the charge transform at
`γ` and `c^γ` the charge constant. -/
theorem tendsto_one_sub_chargeTransform_div_rpow {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) {R : V}
    (hR : 0 < G.extinctionVector Q R) :
    Tendsto (fun t => (1 - G.chargeTransform Q γ t R / G.extinctionVector Q R) /
      t ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) (𝓝[>] 0) (𝓝 (G.chargeConstant Q hQ γ R)) := by
  have h := tendsto_transformDeficit_div_rpow hQ hγ (R, 0)
  rw [ruleHeight_conditionedSystem hQ] at h
  refine h.congr fun t => ?_
  rw [transformDeficit, if_neg (show ¬G.extinctionVector Q (R, 0).1 = 0 from hR.ne')]

end PricedGrammars.Skeleton
