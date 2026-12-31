/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareTuning
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.GDelta.MetrizableSpace
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.LinearAlgebra.SumIff
import PricedGrammars.Estimation.MomentMapDerivative
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# The rank of the residual Jacobian

At a positive charge on a productive skeleton, the residual Jacobian `J_res = ∂Γ̄/∂η`
of the solved charges in the share logits factors as the resolvent `(I − J)⁻¹` (invertible) times
a matrix whose column of a production `p` of a rule `R` is the one-hot vector of `R` carrying the
logit source `P(p|R)·(Γ̄(p) − Γ̄(R))`. The logit source of a rule vanishes exactly when the solved
charges through the productions of that rule are all equal. Hence the rank of `J_res` is the number
of rules whose solved charges through the productions are not all equal, the column block of each
rule has rank at most one, and `J_res` is injective on gauge-fixed directions exactly when every
rule has at most two productions, with unequal solved charges through them where it has two.

## Main results

* `Skeleton.logitSource_ne_zero_iff`, `Skeleton.exists_logitSource_ne_zero_iff` — at a positive
  charge on a productive skeleton, as in the next three items: the logit source of a production
  vanishes iff the solved charge through it is the rule's; some logit source of a rule is nonzero
  iff the rule's solved charges through the productions are not all equal.
* `Skeleton.rank_residualJacobian` — `rank J_res` is the number of rules with unequal
  solved charges through the productions.
* `Skeleton.rank_residualJacobian_submatrix_le_one` — each rule's column block has rank at
  most one.
* `Skeleton.isQuotientFullRank_iff` — full column rank on the gauge quotient iff every rule
  has at most two productions, with unequal solved charges through them where it has two.
* `Skeleton.cutIf_residualJacobian_rank` — the three statements on either arm of an admissible
  grammar.
* `Skeleton.cutIf_rank_residualJacobian_eq_card` — on either arm of an admissible grammar, the rank
  counts the rules reachable from the start with at least two productions and two different
  production charges.
* `Skeleton.eventually_prodChargeFun_eq_of_rank` — at a positive charge with continuous solved
  charges on a productive skeleton, where the rank is constant near given logits, the rules with
  equal production charges there keep them equal nearby.

## Modeling decisions

* **The solved charges are those of the moment map**: `Γ̄ = Γ̄_{γ,σ(η)}`, and `Γ̄(p)` is
  `prodChargeFun` at `Γ̄`.
* **Rank is Mathlib's `Matrix.rank`** over `ℝ`; the gauge quotient is read through
  `IsQuotientFullRank` (injectivity on gauge-fixed flat directions).

## Scope

Rank statements at one logit vector, and near one where the rank is constant. Nothing here bounds
the smallest gain on the gauge quotient.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {H : Skeleton V}

/-! ### The logit source vanishes exactly at equal solved charges through the productions -/

/-- **The logit source of a production vanishes iff the solved charge through it is the rule's**:
`P(p|R)·(Γ̄(p) − Γ̄(R)) ≠ 0 ↔ Γ̄(p) ≠ Γ̄(R)`, the pricing output being strictly positive. Here `H`
is productive and `γ` a positive charge. -/
theorem logitSource_ne_zero_iff (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) (R : V) (p : H.Production R) :
    H.logitSource γ (H.softmaxShare η) R p ≠ 0 ↔
      H.prodChargeFun γ (H.momentMap γ η) R p ≠ H.momentMap γ η R := by
  have hW :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
          (H.softmaxShare_pos η) hG
  have hP := UnnormalizedSharePricing.pricingOutput_pos hγ (H.softmaxShare_pos η) hW R p
  rw [logitSource_apply, ne_eq, mul_eq_zero, not_or, sub_eq_zero]
  exact ⟨fun h => h.2, fun h => ⟨hP.ne', h⟩⟩

/-- **Some logit source of a rule is nonzero iff the rule's production charges are not all equal.**
Here `H` is productive and `γ` a positive charge. -/
theorem exists_logitSource_ne_zero_iff (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) (R : V) :
    (∃ p : H.Production R, H.logitSource γ (H.softmaxShare η) R p ≠ 0) ↔
      ∃ p q : H.Production R, H.prodChargeFun γ (H.momentMap γ η) R p ≠
        H.prodChargeFun γ (H.momentMap γ η) R q := by
  have hW :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
          (H.softmaxShare_pos η) hG
  set Γp := H.prodChargeFun γ (H.momentMap γ η) R with hΓp
  set W := H.momentMap γ η R with hWdef
  constructor
  · rintro ⟨p, hp⟩
    rw [logitSource_ne_zero_iff hG hγ] at hp
    by_contra hall
    push Not at hall
    have hsum := sum_logitSource hG hγ η R
    have hterm : ∀ q : H.Production R, H.logitSource γ (H.softmaxShare η) R q =
        H.pricingOutput γ (H.softmaxShare η) (H.chargedLfp γ (H.softmaxShare η)) R q *
          (Γp p - W) := by
      intro q
      rw [logitSource_apply, ← hall q p]
      rfl
    simp_rw [hterm] at hsum
    rw [← Finset.sum_mul] at hsum
    have hpos : 0 < ∑ q : H.Production R,
        H.pricingOutput γ (H.softmaxShare η) (H.chargedLfp γ (H.softmaxShare η)) R q :=
      Finset.sum_pos (fun q _ => UnnormalizedSharePricing.pricingOutput_pos hγ
        (H.softmaxShare_pos η) hW R q) ⟨p, Finset.mem_univ p⟩
    rcases mul_eq_zero.mp hsum with h | h
    · exact hpos.ne' h
    · exact hp (sub_eq_zero.mp h)
  · rintro ⟨p, q, hpq⟩
    by_cases hp : Γp p = W
    · refine ⟨q, (logitSource_ne_zero_iff hG hγ η R q).mpr ?_⟩
      intro hq
      exact hpq (hp.trans hq.symm)
    · exact ⟨p, (logitSource_ne_zero_iff hG hγ η R p).mpr hp⟩

/-! ### The factorisation through the resolvent -/

section Factor

/-- On a productive skeleton, at a positive charge, the resolvent `I − J` at the softmax shares has
a unit determinant. -/
theorem isUnit_det_one_sub_solverJacobian [DecidableEq V] (hG : H.Productive)
    {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) :
    IsUnit (1 - H.solverJacobian γ (H.softmaxShare η)).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (ChargedSolveAnalytic.isUnit_one_sub_tangentMap hγ (H.softmaxShare_pos η)
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
          (H.softmaxShare_pos η) hG))

/-- The resolvent `(I − J)⁻¹` of the solver Jacobian `J` at the softmax shares of any logits has a
unit determinant. Here `H` is productive and `γ` is a positive charge. -/
theorem isUnit_det_inv_one_sub_solverJacobian [DecidableEq V]
    (hG : H.Productive) {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) :
    IsUnit (1 - H.solverJacobian γ (H.softmaxShare η))⁻¹.det := by
  rw [det_nonsing_inv]
  exact (isUnit_det_one_sub_solverJacobian hG hγ η).ringInverse

variable [DecidableEq (Σ R : V, H.Production R)]

/-- **The residual Jacobian factors through the resolvent**: `J_res = (I − J)⁻¹·D` with `D[T, ⟨R,
p⟩] = e_R(T)·P(p|R)·(Γ̄(p) − Γ̄(R))`. Here `H` is productive and `γ` a positive charge. -/
theorem residualJacobian_eq_inv_mul [DecidableEq V] (hG : H.Productive)
    {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) :
    H.residualJacobian γ η = (1 - H.solverJacobian γ (H.softmaxShare η))⁻¹ *
      Matrix.of fun (T : V) (a : Σ R : V, H.Production R) =>
        (Pi.single a.1 (H.logitSource γ (H.softmaxShare η) a.1 a.2) : V → ℝ) T := by
  ext S ⟨R, p⟩
  rw [residualJacobian_apply_eq_mulVec hG hγ]
  rfl

/-- **The rank of the residual Jacobian** is the number of rules whose production charges are not
all equal. Here `H` is productive and `γ` a positive charge. -/
theorem rank_residualJacobian (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun)
    [DecidablePred fun R : V => ∃ p q : H.Production R,
      H.prodChargeFun γ (H.momentMap γ η) R p ≠ H.prodChargeFun γ (H.momentMap γ η) R q] :
    (H.residualJacobian γ η).rank =
      (Finset.univ.filter fun R : V => ∃ p q : H.Production R,
        H.prodChargeFun γ (H.momentMap γ η) R p ≠ H.prodChargeFun γ (H.momentMap γ η) R
            q).card := by
  classical
  set L := H.logitSource γ (H.softmaxShare η) with hL
  set D : Matrix V (Σ R : V, H.Production R) ℝ :=
    Matrix.of fun (T : V) (a : Σ R : V, H.Production R) => (Pi.single a.1 (L a.1 a.2) : V → ℝ) T
    with hD
  have hDD : D * Dᵀ = diagonal fun R => ∑ p : H.Production R, L R p ^ 2 := by
    ext T T'
    rw [mul_apply, Fintype.sum_sigma, diagonal_apply]
    by_cases hTT : T = T'
    · subst hTT
      rw [if_pos rfl, Finset.sum_eq_single T]
      · refine Finset.sum_congr rfl fun p _ => ?_
        simp [hD, sq]
      · intro R _ hR
        refine Finset.sum_eq_zero fun p _ => ?_
        simp [hD, Pi.single_apply, Ne.symm hR]
      · simp
    · rw [if_neg hTT]
      refine Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun p _ => ?_
      by_cases hR : R = T
      · subst hR
        simp [hD, Pi.single_apply, Ne.symm hTT]
      · simp [hD, Pi.single_apply, Ne.symm hR]
  rw [residualJacobian_eq_inv_mul hG hγ,
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_inv_one_sub_solverJacobian hG hγ η),
    ← rank_self_mul_transpose, hDD, rank_diagonal, Fintype.card_subtype]
  congr 1
  refine Finset.filter_congr fun R _ => ?_
  rw [← exists_logitSource_ne_zero_iff hG hγ η R, Ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg _)]
  simp [hL]

/-- **The column block of a rule has rank at most one**: rule-indexed solved-charge targets identify
at most one direction per rule. Here `H` is productive and `γ` a positive charge. -/
theorem rank_residualJacobian_submatrix_le_one (hG : H.Productive)
    {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) (R : V) :
    ((H.residualJacobian γ η).submatrix id (Sigma.mk (β := H.Production) R)).rank ≤ 1 := by
  classical
  have h : (H.residualJacobian γ η).submatrix id (Sigma.mk (β := H.Production) R) =
      vecMulVec (fun S => (1 - H.solverJacobian γ (H.softmaxShare η))⁻¹ S R)
        (H.logitSource γ (H.softmaxShare η) R) := by
    ext S p
    rw [submatrix_apply, id, residualJacobian_apply_eq_mul hG hγ, vecMulVec_apply]
  rw [h]
  exact rank_vecMulVec_le _ _

/-- **Full column rank on the gauge quotient**: the residual Jacobian kills no nonzero gauge-fixed
direction iff every rule has at most two productions, with unequal production charges where it has
two. Here `H` is productive and `γ` a positive charge. -/
theorem isQuotientFullRank_iff (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) :
    H.IsQuotientFullRank γ η ↔
      ∀ R : V, H.n R ≤ 2 ∧ (H.n R = 2 → ∃ p q : H.Production R,
        H.prodChargeFun γ (H.momentMap γ η) R p ≠ H.prodChargeFun γ (H.momentMap γ
            η) R q) := by
  classical
  set L := H.logitSource γ (H.softmaxShare η) with hL
  -- the kernel condition, rule by rule
  have hmul : ∀ v : (Σ R : V, H.Production R) → ℝ,
      H.residualJacobian γ η *ᵥ v = 0 ↔ ∀ R, ∑ p : H.Production R, L R p * v ⟨R, p⟩ = 0 := by
    intro v
    have hDv : (Matrix.of fun (T : V) (a : Σ R : V, H.Production R) =>
        (Pi.single a.1 (L a.1 a.2) : V → ℝ) T) *ᵥ v =
          fun R => ∑ p : H.Production R, L R p * v ⟨R, p⟩ := by
      funext T
      rw [mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single T]
      · simp
      · intro R _ hR
        refine Finset.sum_eq_zero fun p _ => ?_
        simp [Pi.single_apply, Ne.symm hR]
      · simp
    rw [residualJacobian_eq_inv_mul hG hγ, ← mulVec_mulVec, hDv]
    constructor
    · intro h
      have h0 := eq_zero_of_mulVec_eq_zero
        (isUnit_det_inv_one_sub_solverJacobian hG hγ η).ne_zero h
      exact fun R => congrFun h0 R
    · intro h
      have h0 : (fun R => ∑ p : H.Production R, L R p * v ⟨R, p⟩) = 0 := funext h
      rw [h0, mulVec_zero]
  have hrule : ∀ R : V, (∀ x : H.Production R → ℝ, ∑ p, x p = 0 → ∑ p, L R p * x p = 0 → x = 0) ↔
      H.n R ≤ 2 ∧ (H.n R = 2 → ∃ p q : H.Production R,
        H.prodChargeFun γ (H.momentMap γ η) R p ≠ H.prodChargeFun γ (H.momentMap γ
            η) R q) := by
    intro R
    rw [Finset.forall_eq_zero_of_sum_iff (L R) (sum_logitSource hG hγ η R),
      ← exists_logitSource_ne_zero_iff hG hγ η R]
    have : L R ≠ 0 ↔ ∃ p, L R p ≠ 0 := by
      rw [Ne, funext_iff]
      push Not
      rfl
    rw [this]
    rfl
  simp_rw [← hrule]
  constructor
  · intro hfr R x hx hfx
    have hv := hfr (Sigma.uncurry (Pi.single (M := fun T => H.Production T → ℝ) R x))
      (by
        intro T
        rw [Sigma.curry_uncurry]
        by_cases hT : T = R
        · subst hT
          simpa using hx
        · simp [hT])
      ((hmul _).mpr (by
        intro T
        by_cases hT : T = R
        · subst hT
          simpa [Sigma.uncurry] using hfx
        · simp [Sigma.uncurry, hT]))
    funext p
    have := congrFun hv ⟨R, p⟩
    simpa [Sigma.uncurry] using this
  · intro hr v hv hJv
    have h := (hmul v).mp hJv
    funext ⟨R, p⟩
    have := hr R (fun q => v ⟨R, q⟩) (hv R) (h R)
    exact congrFun this p

end Factor

/-! ### The admissible grammar, on either arm -/

section Accepted

/-- **The rank of the residual Jacobian at an admissible grammar**, on either arm: `rank J_res` is
the number of rules whose production charges are not all equal; each rule's
column block has rank at most one; and `J_res` has full column rank on the gauge quotient iff every
rule has at most two productions, with unequal solved charges through them where it has two. -/
theorem cutIf_residualJacobian_rank [DecidableEq V] {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (η : G.ProdFun)
    [DecidablePred fun R : V => ∃ p q : G.Production R,
      (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ η) R p ≠
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ η) R q] :
    ((G.cutIf cut).residualJacobian γ η).rank =
      (Finset.univ.filter fun R : V => ∃ p q : G.Production R,
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ η) R p ≠
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
              η) R q).card ∧
    (∀ R : V, (((G.cutIf cut).residualJacobian γ η).submatrix id
      (Sigma.mk (β := G.Production) R)).rank ≤ 1) ∧
    ((G.cutIf cut).IsQuotientFullRank γ η ↔
      ∀ R : V, G.n R ≤ 2 ∧ (G.n R = 2 → ∃ p q : G.Production R,
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ η) R p ≠
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
              η) R q)) := by
  have hG := G.cutIf_productive cut hadm.productive
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  exact ⟨(rank_residualJacobian hG hγ η).trans
      (congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)),
    fun R => rank_residualJacobian_submatrix_le_one hG hγ η R,
    isQuotientFullRank_iff hG hγ η⟩

section

open Filter Topology
open scoped ContDiff
variable {V : Type*} [Fintype V] {H : Skeleton V}
variable [DecidableEq V]

open Classical in
/-- **The rank counts the reachable rules with unequal solved charges through their productions.**
At an admissible grammar, on either arm, the rank of the residual Jacobian at logits `η` is the
number of rules reachable from the start with at least two productions and two productions of
different production charges at the solved charges `Γ̄(η)`. -/
theorem cutIf_rank_residualJacobian_eq_card (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (η : G.ProdFun) :
    ((G.cutIf cut).residualJacobian γ η).rank =
      (Finset.univ.filter fun R : V => G.Reach s R ∧ 2 ≤ G.n R ∧ ∃ p q : G.Production R,
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ η) R p ≠
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
              η) R q).card := by
  rw [(cutIf_residualJacobian_rank hadm cut η).1]
  congr 1
  refine Finset.filter_congr fun R _ => ⟨fun hex => ⟨hadm.preconditioned R, ?_, hex⟩,
    fun h => h.2.2⟩
  obtain ⟨p, q, hpq⟩ := hex
  exact Fintype.one_lt_card_iff.mpr ⟨p, q, fun h => hpq (by rw [h])⟩

open Classical in
/-- If the residual Jacobian has the same rank `r` at all logits of an open set containing `ηtrue`,
then at all logits near `ηtrue` its rank is the one at `ηtrue`. -/
theorem eventually_rank_residualJacobian_eq {V : Type*} [Fintype V]
    {H : PricedGrammars.Skeleton V} [DecidableEq ((R : V) × H.Production R)]
    {γ ηtrue : H.ProdFun} {r : ℕ} {U : Set H.ProdFun} (hU : IsOpen U) (hηU : ηtrue ∈ U)
    (hUr : ∀ η ∈ U, (H.residualJacobian γ η).rank = r) : ∀ᶠ (η : H.ProdFun) in nhds ηtrue,
    (H.residualJacobian γ η).rank = (H.residualJacobian γ ηtrue).rank := by
  filter_upwards [hU.mem_nhds hηU] with η hη
  rw [hUr η hη, hUr ηtrue hηU]

open Classical in
/-- **Constant rank keeps equal production charges equal nearby.** On a productive skeleton, at a
positive charge with continuous solved charges `Γ̄`, let the residual Jacobian have the rank it has
at logits `ηtrue` at all logits near `ηtrue`. Then at all logits `η` near `ηtrue`, every rule whose
production charges are all equal at `Γ̄(ηtrue)` has them all equal at `Γ̄(η)`. -/
theorem eventually_prodChargeFun_eq_of_rank {V : Type*} [Fintype V]
    {H : PricedGrammars.Skeleton V} [DecidableEq ((R : V) × H.Production R)]
    (hprod : H.Productive) {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ)
    (hWc : Continuous (H.momentMap γ)) {ηtrue : H.ProdFun}
    (hrank : ∀ᶠ (η : H.ProdFun) in nhds ηtrue,
      (H.residualJacobian γ η).rank = (H.residualJacobian γ ηtrue).rank) :
    ∀ᶠ (η : H.ProdFun) in nhds ηtrue, ∀ (R : V),
      (∀ (p q : H.Production R), H.prodChargeFun γ (H.momentMap γ ηtrue) R p =
        H.prodChargeFun γ (H.momentMap γ ηtrue) R q) →
      ∀ (p q : H.Production R), H.prodChargeFun γ (H.momentMap γ η) R p =
        H.prodChargeFun γ (H.momentMap γ η) R q :=
    by
  classical
  have hpwc : ∀ R (p : H.Production R), Continuous fun η : H.ProdFun =>
      H.prodChargeFun γ (H.momentMap γ η) R p := by
    intro R p
    simp only [prodChargeFun_apply]
    exact continuous_const.add (continuous_finsetSum _ fun S _ =>
      continuous_const.mul ((continuous_apply S).comp hWc))
  set P : H.ProdFun → V → Prop := fun η R => ∃ p q : H.Production R,
      H.prodChargeFun γ (H.momentMap γ η) R p ≠ H.prodChargeFun γ (H.momentMap γ η) R q
    with hPdef
  have hopen : ∀ᶠ η in 𝓝 ηtrue, ∀ R, P ηtrue R → P η R := by
    refine eventually_all.mpr fun R => ?_
    by_cases hR : P ηtrue R
    · obtain ⟨p, q, hpq⟩ := hR
      exact (((hpwc R p).sub (hpwc R q)).continuousAt.eventually_ne
        (sub_ne_zero.mpr hpq)).mono fun η h _ => ⟨p, q, sub_ne_zero.mp h⟩
    · exact Eventually.of_forall fun η h => absurd h hR
  filter_upwards [hopen, hrank] with η hη hηr
  intro R hR p q
  by_contra hne
  have hsub : Finset.univ.filter (P ηtrue) ⊂ Finset.univ.filter (P η) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun R' hR' => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR' ⊢
      exact hη R' hR'
    · have hmem : R ∈ Finset.univ.filter (P η) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨p, q, hne⟩
      rw [← h] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨p', q', h'⟩ := hmem
      exact h' (hR p' q')
  have hlt := Finset.card_lt_card hsub
  have hrk : ∀ η', (H.residualJacobian γ η').rank = (Finset.univ.filter (P η')).card :=
    fun η' => by convert rank_residualJacobian hprod hγ η'
  rw [← hrk, ← hrk, hηr] at hlt
  exact lt_irrefl _ hlt

end

end Accepted

end Skeleton

end PricedGrammars
