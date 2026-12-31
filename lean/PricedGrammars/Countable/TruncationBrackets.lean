/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LeastFixedPoint
public import PricedGrammars.Countable.Moments
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# Truncation brackets: the iterates from zero and from the structural bound

On a countable skeleton at a charge `γ` and shares `m`, the iterate from zero `Φ_m^n(0)` and the
iterate from the structural bound `Φ_m^n(bnd_m)` bracket the least fixed point `Γ̄_m` at every step,
`Φ_m^n(0) ≤ Γ̄_m ≤ Φ_m^n(bnd_m)`. That the first increases and the second decreases to `Γ̄_m`, under
a charge floor at share scale at most one, is in
`PricedGrammars.Countable.TruncationBracketsGeneral`. Here: under a charge floor at share scale at
most one, the iteration from any supersolution finite at every rule converges to `Γ̄_m`. The
iterates from zero satisfy a first-step recursion. At a positive charge and a vector `x` finite at
every rule, the charge per node plus the mean matrix acting on `x` of the row `m_p·Φ_m(x)(R)/γ_x(p)`
equals `ms_R(m)·Φ_m(x)(R)`, and the row is a probability row where `Φ_m(x)(R)` is finite and
positive; at a closed share profile, wherever `Φ_m^k(0)` is finite, this gives `Φ_m^{k+1}(0) = d_k +
M_k Φ_m^k(0)` with `d_k`, `M_k` the charge per node and mean matrix of that row at `Φ_m^k(0)`. Read
on the grammar unrolled to depth `n`, whose leaf productions carry zero in place of the charge, this
recursion is the first-step recursion of that grammar's expected charge; that reading is proved in
`PricedGrammars/Countable/IterateUnrolledCharge.lean`. The uncapped depth-unrolled skeleton
`CountableSkeleton.depthUnrolled` is constructed, and
`CountableSkeleton.depthUnrolled_frozen_iterates` reads `Φ_m^n(0)` at its root copies as the least
fixed point with the copies of depth at least `n` held at `0`.

## Main results

* `CountableSkeleton.chargedLfp_le_iterate_of_isSupersolution` — every iterate from a
  supersolution lies above `Γ̄_m`; no hypothesis.
* `CountableSkeleton.chargedPhiAtShares_iInf_iterate_of_isSupersolution` — the limit of the
  iteration from a supersolution is a fixed point; no hypothesis.
* `CountableSkeleton.tendsto_iterate_of_isSupersolution` — under a charge floor at share scale at
  most one, the iteration from a supersolution finite at every rule converges to `Γ̄_m`.
* `CountableSkeleton.chargePerNode_add_meanMatrix_smul_eq_shareScale_mul` — at a positive charge
  and a finite vector `x`, the row `Q_x(p|R) = m_p·Φ_m(x)(R)/γ_x(p)` has
  `d^γ_{Q_x}(R) + (M_{Q_x} x)(R) = ms_R(m)·Φ_m(x)(R)`.
* `CountableSkeleton.tsum_stepRow` — that row sums to one where `Φ_m(x)(R)` is finite and positive.
* `CountableSkeleton.iterate_succ_zero_eq_chargePerNode_add_meanMatrix_smul` — at a closed share
  profile and a positive charge, wherever `Φ_m^k(0)` is finite,
  `Φ_m^{k+1}(0) = d^γ_{Q_k} + M_{Q_k} Φ_m^k(0)` with `Q_k` the row at `Φ_m^k(0)`.
* `CountableSkeleton.tsum_stepRow_iterate` — the row at the iterate,
  `Σ_p m_p·Φ_m^{n+1}(0)(R)/γ_{Φ_m^n(0)}(p)`, sums to one where `Φ_m^{n+1}(0)(R)` is finite and
  positive; no other hypothesis.
* `CountableSkeleton.iterate_succ_zero_recursion_of_hasChargeFloor` — on a productive skeleton,
  under a charge floor, at a share profile, at every `n`: `Φ_m^{n+1}(0)` is the charge per node plus
  the mean matrix acting on `Φ_m^n(0)` of that row, and the row sums to one at every rule where
  `Φ_m^{n+1}(0)` is positive.

## Modeling decisions

* **The structural bound is the countable one.** `CountableSkeleton.structuralBound` recurses on
  productive depth along the countable skeleton's witness productions; it is a finite
  supersolution at unnormalised shares on a productive skeleton.
* **Unnormalised shares of share scale at most one.** The convergence under a charge floor is stated
  at shares with `ms_R(m) ≤ 1` at every rule; the recursion of the iterates from zero uses share
  scale one, and is stated at a share profile or a closed share profile.
* **The recursion, not the unrolled grammar.** What is proved is the one-step identity
  `Φ_m^{k+1}(0) = d_k + M_k Φ_m^k(0)` on the given skeleton. The grammar unrolled to depth `n` (a
  copy of every rule at every depth below `n`, references going one depth down, leaf productions at
  depth `n` with zero in place of the charge) would price to `Φ_m^{n-k}(0)` at depth `k`, and its
  expected charge obeys the same first-step recursion
  (`PricedGrammars/Countable/IterateUnrolledCharge.lean`).
* **The step row is written at the iterate.** Its numerator is `Φ_m^{n+1}(0)(R)`, the iterate
  itself, so that the recursion and the probability row read the same function; on a productive
  skeleton every iterate from zero lies below `Γ̄_m`, which a charge floor keeps finite.

## Scope

The convergence of the iterates from the structural bound and from a supersolution is proved under a
charge floor at share scale at most one; without a floor the iterates from a supersolution decrease
to a fixed point that may lie above `Γ̄_m`. The convergence from zero needs the positive rule floor
(RF), which a charge floor gives at share scale at most one. No rate of convergence is claimed. The
rule truncation (rules beyond an enumeration index priced at `∞`), the computability of `Γ̄_m` on a
computable presentation, and the network reading of the brackets are not treated. That `Φ_m^n(0)` is
the exact expected charge of the grammar unrolled to depth `n` is proved in
`PricedGrammars/Countable/IterateUnrolledCharge.lean`; here only the first-step recursion of the
iterates from zero is. On the uncapped depth-unrolled skeleton the iterates from zero are read at
the root copies held at `0` from depth `n` (`CountableSkeleton.depthUnrolled_frozen_iterates`).

## Tags

countable skeleton, charged operator, truncation, bracket, iterate from zero, structural bound,
supersolution, first-step recursion
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The iteration from a supersolution -/

/-- The iteration of the charged operator from a supersolution decreases. -/
theorem antitone_iterate_of_isSupersolution {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞} (hy : G.IsSupersolution γ m y) :
    Antitone fun n => (G.chargedPhiAtShares γ m)^[n] y :=
  (G.chargedPhiAtShares γ m).monotone.antitone_iterate_of_map_le hy

/-- **Every iterate from a supersolution lies above the least fixed point**; no hypothesis. -/
theorem chargedLfp_le_iterate_of_isSupersolution {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞} (hy : G.IsSupersolution γ m y) (n : ℕ) :
    G.chargedLfp γ m ≤ (G.chargedPhiAtShares γ m)^[n] y :=
  (Function.iterate_fixed (chargedPhiAtShares_chargedLfp γ m) n).symm.trans_le
    ((G.chargedPhiAtShares γ m).monotone.iterate n (chargedLfp_le_of_isSupersolution hy))

/-- **The limit of the iteration from a supersolution is a fixed point** of the charged operator; no
hypothesis. -/
theorem chargedPhiAtShares_iInf_iterate_of_isSupersolution {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞} (hy : G.IsSupersolution γ m y) :
    G.chargedPhiAtShares γ m (⨅ n, (G.chargedPhiAtShares γ m)^[n] y) =
      ⨅ n, (G.chargedPhiAtShares γ m)^[n] y := by
  rw [chargedPhiAtShares_iInf γ m (antitone_iterate_of_isSupersolution hy)]
  refine le_antisymm (le_iInf fun n => ?_) (le_iInf fun n => ?_)
  · exact (iInf_le _ n).trans (by
      rw [← Function.iterate_succ_apply' (G.chargedPhiAtShares γ m) n y]
      exact antitone_iterate_of_isSupersolution hy n.le_succ)
  · rw [← Function.iterate_succ_apply' (G.chargedPhiAtShares γ m) n y]
    exact iInf_le _ (n + 1)

/-- **The iteration from a finite supersolution converges to the least fixed point under a charge
floor**: at shares of share scale at most one at every rule, the iterates `Φ_m^n(y)` from a
supersolution `y` finite at every rule converge to `Γ̄_m` at every rule. -/
theorem tendsto_iterate_of_isSupersolution {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) {y : V → ℝ≥0∞} (hy : G.IsSupersolution γ m y)
    (hfin : ∀ R, y R ≠ ⊤) (R : V) :
    Tendsto (fun n => (G.chargedPhiAtShares γ m)^[n] y R) atTop
      (𝓝 (G.chargedLfp γ m R)) := by
  have hRF : G.HasPositiveRuleFloor γ m := hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor
    fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hms R)
  set L := ⨅ n, (G.chargedPhiAtShares γ m)^[n] y with hL
  have hsolved : G.IsSolvedCharge γ m L :=
    ⟨fun R => (chargedLfp_pos hRF R).trans_le
      ((le_iInf fun n => chargedLfp_le_iterate_of_isSupersolution hy n :
        G.chargedLfp γ m ≤ L) R),
    fun R => ne_top_of_le_ne_top (hfin R) ((iInf_le _ 0 : L ≤ _) R),
    chargedPhiAtShares_iInf_iterate_of_isSupersolution hy⟩
  have heq := eq_chargedLfp_of_hasChargeFloor hfl hms hsolved
  rw [← heq, hL, iInf_apply]
  exact tendsto_atTop_iInf fun _ _ hnk => antitone_iterate_of_isSupersolution hy hnk R

/-! ### The two brackets -/

/-! ### One step of the charged operator is a first-step recursion -/

/-- **One step of the charged operator as a first-step recursion**: at a charge positive on every
production and a vector `x` finite at every rule, the row `Q_x(p|R) = m_p·Φ_m(x)(R)/γ_x(p)` has
charge per node plus mean matrix acting on `x` equal to `ms_R(m)·Φ_m(x)(R)`. -/
theorem chargePerNode_add_meanMatrix_smul_eq_shareScale_mul {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hfin : ∀ S, x S ≠ ⊤) (R : V) :
    (G.chargePerNode γ (fun R p => m R p * G.chargedPhiAtShares γ m x R / G.prodCharge γ x p) +
        G.meanMatrix (fun R p => m R p * G.chargedPhiAtShares γ m x R / G.prodCharge γ x p) •
          x) R =
      G.shareScale m R * G.chargedPhiAtShares γ m x R := by
  have key : ∀ p : G.Production R,
      m R p * G.chargedPhiAtShares γ m x R / G.prodCharge γ x p * G.prodCharge γ x p =
        m R p * G.chargedPhiAtShares γ m x R := fun p =>
    ENNReal.div_mul_cancel (prodCharge_pos x (hγ R p)).ne' (prodCharge_ne_top γ hfin p)
  rw [Pi.add_apply, chargePerNode_apply, NonnegKernel.smul_apply]
  simp only [meanMatrix_apply]
  rw [ENNReal.tsum_tsum_mul_assoc, ← ENNReal.tsum_add, shareScale_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  rw [← mul_add, ← prodCharge_eq_tsum]
  exact key p

/-- **The step row is a probability row** where the charged operator at `x` is finite and positive:
`Σ_p m_p·Φ_m(x)(R)/γ_x(p) = 1`. -/
theorem tsum_stepRow {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    {x : V → ℝ≥0∞} {R : V} (hpos : 0 < G.chargedPhiAtShares γ m x R)
    (hfin : G.chargedPhiAtShares γ m x R ≠ ⊤) :
    ∑' p, m R p * G.chargedPhiAtShares γ m x R / G.prodCharge γ x p = 1 := by
  have hsum : ∑' p, m R p / G.prodCharge γ x p = (G.chargedPhiAtShares γ m x R)⁻¹ := by
    rw [chargedPhiAtShares_apply, inv_inv]
  calc ∑' p, m R p * G.chargedPhiAtShares γ m x R / G.prodCharge γ x p
      = ∑' p, G.chargedPhiAtShares γ m x R * (m R p / G.prodCharge γ x p) := by
        refine tsum_congr fun p => ?_
        rw [mul_comm (m R p), mul_div_assoc]
    _ = G.chargedPhiAtShares γ m x R * (G.chargedPhiAtShares γ m x R)⁻¹ := by
        rw [ENNReal.tsum_mul_left, hsum]
    _ = 1 := ENNReal.mul_inv_cancel hpos.ne' hfin

/-- **The first-step recursion of the iterates from zero**: at a closed share profile and a
positive charge, wherever `Φ_m^k(0)` is finite at every rule, the next iterate is the charge per
node plus the mean matrix acting on `Φ_m^k(0)` of the row `Q_k(p|R) = m_p·Φ_m^{k+1}(0)(R)/γ_k(p)`,
`γ_k(p)` the production charge of `p` at `Φ_m^k(0)`. -/
theorem iterate_succ_zero_eq_chargePerNode_add_meanMatrix_smul {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile m)
    {k : ℕ} (hfin : ∀ S, (G.chargedPhiAtShares γ m)^[k] 0 S ≠ ⊤) :
    (G.chargedPhiAtShares γ m)^[k + 1] 0 =
      G.chargePerNode γ (fun R p => m R p * (G.chargedPhiAtShares γ m)^[k + 1] 0 R /
          G.prodCharge γ ((G.chargedPhiAtShares γ m)^[k] 0) p) +
        G.meanMatrix (fun R p => m R p * (G.chargedPhiAtShares γ m)^[k + 1] 0 R /
          G.prodCharge γ ((G.chargedPhiAtShares γ m)^[k] 0) p) •
          (G.chargedPhiAtShares γ m)^[k] 0 := by
  funext R
  simp only [Function.iterate_succ_apply']
  rw [chargePerNode_add_meanMatrix_smul_eq_shareScale_mul hγ hfin R, hm R, one_mul]

/-- **The step row at the iterate is a probability row**: where `Φ_m^{n+1}(0)(R)` is finite and
positive, `Σ_p m_p·Φ_m^{n+1}(0)(R)/γ_{Φ_m^n(0)}(p) = 1`. -/
theorem tsum_stepRow_iterate {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    {n : ℕ} {R : V} (hpos : 0 < (G.chargedPhiAtShares γ m)^[n + 1] 0 R)
    (hfin : (G.chargedPhiAtShares γ m)^[n + 1] 0 R ≠ ⊤) :
    ∑' p, m R p * (G.chargedPhiAtShares γ m)^[n + 1] 0 R /
      G.prodCharge γ ((G.chargedPhiAtShares γ m)^[n] 0) p = 1 := by
  rw [Function.iterate_succ_apply'] at hpos hfin ⊢
  exact tsum_stepRow hpos hfin

/-- **The first-step recursion of the iterates from zero, with its probability row**: on a
productive skeleton, under a charge floor, at a share profile, at every `n` the iterate
`Φ_m^{n+1}(0)` is the charge per node plus the mean matrix acting on `Φ_m^n(0)` of the row
`m_p·Φ_m^{n+1}(0)(R)/γ_{Φ_m^n(0)}(p)`, and that row sums to one at every rule where
`Φ_m^{n+1}(0)` is positive. The recursion holds on every countable skeleton at a positive charge
and a closed share profile: `CountableSkeleton.iterate_succ_zero_recursion`. -/
theorem iterate_succ_zero_recursion_of_hasChargeFloor (hG : G.Productive)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) (n : ℕ) :
    (G.chargedPhiAtShares γ m)^[n + 1] 0 =
        G.chargePerNode γ (fun R p => m R p * (G.chargedPhiAtShares γ m)^[n + 1] 0 R /
            G.prodCharge γ ((G.chargedPhiAtShares γ m)^[n] 0) p) +
          G.meanMatrix (fun R p => m R p * (G.chargedPhiAtShares γ m)^[n + 1] 0 R /
            G.prodCharge γ ((G.chargedPhiAtShares γ m)^[n] 0) p) •
            (G.chargedPhiAtShares γ m)^[n] 0 ∧
      ∀ R, 0 < (G.chargedPhiAtShares γ m)^[n + 1] 0 R →
        ∑' p, m R p * (G.chargedPhiAtShares γ m)^[n + 1] 0 R /
          G.prodCharge γ ((G.chargedPhiAtShares γ m)^[n] 0) p = 1 := by
  have hfin : ∀ k S, (G.chargedPhiAtShares γ m)^[k] 0 S ≠ ⊤ := fun k S =>
    (((iterate_zero_le_and_le_iterate_top γ m (chargedPhiAtShares_chargedLfp γ m)
      k).1 S).trans_lt (((chargedLfp_le_structuralBound_of_isProductive γ hm.1
        (hG S)).1).trans_lt (structuralBound_lt_top γ hm.1 (hG S)))).ne
  exact ⟨iterate_succ_zero_eq_chargePerNode_add_meanMatrix_smul
      hfl.hasPerRuleChargeFloor.isPositiveCharge hm.isClosedShareProfile (hfin n),
    fun R hpos => tsum_stepRow_iterate hpos (hfin (n + 1) R)⟩

end CountableSkeleton

end PricedGrammars

end
