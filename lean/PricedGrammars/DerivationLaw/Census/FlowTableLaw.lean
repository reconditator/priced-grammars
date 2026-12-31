/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.FlowPolytopePressure
import PricedGrammars.Classical.NonnegMatrix.AffineSolutionGap
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.PerronDirection
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.Pricing.ChargedCertificate

/-!
# The rows of a flow table have spectral radius one

A flow table `μ` from `s` puts the mass `π(R)` on the productions of `R` and has the row laws
`μ(R, p) / π(R)`. The flow condition says that `π` is fixed on the left by the mean matrix of
these rows, so the rows of every flow table have spectral radius one. Where every rule reaches
every rule, the strictly positive flow tables and the strictly positive critical laws, the proper
laws whose mean matrix has spectral radius one, correspond one to one.

## Main definitions

* `PricedGrammars.Skeleton.flowRows` — the row laws of a table.

## Main results

* `PricedGrammars.Skeleton.IsFlowTable.vecMul_flowRowMass` — the masses `π` are fixed on the
  left by the mean matrix of the row laws.
* `PricedGrammars.Skeleton.IsFlowTable.realRadius_flowRows` — this mean matrix has spectral radius
  one, for every flow table.
* `PricedGrammars.Skeleton.bijOn_flowRows` — the correspondence, where every rule reaches every
  rule.

## Modeling decisions

* At a rule without mass the row of `PricedGrammars.Skeleton.flowRows` is zero.
* The rows sum to one at a rule with mass, `PricedGrammars.Skeleton.sum_flowRows`; a flow table may
  leave a rule without mass.

## Scope

* The correspondence is stated where every rule reaches every rule, and for strictly positive tables
  and laws only.

## Tags

flow table, critical law, Perron vector, spectral radius
-/

@[expose] public section

open Matrix

noncomputable section

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {s : V}

/-- The **row laws of a table**: `μ(R, p) / π(R)`, `π(R)` the mass on the productions of `R`; zero
at a rule without mass. -/
def flowRows (μ : (Σ R : V, G.Production R) → ℝ) : G.ProdFun := fun R p =>
  μ ⟨R, p⟩ / flowRowMass μ R

variable {μ : (Σ R : V, G.Production R) → ℝ}

/-- The mass that a nonnegative table puts on the productions of a rule is nonnegative. -/
theorem flowRowMass_nonneg (hμ : ∀ e, 0 ≤ μ e) (R : V) : 0 ≤ flowRowMass μ R :=
  Finset.sum_nonneg fun _ _ => hμ _

/-- The mass at a rule times its row law gives the table back, for a nonnegative table. -/
theorem flowRowMass_mul_flowRows (hμ : ∀ e, 0 ≤ μ e) (R : V) (p : G.Production R) :
    flowRowMass μ R * flowRows μ R p = μ ⟨R, p⟩ := by
  rcases eq_or_ne (flowRowMass μ R) 0 with h | h
  · rw [h, zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hμ _).1 h p (Finset.mem_univ p)).symm
  · exact mul_div_cancel₀ _ h

/-- The row laws of a nonnegative table are nonnegative. -/
theorem flowRows_nonneg (hμ : ∀ e, 0 ≤ μ e) (R : V) (p : G.Production R) : 0 ≤ flowRows μ R p :=
  div_nonneg (hμ _) (flowRowMass_nonneg hμ R)

/-- At a rule with mass the row laws sum to one. -/
theorem sum_flowRows {R : V} (h : flowRowMass μ R ≠ 0) : ∑ p, flowRows μ R p = 1 := by
  simp only [flowRows]
  rw [← Finset.sum_div]
  exact div_self h

/-- The masses `π` of a nonnegative table times the mean matrix of its rows give at `S` the mass of
the references to `S`, `Σ_{(R, p)} μ(R, p) c_p(S)`. -/
theorem vecMul_flowRowMass (hμ : ∀ e, 0 ≤ μ e) (S : V) :
    (flowRowMass μ ᵥ* G.meanMatrix (flowRows μ)) S = ∑ e, μ e * (G.mult e.1 e.2 S : ℝ) := by
  rw [vecMul, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [meanMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [← mul_assoc, flowRowMass_mul_flowRows hμ]

/-- **The masses of a flow table are fixed on the left by the mean matrix of its rows.** -/
theorem IsFlowTable.vecMul_flowRowMass (hμ : IsFlowTable G s μ) :
    flowRowMass μ ᵥ* G.meanMatrix (flowRows μ) = flowRowMass μ :=
  funext fun S => (Skeleton.vecMul_flowRowMass hμ.1 S).trans (hμ.2.2.2 S).symm

/-- The masses of a flow table sum to one. -/
theorem IsFlowTable.sum_flowRowMass (hμ : IsFlowTable G s μ) : ∑ R, flowRowMass μ R = 1 := by
  rw [← hμ.2.1, Fintype.sum_sigma]
  rfl

variable [DecidableEq V]

/-- **The rows of every flow table have spectral radius one.** -/
theorem IsFlowTable.realRadius_flowRows (hμ : IsFlowTable G s μ) :
    (G.meanMatrix (flowRows μ)).realRadius = 1 := by
  have : Nonempty V := ⟨s⟩
  have hM : ∀ R S, 0 ≤ G.meanMatrix (flowRows μ) R S := G.meanMatrix_nonneg (flowRows_nonneg hμ.1)
  have hfix := hμ.vecMul_flowRowMass
  have hπ := flowRowMass_nonneg hμ.1
  have hT : (G.meanMatrix (flowRows μ))ᵀ.realRadius = (G.meanMatrix (flowRows μ)).realRadius := by
    rw [realRadius, realRadius, transpose_map, spectralRadius_transpose]
  -- a column of a rule without mass is zero
  have hcol : ∀ S, flowRowMass μ S = 0 → ∀ R, G.meanMatrix (flowRows μ) R S = 0 := fun S hS R => by
    rcases eq_or_ne (flowRowMass μ R) 0 with h | h
    · rw [meanMatrix_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [flowRows, h, div_zero, zero_mul]
    · have h1 := congrFun hfix S
      rw [hS, vecMul, dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun R _ =>
        mul_nonneg (hπ R) (hM R S)] at h1
      exact (mul_eq_zero.1 (h1 R (Finset.mem_univ R))).resolve_left h
  refine le_antisymm ?_ ?_
  · rw [← hT]
    refine realRadius_le_of_mulVec_le (v := fun R => flowRowMass μ R +
      if flowRowMass μ R = 0 then 1 else 0) (fun i j => hM j i) (fun R => ?_) zero_le_one
        fun S => ?_
    · split_ifs with h
      · rw [h]; norm_num
      · simpa using (hπ R).lt_of_ne' h
    · rw [one_mul, mulVec_transpose]
      rcases eq_or_ne (flowRowMass μ S) 0 with h | h
      · rw [vecMul, dotProduct, Finset.sum_eq_zero fun R _ => by rw [hcol S h R, mul_zero], h]
        norm_num
      · rw [if_neg h, add_zero]
        refine le_of_eq_of_le ?_ (congrFun hfix S).le
        rw [vecMul, vecMul, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun R _ => ?_
        rcases eq_or_ne (flowRowMass μ R) 0 with h' | h'
        · have : G.meanMatrix (flowRows μ) R S = 0 := by
            rw [meanMatrix_apply]
            exact Finset.sum_eq_zero fun p _ => by rw [flowRows, h', div_zero, zero_mul]
          rw [this, mul_zero, mul_zero]
        · rw [if_neg h', add_zero]
  · rw [← hT]
    refine le_realRadius_of_smul_le_mulVec_of_nonneg (fun i j => hM j i) hπ (fun h => ?_)
      zero_le_one fun S => ?_
    · have := hμ.sum_flowRowMass
      rw [h] at this
      simp at this
    · rw [one_mul, mulVec_transpose, hfix]

/-- **Strictly positive flow tables and strictly positive critical laws.** Where every rule reaches
every rule, passing from a table to its rows is a one-to-one correspondence between the strictly
positive flow tables from `s` and the strictly positive proper laws whose mean matrix has spectral
radius one. -/
theorem bijOn_flowRows (hG : ∀ R S, Condensation.ReachByStep G R S) (s : V) :
    Set.BijOn (flowRows (G := G)) {μ | IsFlowTable G s μ ∧ ∀ e, 0 < μ e}
      {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ (G.meanMatrix Q).realRadius = 1} := by
  have : Nonempty V := ⟨s⟩
  have hirr : ∀ {Q : G.ProdFun}, G.IsPositiveLaw Q → (G.meanMatrix Q).IsIrreducible := fun hQ =>
    (isIrreducible_iff_stronglyConnectedOn_univ (G.meanMatrix_nonneg fun R p => (hQ R p).le)).2
      fun R _ S _ => CutDrawnComparison.reachable_meanMatrix_of_reach hQ (hG R S)
  have hmass : ∀ {μ : (Σ R : V, G.Production R) → ℝ}, (∀ e, 0 < μ e) → ∀ R, 0 < flowRowMass μ R :=
    fun hμ R => Finset.sum_pos (fun p _ => hμ _) Finset.univ_nonempty
  refine ⟨fun μ hμ => ⟨⟨flowRows_nonneg hμ.1.1, fun R => ?_⟩, fun R p =>
    div_pos (hμ.2 _) (hmass hμ.2 R), hμ.1.realRadius_flowRows⟩, fun μ hμ ν hν h => ?_,
    fun Q hQ => ?_⟩
  · exact sum_flowRows (hmass hμ.2 R).ne'
  · have hP : G.IsPositiveLaw (flowRows μ) := fun R p => div_pos (hμ.2 _) (hmass hμ.2 R)
    have h1 := hμ.1.vecMul_flowRowMass
    have h2 := hν.1.vecMul_flowRowMass
    rw [← h] at h2
    obtain ⟨c, hc⟩ := (hirr hP).transpose.eq_smul (r := 1) (z := flowRowMass μ)
      (w := flowRowMass ν) (hmass hμ.2) (fun S => by rw [mulVec_transpose, h1, one_mul])
      (fun S => by rw [mulVec_transpose, h2, one_mul])
    have hc1 : c = 1 := by
      have h3 := hν.1.sum_flowRowMass
      rw [Finset.sum_congr rfl fun R _ => hc R, ← Finset.mul_sum, hμ.1.sum_flowRowMass,
        mul_one] at h3
      exact h3
    funext e
    rw [← flowRowMass_mul_flowRows hμ.1.1 e.1 e.2, ← flowRowMass_mul_flowRows hν.1.1 e.1 e.2, h,
      hc, hc1, one_mul]
  · obtain ⟨hQp, hQ0, hQ1⟩ := hQ
    obtain ⟨u, hu, hfix⟩ := exists_mem_stdSimplex_vecMul_eq_realRadius_mul
      (G.meanMatrix_nonneg hQp.1)
    simp only [hQ1, one_mul] at hfix
    have hpow : ∀ k, u ᵥ* G.meanMatrix Q ^ k = u := fun k => by
      induction k with
      | zero => rw [pow_zero, vecMul_one]
      | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih]; exact funext hfix
    have hupos : ∀ R, 0 < u R := fun S => by
      obtain ⟨R, -, hR⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hu.2.trans_ne one_ne_zero)
      obtain ⟨k, hk⟩ := (hirr hQ0).exists_pow_pos R S
      rw [← congrFun (hpow k) S]
      exact (mul_pos ((hu.1 R).lt_of_ne' hR) hk).trans_le (Finset.single_le_sum
        (f := fun i => u i * (G.meanMatrix Q ^ k) i S) (fun i _ => mul_nonneg (hu.1 i)
          (pow_apply_nonneg (G.meanMatrix_nonneg hQp.1) k i S)) (Finset.mem_univ R))
    have hm : ∀ R, flowRowMass (G := G) (fun e => u e.1 * Q e.1 e.2) R = u R := fun R => by
      change ∑ p, u R * Q R p = u R
      rw [← Finset.mul_sum, hQp.2 R, mul_one]
    refine ⟨fun e => u e.1 * Q e.1 e.2, ⟨⟨fun e => mul_nonneg (hu.1 _) (hQp.1 _ _), ?_, fun e _ =>
      Or.inr (hG s e.1), fun S => ?_⟩, fun e => mul_pos (hupos _) (hQ0 _ _)⟩, ?_⟩
    · rw [Fintype.sum_sigma]
      exact (Finset.sum_congr rfl fun R _ => hm R).trans hu.2
    · refine (hm S).trans ((hfix S).symm.trans ?_)
      rw [vecMul, dotProduct, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [meanMatrix_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => (mul_assoc _ _ _).symm
    · funext R p
      rw [flowRows, hm R]
      exact mul_div_cancel_left₀ _ (hupos R).ne'

end PricedGrammars.Skeleton
