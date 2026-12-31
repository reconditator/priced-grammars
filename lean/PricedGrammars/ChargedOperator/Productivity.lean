/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Convergence
public import PricedGrammars.Skeleton.ProductiveDepth
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import PricedGrammars.ChargedOperator.StepProductionChargeBounds

/-!
# Productivity and the structural bound

The witness production of a productive rule, and the structural bound that discharges the
post-fixed-point hypothesis that `Convergence` is parametrized over, yielding convergence on
productive skeletons with no further hypothesis (synchronous schedule).

## Main definitions

* `Skeleton.totalCost`, `Skeleton.gBound` — the total surcharge and the geometric
  envelope built from it and from the constants `Skeleton.maxDeg`,
  `Skeleton.maxMult` of `PricedGrammars.Skeleton.ProductiveDepth`.
* `Skeleton.bBound` — a nonnegative post-fixed point of `Φ` on productive
  skeletons (the structural bound, in geometric-envelope form).

The productive set `Skeleton.IsProductive`, the stages `Skeleton.prodStage` and
the admission depth `Skeleton.depth` (the productive depth) are in
`PricedGrammars.Skeleton.ProductiveDepth`.

## Main results

* `Skeleton.exists_witness_production` — a productive rule has a production all of
  whose references have strictly smaller productive depth.
* `Skeleton.Phi_bBound_le` — `bBound` is a post-fixed point of `Φ`.
* `Skeleton.tendsto_iter_of_productive`,
  `Skeleton.isFixedPoint_stepChargedLfp`,
  `Skeleton.one_le_stepChargedLfp_of_productive` — on a productive skeleton, the
  synchronous iteration from `0` converges to `Γ̄`, a fixed point of `Φ`, with `1 ≤ Γ̄`.

## Modeling decisions

* **Grammar and operator.** A `Skeleton` on a finite rule type. `Φ` is the harmonic-mean map at the
  step charge `1 + κ_p`, `κ_p ≥ 0`, with equal shares.
* **Productivity is skeleton-wide.** `Skeleton.Productive` asks every rule to be
  productive, not only the rules reachable from a start.
* **Synchronous iteration from `0`.** `Skeleton.stepChargedLfp` is the supremum of
  `Φ^[k] 0`.

## Scope

Convergence, the fixed point and its bounds need every rule to be productive; nothing here
is claimed on a skeleton with an unproductive rule. `bBound` is a coarse envelope, used only as a
post-fixed point; it is not claimed to be close to `Γ̄`, and the bound `Γ̄ ≤ bBound` is not
stated here. Leastness of `Γ̄` among nonnegative fixed points, and the harmonic probabilities
read at `Γ̄`, are not stated here. Only the step charge with equal shares is treated; other
charges and share vectors are not.

## Implementation notes

A structural bound by recursion along one witness production per rule,
`B(R) = (n_R/m_{p^wit})·(γ_{p^wit} + Σ_S c_{p^wit}(S)·B(S))`, at a general charge and unnormalised
shares, is `Skeleton.structuralBound` (in `ChargedSolve`); this module does not
use it. Here we use the coarser geometric envelope
`bBound R = g (depth R)` where `g 0 = 0` and
`g (k+1) = maxDeg·(1 + totalCost + maxMult·g k)`; retaining only the witness
production in the harmonic mean shows `Φ bBound ≤ bBound`. Since
`Convergence` accepts an arbitrary post-fixed point, the coarser envelope serves
equally; `bBound ≥ B` is not needed and not claimed.

## Tags

skeleton, productivity, structural bound, fixed point
-/

@[expose] public section

open scoped BigOperators Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- Rules admitted at any stage are productive. -/
lemma isProductive_of_mem_prodStage {k : ℕ} {R : V} (h : R ∈ G.prodStage k) :
    G.IsProductive R := by
  induction k generalizing R with
  | zero => simp [prodStage] at h
  | succ k ih =>
      simp only [prodStage, Set.mem_union, Set.mem_ofPred_eq] at h
      rcases h with h | ⟨p, hp⟩
      · exact ih h
      · exact .step p fun S hS => ih (hp S hS)

/-- No admission strictly below the productive depth. -/
lemma not_mem_prodStage_of_lt_depth {R : V} {k : ℕ} (hk : k < G.depth R) :
    R ∉ G.prodStage k :=
  fun hmem => absurd (G.depth_le hmem) (not_le.mpr hk)

/-- A productive rule has productive depth at least one. -/
lemma depth_ne_zero {R : V} (h : G.IsProductive R) : G.depth R ≠ 0 := by
  intro h0
  have hmem := G.mem_prodStage_depth h
  rw [h0] at hmem
  simp [prodStage] at hmem

/-- **Witness production** — a productive rule has a production all of
whose references have strictly smaller productive depth. -/
lemma exists_witness_production {R : V} (h : G.IsProductive R) :
    ∃ p : G.Production R, ∀ S, G.mult R p S ≠ 0 → G.depth S < G.depth R := by
  obtain ⟨k, hk⟩ : ∃ k, G.depth R = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 => by
      have hmem := G.mem_prodStage_depth h
      rw [h0] at hmem
      simp [prodStage] at hmem
  have hmem := G.mem_prodStage_depth h
  rw [hk] at hmem
  simp only [prodStage, Set.mem_union, Set.mem_ofPred_eq] at hmem
  rcases hmem with hmem | ⟨p, hp⟩
  · exact absurd hmem (G.not_mem_prodStage_of_lt_depth (by omega))
  · refine ⟨p, fun S hS => ?_⟩
    have hle := G.depth_le (hp S hS)
    omega

/-- Total cost surcharge over all productions — a crude uniform bound on any
single `cost R p`. -/
noncomputable def totalCost : ℝ := ∑ R, ∑ p : G.Production R, G.cost R p

/-- The total cost is nonnegative. -/
lemma totalCost_nonneg : 0 ≤ G.totalCost :=
  Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun p _ => G.cost_nonneg R p

/-- Each surcharge is at most the total. -/
lemma cost_le_totalCost {R : V} (p : G.Production R) : G.cost R p ≤ G.totalCost := by
  have h1 : G.cost R p ≤ ∑ q : G.Production R, G.cost R q :=
    Finset.single_le_sum (f := fun q : G.Production R => G.cost R q)
      (fun q _ => G.cost_nonneg R q) (Finset.mem_univ p)
  have h2 : (∑ q : G.Production R, G.cost R q) ≤ G.totalCost :=
    Finset.single_le_sum (f := fun R : V => ∑ q : G.Production R, G.cost R q)
      (fun T _ => Finset.sum_nonneg fun q _ => G.cost_nonneg T q)
      (Finset.mem_univ R)
  exact le_trans h1 h2

/-- `n_R ≤ maxDeg`. -/
lemma n_le_maxDeg (R : V) : G.n R ≤ G.maxDeg := Finset.le_sup (Finset.mem_univ R)

/-- Every production's total multiplicity is at most `Skeleton.maxMult`. -/
lemma sum_mult_le_maxMult {R : V} (p : G.Production R) :
    ∑ S, G.mult R p S ≤ G.maxMult := by
  have h1 : ∑ S, G.mult R p S
      ≤ Finset.univ.sup fun p : G.Production R => ∑ S, G.mult R p S :=
    Finset.le_sup (f := fun q : G.Production R => ∑ S, G.mult R q S) (Finset.mem_univ p)
  have h2 : (Finset.univ.sup fun p : G.Production R => ∑ S, G.mult R p S) ≤ G.maxMult :=
    Finset.le_sup
      (f := fun R : V => Finset.univ.sup fun p : G.Production R => ∑ S, G.mult R p S)
      (Finset.mem_univ R)
  exact le_trans h1 h2

/-- The geometric envelope: `g 0 = 0`, `g (k+1) = maxDeg·(1 + totalCost + maxMult·g k)`. Through
`bBound` it gives a post-fixed point of `Φ` on productive skeletons, used in place of the structural
bound `Skeleton.structuralBound`; no comparison between the two is claimed. -/
noncomputable def gBound : ℕ → ℝ
  | 0 => 0
  | k + 1 => (G.maxDeg : ℝ) * (1 + G.totalCost + (G.maxMult : ℝ) * gBound k)

/-- Unfolding equation for `gBound` at a successor. -/
lemma gBound_succ (k : ℕ) :
    G.gBound (k + 1)
      = (G.maxDeg : ℝ) * (1 + G.totalCost + (G.maxMult : ℝ) * G.gBound k) := rfl

/-- `gBound` is nonnegative. -/
lemma gBound_nonneg (k : ℕ) : 0 ≤ G.gBound k := by
  induction k with
  | zero => simp [gBound]
  | succ k ih =>
      rw [gBound_succ]
      exact mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (add_nonneg zero_le_one G.totalCost_nonneg)
          (mul_nonneg (Nat.cast_nonneg _) ih))

/-- `gBound` is monotone. -/
lemma gBound_mono : Monotone G.gBound := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero =>
      have h0 : G.gBound 0 = 0 := rfl
      rw [h0]
      exact G.gBound_nonneg 1
  | succ k ih =>
      have hM : (G.maxMult : ℝ) * G.gBound k ≤ (G.maxMult : ℝ) * G.gBound (k + 1) :=
        mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
      calc G.gBound (k + 1)
          = (G.maxDeg : ℝ) * (1 + G.totalCost + (G.maxMult : ℝ) * G.gBound k) :=
            G.gBound_succ k
        _ ≤ (G.maxDeg : ℝ)
              * (1 + G.totalCost + (G.maxMult : ℝ) * G.gBound (k + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        _ = G.gBound (k + 1 + 1) := (G.gBound_succ (k + 1)).symm

/-- The structural bound `b(R) = g (depth R)` — a geometric envelope along
productive depth. -/
noncomputable def bBound (R : V) : ℝ := G.gBound (G.depth R)

/-- `bBound` is nonnegative. -/
lemma bBound_nonneg (R : V) : 0 ≤ G.bBound R := G.gBound_nonneg _

/-- Retaining a single production in the harmonic mean can only enlarge it: `Φ(x)(R) ≤ n_R · γ_x(p)`
for any production `p` of `R`, at a nonnegative state `x`. -/
lemma Phi_le_n_mul_stepProdCharge {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) {R : V} (p : G.Production
    R) :
    G.Φ x R ≤ (G.n R : ℝ) * G.stepProdCharge x p := by
  have hwp : 0 < G.stepProdCharge x p := G.stepProdCharge_pos hx p
  have hsum_ge : (G.stepProdCharge x p)⁻¹ ≤ ∑ q : G.Production R,
      (G.stepProdCharge x q)⁻¹ :=
    Finset.single_le_sum (fun q _ => inv_nonneg.mpr (G.stepProdCharge_pos hx q).le)
      (Finset.mem_univ p)
  have hpos : 0 < ∑ q : G.Production R, (G.stepProdCharge x q)⁻¹ :=
    lt_of_lt_of_le (inv_pos.mpr hwp) hsum_ge
  rw [Φ, div_le_iff₀ hpos]
  calc (G.n R : ℝ)
      = (G.n R : ℝ) * (G.stepProdCharge x p * (G.stepProdCharge x p)⁻¹) := by
        rw [mul_inv_cancel₀ hwp.ne', mul_one]
    _ = (G.n R : ℝ) * G.stepProdCharge x p * (G.stepProdCharge x p)⁻¹ := by ring
    _ ≤ (G.n R : ℝ) * G.stepProdCharge x p * ∑ q : G.Production R,
        (G.stepProdCharge x q)⁻¹ :=
        mul_le_mul_of_nonneg_left hsum_ge
          (mul_nonneg (Nat.cast_nonneg _) hwp.le)

/-- **Structural bound, geometric form.** On a productive skeleton
`bBound` is a post-fixed point of `Φ`: retaining only the witness production bounds
the harmonic mean at productive depth `k + 1` by the envelope at `k + 1`. -/
theorem Phi_bBound_le (hG : G.Productive) (R : V) : G.Φ G.bBound R ≤ G.bBound R := by
  obtain ⟨p, hp⟩ := G.exists_witness_production (hG R)
  obtain ⟨k, hk⟩ : ∃ k, G.depth R = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 => by
      have hmem := G.mem_prodStage_depth (hG R)
      rw [h0] at hmem
      simp [prodStage] at hmem
  have hb : ∀ S, 0 ≤ G.bBound S := G.bBound_nonneg
  have hsum : ∑ S, (G.mult R p S : ℝ) * G.bBound S
      ≤ (G.maxMult : ℝ) * G.gBound k := by
    calc ∑ S, (G.mult R p S : ℝ) * G.bBound S
        ≤ ∑ S, (G.mult R p S : ℝ) * G.gBound k := by
          refine Finset.sum_le_sum fun S _ => ?_
          rcases eq_or_ne (G.mult R p S) 0 with hS | hS
          · simp [hS]
          · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hlt := hp S hS
            exact G.gBound_mono (by omega : G.depth S ≤ k)
      _ = (∑ S, (G.mult R p S : ℝ)) * G.gBound k := by rw [Finset.sum_mul]
      _ ≤ (G.maxMult : ℝ) * G.gBound k := by
          refine mul_le_mul_of_nonneg_right ?_ (G.gBound_nonneg k)
          exact_mod_cast G.sum_mult_le_maxMult p
  have hw_le : G.stepProdCharge G.bBound p
      ≤ 1 + G.totalCost + (G.maxMult : ℝ) * G.gBound k := by
    have hc := G.cost_le_totalCost p
    simp only [stepProdCharge]
    linarith
  have hw0 : 0 ≤ G.stepProdCharge G.bBound p :=
      le_trans zero_le_one (G.one_le_stepProdCharge hb p)
  calc G.Φ G.bBound R
      ≤ (G.n R : ℝ) * G.stepProdCharge G.bBound p :=
          G.Phi_le_n_mul_stepProdCharge hb p
    _ ≤ (G.maxDeg : ℝ) * (1 + G.totalCost + (G.maxMult : ℝ) * G.gBound k) := by
        refine mul_le_mul ?_ hw_le hw0 (Nat.cast_nonneg _)
        exact_mod_cast G.n_le_maxDeg R
    _ = G.gBound (k + 1) := (G.gBound_succ k).symm
    _ = G.bBound R := by rw [bBound, hk]

/-!
### Convergence on productive skeletons

The parametrized results of `Convergence`, with the post-fixed point
discharged by `bBound`.
-/

/-- **Convergence.** On a productive skeleton the synchronous iteration from `0` converges
coordinatewise to the from-zero solve `Γ̄`. -/
theorem tendsto_iter_of_productive (hG : G.Productive) (R : V) :
    Filter.Tendsto (fun k => (G.Φ^[k] (0 : V → ℝ)) R) Filter.atTop (𝓝 (G.stepChargedLfp R)) :=
  G.tendsto_iter G.bBound_nonneg (G.Phi_bBound_le hG) R

/-- **Fixed point.** On a productive skeleton the from-zero solve `Γ̄` is a fixed point of `Φ`. -/
theorem isFixedPoint_stepChargedLfp (hG : G.Productive) : G.IsFixedPoint G.stepChargedLfp :=
  fun R => G.Phi_stepChargedLfp G.bBound_nonneg (G.Phi_bBound_le hG) R

/-- **Lower bound.** `1 ≤ Γ̄` on a productive skeleton, `Γ̄` the solved charge at the step charge `1
+ cost` and equal shares. -/
theorem one_le_stepChargedLfp_of_productive (hG : G.Productive) {R : V} :
    1 ≤ G.stepChargedLfp R :=
  G.one_le_stepChargedLfp G.bBound_nonneg (G.Phi_bBound_le hG)

end Skeleton

end PricedGrammars
