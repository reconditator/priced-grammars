/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Diversity.DiversityPricing
import PricedGrammars.Charge.ComponentSupplied.DiversityExits
import PricedGrammars.Classical.NonnegMatrix.PrincipalBlockPowers
import PricedGrammars.Classical.NonnegMatrix.SupersolutionDefect
import PricedGrammars.DerivationLaw.Entropy.DrawnLawEntropyLedger
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Diversity.DiversityDecoupling
import PricedGrammars.Diversity.DiversityExitBalancing
import PricedGrammars.Diversity.DiversityFieldBounds
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket

/-!
# The component-local log-ledger of the Diversity pricing, and the ledger in solved charges

Fix a productive skeleton, a strictly positive export vector `pool` and a share vector
`m`. The Diversity pricing prices the cut skeleton at the charge `γ_pool` and the shares `m`; its
rows `P` are drawn on the full skeleton, `M` is their mean matrix, `Γ̄_{pool,m}` the solved
charges, `Γ̄_{pool,m}(·)` the solved charges through the productions, `g =
ln(Γ̄_{pool,m}(·)/γ_pool)` the stay gain, and `eff = eff_{pool,m}` the diversity of the cut law.
This module writes the logarithm of `eff` as a ledger in those pricing-coordinate objects, bounds
`eff` below by one, splits the ledger at the boundary of each component, and reads it at a Diversity
export vector.

## Main results

The ledger and its split (every positive export vector, every share vector):

* `Skeleton.log_exportMap_eq_ledger` —
  `ln eff(R) = ln N_walk(R) + Σ_p P ln Γ̄_{pool,m}(·) − Σ_p P ln m + Σ_S M(R,S) ln eff(S)`,
  with `N_walk = n/Γ̄_{pool,m}` the walk count.
* `Skeleton.sum_diversityRows_mul_log_charge` — the drawn-row average of `ln γ_pool` is
  `−Σ_{S ∉ C(R)} M(R,S) ln pool(S)`.
* `Skeleton.walkCount_diversityChargedLfp_pos` — the walk count is positive.
* `Skeleton.log_exportMap_eq_split` — the ledger split at the component boundary:
  `ln eff(R) = ln N_walk + P·g − P·ln m + Σ_{S ∉ C} M(R,S)[ln eff(S) − ln pool(S)] +
  Σ_{S ∈ C} M(R,S) ln eff(S)`.
* `Skeleton.diversity_chargedLfpLedger` — the collected statement, for every rule `R`:
  (a) the ledger, `eff(R) ≥ 1`, and, when `m` is the equal shares, the share term
  `Σ_p P(p|R) ln m_p` is zero; (b) the split, written as
  `ln eff(R) = ln N_walk(R) + Σ_p P(p|R) g(p) − Σ_p P(p|R) ln m_p +
  Σ_{S ∈ C(R)} M(R,S) ln eff(S) + Σ_{S ∉ C(R)} M(R,S) (ln eff(S) − ln pool(S))`.

The ledger at an export vector:

* `Skeleton.exportVector_mismatch_eq_zero`, `Skeleton.log_exportMap_eq_componentLedger` —
  at a Diversity export vector the mismatch vanishes and
  `ln eff(R) = ln N_walk + P·g − P·ln m + Σ_{S ∈ C(R)} M(R,S) ln eff(S)`.
* `Skeleton.log_exportMap_eq_neumannSolve_blockOn` — on the component of `R`, `ln eff` is the
  Neumann solve of the block of `M` on the component, with source `ln N_walk + P·g − P·ln m`.
* `Skeleton.walkCount_diversityChargedLfp_eq_sum_mul_below`,
  `Skeleton.exportMap_eq_walkCount_mul_exp_of_isAllExit` — at an all-exit rule,
  `N_walk(R) = Σ_p m_p·below(p)`, and at an export vector `eff(R) = N_walk(R)·exp(−Σ_p P ln m)`.
* `Skeleton.exportVector_componentLedger` — the ledger at an export vector: vanishing
  mismatch, the Neumann form on each component, and the all-exit closed forms (at general shares and
  at equal shares).
* `Skeleton.exportVector_cyclic_ledger` — at equal shares, on a cyclic component,
  `ln eff(R) − ln N_walk(R) = P·g + Σ_{S ∈ C} M(R,S) ln eff(S) > 0`.
* `Skeleton.mismatch_diversityExportVector_eq_zero` — at the Diversity charge and any shares
  equal to one strictly below the component of `R`, the mismatch between the diversity of the cut
  law and the Diversity export vector vanishes at `R`.

## Modeling decisions

* **Pricing coordinates only.** `eff` is `Skeleton.exportMap`, the diversity of the law the
  Diversity pricing draws; every object is a charge, a share, a solved charge or the pricing
  output of the cut skeleton; no probability row is formed otherwise or edited.
* **General export vector, general shares.** The ledger, its split and the bound `eff ≥ 1` hold at
  every strictly positive export vector (not only a Diversity export vector) and every share vector;
  the Diversity-export-vector statements specialise the export vector, and the equal-share
  statements specialise the shares (in the collected statement, as an implication).
* **The Neumann solve of the block is read on the component.** Off the component the block has zero
  rows, so its Neumann solve there is the source itself; only its values on the component are
  claimed.
* **Order of the split.** In the collected statement the component sum and the outside sum are
  written in that order; the two pieces are those of `Skeleton.log_exportMap_eq_split`.
* **Lemmas from other modules.** The per-production identity
  `ln γ_pool(p) = −Σ_{S ∉ C(R)} c_p(S) ln pool(S)` is `Skeleton.log_charge_eq_neg_sum` of
  `ExportCharge`; the vanishing multiplicities at an all-exit rule are
  `Skeleton.mult_eq_zero_of_isAllExit` of `ComponentStructure`; and the identification of the
  equal-share Diversity solved charges and rows with `Condensation.baseChargedLfp` and
  `Condensation.baseAssign` at the export vector is `DiversityPricingTheory`'s
  (`Skeleton.diversityChargedLfp_equalShares_eq_baseChargedLfp`,
  `Skeleton.diversityRows_equalShares_eq_baseAssign`). All are used here.

## Scope

The skeleton is assumed productive, except in the average of `ln γ_pool` and the two statements that
the mismatch vanishes, which hold on every skeleton. Everything is read off the one-step ledger of
the cut law's own diversity: the statements are identities and a lower bound at one export vector.
Nothing here says which export vector is a Diversity export vector, nor how `eff` moves when the
shares or the export vector move; nothing compares the Diversity export vectors at two share vectors
beyond the vanishing of the mismatch when the shares strictly below a component are equal, and the
exact set of shares where it vanishes is not characterised.

## Tags

diversity, export vector, ledger, component boundary, Neumann solve, walk count, stay gain,
solved charge, share vector
-/

@[expose] public section
section ComponentLedger

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The log-ledger of the Diversity pricing**, at every positive export vector and share vector:
`ln eff(R) = ln N_walk(R) + Σ_p P(p|R) ln Γ̄(p) − Σ_p P(p|R) ln m_p + Σ_S M(R,S) ln eff(S)`, where
`eff = eff_{pool,m}`, `Γ̄ = Γ̄_{pool,m}`, `N_walk = n/Γ̄` is the walk count at the Diversity solved
charges and `M` the mean matrix of the Diversity rows. Here `G` is productive. -/
theorem log_exportMap_eq_ledger (hG : G.Productive) {pool : V → ℝ}
    (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) :
    Real.log (G.exportMap m pool R) =
      Real.log (Condensation.walkCount G (G.diversityChargedLfp pool m) R) +
        ∑ p : G.Production R,
            G.diversityRows pool m R p * Real.log (G.diversityProdCharge pool m R p) -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) +
        ∑ S, G.diversityMean pool m R S * Real.log (G.exportMap m pool S) := by
  obtain ⟨hW, -⟩ := G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm.1
  have h := DrawnLedger.derivationDiversity_eq_exp_rowEntropy_mul_prod
    (G.diversityCutPricing pool m hpool hm hW) R
  change G.exportMap m pool R = Real.exp (Real.log ((G.n R : ℝ)
      / G.diversityChargedLfp pool m R) +
      ∑ p : G.Production R,
          G.diversityRows pool m R p * Real.log (G.diversityProdCharge pool m R p) -
      ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p)) *
    ∏ S, G.exportMap m pool S ^ G.diversityMean pool m R S at h
  rw [h, Real.log_mul (Real.exp_pos _).ne'
    (Finset.prod_pos fun S _ => Real.rpow_pos_of_pos (G.exportMap_pos m pool S) _).ne',
    Real.log_exp,
    Real.log_prod (fun S _ => (Real.rpow_pos_of_pos (G.exportMap_pos m pool S) _).ne')]
  simp only [Real.log_rpow (G.exportMap_pos m pool _)]
  rfl

/-- The drawn-row average of the log-charge is minus the mean-weighted logarithm of the export
vector outside the component: `Σ_p P(p|R) ln γ_pool(p) = −Σ_{S ∉ C(R)} M(R,S) ln pool(S)`. Here
`pool` is strictly positive. -/
theorem sum_diversityRows_mul_log_charge {pool : V → ℝ} (hpool : ∀ S, 0 < pool S)
    (m : G.ProdFun) (R : V) :
    ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (Condensation.charge G pool R p) =
      -∑ S ∈ (Condensation.component G R)ᶜ, G.diversityMean pool m R S * Real.log (pool S) := by
  simp only [G.log_charge_eq_neg_sum hpool, diversityMean_apply, Finset.sum_mul, mul_neg,
    Finset.mul_sum, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun p _ => ?_)
  ring

/-- **The log-ledger split at the component boundary**, at every positive export vector and share
vector: `ln eff(R) = ln N_walk(R) + Σ_p P g − Σ_p P ln m + Σ_{S ∉ C(R)} M(R,S)[ln eff(S) − ln
pool(S)] + Σ_{S ∈ C(R)} M(R,S) ln eff(S)`, with `g` the stay gain. Here `G` is productive. -/
theorem log_exportMap_eq_split (hG : G.Productive) {pool : V → ℝ}
    (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) :
    Real.log (G.exportMap m pool R) =
      Real.log (Condensation.walkCount G (G.diversityChargedLfp pool m) R) +
        ∑ p : G.Production R, G.diversityRows pool m R p * G.stayGain pool m R p -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) +
        ∑ S ∈ (Condensation.component G R)ᶜ, G.diversityMean pool m R S *
          (Real.log (G.exportMap m pool S) - Real.log (pool S)) +
        ∑ S ∈ Condensation.component G R, G.diversityMean pool m R S *
          Real.log (G.exportMap m pool S) := by
  have hg : ∀ p : G.Production R, G.stayGain pool m R p =
      Real.log (G.diversityProdCharge pool m R p)
          - Real.log (Condensation.charge G pool R p) :=
    fun p => by
      rw [stayGain_apply,
          Real.log_div (G.diversityProdCharge_pos hG hpool hm.1 R p).ne'
        (Condensation.charge_pos G pool hpool R p).ne']
  have hc := G.sum_diversityRows_mul_log_charge hpool m R
  have hsplit := Finset.sum_add_sum_compl (Condensation.component G R)
    (fun S => G.diversityMean pool m R S * Real.log (G.exportMap m pool S))
  rw [G.log_exportMap_eq_ledger hG hpool hm R, ← hsplit]
  simp only [hg, mul_sub, Finset.sum_sub_distrib]
  rw [hc]
  ring

/-- **The mismatch vanishes at an export vector**: at a Diversity export vector at shares `m`, the
term `Σ_{S ∉ C(R)} M(R,S)[ln eff(S) − ln pool(S)]` is zero, since `eff = pool`. Here `pool` is the
export vector, `M` the mean matrix of the Diversity rows and `eff` the diversity of the cut law,
both at `pool` and `m`. -/
theorem exportVector_mismatch_eq_zero {m : G.ProdFun} {pool : V → ℝ}
    (hpool : G.IsDiversityExportVector m pool) (R : V) :
    ∑ S ∈ (Condensation.component G R)ᶜ, G.diversityMean pool m R S *
      (Real.log (G.exportMap m pool S) - Real.log (pool S)) = 0 := by
  rw [hpool.2]
  simp

/-- **The component ledger at an export vector**: at a Diversity export vector at shares `m`, `ln
eff(R) = ln N_walk(R) + Σ_p P g − Σ_p P ln m + Σ_{S ∈ C(R)} M(R,S) ln eff(S)`. Here `G` is
productive and `m` a share vector. -/
theorem log_exportMap_eq_componentLedger (hG : G.Productive) {m : G.ProdFun}
    (hm : G.IsShareVector m) {pool : V → ℝ} (hpool : G.IsDiversityExportVector m pool) (R : V) :
    Real.log (G.exportMap m pool R) =
      Real.log (Condensation.walkCount G (G.diversityChargedLfp pool m) R) +
        ∑ p : G.Production R, G.diversityRows pool m R p * G.stayGain pool m R p -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) +
        ∑ S ∈ Condensation.component G R, G.diversityMean pool m R S *
          Real.log (G.exportMap m pool S) := by
  rw [G.log_exportMap_eq_split hG hpool.1 hm R, G.exportVector_mismatch_eq_zero hpool R,
    add_zero]

/-- **The Neumann form of the component ledger**: at a Diversity export vector at shares `m`, the
log-export at `R` is the Neumann solve of the block of the mean matrix on the component of `R`, with
source `ln N_walk + P·g − P·ln m`. Here `G` is productive and `m` a share vector. -/
theorem log_exportMap_eq_neumannSolve_blockOn (hG : G.Productive)
    {m : G.ProdFun} (hm : G.IsShareVector m) {pool : V → ℝ}
    (hpool : G.IsDiversityExportVector m pool) (R : V) :
    Real.log (G.exportMap m pool R) =
      ((G.diversityMean pool m).blockOn (↑(Condensation.component G R) : Set V)
        |>.neumannSolve fun S =>
          Real.log (Condensation.walkCount G (G.diversityChargedLfp pool m) S) +
          ∑ q : G.Production S, G.diversityRows pool m S q * G.stayGain pool m S q -
          ∑ q : G.Production S, G.diversityRows pool m S q * Real.log (m S q)) R := by
  set C := Condensation.component G R with hC
  set f : V → ℝ := fun S =>
    Real.log (Condensation.walkCount G (G.diversityChargedLfp pool m) S) +
      ∑ q : G.Production S, G.diversityRows pool m S q * G.stayGain pool m S q -
      ∑ q : G.Production S, G.diversityRows pool m S q * Real.log (m S q) with hf
  obtain ⟨hprop, -, hsub, -⟩ := G.diversityRows_isProperLaw_and_summable hG hpool.1 hm
  have hM0 : ∀ i j, 0 ≤ G.diversityMean pool m i j := fun i j =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hprop.1 i p) (Nat.cast_nonneg _)
  have hsum : ∀ i j, Summable fun k => ((G.diversityMean pool m).blockOn (↑C : Set V) ^ k) i j :=
    Matrix.summable_pow_blockOn_of_forall_mem hM0 _
      (fun i _ j _ => Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub i j)
  let y : V → ℝ := fun S => if S ∈ C then Real.log (G.exportMap m pool S) else f S
  have hy : y = f + ((G.diversityMean pool m).blockOn (↑C : Set V)).mulVec y := by
    funext S
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    by_cases hS : S ∈ C
    · have hCS : Condensation.component G S = C := Condensation.component_eq_of_mem G hS
      have := G.log_exportMap_eq_componentLedger hG hm hpool S
      rw [hCS] at this
      simp only [y, if_pos hS, this, hf]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ C)]
      · refine Finset.sum_congr rfl fun T hT => ?_
        rw [Matrix.blockOn_of_mem (Finset.mem_coe.2 hS) (Finset.mem_coe.2 hT), if_pos hT]
      · intro T _ hT
        rw [Matrix.blockOn_of_notMem_right (by simpa using hT), zero_mul]
    · simp only [y, if_neg hS]
      rw [Finset.sum_eq_zero fun T _ => by
        rw [Matrix.blockOn_of_notMem_left (by simpa using hS), zero_mul], add_zero]
  have h := congrFun (Matrix.neumannSolve_eq_of_residual_eq_zero hsum hy) R
  rw [h]
  exact (if_pos (Condensation.mem_component_self G R)).symm

/-- The walk count at the Diversity solved charges is strictly positive, on a productive
skeleton, at a positive export vector and positive unnormalised shares. -/
theorem walkCount_diversityChargedLfp_pos (hG : G.Productive) {pool : V
    → ℝ}
    (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) (R : V) :
    0 < Condensation.walkCount G (G.diversityChargedLfp pool m) R :=
  div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R)))
    ((G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm).2 R)

/-- **The walk count at an all-exit rule**: `N_walk(R) = Σ_p m_p·below(p)`, at every positive export
vector and share vector. Here `G` is productive. -/
theorem walkCount_diversityChargedLfp_eq_sum_mul_below (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsShareVector m) {R : V}
    (hR : Condensation.IsAllExit G R) :
    Condensation.walkCount G (G.diversityChargedLfp pool m) R =
      ∑ p : G.Production R, m R p * Condensation.below G pool R p := by
  rw [Condensation.walkCount, G.n_div_diversityChargedLfp_eq_sum hG hpool hm R]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [G.diversityProdCharge_eq_charge_of_isExit pool m (hR p), Condensation.charge,
    div_inv_eq_mul]

/-- **The export at an all-exit rule**, at a Diversity export vector at shares `m`: `eff(R) =
N_walk(R)·exp(−Σ_p P(p|R) ln m_p)`. Here `G` is productive and `m` a share vector. -/
theorem exportMap_eq_walkCount_mul_exp_of_isAllExit (hG : G.Productive)
    {m : G.ProdFun} (hm : G.IsShareVector m) {pool : V → ℝ}
    (hpool : G.IsDiversityExportVector m pool) {R : V} (hR : Condensation.IsAllExit G R) :
    G.exportMap m pool R = Condensation.walkCount G (G.diversityChargedLfp pool m) R *
      Real.exp (-∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p)) := by
  have hg : ∀ p : G.Production R, G.stayGain pool m R p = 0 := fun p => by
    rw [stayGain_apply, G.diversityProdCharge_eq_charge_of_isExit pool m (hR p),
      div_self (Condensation.charge_pos G pool hpool.1 R p).ne', Real.log_one]
  have hM : ∀ S ∈ Condensation.component G R, G.diversityMean pool m R S = 0 := fun S hS => by
    rw [diversityMean_apply]
    exact Finset.sum_eq_zero fun p _ => by
      rw [G.mult_eq_zero_of_isAllExit hR p hS, Nat.cast_zero, mul_zero]
  have h := G.log_exportMap_eq_componentLedger hG hm hpool R
  simp only [hg, mul_zero, Finset.sum_const_zero, add_zero] at h
  have hz : ∑ S ∈ Condensation.component G R, G.diversityMean pool m R S *
      Real.log (G.exportMap m pool S) = 0 :=
    Finset.sum_eq_zero fun S hS => by rw [hM S hS, zero_mul]
  rw [hz, add_zero] at h
  rw [← Real.exp_log (G.exportMap_pos m pool R), h, sub_eq_add_neg, Real.exp_add,
    Real.exp_log (G.walkCount_diversityChargedLfp_pos hG hpool.1 hm.1 R)]

/-- **The component-local ledger at a Diversity export vector.** At a Diversity export vector `pool`
at shares `m`, with `eff = eff_{pool,m}`: (a) the mismatch `Σ_{S ∉ C(R)} M(R,S)[ln eff(S) − ln
pool(S)]` vanishes, and on the component of `R` the log-export is the Neumann solve of the block of
the mean matrix, with source `ln N_walk + P·g − P·ln m`; (b) at an all-exit rule, `eff(R) =
N_walk(R)·exp(−Σ_p P ln m_p)` with `N_walk(R) = Σ_p m_p·below(p)`, and at equal shares `eff(R) =
N_walk(R) = Σ_p Π_S eff(S)^{c_p(S)}`. Here `G` is productive and `m` a share vector. -/
theorem exportVector_componentLedger (hG : G.Productive) (m : G.ProdFun)
    (hm : G.IsShareVector m) (pool : V → ℝ) (hpool : G.IsDiversityExportVector m pool) :
    (∀ R, ∑ S ∈ (Condensation.component G R)ᶜ, G.diversityMean pool m R S *
      (Real.log (G.exportMap m pool S) - Real.log (pool S)) = 0) ∧
    (∀ R, Real.log (G.exportMap m pool R) =
      ((G.diversityMean pool m).blockOn (↑(Condensation.component G R) : Set V)
        |>.neumannSolve fun S =>
          Real.log (Condensation.walkCount G (G.diversityChargedLfp pool m) S) +
          ∑ q : G.Production S, G.diversityRows pool m S q * G.stayGain pool m S q -
          ∑ q : G.Production S, G.diversityRows pool m S q * Real.log (m S q)) R) ∧
    ∀ R, Condensation.IsAllExit G R →
      G.exportMap m pool R = Condensation.walkCount G (G.diversityChargedLfp pool m) R *
        Real.exp (-∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p)) ∧
      Condensation.walkCount G (G.diversityChargedLfp pool m) R =
        ∑ p : G.Production R, m R p * Condensation.below G pool R p ∧
      (m = G.equalShares →
        G.exportMap m pool R = Condensation.walkCount G (G.diversityChargedLfp pool m) R ∧
        Condensation.walkCount G (G.diversityChargedLfp pool m) R =
          ∑ p : G.Production R, ∏ S, G.exportMap m pool S ^ G.mult R p S) := by
  refine ⟨G.exportVector_mismatch_eq_zero hpool,
    G.log_exportMap_eq_neumannSolve_blockOn hG hm hpool, fun R hR => ?_⟩
  have h1 := G.exportMap_eq_walkCount_mul_exp_of_isAllExit hG hm hpool hR
  have h2 := G.walkCount_diversityChargedLfp_eq_sum_mul_below hG hpool.1 hm hR
  refine ⟨h1, h2, fun hm1 => ⟨?_, ?_⟩⟩
  · have hone : ∀ p : G.Production R, m R p = 1 := fun p => by rw [hm1]; rfl
    rw [h1, Finset.sum_eq_zero fun p _ => by rw [hone p, Real.log_one, mul_zero], neg_zero,
      Real.exp_zero, mul_one]
  · have hone : ∀ p : G.Production R, m R p = 1 := fun p => by rw [hm1]; rfl
    rw [h2, hpool.2]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hone p, one_mul, Skeleton.below_eq_prod_of_isExit G pool (hR p)]

/-- **The ledger on a cyclic component at equal shares.** At a Diversity export vector at equal
shares, at every rule `R` of a cyclic component: `ln eff(R) − ln N_walk(R) = Σ_p P(p|R) g(p) + Σ_{S
∈ C(R)} M(R,S) ln eff(S)`, and this is strictly positive: the walk count is strictly below the
diversity. Here `G` is productive. -/
theorem exportVector_cyclic_ledger (hG : G.Productive) (pool : V → ℝ)
    (hpool : G.IsDiversityExportVector G.equalShares pool) (R : V)
    (hR : ¬ Condensation.IsAcyclicComponent G R) :
    Real.log (G.exportMap G.equalShares pool R) -
        Real.log (Condensation.walkCount G (G.diversityChargedLfp pool G.equalShares) R) =
      ∑ p : G.Production R, G.diversityRows pool G.equalShares R p * G.stayGain pool G.equalShares R
          p +
        ∑ S ∈ Condensation.component G R,
          G.diversityMean pool G.equalShares R S * Real.log (G.exportMap G.equalShares pool S) ∧
    0 < ∑ p : G.Production R, G.diversityRows pool G.equalShares R p *
          G.stayGain pool G.equalShares R p +
        ∑ S ∈ Condensation.component G R,
          G.diversityMean pool G.equalShares R S * Real.log (G.exportMap G.equalShares pool S) := by
  have hm : G.IsShareVector G.equalShares := isShareVector_equalShares
  obtain ⟨hprop, hposl, -, -⟩ := G.diversityRows_isProperLaw_and_summable hG hpool.1 hm
  refine ⟨?_, ?_⟩
  · have hz : ∑ p : G.Production R, G.diversityRows pool G.equalShares R p *
        Real.log (G.equalShares R p) = 0 := Finset.sum_eq_zero fun p _ => by
      rw [show G.equalShares R p = 1 from rfl, Real.log_one, mul_zero]
    rw [G.log_exportMap_eq_componentLedger hG hm hpool R, hz]
    ring
  · obtain ⟨p, S, hS, hpS⟩ := PoweredComponent.exists_stay_of_mem_cycComponents
      ((Condensation.mem_cycComponents G _).2 ⟨R, hR, rfl⟩) (Condensation.mem_component_self G R)
    have hgp := G.stayGain_pos_of_isStay hG hpool.1 hm.1 (p := p) ⟨S, hS, hpS⟩
    refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun T _ => mul_nonneg
      (Finset.sum_nonneg fun q _ => mul_nonneg (hprop.1 R q) (Nat.cast_nonneg _))
      (Real.log_nonneg (G.one_le_exportMap_of_downClosure hpool.1 hm fun U _ => hG U)))
    refine lt_of_lt_of_le (mul_pos (hposl R p) hgp) (Finset.single_le_sum (f := fun q =>
      G.diversityRows pool G.equalShares R q * G.stayGain pool G.equalShares R q)
      (fun q _ => mul_nonneg (hprop.1 R q) (G.stayGain_nonneg hG hpool.1 hm.1 R q))
      (Finset.mem_univ p))

/-- **The mismatch at the Diversity charge vanishes when the shares below are equal.** At the
Diversity export vector `eff_D` and any shares `m`, if every rule strictly below `R` has all its
shares equal to one, then `Σ_{S ∉ C(R)} M(R,S)[ln eff_m(S) − ln eff_D(S)] = 0`, where `eff_m` is the
diversity of the cut law at the Diversity charge and shares `m`, and `M` the mean matrix of its
rows. It holds on every skeleton. -/
theorem mismatch_diversityExportVector_eq_zero (m : G.ProdFun) (R : V)
    (hbelow : ∀ S, Condensation.StrictlyBelow G S R → ∀ q : G.Production S, m S q = 1) :
    ∑ S ∈ (Condensation.component G R)ᶜ, G.diversityMean G.diversityExportVector m R S *
      (Real.log (G.exportMap m G.diversityExportVector S) - Real.log (G.diversityExportVector S))
          = 0 := by
  refine Finset.sum_eq_zero fun S hSc => ?_
  have hSnot : S ∉ Condensation.component G R := Finset.mem_compl.1 hSc
  by_cases hmult : ∃ p : G.Production R, G.mult R p S ≠ 0
  · obtain ⟨p, hp⟩ := hmult
    have hSR : Condensation.StrictlyBelow G S R :=
      Condensation.strictlyBelow_of_mult_ne_zero G (Condensation.mem_component_self G R) hp hSnot
    -- every rule of the down-closure of `S` is strictly below `R`
    have hdown : ∀ U ∈ Condensation.downClosure G S, Condensation.StrictlyBelow G U R := by
      intro U hU
      have hRU : Condensation.ReachByStep G R U := by
        rcases (Condensation.mem_downClosure G S U).1 hU with rfl | hSU
        · exact hSR.1
        · exact hSR.1.trans hSU
      refine ⟨hRU, fun hUc => hSR.2 ?_⟩
      have hUR : U = R ∨ Condensation.ReachByStep G U R := by
        rcases (Condensation.mem_component_iff G R U).1 hUc with h | h
        · exact Or.inl h
        · exact Or.inr h.2
      have hSRr : Condensation.ReachByStep G S R := by
        rcases (Condensation.mem_downClosure G S U).1 hU with rfl | hSU
        · rcases hUR with rfl | h
          · exact absurd hSR (Condensation.not_strictlyBelow_self G _)
          · exact h
        · rcases hUR with rfl | h
          · exact hSU
          · exact hSU.trans h
      exact (Condensation.mem_component_iff G R S).2 (Or.inr ⟨hSR.1, hSRr⟩)
    have hrows : ∀ T ∈ Condensation.downClosure G S, ∀ q : G.Production T,
        G.diversityRows G.diversityExportVector m T q =
          G.diversityRows G.diversityExportVector G.equalShares T q := by
      intro T hT q
      refine (G.diversityPricing_congr_on_component (R := T) (fun _ _ _ => rfl)
        (fun U hU q' => ?_)).2.1 T (Condensation.mem_component_self G T) q
      have hUT : U ∈ Condensation.downClosure G T := by
        rcases (Condensation.mem_component_iff G T U).1 hU with h | h
        · exact (Condensation.mem_downClosure G T U).2 (Or.inl h)
        · exact (Condensation.mem_downClosure G T U).2 (Or.inr h.1)
      exact hbelow U (hdown U (Condensation.downClosure_subset_of_mem G hT hUT)) q'
    have heff : G.exportMap m G.diversityExportVector S = G.diversityExportVector S := by
      rw [exportMap_apply, G.derivationDiversity_congr_of_eqOn_downClosure hrows]
      exact congrFun (G.isDiversityExportVector_diversityExportVectorAt G.equalShares).2 S
    rw [heff, sub_self, mul_zero]
  · simp only [not_exists, not_not] at hmult
    rw [diversityMean_apply, Finset.sum_eq_zero fun p _ => by rw [hmult p, Nat.cast_zero,
      mul_zero], zero_mul]

end Skeleton

end PricedGrammars

end ComponentLedger

section ExpectedChargeLedger

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The Diversity ledger in solved charges.** At every strictly positive export vector and share
vector on a productive skeleton: the log-ledger of the diversity of the cut law,
the bound `eff ≥ 1`, the vanishing of the share term at equal shares, and the ledger split at the
component boundary into the component sum and the outside sum against the export vector. -/
theorem diversity_chargedLfpLedger (hG : G.Productive) (pool : V → ℝ)
    (hpool : ∀ S, 0 < pool S) (m : G.ProdFun) (hm : G.IsShareVector m) :
    (∀ R, Real.log (G.exportMap m pool R) =
      Real.log (Condensation.walkCount G (G.diversityChargedLfp pool m) R) +
        ∑ p : G.Production R, G.diversityRows pool m R p *
          Real.log (G.diversityProdCharge pool m R p) -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) +
        ∑ S, G.diversityMean pool m R S * Real.log (G.exportMap m pool S)) ∧
    (∀ R, 1 ≤ G.exportMap m pool R) ∧
    (m = G.equalShares → ∀ R,
      ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) = 0) ∧
    ∀ R, Real.log (G.exportMap m pool R) =
      Real.log (Condensation.walkCount G (G.diversityChargedLfp pool m) R) +
        ∑ p : G.Production R, G.diversityRows pool m R p * G.stayGain pool m R p -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) +
        ∑ S ∈ Condensation.component G R,
          G.diversityMean pool m R S * Real.log (G.exportMap m pool S) +
        ∑ S ∈ (Condensation.component G R)ᶜ, G.diversityMean pool m R S *
          (Real.log (G.exportMap m pool S) - Real.log (pool S)) := by
  refine ⟨G.log_exportMap_eq_ledger hG hpool hm, G.one_le_exportMap hG hpool hm,
    ?_, fun R => ?_⟩
  · rintro rfl R
    simp [equalShares, unitCharge]
  · rw [G.log_exportMap_eq_split hG hpool hm R, add_right_comm]

end Skeleton

end PricedGrammars

end ExpectedChargeLedger
