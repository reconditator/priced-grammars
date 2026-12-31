/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.CountConditions
public import PricedGrammars.Estimation.PriorPseudoCounts
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Estimation.CountConditionsRefusal
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Estimation.SolvedChargeTargets
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.ShareIdentifiability

/-!
# Solved-charge targets as count conditions, on the whole skeleton and on either arm

On the priced skeleton of either arm (`G.cutIf cut`: the cut skeleton when `cut` holds, the whole
skeleton otherwise) of an admissible grammar, a share vector `m` prices to solved charges
`Γ̄_{γ,m} = E` exactly when its expected uses `U_m = drawnUses cut γ m s` meet the `|V|` count
equalities `Σ_{p∈R} (γ_E(p) − E(R))·U_m(p) = 0`, where `γ_E` is the production charge of the priced
skeleton at `E` (`prodChargeFun γ E` on the whole skeleton). Hence any list of count conditions met
exactly by the vectors meeting those equalities selects the share vectors pricing to `E`, and, at a
target `E > 0`, a refusal certificate for it exists exactly when `E` fails the interval check at
some rule. The whole skeleton is stated first, then either arm.

## Main results

### The whole skeleton

* `Skeleton.chargedLfp_eq_iff_sum_drawnUses_eq_zero` — at an admissible grammar and a share vector
  `m`, `Γ̄_{γ,m} = E` exactly when the count equalities hold at the expected uses of `m`, for any
  real target `E`;
* `Skeleton.setOf_meetsCountConditions_eq_of_targets`,
  `Skeleton.exists_isRefusalCertificate_iff_of_targets` — at an admissible grammar, the
  identification of the share vectors meeting such conditions with those pricing to `E`, and refusal
  exactly when the interval check fails (at a positive target).

### Either arm

* `Skeleton.cutIf_chargedLfp_eq_iff_sum_drawnUses_eq_zero` — on either
  arm, `Γ̄_{γ,m} = E` exactly when the count equalities hold at the expected uses of `m`
  (admissible grammar, share vector `m`, any real target `E`);
* `Skeleton.cutIf_setOf_meetsCountConditions_eq_of_targets`,
  `Skeleton.cutIf_exists_isRefusalCertificate_iff_of_targets` — at an admissible grammar, on either
  arm: the identification of the share vectors meeting such conditions with those pricing to `E`,
  and (at a positive target) refusal exactly when the interval check fails.

## Modeling decisions

* The arm is a Boolean `cut`: the solved charges are those of the priced skeleton
  `G.cutIf cut`, and the expected uses are `drawnUses cut γ m s`, the uses of the drawn
  rows of that skeleton read on the productions of `G` (the skeleton has the same productions).
  At `cut = false` the solved charges are `chargedLfp γ m` of the grammar itself and the
  expected uses are `drawnUses false γ m s`; this is the whole-skeleton statement
  `Skeleton.setOf_meetsCountConditions_eq_of_targets` and
  `Skeleton.exists_isRefusalCertificate_iff_of_targets`.
* The `|V|` equalities enter as any list of conditions that a vector meets exactly when it meets
  them (an equality is two conditions); the interval check is written out rule by rule on the
  priced skeleton of the arm.

## Scope

The equivalence `Γ̄_{γ,m} = E` needs no sign on `E`; the refusal clause needs `E > 0` at every
rule. Only share vectors (positive shares) are treated.

## Tags

solved charge, target, count conditions, interval check, refusal certificate, cut arm

-/

@[expose] public section
section WholeSkeletonTargets

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Solved-charge targets as count equalities.** At an admissible grammar with start `s` and
charge `γ`, on the whole skeleton, a share vector `m` has solved charges `Γ̄_{γ,m} = E` exactly
when its expected uses `U_m` meet the `|V|` equalities `Σ_{p∈R} (γ_E(p) − E(R))·U_m(p) = 0`, with
`γ_E = prodChargeFun γ E`. -/
theorem chargedLfp_eq_iff_sum_drawnUses_eq_zero {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {m : G.ProdFun} (hm : G.IsShareVector m) (E : V → ℝ) :
    G.chargedLfp γ m = E ↔
      ∀ R, ∑ p : G.Production R,
          (G.prodChargeFun γ E R p - E R) * G.drawnUses false γ m s R p = 0 := by
  obtain ⟨hP, -, hPsub⟩ := drawnChart_safe hadm false hm
  set P := G.drawnChart false γ m with hPdef
  set Γ := G.chargedLfp γ m with hΓdef
  have hchart : P = G.chart γ m := rfl
  have hΓ : ∀ R, Γ R = ∑ p : G.Production R, P R p * G.prodChargeFun γ Γ R p := fun R =>
    chargedLfp_eq_sum_chart_mul hadm.charge_pos hm.isClosedShare
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hadm.charge_pos
          hm.1 hadm.productive) R
  have hsum : ∀ R, ∑ p : G.Production R,
      (G.prodChargeFun γ E R p - E R) * G.drawnUses false γ m s R p =
      G.drawnTreeLawVisitation false γ m s R * (∑ p : G.Production R,
          P R p * G.prodChargeFun γ E R p - E R) := by
    intro R
    have h1 : ∑ p : G.Production R, P R p = 1 := hP.2 R
    simp only [drawnUses_apply, ← hPdef]
    have e : ∀ p : G.Production R,
        (G.prodChargeFun γ E R p - E R) * (G.drawnTreeLawVisitation false γ m s R * P R p) =
          G.drawnTreeLawVisitation false γ m s R * (P R p * G.prodChargeFun γ E R p) -
          G.drawnTreeLawVisitation false γ m s R * E R * P R p := fun p => by ring
    rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, h1]
    ring
  constructor
  · intro hΓE R
    rw [hsum R, ← hΓE, ← hΓ R, sub_self, mul_zero]
  · intro h
    have hrow : ∀ R, ∑ p : G.Production R, P R p * G.prodChargeFun γ E R p = E R := fun R => by
      have := h R
      rw [hsum R] at this
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (drawnTreeLawVisitation_pos hadm false hm R).ne'
      · linarith
    -- the difference solves the homogeneous mean equation
    set x : V → ℝ := fun R => E R - Γ R with hx
    have hxeq : x = 0 + G.meanMatrix P *ᵥ x := by
      funext R
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, Matrix.mulVec, dotProduct,
        meanMatrix_apply, hx]
      rw [← hrow R, hΓ R, ← Finset.sum_sub_distrib]
      simp only [prodChargeFun_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    have hx0 := Matrix.eq_neumannSolve_of_spectralRadius_lt_one hPsub hxeq
    funext R
    have := congrFun hx0 R
    simp only [neumannSolve, mulVec_zero, Pi.zero_apply, tsum_zero] at this
    simp only [hx] at this
    linarith

/-- **Count conditions for a target select the share vectors pricing to it.** At an admissible
grammar with start `s` and charge `γ`, on the whole skeleton: for every list of count conditions met
exactly by the vectors `N` meeting the `|V|` equalities `Σ_{p∈R} (γ_E(p) − E(R))·N(p) = 0`, with
`γ_E` the production charge at the target `E`, the share vectors whose expected uses meet the
conditions are those with solved charges `Γ̄_{γ,m} = E`. -/
theorem setOf_meetsCountConditions_eq_of_targets (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (E : V → ℝ) {k : ℕ} (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ)
    (hcond : ∀ N : G.ProdFun, G.MeetsCountConditions a abar N ↔
      ∀ R, ∑ p : G.Production R, (G.prodChargeFun γ E R p - E R) * N R p = 0) :
    {m : G.ProdFun | G.IsShareVector m ∧
        G.MeetsCountConditions a abar (G.drawnUses false γ m s)} =
      {m : G.ProdFun | G.IsShareVector m ∧ G.chargedLfp γ m = E} := by
  ext m
  exact ⟨fun ⟨hm, hmeet⟩ =>
      ⟨hm, (chargedLfp_eq_iff_sum_drawnUses_eq_zero hadm hm E).2 ((hcond _).1 hmeet)⟩,
    fun ⟨hm, hW⟩ =>
      ⟨hm, (hcond _).2 ((chargedLfp_eq_iff_sum_drawnUses_eq_zero hadm hm E).1 hW)⟩⟩

/-- **Count conditions for a target are refused exactly when the target fails the interval check.**
At an admissible grammar with start `s` and charge `γ`, on the whole skeleton, and a target `E > 0`:
for every list of count conditions met exactly by the vectors `N` meeting the `|V|` equalities
`Σ_{p∈R} (γ_E(p) − E(R))·N(p) = 0`, with `γ_E` the production charge at `E`, a refusal certificate
exists exactly when `E` fails the interval check (at some rule, `E(R)` is not strictly between two
production charges `γ_E(p)` and not equal to all of them). -/
theorem exists_isRefusalCertificate_iff_of_targets (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (E : V → ℝ) (hE : ∀ R, 0 < E R) {k : ℕ}
    (a : Fin k → G.ProdFun) (abar : Fin k → ℝ)
    (hcond : ∀ N : G.ProdFun, G.MeetsCountConditions a abar N ↔
      ∀ R, ∑ p : G.Production R, (G.prodChargeFun γ E R p - E R) * N R p = 0) :
    (∃ (ζ : Fin k → ℝ) (π : V → ℝ), G.IsRefusalCertificate a abar s ζ π) ↔
      ¬ ∀ R, ((∃ p : G.Production R, (G.cutIf false).prodChargeFun γ E R p < E R) ∧
          ∃ p : G.Production R, E R < (G.cutIf false).prodChargeFun γ E R p) ∨
        ∀ p : G.Production R, (G.cutIf false).prodChargeFun γ E R p = E R := by
  have hset := setOf_meetsCountConditions_eq_of_targets G s γ hadm E a abar hcond
  rw [← countConditions_refusal_theory G s γ hadm false k a abar]
  have hex : (∃ m : G.ProdFun, G.IsShareVector m ∧
      G.MeetsCountConditions a abar (G.drawnUses false γ m s)) ↔
      ∃ m : G.ProdFun, G.IsShareVector m ∧ G.chargedLfp γ m = E := by
    exact ⟨fun ⟨m, hm⟩ => ⟨m, (Set.ext_iff.1 hset m).1 hm⟩,
      fun ⟨m, hm⟩ => ⟨m, (Set.ext_iff.1 hset m).2 hm⟩⟩
  rw [hex]
  exact not_congr (exists_isShareVector_chargedLfp_eq_iff
    (G.cutIf_productive false hadm.productive) hadm.charge_pos hE)

end Skeleton

end PricedGrammars

end WholeSkeletonTargets

section ArmTargets

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Solved-charge targets as count equalities, on either arm.** At an admissible grammar with
start `s` and charge `γ`, on the priced skeleton of the arm `cut`, a share vector `m` has solved
charges `Γ̄_{γ,m} = E` exactly when its expected uses `U_m` meet the `|V|` equalities
`Σ_{p∈R} (γ_E(p) − E(R))·U_m(p) = 0`, with `γ_E` the production charge of the priced skeleton
at `E`. -/
theorem cutIf_chargedLfp_eq_iff_sum_drawnUses_eq_zero {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m)
    (E : V → ℝ) :
    (G.cutIf cut).chargedLfp γ m = E ↔
      ∀ R, ∑ p : G.Production R,
          ((G.cutIf cut).prodChargeFun γ E R p - E R) *
            G.drawnUses cut γ m s R p = 0 := by
  have hpr : (G.cutIf cut).Productive := G.cutIf_productive cut hadm.productive
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  have hmH : (G.cutIf cut).IsShareVector m := hm
  obtain ⟨hP, -, -⟩ := drawnChart_safe hadm cut hm
  obtain ⟨-, -, -, hPsub, -⟩ :=
    drawnChart_gated_safe hadm cut (IsGatedClosedShare.of_pos hpr hm.1 hm.2)
  set P := G.drawnChart cut γ m with hPdef
  set Γ := (G.cutIf cut).chargedLfp γ m with hΓdef
  have hΓ : ∀ R, Γ R =
      ∑ p : G.Production R, P R p * (G.cutIf cut).prodChargeFun γ Γ R p := fun R =>
    chargedLfp_eq_sum_chart_mul hγ hmH.isClosedShare
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hmH.1 hpr) R
  have hsum : ∀ R, ∑ p : G.Production R,
      ((G.cutIf cut).prodChargeFun γ E R p - E R) * G.drawnUses cut γ m s R p =
      G.drawnTreeLawVisitation cut γ m s R * (∑ p : G.Production R,
          P R p * (G.cutIf cut).prodChargeFun γ E R p - E R) := by
    intro R
    have h1 : ∑ p : G.Production R, P R p = 1 := hP.2 R
    simp only [drawnUses_apply, ← hPdef]
    have e : ∀ p : G.Production R,
        ((G.cutIf cut).prodChargeFun γ E R p - E R) *
            (G.drawnTreeLawVisitation cut γ m s R * P R p) =
          G.drawnTreeLawVisitation cut γ m s R *
              (P R p * (G.cutIf cut).prodChargeFun γ E R p) -
          G.drawnTreeLawVisitation cut γ m s R * E R * P R p := fun p => by ring
    rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, h1]
    ring
  constructor
  · intro hΓE R
    rw [hsum R, ← hΓE, ← hΓ R, sub_self, mul_zero]
  · intro h
    have hrow : ∀ R, ∑ p : G.Production R,
        P R p * (G.cutIf cut).prodChargeFun γ E R p = E R := fun R => by
      have := h R
      rw [hsum R] at this
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (drawnTreeLawVisitation_pos hadm cut hm R).ne'
      · linarith
    have key : ∀ (H : Skeleton V) (Q γ' : H.ProdFun) (Y : V → ℝ),
        (∀ R, Y R = ∑ p : H.Production R, Q R p * H.prodChargeFun γ' Y R p) →
        (∀ R, ∑ p : H.Production R, Q R p * H.prodChargeFun γ' E R p = E R) →
        (fun R => E R - Y R) = 0 + H.meanMatrix Q *ᵥ (fun R => E R - Y R) := by
      intro H Q γ' Y hY hE'
      funext R
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, Matrix.mulVec, dotProduct,
        meanMatrix_apply]
      rw [← hE' R, hY R, ← Finset.sum_sub_distrib]
      simp only [prodChargeFun_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    have hxeq := key (G.cutIf cut) ((G.cutIf cut).chart γ m) γ Γ hΓ hrow
    have hx0 := Matrix.eq_neumannSolve_of_spectralRadius_lt_one hPsub hxeq
    funext R
    have := congrFun hx0 R
    simp only [neumannSolve, mulVec_zero, Pi.zero_apply, tsum_zero] at this
    linarith

/-- **Count conditions for a target select the share vectors pricing to it, on either arm.** At an
admissible grammar with start `s` and charge `γ`, on the priced skeleton of the arm `cut`: for every
list of count conditions met exactly by the vectors `N` meeting the `|V|` equalities
`Σ_{p∈R} (γ_E(p) − E(R))·N(p) = 0`, with `γ_E` the production charge of the priced skeleton at the
target `E`, the share vectors whose expected uses meet the conditions are those with solved charges
`Γ̄_{γ,m} = E`.
-/
theorem cutIf_setOf_meetsCountConditions_eq_of_targets (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (E : V → ℝ) {k : ℕ}
    (a : Fin k → G.ProdFun) (abar : Fin k → ℝ)
    (hcond : ∀ N : G.ProdFun, G.MeetsCountConditions a abar N ↔
      ∀ R, ∑ p : G.Production R,
        ((G.cutIf cut).prodChargeFun γ E R p - E R) * N R p = 0) :
    {m : G.ProdFun | G.IsShareVector m ∧
        G.MeetsCountConditions a abar (G.drawnUses cut γ m s)} =
      {m : G.ProdFun | G.IsShareVector m ∧
        (G.cutIf cut).chargedLfp γ m = E} := by
  ext m
  exact ⟨fun ⟨hm, hmeet⟩ => ⟨hm,
      (cutIf_chargedLfp_eq_iff_sum_drawnUses_eq_zero hadm cut hm E).2
        ((hcond _).1 hmeet)⟩,
    fun ⟨hm, hW⟩ => ⟨hm, (hcond _).2
      ((cutIf_chargedLfp_eq_iff_sum_drawnUses_eq_zero hadm cut hm E).1 hW)⟩⟩

/-- **Count conditions for a target are refused exactly when the target fails the interval check, on
either arm.** At an admissible grammar with start `s` and charge `γ`, on the priced skeleton of the
arm `cut`, and a target `E > 0`: for every list of count conditions met exactly by the vectors `N`
meeting the `|V|` equalities `Σ_{p∈R} (γ_E(p) − E(R))·N(p) = 0`, with `γ_E` the production charge of
the priced skeleton at `E`, a refusal certificate exists exactly when `E` fails the interval check
(at some rule, `E(R)` is not strictly between two production charges `γ_E(p)` and not equal to all
of them). -/
theorem cutIf_exists_isRefusalCertificate_iff_of_targets (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (E : V → ℝ)
    (hE : ∀ R, 0 < E R) {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ)
    (hcond : ∀ N : G.ProdFun, G.MeetsCountConditions a abar N ↔
      ∀ R, ∑ p : G.Production R,
        ((G.cutIf cut).prodChargeFun γ E R p - E R) * N R p = 0) :
    (∃ (ζ : Fin k → ℝ) (π : V → ℝ), G.IsRefusalCertificate a abar s ζ π) ↔
      ¬ ∀ R, ((∃ p : G.Production R, (G.cutIf cut).prodChargeFun γ E R p < E R) ∧
          ∃ p : G.Production R, E R < (G.cutIf cut).prodChargeFun γ E R p) ∨
        ∀ p : G.Production R, (G.cutIf cut).prodChargeFun γ E R p = E R := by
  have hset := cutIf_setOf_meetsCountConditions_eq_of_targets G s γ hadm cut E a abar hcond
  rw [← countConditions_refusal_theory G s γ hadm cut k a abar]
  have hex : (∃ m : G.ProdFun, G.IsShareVector m ∧
      G.MeetsCountConditions a abar (G.drawnUses cut γ m s)) ↔
      ∃ m : G.ProdFun, G.IsShareVector m ∧
        (G.cutIf cut).chargedLfp γ m = E :=
    ⟨fun ⟨m, hm⟩ => ⟨m, (Set.ext_iff.1 hset m).1 hm⟩,
      fun ⟨m, hm⟩ => ⟨m, (Set.ext_iff.1 hset m).2 hm⟩⟩
  rw [hex]
  exact not_congr (exists_isShareVector_chargedLfp_eq_iff
    (G.cutIf_productive cut hadm.productive) hadm.charge_pos hE)

end Skeleton

end PricedGrammars

end ArmTargets
