/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
public import PricedGrammars.Pricing.ShareScaleChart
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.NonnegMatrix.AffineNeumann
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# Witness: raising the share scale can lower the entropy

Multiply a share vector by a scale `u > 0` and price: in the grammar of this module the reference
gets cheaper as the scale grows, and the pricing output gives it more probability. That need not
raise the entropy. On the two rules `S → ⟨A⟩ | b`, `A → a` at the unit charge, with shares `3/2` and
`1/2` at `S`, the pricing output references `A` with probability `3u/(1 + 4u)`: it is `1/2` at
`u = 1/2` and grows from there. The entropy of the derivations from `S` is `ln 2` at `u = 1/2` and
strictly decreasing in `u` from `1/2` on, share scale one included.

## Main results

* `ScaleEntropyWitness.solvedCharge_eq` — the solved charge at the scale `u > 0` is
  `(4(1 + u)/(u(1 + 4u)), 1/u)`.
* `ScaleEntropyWitness.isSubcriticalLaw_scaledLaw` — the pricing output at every scale `u > 0` is
  proper and subcritical, with probability `3u/(1 + 4u)` at the reference.
* `ScaleEntropyWitness.logDiversity_scaledLaw` — at every `u > 0` its derivation entropy from `S` is
  the binary entropy of `3u/(1 + 4u)`.
* `ScaleEntropyWitness.strictAntiOn_logDiversity_scaledLaw` — that entropy is strictly decreasing in
  `u` on `[1/2, ∞)`.

## Modeling decisions

* The law at the scale `u` is `Skeleton.shareScaleChart` at the unit charge, which prices the
  unnormalised shares `u·m`, `m` a share vector (`ScaleEntropyWitness.isShareVector_shares`).
* The rule `S` is `false` and `A` is `true`; the first production of `S` is the reference.

## Scope

* The grammar has no recursion, and every proper law on it is subcritical
  (`ScaleEntropyWitness.isSubcriticalLaw_of_isProperLaw`). No condition is given under
  which the entropy grows with the scale.

## Tags

witness, share scale, derivation entropy, binary entropy
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace ScaleEntropyWitness

open Skeleton DerivationLaw

/-- The productions: two at `S`, one at `A`, in the skeleton `refOrStop`. -/
abbrev Prod : Bool → Type
  | false => Fin 2
  | true => Fin 1

/-- The skeleton `S → ⟨A⟩ | b`, `A → a`, with `S = false` and `A = true`. -/
abbrev refOrStop : Skeleton Bool where
  Production := Prod
  eFin R := match R with
    | false => inferInstanceAs (Fintype (Fin 2))
    | true => inferInstanceAs (Fintype (Fin 1))
  nonempty R := match R with
    | false => inferInstanceAs (Nonempty (Fin 2))
    | true => inferInstanceAs (Nonempty (Fin 1))
  mult R p S := match R, p with
    | false, p => if p = (0 : Fin 2) ∧ S = true then 1 else 0
    | true, _ => 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The share vector of `refOrStop`: `3/2` at the reference, `1/2` at `b`, `1` at `a`. -/
def shares : ∀ R : Bool, Prod R → ℝ
  | false => fun p : Fin 2 => if p = 0 then 3 / 2 else 1 / 2
  | true => fun _ => 1

/-- The unnormalised shares of `refOrStop` at the scale `u`: `u` times `shares`. -/
def scaledShares (u : ℝ) : refOrStop.ProdFun := fun R p => u * shares R p

/-- The solved charge of `refOrStop` at the unit charge and the scale `u`, as a formula:
`4(1 + u)/(u(1 + 4u))` at `S` and `1/u` at `A`, an entry with a zero denominator being `0`. -/
def solvedCharge (u : ℝ) : Bool → ℝ
  | false => 4 * (1 + u) / (u * (1 + 4 * u))
  | true => 1 / u

/-- The pricing output at the scale `u`: the chart at the share scale `u`, at the unit charge, of
`shares` on `refOrStop`. -/
def scaledLaw (u : ℝ) : refOrStop.ProdFun :=
  refOrStop.shareScaleChart (fun _ _ => 1) u shares

theorem scaledLaw_eq (u : ℝ) : scaledLaw u =
    refOrStop.pricingOutput (fun _ _ => 1) (scaledShares u)
      (refOrStop.chargedLfp (fun _ _ => 1) (scaledShares u)) := rfl

theorem isShareVector_shares : refOrStop.IsShareVector shares := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · cases R
    · simp only [shares]; split_ifs <;> norm_num
    · simp [shares]
  · cases R
    · change ∑ p : Fin 2, (if p = 0 then (3 / 2 : ℝ) else 1 / 2) = ((Fintype.card (Fin 2) : ℕ) : ℝ)
      rw [Fin.sum_univ_two]; norm_num
    · change ∑ p : Fin 1, (1 : ℝ) = ((Fintype.card (Fin 1) : ℕ) : ℝ)
      simp

theorem prodCharge_ref (x : Bool → ℝ) :
    refOrStop.prodCharge (R := false) (fun _ _ => 1) x (0 : Fin 2) = 1 + x true := by
  change 1 + ∑ S : Bool, ((if (0 : Fin 2) = 0 ∧ S = true then 1 else 0 : ℕ) : ℝ) * x S = _
  simp

theorem prodCharge_stop (x : Bool → ℝ) :
    refOrStop.prodCharge (R := false) (fun _ _ => 1) x (1 : Fin 2) = 1 := by
  change 1 + ∑ S : Bool, ((if (1 : Fin 2) = 0 ∧ S = true then 1 else 0 : ℕ) : ℝ) * x S = _
  simp

theorem prodCharge_leaf (x : Bool → ℝ) (p : Fin 1) :
    refOrStop.prodCharge (R := true) (fun _ _ => 1) x p = 1 := by
  change 1 + ∑ S : Bool, ((0 : ℕ) : ℝ) * x S = _
  simp

/-- **The solved charge at the scale `u`** is `(4(1 + u)/(u(1 + 4u)), 1/u)` (`solvedCharge u`). Here
`u > 0`, the grammar is `refOrStop`, the charge is the unit charge and the shares are `u` times
`shares`. -/
theorem solvedCharge_eq {u : ℝ} (hu : 0 < u) :
    refOrStop.chargedLfp (fun _ _ => 1) (scaledShares u) = solvedCharge u := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ => one_pos)
    (fun R p => mul_pos hu (isShareVector_shares.1 R p)) ⟨fun R => ?_, fun R => ?_⟩
  · cases R <;> simp only [solvedCharge] <;> positivity
  · rw [chargedPhiAtShares_apply]
    cases R
    · change ((Fintype.card (Fin 2) : ℕ) : ℝ) / ∑ p : Fin 2, _ = _
      rw [Fin.sum_univ_two, prodCharge_ref, prodCharge_stop]
      simp only [solvedCharge, shares, Fintype.card_fin]
      norm_num
      field_simp
      ring
    · change ((Fintype.card (Fin 1) : ℕ) : ℝ) / ∑ p : Fin 1, _ = _
      rw [Fin.sum_univ_one, prodCharge_leaf]
      simp [solvedCharge, shares]

theorem scaledLaw_ref {u : ℝ} (hu : 0 < u) :
    scaledLaw u false (0 : Fin 2) = 3 * u / (1 + 4 * u) := by
  rw [scaledLaw_eq, solvedCharge_eq hu, pricingOutput_apply, prodCharge_ref,
    show refOrStop.n false = 2 from rfl]
  simp only [solvedCharge, scaledShares, shares]
  norm_num
  field_simp
  ring

theorem scaledLaw_stop {u : ℝ} (hu : 0 < u) :
    scaledLaw u false (1 : Fin 2) = 1 - 3 * u / (1 + 4 * u) := by
  rw [scaledLaw_eq, solvedCharge_eq hu, pricingOutput_apply, prodCharge_stop,
    show refOrStop.n false = 2 from rfl]
  simp only [solvedCharge, scaledShares, shares]
  norm_num
  field_simp
  ring

theorem scaledLaw_leaf {u : ℝ} (hu : 0 < u) (p : Fin 1) : scaledLaw u true p = 1 := by
  rw [scaledLaw_eq, solvedCharge_eq hu, pricingOutput_apply, prodCharge_leaf,
    show refOrStop.n true = 1 from rfl]
  simp only [solvedCharge, scaledShares, shares]
  norm_num
  field_simp

theorem meanMatrix_scaledLaw {u : ℝ} (hu : 0 < u) (R S : Bool) :
    refOrStop.meanMatrix (scaledLaw u) R S =
      if R = false ∧ S = true then 3 * u / (1 + 4 * u) else 0 := by
  cases R
  · change ∑ p : Fin 2, scaledLaw u false p *
      ((if p = 0 ∧ S = true then 1 else 0 : ℕ) : ℝ) = _
    rw [Fin.sum_univ_two, scaledLaw_ref hu]
    cases S <;> simp
  · change ∑ p : Fin 1, scaledLaw u true p * ((0 : ℕ) : ℝ) = _
    simp

/-- Every proper law on `refOrStop` is subcritical. -/
theorem isSubcriticalLaw_of_isProperLaw {Q : refOrStop.ProdFun} (hQ : refOrStop.IsProperLaw Q) :
    refOrStop.IsSubcriticalLaw Q := by
  have h1 : Q false (0 : Fin 2) ≤ 1 :=
    (Finset.single_le_sum (fun p _ => hQ.1 false p) (Finset.mem_univ (0 : Fin 2))).trans_eq
      (hQ.2 false)
  have hm : ∀ R S, refOrStop.meanMatrix Q R S =
      if R = false ∧ S = true then Q false (0 : Fin 2) else 0 := by
    rintro (_ | _) S
    · change ∑ p : Fin 2, Q false p * ((if p = 0 ∧ S = true then 1 else 0 : ℕ) : ℝ) = _
      rw [Fin.sum_univ_two]
      cases S <;> simp
    · change ∑ p : Fin 1, Q true p * ((0 : ℕ) : ℝ) = _
      simp
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt hQ.1 (d := fun R => if R then 1 else 2)
    (fun R => by cases R <;> norm_num) fun R => ?_
  rw [Matrix.mulVec, dotProduct, Fintype.sum_bool, hm, hm]
  cases R <;> simp
  linarith

/-- **The pricing output at a scale**: at every `u > 0` it is proper and subcritical, and it takes
the reference with probability `3u/(1 + 4u)`. Here the grammar is `refOrStop` at the unit charge and
the shares are `u` times `shares`. -/
theorem isSubcriticalLaw_scaledLaw {u : ℝ} (hu : 0 < u) :
    refOrStop.IsProperLaw (scaledLaw u) ∧ refOrStop.IsSubcriticalLaw (scaledLaw u) ∧
      scaledLaw u false (0 : Fin 2) = 3 * u / (1 + 4 * u) := by
  have hp0 : 0 < 3 * u / (1 + 4 * u) := by positivity
  have hp1 : 3 * u / (1 + 4 * u) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hQ0 : ∀ R (p : refOrStop.Production R), 0 ≤ scaledLaw u R p := by
    rintro (_ | _) p
    · change Fin 2 at p
      fin_cases p
      · exact (scaledLaw_ref hu).symm ▸ hp0.le
      · exact (scaledLaw_stop hu).symm ▸ sub_nonneg.2 hp1.le
    · exact (scaledLaw_leaf hu p).symm ▸ zero_le_one
  refine ⟨⟨hQ0, ?_⟩, ?_, scaledLaw_ref hu⟩
  · rintro (_ | _)
    · change ∑ p : Fin 2, scaledLaw u false p = 1
      rw [Fin.sum_univ_two, scaledLaw_ref hu, scaledLaw_stop hu]; ring
    · change ∑ p : Fin 1, scaledLaw u true p = 1
      rw [Fin.sum_univ_one, scaledLaw_leaf hu]
  · refine isSubcriticalLaw_of_meanMatrix_mulVec_lt hQ0 (d := fun R => if R then 1 else 2)
      (fun R => by cases R <;> norm_num) fun R => ?_
    rw [Matrix.mulVec, dotProduct, Fintype.sum_bool, meanMatrix_scaledLaw hu,
      meanMatrix_scaledLaw hu]
    cases R
    · simp; linarith
    · simp

/-- **The entropy at a scale** is the binary entropy of the probability `3u/(1 + 4u)` of the
reference. Here the law is the pricing output of `refOrStop` at the unit charge and `u` times
`shares`, `u > 0`, and the entropy is that of the derivations from `S`. -/
theorem logDiversity_scaledLaw {u : ℝ} (hu : 0 < u) :
    logDiversity refOrStop (scaledLaw u) false = Real.binEntropy (3 * u / (1 + 4 * u)) := by
  have hM : refOrStop.meanMatrix (scaledLaw u) * refOrStop.meanMatrix (scaledLaw u) = 0 := by
    ext R S
    rw [Matrix.mul_apply, Fintype.sum_bool]
    simp [meanMatrix_scaledLaw hu]
  rw [logDiversity, Matrix.neumannSolve_eq_add_mulVec_of_mul_self_eq_zero hM]
  have hleaf : ruleEntropy refOrStop (scaledLaw u) true = 0 := by
    change ∑ p : Fin 1, Real.negMulLog (scaledLaw u true p) = 0
    rw [Fin.sum_univ_one, scaledLaw_leaf hu, Real.negMulLog_one]
  have hroot : ruleEntropy refOrStop (scaledLaw u) false =
      Real.binEntropy (3 * u / (1 + 4 * u)) := by
    change ∑ p : Fin 2, Real.negMulLog (scaledLaw u false p) = _
    rw [Fin.sum_univ_two, scaledLaw_ref hu, scaledLaw_stop hu,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_bool, hleaf, hroot, meanMatrix_scaledLaw hu,
    meanMatrix_scaledLaw hu]
  simp

/-- **On `refOrStop` at the unit charge, raising the share scale from `1/2` on lowers the entropy.**
The entropy of the derivations from `S` under the pricing output at `u` times `shares` is `ln 2` at
`u = 1/2` and strictly decreasing in `u` from there on. -/
theorem strictAntiOn_logDiversity_scaledLaw :
    logDiversity refOrStop (scaledLaw (1 / 2)) false = Real.log 2 ∧
      StrictAntiOn (fun u => logDiversity refOrStop (scaledLaw u) false) (Set.Ici (1 / 2)) := by
  refine ⟨?_, fun u hu v hv huv => ?_⟩
  · rw [logDiversity_scaledLaw (by norm_num), show (3 * (1 / 2 : ℝ) / (1 + 4 * (1 / 2))) = 2⁻¹ by
      norm_num, Real.binEntropy_two_inv]
  · have hu0 : (1 / 2 : ℝ) ≤ u := hu
    have hv0 : (1 / 2 : ℝ) ≤ v := hv
    have hmem : ∀ {w : ℝ}, 1 / 2 ≤ w → 3 * w / (1 + 4 * w) ∈ Set.Icc (2⁻¹ : ℝ) 1 := fun hw =>
      ⟨by rw [le_div_iff₀ (by linarith)]; linarith, by rw [div_le_one (by linarith)]; linarith⟩
    change logDiversity _ (scaledLaw v) _ < logDiversity _ (scaledLaw u) _
    rw [logDiversity_scaledLaw (by linarith), logDiversity_scaledLaw (by linarith)]
    refine Real.binEntropy_strictAntiOn (hmem hu0) (hmem hv0) ?_
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

end ScaleEntropyWitness

end PricedGrammars

end
