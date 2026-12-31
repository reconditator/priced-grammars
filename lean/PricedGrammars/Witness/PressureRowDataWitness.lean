/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.StayMassPressureBounds
public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.Estimation.BranchingDivergenceWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.BranchingRulePressure

/-!
# The pressure is not a function of the solved charges and the rows

Two one-rule skeletons, `A → ⟨A⟩⟨A⟩ | ε` at the charges `1` and `5/4` and `A → ⟨A⟩ | ε` at the
charges `3` and `5/4`, both at equal shares. The two pricings have the same solved charge, `2`, the
same solved charges through the productions, `5` and `5/4`, and the same output, `1/5` and `4/5`.
Their pressures differ: at every real order `β` they are `log 2 + β log(2/5)` and `β log(1/5)`. What
separates them is the number of references of the first production, which none of these numbers
records.

The first skeleton also shows what the upper bound of the pressure by the powered stay masses needs.
Its one rule has the powered stay mass `(1/5)^β`, and at every order above `−1` the pressure is
strictly greater than the logarithm of that mass. The upper bound is proved where every production
carries at most one reference (`Skeleton.pressure_le_iSup_log_poweredStayMass`), and here one
carries two.

## Main results

* `PressureRowDataWitness.exists_pricedGrammar_pressure_ne` — the two pricings, their common row
  data and their pressures.
* `PressureRowDataWitness.log_poweredStayMass_lt_pressure` — at every pricing of
  `A → ⟨A⟩⟨A⟩ | ε` with output `(1/5, 4/5)`, the pressure is above the logarithm of the only powered
  stay mass at every order above `−1`.
* `PressureRowDataWitness.pressure_eq` — the pressure at that output.

## Modeling decisions

* The skeletons are `BranchingDivergence.treeSkeleton` and `RigidSelfLoopWitness.skeleton`; in both,
  production `true` references the rule and production `false` does not.
* The solved charge is a field of the pricing, checked to solve the pricing equation; nothing is
  approximated.

## Scope

Two labelled witnesses with one rule each. Nothing is claimed about which further data would
determine the pressure in general.

## Tags

witness
-/

@[expose] public section

open Polynomial

namespace PricedGrammars

namespace PressureRowDataWitness

open Skeleton BranchingDivergence RigidSelfLoopWitness

/-- **The pressure of `A → ⟨A⟩⟨A⟩ | ε` at the output `(1/5, 4/5)`** is `log 2 + β log(2/5)` at every
real order: the point of contact of the tangent through the origin is `2^β`. -/
theorem pressure_eq {Q : treeSkeleton.ProdFun} (ht : Q () true = 1 / 5) (hf : Q () false = 4 / 5)
    (β : ℝ) :
    treeSkeleton.pressure Q () β = ((Real.log 2 + β * Real.log (2 / 5) : ℝ) : EReal) := by
  have hQ : ∀ R p, 0 < Q R p := by
    rintro ⟨⟩ (p : Bool)
    cases p
    · rw [hf]; norm_num
    · rw [ht]; norm_num
  obtain ⟨y, hy⟩ := exists_tangentPoint_pressure_eq_log (G := treeSkeleton) hQ (R := ())
    (fun _ T hT => absurd (Subsingleton.elim T ()) hT) ⟨false, rfl⟩ ⟨true, le_rfl⟩
  obtain ⟨⟨-, huniq⟩, hp, -⟩ := hy β
  have hpoly : treeSkeleton.selfReferencePolynomial Q β () =
      C ((1 / 5 : ℝ) ^ β) * X ^ 2 + C ((4 / 5 : ℝ) ^ β) := by
    rw [selfReferencePolynomial]
    change ∑ p : Bool, _ = _
    rw [Fintype.sum_bool, ht, hf]
    simp
  have h2 : (0 : ℝ) < 2 ^ β := by positivity
  have e4 : (4 / 5 : ℝ) ^ β = (1 / 5) ^ β * (2 ^ β) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm β, Real.rpow_mul (by norm_num),
      ← Real.mul_rpow (by norm_num) (by positivity)]
    norm_num
  have e2 : (2 / 5 : ℝ) ^ β = (1 / 5) ^ β * 2 ^ β := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hd : ∀ z : ℝ, (derivative (treeSkeleton.selfReferencePolynomial Q β ())).eval z =
      2 * (1 / 5 : ℝ) ^ β * z := fun z => by
    rw [hpoly]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, eval_mul,
      eval_C, eval_pow, eval_X, zero_mul, zero_add, add_zero]
    norm_num
    ring
  have hroot := (huniq (2 ^ β) h2).1 (by
    rw [hd, hpoly]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [e4]; ring)
  rw [hp, ← hroot, hd, show 2 * (1 / 5 : ℝ) ^ β * 2 ^ β = 2 * (2 / 5) ^ β by rw [e2]; ring,
    Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by norm_num)]

/-- **The upper bound by the powered stay masses can fail where a production carries two
references.** On `A → ⟨A⟩⟨A⟩ | ε` at the output `(1/5, 4/5)` the one powered stay mass is `(1/5)^β`,
and at every order `β > −1` its logarithm is strictly less than the pressure. -/
theorem log_poweredStayMass_lt_pressure {Q : treeSkeleton.ProdFun} (ht : Q () true = 1 / 5)
    (hf : Q () false = 4 / 5) :
    (∀ β : ℝ, poweredStayMass Q β () = (1 / 5) ^ β) ∧
    ∀ β : ℝ, -1 < β →
      ((Real.log (poweredStayMass Q β ()) : ℝ) : EReal) < treeSkeleton.pressure Q () β := by
  have hmass : ∀ β : ℝ, poweredStayMass Q β () = (1 / 5) ^ β := by
    intro β
    have hface : Condensation.stayFace treeSkeleton () = {(true : Bool)} := by
      ext (p : Bool)
      refine (Condensation.mem_stayFace treeSkeleton () p).trans ?_
      constructor
      · rintro ⟨S, -, hS⟩
        cases p
        · exact absurd rfl hS
        · exact Finset.mem_singleton_self _
      · intro h
        obtain rfl := Finset.mem_singleton.1 h
        exact ⟨(), Condensation.mem_component_self _ _, two_ne_zero⟩
    rw [poweredStayMass, hface]
    exact (Finset.sum_singleton _ _).trans (by rw [ht])
  refine ⟨hmass, fun β hβ => ?_⟩
  rw [hmass, pressure_eq ht hf, EReal.coe_lt_coe_iff, Real.log_rpow (by norm_num)]
  have h1 : Real.log (2 / 5) = Real.log 2 + Real.log (1 / 5) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [h1]
  nlinarith

/-- **The pressure is not a function of the solved charges and the rows.** There are pricings `P` of
`A → ⟨A⟩⟨A⟩ | ε` at the charges `1` and `5/4` and `P'` of `A → ⟨A⟩ | ε` at the charges `3` and
`5/4`, both at equal shares, with the same solved charge `2`, the same solved charges `5` and `5/4`
through the productions and the same output `(1/5, 4/5)`. At every real `β` the pressure of the
first is `log 2 + β log(2/5)` and that of the second is `β log(1/5)`. -/
theorem exists_pricedGrammar_pressure_ne :
    ∃ (P : treeSkeleton.PricedGrammar) (P' : skeleton.PricedGrammar),
      (P.charge () true = 1 ∧ P.charge () false = 5 / 4) ∧
      (P'.charge () true = 3 ∧ P'.charge () false = 5 / 4) ∧
      P.shares = treeSkeleton.equalShares ∧ P'.shares = skeleton.equalShares ∧
      (P.solvedCharge () = 2 ∧ P'.solvedCharge () = 2) ∧
      (P.prodSolvedCharge () true = 5 ∧ P'.prodSolvedCharge () true = 5) ∧
      (P.prodSolvedCharge () false = 5 / 4 ∧ P'.prodSolvedCharge () false = 5 / 4) ∧
      (P.output () true = 1 / 5 ∧ P'.output () true = 1 / 5) ∧
      (P.output () false = 4 / 5 ∧ P'.output () false = 4 / 5) ∧
      ∀ β : ℝ, P.pressure () β = ((Real.log 2 + β * Real.log (2 / 5) : ℝ) : EReal) ∧
        P'.pressure () β = ((β * Real.log (1 / 5) : ℝ) : EReal) := by
  let γ : treeSkeleton.ProdFun := fun _ (p : Bool) => if p then 1 else 5 / 4
  let γ' : skeleton.ProdFun := fun _ p => if p then 3 else 5 / 4
  have hγ : treeSkeleton.IsPositiveCharge γ := fun _ (p : Bool) => by
    cases p <;> norm_num [γ]
  have hγ' : skeleton.IsPositiveCharge γ' := fun _ p => by
    cases p <;> norm_num [γ']
  have hn : (treeSkeleton.n () : ℝ) = 2 := by
    change ((Fintype.card Bool : ℕ) : ℝ) = 2; norm_num
  have hn' : (skeleton.n () : ℝ) = 2 := by
    change ((Fintype.card Bool : ℕ) : ℝ) = 2; norm_num
  have ct : treeSkeleton.prodCharge γ (fun _ => 2) (R := ()) true = 5 := by
    norm_num [prodCharge, γ]
  have cf : treeSkeleton.prodCharge γ (fun _ => 2) (R := ()) false = 5 / 4 := by
    norm_num [prodCharge, γ]
  have ct' : skeleton.prodCharge γ' (fun _ => 2) (R := ()) true = 5 := by
    norm_num [prodCharge, γ']
  have cf' : skeleton.prodCharge γ' (fun _ => 2) (R := ()) false = 5 / 4 := by
    norm_num [prodCharge, γ']
  let P : treeSkeleton.PricedGrammar :=
    { charge := γ, shares := treeSkeleton.equalShares, solvedCharge := fun _ => 2
      charge_pos := hγ, isShareVector := isShareVector_equalShares
      isFixedPoint := ⟨fun _ => by norm_num, fun _ => by
        simp only [chargedPhiAtShares]
        change (treeSkeleton.n () : ℝ) / ∑ p : Bool, _ = _
        rw [Fintype.sum_bool, hn]
        change 2 / (1 * (treeSkeleton.prodCharge γ (fun _ => 2) (R := ()) true)⁻¹ +
          1 * (treeSkeleton.prodCharge γ (fun _ => 2) (R := ()) false)⁻¹) = _
        rw [ct, cf]; norm_num⟩ }
  let P' : skeleton.PricedGrammar :=
    { charge := γ', shares := skeleton.equalShares, solvedCharge := fun _ => 2
      charge_pos := hγ', isShareVector := isShareVector_equalShares
      isFixedPoint := ⟨fun _ => by norm_num, fun _ => by
        simp only [chargedPhiAtShares]
        change (skeleton.n () : ℝ) / ∑ p : Bool, _ = _
        rw [Fintype.sum_bool, hn']
        change 2 / (1 * (skeleton.prodCharge γ' (fun _ => 2) (R := ()) true)⁻¹ +
          1 * (skeleton.prodCharge γ' (fun _ => 2) (R := ()) false)⁻¹) = _
        rw [ct', cf']; norm_num⟩ }
  have ot : P.output () true = 1 / 5 := by
    change 1 * 2 / ((treeSkeleton.n () : ℝ) *
      treeSkeleton.prodCharge γ (fun _ => 2) (R := ()) true) = _
    rw [hn, ct]; norm_num
  have of : P.output () false = 4 / 5 := by
    change 1 * 2 / ((treeSkeleton.n () : ℝ) *
      treeSkeleton.prodCharge γ (fun _ => 2) (R := ()) false) = _
    rw [hn, cf]; norm_num
  have ot' : P'.output () true = 1 / 5 := by
    change 1 * 2 / ((skeleton.n () : ℝ) *
      skeleton.prodCharge γ' (fun _ => 2) (R := ()) true) = _
    rw [hn', ct']; norm_num
  have of' : P'.output () false = 4 / 5 := by
    change 1 * 2 / ((skeleton.n () : ℝ) *
      skeleton.prodCharge γ' (fun _ => 2) (R := ()) false) = _
    rw [hn', cf']; norm_num
  refine ⟨P, P', ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl⟩, ⟨ct, ct'⟩, ⟨cf, cf'⟩, ⟨ot, ot'⟩,
    ⟨of, of'⟩, fun β => ⟨?_, ?_⟩⟩
  · rw [P.pressure_eq]; exact pressure_eq ot of β
  · rw [RigidSelfLoopWitness.pressure_eq P' β, ot']

end PressureRowDataWitness

end PricedGrammars
