/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ConductanceSeriesThroughReference
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Witness.CountableConductanceSeriesWitness

/-!
# Witness: the conductance series must follow the most conductive reference

At a positive charge and unnormalised shares where the least fixed point is a solved charge, if the
conductance series diverges at a rule, every solved charge takes the same value there
(`PricedGrammars.CountableSkeleton.IsSolvedCharge.eq_of_conductanceSeries_eq_top`). The series reads
a production through its most conductive reference. One grammar shows that this cannot be relaxed to
a reference chosen in advance: read through another reference, the series diverges at a rule where
two solved charges differ.

**The loop above the pass/stop chain.** Rules `R_n` (`n ∈ ℕ`) and one rule `F`:
`R_n → a ∣ ⟨R_{n+1}⟩` and `F → a ∣ ⟨F⟩⟨R_0⟩`, at shares `1/2, 1/2` everywhere; the terminal
productions and the second production of `F` are charged `1`, the pass production of `R_n` is
charged `4^{-n}`. The chain is the pass/stop chain of
`PricedGrammars.CountableSkeleton.SolvedChargeContinuumWitness`, whose least and greatest fixed
points differ at `R_0`.

* Read through `F` itself at `F` (and through `R_{n+1}` at `R_n`), the terms at `F` halve at every
  step, `c^σ_k(F) = 2^{-k}`, and the series diverges at `F`.
* Read through the most conductive reference, the terms at `F` follow `R_0`, where they grow like
  `2^k`: the conductance series CONVERGES at `F`, as the uniqueness theorem requires.
* The value at `F` of a solved charge determines its value at `R_0`; so the least and the greatest
  fixed points, which differ at `R_0`, differ at `F`.

## Main results

* `ConductanceSeriesReferenceWitness.witness_conductanceSeriesThrough_eq_top_chargedLfp_ne_gfp` — on
  the loop above the pass/stop chain: positive charge, a share profile, productive, the positive
  rule floor (RF), the least fixed point a solved charge, the chosen references referred to by their
  productions; the series read through the chosen references diverges at `F`; the conductance series
  converges at `F`; the least and the greatest fixed points are solved charges that differ at `F`.
* `ConductanceSeriesReferenceWitness.chargedPhiAtShares_some` — on the chain's rules the charged
  operator is the pass/stop chain's.
* `ConductanceSeriesReferenceWitness.apply_some_zero_eq_of_apply_none_eq` — two solved charges
  equal at `F` are equal at `R_0`.

## Modeling decisions

* The skeleton lives on `Option ℕ`: `some n` is `R_n`, `none` is `F`; every rule has the
  productions `Bool` (`false` the terminal `a`, `true` the production with references).
* The charge on the chain is `CountableSkeleton.SolvedChargeContinuumWitness.passCharge 4`.
* The chosen references are `F` at both productions of `F` and `R_{n+1}` at both productions of
  `R_n`; the terminal productions refer to no rule and contribute `0` to the terms read through
  them.

## Scope

* This is a witness only: it shows that the divergence of the series read through a reference chosen
  in advance does not give a unique solved charge
  (`ConductanceSeriesReferenceWitness.conductanceSeriesThrough_none_eq_top`,
  `ConductanceSeriesReferenceWitness.chargedLfp_none_ne_gfp_none`).
  No criterion in both directions is claimed.
* The series at `F` are decided; on the chain, the series of inverse conductance terms is shown to
  converge at `R_0` only
  (`ConductanceSeriesReferenceWitness.tsum_inv_conductanceTerm_some_zero_ne_top`).

## Tags

conductance series, witness, reference, uniqueness of the solved charge, pass/stop chain
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ConductanceSeriesReferenceWitness

open SolvedChargeContinuumWitness

/-- **The loop above the pass/stop chain**: `R_n → a ∣ ⟨R_{n+1}⟩` with `R_n` the rule `some n`, and
`F → a ∣ ⟨F⟩⟨R_0⟩` with `F` the rule `none`; production `false` is the terminal `a`. -/
abbrev loopedPassStop : CountableSkeleton (Option ℕ) where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult
    | none, b => if b then Finsupp.single none 1 + Finsupp.single (some 0) 1 else 0
    | some n, b => if b then Finsupp.single (some (n + 1)) 1 else 0

/-- **The charge**: `1` at both productions of `F`; on the chain, `1` at the terminal and `4^{-n}`
at the pass production of `R_n`. -/
def loopCharge : ∀ R, loopedPassStop.Production R → ℝ≥0
  | none, _ => 1
  | some n, b => passCharge 4 n b

/-- **The shares**: `1/2` at every production. -/
def loopShares : ∀ R, loopedPassStop.Production R → ℝ≥0∞ := fun _ _ => 2⁻¹

/-- **The chosen references**: `F` at the productions of `F`, `R_{n+1}` at those of `R_n`. -/
def loopChoice : ∀ R, loopedPassStop.Production R → Option ℕ
  | none, _ => none
  | some n, _ => some (n + 1)

/-- The charge of the loop above the pass/stop chain is positive on every production. -/
theorem isPositiveCharge_loopCharge : loopedPassStop.IsPositiveCharge loopCharge := by
  rintro (_ | n) p
  · simp [loopCharge]
  · exact passCharge_pos (by norm_num) n p

/-- The shares of the loop above the pass/stop chain are a share profile. -/
theorem isShareProfile_loopShares : loopedPassStop.IsShareProfile loopShares := by
  refine ⟨fun R p => by simp [loopShares], fun R => ?_⟩
  change ∑' _ : Bool, (2⁻¹ : ℝ≥0∞) = 1
  rw [tsum_bool]
  exact ENNReal.inv_two_add_inv_two

/-- Every rule of the loop above the pass/stop chain is productive: `a` is terminal. -/
theorem productive_loopedPassStop : loopedPassStop.Productive := by
  intro R
  exact IsProductive.step (G := loopedPassStop) (R := R) (show Bool from false) fun S h => by
    cases R <;> simp at h

/-- The positive rule floor (RF) holds on the loop above the pass/stop chain: two productions at
every rule, the charge positive. Here the charge is `loopCharge` and the shares are `loopShares`. -/
theorem hasPositiveRuleFloor_loopCharge :
    loopedPassStop.HasPositiveRuleFloor loopCharge loopShares :=
  hasPositiveRuleFloor_of_hasFiniteProductions (fun _ => (inferInstance : Finite Bool))
    isPositiveCharge_loopCharge fun R p => (isShareProfile_loopShares.1 R p).2

/-- The least fixed point is a solved charge on the loop above the pass/stop chain. Here the charge
is `loopCharge` and the shares are `loopShares`. -/
theorem isSolvedCharge_chargedLfp_loopCharge :
    loopedPassStop.IsSolvedCharge loopCharge loopShares
      (loopedPassStop.chargedLfp loopCharge loopShares) :=
  isSolvedCharge_chargedLfp productive_loopedPassStop isShareProfile_loopShares.1
    hasPositiveRuleFloor_loopCharge

/-- The greatest fixed point is a solved charge on the loop above the pass/stop chain. Here the
charge is `loopCharge` and the shares are `loopShares`. -/
theorem isSolvedCharge_gfp_loopCharge :
    loopedPassStop.IsSolvedCharge loopCharge loopShares
      (loopedPassStop.chargedPhiAtShares loopCharge loopShares).gfp :=
  isSolvedCharge_gfp productive_loopedPassStop isShareProfile_loopShares.1
    hasPositiveRuleFloor_loopCharge

/-- Each production with a reference refers to its chosen rule. Here, on the loop above the
pass/stop chain, the chosen references are `loopChoice`. -/
theorem mult_loopChoice_ne_zero (R : Option ℕ) (p : loopedPassStop.Production R)
    (hp : loopedPassStop.mult R p ≠ 0) : loopedPassStop.mult R p (loopChoice R p) ≠ 0 := by
  cases R <;> cases p <;> simp_all [loopChoice]

/-! ### The charged operator -/

/-- **On the chain's rules the charged operator is the pass/stop chain's**, at the vector restricted
to the chain. Here, on the loop above the pass/stop chain, the charge is `loopCharge` and the shares
are `loopShares`; the pass/stop chain has the charge `passCharge 4` and the equal shares
`halfShares`. -/
theorem chargedPhiAtShares_some (x : Option ℕ → ℝ≥0∞) (n : ℕ) :
    loopedPassStop.chargedPhiAtShares loopCharge loopShares x (some n) =
      (passChain 1).chargedPhiAtShares (passCharge 4) halfShares (fun k => x (some k)) n := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  refine congrArg _ (tsum_congr fun b => ?_)
  rw [chain_prodCharge, prodCharge_eq_tsum]
  cases b
  · simp [loopShares, halfShares, loopCharge]
  · rw [tsum_eq_single (some (n + 1)) fun S hS => by simp [Ne.symm hS]]
    simp [loopShares, halfShares, loopCharge]

/-- **At `F` the charged operator** is `(1/2 + (1/2)/(1 + x(F) + x(R_0)))⁻¹`. Here, on the loop
above the pass/stop chain, the charge is `loopCharge` and the shares are `loopShares`. -/
theorem chargedPhiAtShares_none (x : Option ℕ → ℝ≥0∞) :
    loopedPassStop.chargedPhiAtShares loopCharge loopShares x none =
      (2⁻¹ + 2⁻¹ / (1 + (x none + x (some 0))))⁻¹ := by
  rw [chargedPhiAtShares_apply]
  change (∑' b : Bool, loopShares none b / loopedPassStop.prodCharge loopCharge x
    (R := none) b)⁻¹ = _
  rw [tsum_bool, prodCharge_eq_tsum, prodCharge_eq_tsum]
  have h : ∑' S, ((loopedPassStop.mult none true S : ℕ) : ℝ≥0∞) * x S = x none + x (some 0) := by
    rw [tsum_eq_sum (s := {none, some 0}) fun S hS => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      simp [Ne.symm hS.1, Ne.symm hS.2]]
    simp [Finsupp.single_apply]
  rw [h]
  simp [loopShares, loopCharge]

/-- At `F` the charged operator is at most `2` at every vector: the terminal production alone gives
it. Here, on the loop above the pass/stop chain, the charge is `loopCharge` and the shares are
`loopShares`. -/
theorem chargedPhiAtShares_none_le_two (x : Option ℕ → ℝ≥0∞) :
    loopedPassStop.chargedPhiAtShares loopCharge loopShares x none ≤ 2 := by
  rw [chargedPhiAtShares_none]
  calc _ ≤ (2⁻¹ : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr le_self_add
    _ = 2 := inv_inv _

/-- At `F` the charged operator is at least `1` at every vector: the second production is charged at
least `1`. Here, on the loop above the pass/stop chain, the charge is `loopCharge` and the shares
are `loopShares`. -/
theorem one_le_chargedPhiAtShares_none (x : Option ℕ → ℝ≥0∞) :
    1 ≤ loopedPassStop.chargedPhiAtShares loopCharge loopShares x none := by
  rw [chargedPhiAtShares_none, ENNReal.one_le_inv]
  calc (2⁻¹ : ℝ≥0∞) + 2⁻¹ / (1 + (x none + x (some 0))) ≤ 2⁻¹ + 2⁻¹ := by
        gcongr
        refine ENNReal.div_le_of_le_mul ?_
        calc (2⁻¹ : ℝ≥0∞) = 2⁻¹ * 1 := (mul_one _).symm
          _ ≤ _ := by gcongr; exact le_self_add
    _ = 1 := ENNReal.inv_two_add_inv_two

/-! ### The least and the greatest fixed points differ at `F` -/

/-- **Two solved charges equal at `F` are equal at `R_0`**: the value at `F` determines the value at
`R_0` through the equation at `F`. Here, on the loop above the pass/stop chain, the charge is
`loopCharge` and the shares are `loopShares`. -/
theorem apply_some_zero_eq_of_apply_none_eq {x y : Option ℕ → ℝ≥0∞}
    (hx : loopedPassStop.IsSolvedCharge loopCharge loopShares x)
    (hy : loopedPassStop.IsSolvedCharge loopCharge loopShares y) (h : x none = y none) :
    x (some 0) = y (some 0) := by
  have hxF := congrFun hx.fixed none
  have hyF := congrFun hy.fixed none
  rw [chargedPhiAtShares_none] at hxF hyF
  rw [h] at hxF
  have he := hxF.trans hyF.symm
  rw [inv_inj] at he
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by simp
  have he' := (ENNReal.add_right_inj h2).mp he
  simp only [div_eq_mul_inv] at he'
  have hA : (1 : ℝ≥0∞) + (y none + x (some 0)) = 1 + (y none + y (some 0)) :=
    inv_inj.mp ((ENNReal.mul_right_inj (by simp) h2).mp he')
  rw [← add_assoc, ← add_assoc] at hA
  exact (ENNReal.add_right_inj (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hy.ne_top none⟩)).mp
    hA

/-- On the chain's rules the least fixed point is at most the pass/stop chain's. Here, on the loop
above the pass/stop chain, the charge is `loopCharge` and the shares are `loopShares`; the pass/stop
chain has the charge `passCharge 4` and the equal shares `halfShares`. -/
theorem chargedLfp_some_le (n : ℕ) :
    loopedPassStop.chargedLfp loopCharge loopShares (some n) ≤
      (passChain 1).chargedLfp (passCharge 4) halfShares n := by
  refine OrderHom.lfp_le (a := (fun R : Option ℕ => R.elim 2
    fun k => (passChain 1).chargedLfp (passCharge 4) halfShares k : Option ℕ → ℝ≥0∞)) _
    (fun R => ?_) (some n)
  cases R with
  | none => exact chargedPhiAtShares_none_le_two _
  | some k =>
    rw [chargedPhiAtShares_some]
    exact (congrFun ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).map_lfp k).le

/-- On the chain's rules the greatest fixed point is at least the pass/stop chain's. Here, on the
loop above the pass/stop chain, the charge is `loopCharge` and the shares are `loopShares`; the
pass/stop chain has the charge `passCharge 4` and the equal shares `halfShares`. -/
theorem gfp_le_gfp_some (n : ℕ) :
    ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp n ≤
      (loopedPassStop.chargedPhiAtShares loopCharge loopShares).gfp (some n) := by
  refine OrderHom.le_gfp (a := (fun R : Option ℕ => R.elim 1
    fun k => ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp k :
      Option ℕ → ℝ≥0∞)) _ (fun R => ?_) (some n)
  cases R with
  | none => exact one_le_chargedPhiAtShares_none _
  | some k =>
    rw [chargedPhiAtShares_some]
    exact (congrFun ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).map_gfp k).ge

/-- **The least and the greatest fixed points differ at `F`.** Here, on the loop above the pass/stop
chain, the charge is `loopCharge` and the shares are `loopShares`. -/
theorem chargedLfp_none_ne_gfp_none :
    loopedPassStop.chargedLfp loopCharge loopShares none ≠
      (loopedPassStop.chargedPhiAtShares loopCharge loopShares).gfp none := by
  intro h
  have h0 := apply_some_zero_eq_of_apply_none_eq isSolvedCharge_chargedLfp_loopCharge
    isSolvedCharge_gfp_loopCharge h
  have hlt := chargedLfp_zero_lt_gfp_zero (bs := 1) (c := 4) (by norm_num) one_ne_zero
  have := (gfp_le_gfp_some 0).trans (h0 ▸ chargedLfp_some_le 0)
  exact absurd hlt (not_lt.mpr this)

/-! ### The two series at `F` -/

/-- **Read through the chosen references, the terms at `F` halve**: `c^σ_k(F) = 2^{-k}`. Here, on
the loop above the pass/stop chain, the charge is `loopCharge`, the shares are `loopShares` and the
chosen references are `loopChoice`. -/
theorem conductanceTermThrough_none (k : ℕ) :
    loopedPassStop.conductanceTermThrough loopCharge loopShares loopChoice k none = 2⁻¹ ^ k := by
  induction k with
  | zero =>
    rw [conductanceTermThrough_zero]
    change ∑' b : Bool, loopShares none b / (loopCharge none b : ℝ≥0∞) = _
    rw [tsum_bool]
    simpa [loopShares, loopCharge] using ENNReal.inv_two_add_inv_two
  | succ k ih =>
    rw [conductanceTermThrough_succ]
    change ∑' b : Bool, loopShares none b * (if loopedPassStop.mult none b (loopChoice none b) = 0
      then 0 else _) = _
    rw [tsum_bool]
    simp [loopShares, loopChoice, ih, pow_succ, mul_comm]

/-- **Read through the chosen references, the series diverges at `F`.** Here, on the loop above the
pass/stop chain, the charge is `loopCharge`, the shares are `loopShares` and the chosen references
are `loopChoice`. -/
theorem conductanceSeriesThrough_none_eq_top :
    loopedPassStop.conductanceSeriesThrough loopCharge loopShares loopChoice none = ⊤ := by
  rw [conductanceSeriesThrough]
  refine top_le_iff.mp (le_trans (le_of_eq (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm)
    (ENNReal.tsum_le_tsum fun k => ?_))
  rw [conductanceTermThrough_none, ENNReal.inv_pow, inv_inv]
  exact one_le_pow₀ one_le_two

/-- The first conductance term at `R_n` is at least `4^n/2`: the pass production alone gives it.
Here, on the loop above the pass/stop chain, the charge is `loopCharge` and the shares are
`loopShares`. -/
theorem le_conductanceTerm_zero_some (n : ℕ) :
    2⁻¹ * 4 ^ n ≤ loopedPassStop.conductanceTerm loopCharge loopShares 0 (some n) := by
  rw [conductanceTerm_zero]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (true : loopedPassStop.Production (some n)))
  simp [loopShares, loopCharge, passCharge, div_eq_mul_inv,
    ENNReal.coe_inv (pow_ne_zero n four_ne_zero)]

/-- A conductance term at a rule is at least its share times the term one step shallower at a rule
the production refers to once. Here, on the loop above the pass/stop chain, the charge is
`loopCharge` and the shares are `loopShares`. -/
theorem le_conductanceTerm_succ_of_mult_eq_one {R S : Option ℕ}
    (p : loopedPassStop.Production R) (hm : loopedPassStop.mult R p S = 1) (k : ℕ) :
    2⁻¹ * loopedPassStop.conductanceTerm loopCharge loopShares k S ≤
      loopedPassStop.conductanceTerm loopCharge loopShares (k + 1) R := by
  rw [conductanceTerm_succ]
  refine le_trans ?_ (ENNReal.le_tsum p)
  refine mul_le_mul' le_rfl ?_
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun S' (_ : loopedPassStop.mult R p S' ≠ 0) =>
    loopedPassStop.conductanceTerm loopCharge loopShares k S' /
      (loopedPassStop.mult R p S' : ℝ≥0∞)) S (by rw [hm]; exact one_ne_zero))
  rw [hm, Nat.cast_one, div_one]

/-- On the loop above the pass/stop chain, the pass production of `R_n` refers to `R_{n+1}` once. -/
theorem mult_some_true (n : ℕ) :
    loopedPassStop.mult (some n) (true : loopedPassStop.Production (some n)) (some (n + 1)) = 1 :=
  by simp

/-- On the loop above the pass/stop chain, the second production of `F` refers to `R_0` once. -/
theorem mult_none_true :
    loopedPassStop.mult none (true : loopedPassStop.Production none) (some 0) = 1 := by
  simp

/-- The series of inverse conductance terms at `R_0` converges: the terms grow like `2^k`. Here, on
the loop above the pass/stop chain, the charge is `loopCharge` and the shares are `loopShares`. -/
theorem tsum_inv_conductanceTerm_some_zero_ne_top :
    ∑' k, (loopedPassStop.conductanceTerm loopCharge loopShares k (some 0))⁻¹ ≠ ⊤ :=
  ConductanceSeriesWitness.tsum_inv_ne_top_of_le
    (a := fun k n => loopedPassStop.conductanceTerm loopCharge loopShares k (some n))
    le_conductanceTerm_zero_some fun k n =>
      le_conductanceTerm_succ_of_mult_eq_one (R := some n) true (mult_some_true n) k

/-- The first conductance term at `F` is `1`. Here, on the loop above the pass/stop chain, the
charge is `loopCharge` and the shares are `loopShares`. -/
theorem conductanceTerm_zero_none :
    loopedPassStop.conductanceTerm loopCharge loopShares 0 none = 1 := by
  rw [conductanceTerm_zero]
  change ∑' b : Bool, loopShares none b / (loopCharge none b : ℝ≥0∞) = _
  rw [tsum_bool]
  simpa [loopShares, loopCharge] using ENNReal.inv_two_add_inv_two

/-- The inverse conductance terms at `F` are at most twice those at `R_0` one step shallower. Here,
on the loop above the pass/stop chain, the charge is `loopCharge` and the shares are `loopShares`.
-/
theorem inv_conductanceTerm_succ_none_le (k : ℕ) :
    (loopedPassStop.conductanceTerm loopCharge loopShares (k + 1) none)⁻¹ ≤
      2 * (loopedPassStop.conductanceTerm loopCharge loopShares k (some 0))⁻¹ := by
  calc _ ≤ (2⁻¹ * loopedPassStop.conductanceTerm loopCharge loopShares k (some 0))⁻¹ :=
        ENNReal.inv_le_inv.mpr (le_conductanceTerm_succ_of_mult_eq_one (R := none) true
          mult_none_true k)
    _ = _ := by rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), inv_inv]

/-- **The conductance series converges at `F`**: through `R_0` its terms grow like `2^k`. Here, on
the loop above the pass/stop chain, the charge is `loopCharge` and the shares are `loopShares`. -/
theorem conductanceSeries_none_ne_top :
    loopedPassStop.conductanceSeries loopCharge loopShares none ≠ ⊤ := by
  rw [conductanceSeries, tsum_eq_zero_add' ENNReal.summable]
  refine ENNReal.add_ne_top.mpr
    ⟨by rw [conductanceTerm_zero_none, inv_one]; exact ENNReal.one_ne_top, ?_⟩
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      tsum_inv_conductanceTerm_some_zero_ne_top) ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum inv_conductanceTerm_succ_none_le

/-- **Witness: the conductance series must follow the most conductive reference.** On the loop above
the pass/stop chain (`R_n → a ∣ ⟨R_{n+1}⟩`, `F → a ∣ ⟨F⟩⟨R_0⟩`, shares `1/2`, the pass production of
`R_n` charged `4^{-n}`, every other production `1`), with the references chosen at `F` and at
`R_{n+1}`: the charge is positive, the shares are a share profile, every rule is productive, the
positive rule floor (RF) holds, the least fixed point is a solved charge, and each production with a
reference refers to its chosen rule. Read through the chosen references the series DIVERGES at `F`;
the conductance series converges at `F`; and the least and the greatest fixed points are solved
charges that DIFFER at `F`. -/
theorem witness_conductanceSeriesThrough_eq_top_chargedLfp_ne_gfp :
    loopedPassStop.IsPositiveCharge loopCharge ∧ loopedPassStop.IsShareProfile loopShares ∧
      loopedPassStop.Productive ∧ loopedPassStop.HasPositiveRuleFloor loopCharge loopShares ∧
      loopedPassStop.IsSolvedCharge loopCharge loopShares
        (loopedPassStop.chargedLfp loopCharge loopShares) ∧
      (∀ R (p : loopedPassStop.Production R), loopedPassStop.mult R p ≠ 0 →
        loopedPassStop.mult R p (loopChoice R p) ≠ 0) ∧
      loopedPassStop.conductanceSeriesThrough loopCharge loopShares loopChoice none = ⊤ ∧
      loopedPassStop.conductanceSeries loopCharge loopShares none ≠ ⊤ ∧
      loopedPassStop.IsSolvedCharge loopCharge loopShares
        (loopedPassStop.chargedPhiAtShares loopCharge loopShares).gfp ∧
      loopedPassStop.chargedLfp loopCharge loopShares none ≠
        (loopedPassStop.chargedPhiAtShares loopCharge loopShares).gfp none :=
  ⟨isPositiveCharge_loopCharge, isShareProfile_loopShares, productive_loopedPassStop,
    hasPositiveRuleFloor_loopCharge, isSolvedCharge_chargedLfp_loopCharge, mult_loopChoice_ne_zero,
    conductanceSeriesThrough_none_eq_top, conductanceSeries_none_ne_top,
    isSolvedCharge_gfp_loopCharge, chargedLfp_none_ne_gfp_none⟩

end ConductanceSeriesReferenceWitness

end CountableSkeleton

end PricedGrammars
