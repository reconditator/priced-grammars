/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PassStopChain
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.GreatestFixedPointAgreement
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.ScalingSymmetry

/-!
# A continuum of solved charges: no floor, an unbounded share scale, a floor above share scale one

The pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{bs}` (`bs ≥ 1`) at the equal shares `sp ≡ 1/2`, with
`γ(a) = 1` and the passing production of `R_n` charged `c^{−n}`, `c > 1`: the charge has no floor.
Its least fixed point `Γ̄` and its greatest fixed point `x^⊤` are solved charges; when `c > 2bs`,
`Γ̄(R_n) ≤ ub·c^{−n}` with `ub = 2c/(c − 2bs)` while `x^⊤ ≥ (2bs − 1)/bs` at every rule, so they
differ, and every value between `Γ̄(R_0)` and `x^⊤(R_0)` is the value at `R_0` of a solved charge:
the solved charges fill an interval at `R_0`. With one reference in the pass production every solved
charge is exact, the laws priced at distinct solved charges are distinct, the law at `x^⊤` finishes
while the law at `Γ̄` does not (`c > 2`), and the law at `x^⊤` reads off to the equal shares, which
price the other law. The endpoints are bracketed at `c = 4` and `c = 5/2`.

The same equation appears twice more. At the unit charge, the chain `R_n → a | ⟨R_{n+1}⟩^{4^n}` at
shares `(1/2, 4^n/2)` (share scale `1/2 + 4^n/2`, unbounded over the rules) has the charged operator
of the case `c = 4`, `bs = 1`: the pass production is scaled by `4^n` in share, charge and number of
references. At `c > 2`, two rule rescalings of the case `bs = 1` carry its solved charges onto those
of chains with a charge floor and share scale above one: form (i), charges `(1, c)` and shares
`(c^{−n}/2, c/2)`, by `x_n ↦ c^n·x_n`; form (ii), charges `(1, c^{−n}κ_{n+1})` and shares
`(1/(2κ_n), κ_{n+1}/(2κ_n))` with `κ_n = (c^n(c − 2) + 1)/(c − 1)`, by `x_n ↦ κ_n·x_n`, at share
scale exactly `c/2` with bounded charges and a positive resistance floor. In both forms the values
at `R_0` are the same interval.

## Main definitions

* `passChain`, `passCharge`, `halfShares` — the pass/stop chain, the charge with no floor, the
  equal shares (in this module's witness namespace).
* `scaledChain`, `scaledShares` — the chain with `4^n` references at the unit charge.
* `rescaledCharge`, `rescaledShares` — form (i); `kappa`, `floorCharge`, `floorShares` — form (ii).
* `realStep`, `realBack` — the real pricing step and its `j`-fold backward composition, used for
  the brackets.

## Main results

* `chargedLfp_le`, `le_gfp`, `chargedLfp_ne_gfp`,
  `chargedLfp_zero_lt_gfp_zero` — at `c > 2bs`: `Γ̄(R_n) ≤ ub·c^{−n}`,
  `x^⊤ ≥ (2bs − 1)/bs`, two distinct solved charges, distinct at `R_0`.
* `setOf_apply_zero_eq_Icc` — at every `c > 0` and `bs ≥ 1`, the values at `R_0` of the solved
  charges are exactly `[Γ̄(R_0), x^⊤(R_0)]`.
* `endpoints_four`, `endpoints_five_halves` — `1.2419 < Γ̄(R_0) < 1.2420` and
  `1.3598 < x^⊤(R_0) < 1.3600` at `c = 4`; `1.343 < Γ̄(R_0) < 1.349` and
  `1.374 < x^⊤(R_0) < 1.375` at `c = 5/2` (one reference in the pass production).
* `toReal_gfp_mem` — at every `c > 0`, with one reference in the pass production, `x^⊤(R_n)`
  lies between `k` real pricing steps backward from `1` and from `2`, at every rule `R_n`.
* `isExactAt`, `expectedCharge_pricingOutput` — with one reference in the pass production every
  solved charge is exact.
* `pricingOutput_injective` — with one reference in the pass production the laws priced at distinct
  vectors are distinct.
* `isFinishing_pricingOutput_gfp`, `extinctionVector_pricingOutput_chargedLfp_lt_one` — with one
  reference in the pass production and `c ≠ 0` the law at `x^⊤` finishes; with one reference and
  `c > 2` the law at `Γ̄` does not.
* `extinctionVector_pricingOutput_pos` — the law at every solved charge finishes with positive
  probability from every rule.
* `extinctionVector_scaledChain_pos_lt_one` — the least pricing of the unit-charge chain finishes
  from `R_0` with a probability strictly between `0` and `1`.
* `lawFamily_pricedLaw_gfp` — with one reference in the pass production and `c > 2`: the law at
  `x^⊤` reads off exactly to the equal shares, which price the law at `Γ̄`, a different law.
* `isFinishing_rootChoiceLaw` — with one reference in the pass production the root-choice law of the
  equal shares finishes.
* `chargedPhiAtShares_scaledChain`, `pricingOutput_scaledChain`, `chargedLfp_scaledChain`,
  `setOf_apply_zero_scaledChain`, `shareScale_scaledShares` — the unit-charge chain has the charged
  operator, rows, least fixed point and interval at `R_0` of the pass/stop chain at `c = 4` with one
  reference in the pass production, at a share scale unbounded over the rules.
* `setOf_apply_zero_rescaled_eq_Icc`, `hasChargeFloor_rescaledCharge`, `shareScale_rescaledShares` —
  form (i), `c > 2`: a charge floor, share scale `c^{−n}/2 + c/2`, the same interval at `R_0`.
* `setOf_apply_zero_floor_eq_Icc`, `hasChargeFloor_floorCharge`, `isBoundedCharge_floorCharge`,
  `shareScale_floorShares`, `le_floorCharge_div_floorShares` — form (ii), `c > 2`: a charge floor,
  bounded charges, share scale exactly `c/2`, resistance floor `min(2, 2(c − 2)/(c − 1))`, the same
  interval at `R_0`.
* `iSup_iterate_zero_lt_iInf_iterate_top_and_structuralBound_floor` — form (ii), `c > 2`: at
  `R_0` the iterates from zero rise to a limit strictly below the infimum of the iterates from `∞`,
  and the least fixed point lies strictly below the infimum of the iterates from the structural
  bound: under a charge floor, share scale at most one cannot be dropped from the agreement of the
  two limits or from the brackets.

## Modeling decisions

* **The chain builders.** The skeletons are `CountableSkeleton.chain` with `Bool` productions;
  the solved charges are read through `PricedGrammars/Countable/PassStopChain.lean`, which turns the
  pricing step into a real Möbius map and proves the interval and the rescalings in general.
* **Brackets, not decimals.** The endpoints have no closed form: they are bracketed by `j`
  backward steps from the bounds `0 ≤ Γ̄(R_j) ≤ ub·c^{−j}` and `1 ≤ x^⊤(R_j) ≤ 2`, evaluated in
  rationals.
* **The unit-charge chain** is linked by the per-production scaling symmetry
  (`CountableSkeleton.chargedPhiAtShares_scale`), forms (i) and (ii) by the rule rescaling
  `CountableSkeleton.setOf_apply_zero_passStop_rescale`.

## Scope

This module is a witness: hand-built chain grammars with infinitely many rules; nothing here is a
result about every admissible grammar. Not proved here: the finishing probabilities of the laws at
intermediate solved charges and their values, the survival probability of the law at `Γ̄` as a
number and that of the unit-charge chain's least pricing (only `0 < q(R_0) < 1` is proved), the
exactness, distinct-law and finishing facts with more than one reference in the pass production, and
the uniqueness of the solved charge at `1 < c ≤ 2bs`, which is proved in another module
(`CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_eq_gfp_iff`).

## Tags

witness, countable skeleton, chain grammar, solved charge, continuum of fixed points, charge floor,
share scale, scaling symmetry
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

/-! ### The skeleton, the charge and the profile -/

/-- **The pass/stop chain with `bs` references in the pass production**: `R_n → a | ⟨R_{n+1}⟩^{bs}`,
production `false` the terminal `a`, production `true` the `bs` references to `R_{n+1}`. -/
abbrev passChain (bs : ℕ) : CountableSkeleton ℕ := chain (fun _ => Bool) fun _ b => bs * b.toNat

/-- With one reference in the pass production the pass/stop chain is the chain with `b.toNat`
references (equal, not definitionally: `1 * b.toNat` and `b.toNat` differ as terms); that chain is
the inexact chain's skeleton `CountableSkeleton.passStop`. -/
theorem passChain_one : passChain 1 = passStop := by
  simp [passChain]

/-- **The charge with no floor**: `γ(a) = 1`, the passing production of `R_n` charged `c^{−n}`; the
floor is missing when `c > 1`, and at `c = 0` the passing charge is `1` at `R_0` and `0` further on.
-/
def passCharge (c : ℝ≥0) : ℕ → Bool → ℝ≥0 := fun n b => if b then c⁻¹ ^ n else 1

/-- **Equal shares** `sp ≡ 1/2`. -/
def halfShares : ℕ → Bool → ℝ≥0∞ := fun _ _ => 2⁻¹

variable {c : ℝ≥0} {bs : ℕ}

theorem passCharge_pos (hc : c ≠ 0) (n : ℕ) (b : Bool) : 0 < passCharge c n b := by
  cases b
  · simp [passCharge]
  · simpa [passCharge] using pow_pos (pos_iff_ne_zero.mpr hc) n

theorem halfShares_pos_ne_top (n : ℕ) (b : Bool) : 0 < halfShares n b ∧ halfShares n b ≠ ⊤ := by
  simp [halfShares]

/-- Equal shares are a share profile of the pass/stop chain with `bs` references in the pass
production. -/
theorem isShareProfile_halfShares : (passChain bs).IsShareProfile halfShares :=
  ⟨fun n b => halfShares_pos_ne_top n b, fun n => by
    change ∑' b : Bool, halfShares n b = 1
    rw [tsum_bool]
    exact ENNReal.inv_two_add_inv_two⟩

/-- Every rule of the pass/stop chain is productive: `a` is terminal. -/
theorem productive_passChain : (passChain bs).Productive := fun n =>
  (chain_isProductive_iff _).mpr ⟨n, le_rfl, false, by simp⟩

/-- The positive rule floor (RF) holds: every rule has finitely many productions and the charge is
positive. Here the grammar is the pass/stop chain with `bs` references in the pass production,
`c ≠ 0`, the charge is `passCharge c` and the shares are equal. -/
theorem hasPositiveRuleFloor (hc : c ≠ 0) :
    (passChain bs).HasPositiveRuleFloor (passCharge c) halfShares :=
  hasPositiveRuleFloor_of_hasFiniteProductions (G := passChain bs) (fun _ => (inferInstance : Finite
      Bool))
    (γ := passCharge c) (fun n b => passCharge_pos hc n b) (m := halfShares)
    fun n b => (halfShares_pos_ne_top n b).2

/-- The least fixed point is a solved charge. Here the grammar is the pass/stop chain with `bs`
references in the pass production, `c ≠ 0`, the charge is `passCharge c` and the shares are equal.
-/
theorem isSolvedCharge_least (hc : c ≠ 0) :
    (passChain bs).IsSolvedCharge (passCharge c) halfShares
      ((passChain bs).chargedLfp (passCharge c) halfShares) :=
  isSolvedCharge_chargedLfp productive_passChain isShareProfile_halfShares.1
    (hasPositiveRuleFloor hc)

/-- The greatest fixed point is a solved charge. Here the grammar is the pass/stop chain with `bs`
references in the pass production, `c ≠ 0`, the charge is `passCharge c` and the shares are equal.
-/
theorem isSolvedCharge_greatest (hc : c ≠ 0) :
    (passChain bs).IsSolvedCharge (passCharge c) halfShares
      ((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp :=
  isSolvedCharge_gfp productive_passChain isShareProfile_halfShares.1 (hasPositiveRuleFloor hc)

/-- **The pricing step in real numbers**: at `R_n`, the value priced at a vector whose value at
`R_{n+1}` is `ofReal t` (`t ≥ 0`) is `ofReal ((1/2 + (1/2)/(c^{−n} + bs·t))⁻¹)`. Here the grammar is
the pass/stop chain with `bs` references in the pass production, `c ≠ 0`, the charge is
`passCharge c` and the shares are equal. -/
theorem chargedPhiAtShares_ofReal (hc : c ≠ 0) (x : ℕ → ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (hx : x (n + 1) = ENNReal.ofReal t) :
    (passChain bs).chargedPhiAtShares (passCharge c) halfShares x n =
      ENNReal.ofReal ((1 / 2 + (1 / 2) / (((c : ℝ)⁻¹) ^ n + bs * t))⁻¹) := by
  rw [chain_chargedPhiAtShares_apply, hx, chainPricingStep_passStop_ofReal (by simp)
    (passCharge_pos hc) halfShares_pos_ne_top n ht]
  simp [passStopStep, passCharge, halfShares, ENNReal.toReal_inv]

/-- A solved charge `x` solves the real recurrence `x(n) = (1/2 + (1/2)/(c^{−n} + bs·x(n+1)))⁻¹`.
Here the grammar is the pass/stop chain with `bs` references in the pass production, `c ≠ 0`, the
charge is `passCharge c` and the shares are equal. -/
theorem toReal_eq (hc : c ≠ 0) {x : ℕ → ℝ≥0∞}
    (hx : (passChain bs).IsSolvedCharge (passCharge c) halfShares x) (n : ℕ) :
    (x n).toReal = (1 / 2 + (1 / 2) / (((c : ℝ)⁻¹) ^ n + bs * (x (n + 1)).toReal))⁻¹ := by
  rw [← congrFun hx.fixed n, chargedPhiAtShares_ofReal hc x ENNReal.toReal_nonneg n
    (ENNReal.ofReal_toReal (hx.ne_top (n + 1))).symm, ENNReal.toReal_ofReal]
  have : 0 ≤ (x (n + 1)).toReal := ENNReal.toReal_nonneg
  positivity

/-! ### Two solved charges -/

/-- **The least fixed point is at most a multiple of `c^{−n}`** when `c > 2bs`:
`Γ̄(R_n) ≤ ub·c^{−n}`, `ub = 2c/(c − 2bs) = 2/(1 − 2bs/c)`. Here the grammar is the pass/stop chain
with `bs` references in the pass production, the charge is `passCharge c` and the shares are equal.
-/
theorem chargedLfp_le (hc : 2 * bs < c) (n : ℕ) :
    (passChain bs).chargedLfp (passCharge c) halfShares n ≤
      ENNReal.ofReal (2 * c / (c - 2 * bs) * ((c : ℝ)⁻¹) ^ n) := by
  have hc0 : c ≠ 0 := by rintro rfl; exact absurd hc (by simp)
  have hcr : (2 * bs : ℝ) < c := by exact_mod_cast hc
  have hcpos : (0 : ℝ) < c := by positivity
  set ub : ℝ := 2 * c / (c - 2 * bs) with hub
  have hub0 : 0 < ub := div_pos (by positivity) (by linarith)
  refine OrderHom.lfp_le (a := fun k => ENNReal.ofReal (ub * ((c : ℝ)⁻¹) ^ k)) _
    (fun k => ?_) n
  rw [chargedPhiAtShares_ofReal hc0 _ (by positivity) k rfl]
  refine ENNReal.ofReal_le_ofReal ?_
  set ε : ℝ := ((c : ℝ)⁻¹) ^ k
  have hε : 0 < ε := by positivity
  have hD : 0 < ε + bs * (ub * (c : ℝ)⁻¹ ^ (k + 1)) := by positivity
  calc (1 / 2 + 1 / 2 / (ε + bs * (ub * (c : ℝ)⁻¹ ^ (k + 1))))⁻¹
      ≤ (1 / 2 / (ε + bs * (ub * (c : ℝ)⁻¹ ^ (k + 1))))⁻¹ :=
        inv_anti₀ (by positivity) (le_add_of_nonneg_left (by norm_num))
    _ = ub * ε := by
        rw [pow_succ, show ((c : ℝ)⁻¹) ^ k = ε from rfl, inv_div, hub]
        have : (c : ℝ) - 2 * bs ≠ 0 := by linarith
        field_simp
        have hne : (c : ℝ) - bs * 2 ≠ 0 := fun h => by linarith
        rw [eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]
        ring

/-- **A solved charge at least `(2bs − 1)/bs` at every rule**: the greatest fixed point, which is a
solved charge (`CountableSkeleton.SolvedChargeContinuumWitness.isSolvedCharge_greatest`). Here the
grammar is the pass/stop chain with `bs` references in the pass production, `c ≠ 0`, `bs ≠ 0`, the
charge is `passCharge c` and the shares are equal. -/
theorem le_gfp (hc : c ≠ 0) (hbs : bs ≠ 0) (n : ℕ) :
    ENNReal.ofReal ((2 * bs - 1) / bs) ≤
      ((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp n := by
  have hb : (1 : ℝ) ≤ bs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hbs
  refine OrderHom.le_gfp (a := fun _ => ENNReal.ofReal ((2 * bs - 1) / bs)) _
    (fun k => ?_) n
  rw [chargedPhiAtShares_ofReal hc _ (by
    have : (0 : ℝ) ≤ 2 * bs - 1 := by linarith
    positivity) k rfl]
  refine ENNReal.ofReal_le_ofReal ?_
  set ε : ℝ := ((c : ℝ)⁻¹) ^ k
  have hε : 0 ≤ ε := by positivity
  have hβ : (bs : ℝ) * ((2 * bs - 1) / bs) = 2 * bs - 1 := by field_simp
  rw [hβ]
  have hβ1 : (1 : ℝ) ≤ 2 * bs - 1 := by linarith
  rw [le_inv_comm₀ (by positivity) (by positivity), inv_div]
  calc 1 / 2 + 1 / 2 / (ε + (2 * bs - 1)) ≤ 1 / 2 + 1 / 2 / (2 * bs - 1) := by
        gcongr
        linarith
    _ = bs / (2 * bs - 1) := by field_simp; ring

/-- **Two distinct solved charges** when `c > 2bs`: the least and the greatest fixed points are
solved charges (`CountableSkeleton.SolvedChargeContinuumWitness.isSolvedCharge_least`,
`CountableSkeleton.SolvedChargeContinuumWitness.isSolvedCharge_greatest`), and they differ. Here the
grammar is the pass/stop chain with `bs` references in the pass production, `bs ≠ 0`, the charge is
`passCharge c` and the shares are equal. -/
theorem chargedLfp_ne_gfp (hc : 2 * bs < c) (hbs : bs ≠ 0) :
    (passChain bs).chargedLfp (passCharge c) halfShares ≠
      ((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp := by
  have hc0 : c ≠ 0 := by rintro rfl; exact absurd hc (by simp)
  have hcr : (2 * bs : ℝ) < c := by exact_mod_cast hc
  have hb : (1 : ℝ) ≤ bs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hbs
  have hc1 : (1 : ℝ) < c := by linarith
  set ub : ℝ := 2 * c / (c - 2 * bs)
  have hκ : (0 : ℝ) < (2 * bs - 1) / bs := by
    have : (0 : ℝ) < 2 * bs - 1 := by linarith
    positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hκ (by positivity : (0 : ℝ) < ub))
    (inv_lt_one_of_one_lt₀ hc1)
  intro h
  have h1 := chargedLfp_le hc n
  rw [h] at h1
  have h2 := (le_gfp hc0 hbs n).trans h1
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [lt_div_iff₀ (by positivity)] at hn
  linarith [mul_comm ub ((c : ℝ)⁻¹ ^ n)]

/-! ### The interval of solved charges at `R_0` -/

/-- **The solved charges fill an interval at `R_0`**: the values at `R_0` of the solved charges are
exactly the interval between the least and the greatest fixed point at `R_0`. Here the grammar is
the pass/stop chain with `bs` references in the pass production, `c ≠ 0`, `bs ≠ 0`, the charge is
`passCharge c` and the shares are equal. -/
theorem setOf_apply_zero_eq_Icc (hc : c ≠ 0) (hbs : bs ≠ 0) :
    {v | ∃ x, (passChain bs).IsSolvedCharge (passCharge c) halfShares x ∧ x 0 = v} =
      Set.Icc ((passChain bs).chargedLfp (passCharge c) halfShares 0)
        (((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp 0) := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(chargedLfp_le_and_le_gfp hx.fixed).1 0,
      (chargedLfp_le_and_le_gfp hx.fixed).2 0⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨z, hz, hz0, -⟩ := exists_isSolvedCharge_passStop (by simp) (by simp [hbs])
      (passCharge_pos hc) halfShares_pos_ne_top (isSolvedCharge_least hc)
      (isSolvedCharge_greatest hc) h1 h2
    exact ⟨z, hz, hz0⟩

/-- **The law priced at a solved charge `x` finishes with positive probability** from every rule: it
stops at once with probability `x(n)/2 > 0`. Here the grammar is the pass/stop chain with `bs`
references in the pass production, the charge is `passCharge c` and the shares are equal. -/
theorem extinctionVector_pricingOutput_pos {x : ℕ → ℝ≥0∞}
    (hx : (passChain bs).IsSolvedCharge (passCharge c) halfShares x) (n : ℕ) :
    0 < (passChain bs).extinctionVector
      ((passChain bs).pricingOutput (passCharge c) halfShares x) n := by
  have h0 : (0 : ℕ → ℝ≥0∞) ≤ (passChain bs).extinctionVector
      ((passChain bs).pricingOutput (passCharge c) halfShares x) := fun _ => zero_le
  refine lt_of_lt_of_le ?_ ((((passChain bs).generatingMap _).monotone h0 n).trans_eq
    (congrFun (generatingMap_extinctionVector _) n))
  rw [chain_generatingMap_apply, tsum_bool, chain_pricingOutput_apply]
  simp only [Bool.toNat_false, mul_zero, pow_zero, mul_one, Pi.zero_apply]
  refine lt_of_lt_of_le ?_ le_self_add
  simp only [halfShares, passCharge, Bool.false_eq_true, if_false, Nat.cast_zero, zero_mul,
    add_zero, ENNReal.coe_one, div_one]
  exact ENNReal.mul_pos (by simp) (hx.pos n).ne'

/-! ### One reference in the pass production: exactness, distinct laws, finishing -/

section Linear

/-- The chain mean of the pricing output at a vector `x` with one reference in the pass production
is the passing probability: `mn_n = P_x(⟨R_{n+1}⟩ | R_n) = (1/2)·x(n)/(c^{−n} + x(n+1))`. Here, on
the pass/stop chain, the charge is `passCharge c` and the shares are equal. -/
theorem chainMean_pricingOutput (x : ℕ → ℝ≥0∞) (n : ℕ) :
    chainMean (fun _ b => 1 * b.toNat) ((passChain 1).pricingOutput (passCharge c) halfShares x) n =
      2⁻¹ * x n / ((c⁻¹ ^ n : ℝ≥0) + x (n + 1)) := by
  rw [chainMean, tsum_bool, chain_pricingOutput_apply, chain_pricingOutput_apply]
  simp [passCharge, halfShares]

/-- The stopping probability at `R_n` of the law priced at a vector `x` is `x(n)/2`. Here, on the
pass/stop chain with one reference in the pass production, the charge is `passCharge c` and the
shares are equal. -/
theorem pricingOutput_false (x : ℕ → ℝ≥0∞) (n : ℕ) :
    (passChain 1).pricingOutput (passCharge c) halfShares x n false = 2⁻¹ * x n := by
  rw [chain_pricingOutput_apply]
  simp [passCharge, halfShares]

/-- **The laws priced at distinct vectors are distinct**: the pricing output at `x` stops at `R_n`
with probability `x(n)/2`, so it determines `x`. Here the grammar is the pass/stop chain with one
reference in the pass production, the charge is `passCharge c` and the shares are equal. -/
theorem pricingOutput_injective :
    Function.Injective ((passChain 1).pricingOutput (passCharge c) halfShares) := by
  intro x y h
  funext n
  have h1 := congrFun (congrFun h n) false
  rw [pricingOutput_false, pricingOutput_false] at h1
  have h2 := congrArg (fun t => 2 * t) h1
  simp only [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul] at h2
  exact h2

/-- At every vector, `mn_n·x(n+1) ≤ x(n)/2`. Here `mn_n` is the chain mean at `R_n` of the law
priced at `x` on the pass/stop chain with one reference in the pass production, at the charge
`passCharge c` and equal shares. -/
theorem chainMean_mul_le (x : ℕ → ℝ≥0∞) (n : ℕ) :
    chainMean (fun _ b => 1 * b.toNat) ((passChain 1).pricingOutput (passCharge c) halfShares x) n *
      x (n + 1) ≤ 2⁻¹ * x n := by
  rw [chainMean_pricingOutput, ENNReal.mul_comm_div]
  refine mul_le_of_le_one_right' (ENNReal.div_le_of_le_mul ?_)
  rw [one_mul]
  exact le_add_self

/-- **Telescoping**: `(Π_{i<j} mn_{n+i})·x(n+j) ≤ 2^{−j}·x(n)` at every vector. Here `mn_n` is the
chain mean at `R_n` of the law priced at `x` on the pass/stop chain with one reference in the pass
production, at the charge `passCharge c` and equal shares. -/
theorem prod_chainMean_mul_le (x : ℕ → ℝ≥0∞) (n j : ℕ) :
    (∏ i ∈ range j, chainMean (fun _ b => 1 * b.toNat)
      ((passChain 1).pricingOutput (passCharge c) halfShares x) (n + i)) * x (n + j) ≤
        2⁻¹ ^ j * x n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, mul_assoc, ← add_assoc]
    calc (∏ i ∈ range j, chainMean (fun _ b => 1 * b.toNat)
          ((passChain 1).pricingOutput (passCharge c) halfShares x) (n + i)) *
          (chainMean (fun _ b => 1 * b.toNat)
            ((passChain 1).pricingOutput (passCharge c) halfShares x) (n + j) * x (n + j + 1))
        ≤ (∏ i ∈ range j, chainMean (fun _ b => 1 * b.toNat)
          ((passChain 1).pricingOutput (passCharge c) halfShares x) (n + i)) *
            (2⁻¹ * x (n + j)) := mul_le_mul' le_rfl (chainMean_mul_le x (n + j))
      _ = 2⁻¹ * ((∏ i ∈ range j, chainMean (fun _ b => 1 * b.toNat)
          ((passChain 1).pricingOutput (passCharge c) halfShares x) (n + i)) * x (n + j)) := by
          ring
      _ ≤ 2⁻¹ * (2⁻¹ ^ j * x n) := by gcongr
      _ = 2⁻¹ ^ (j + 1) * x n := by ring

theorem tendsto_two_inv_pow_mul {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    Tendsto (fun j : ℕ => 2⁻¹ ^ j * a) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.mpr (by norm_num))) (Or.inr ha)

/-- **Every solved charge is exact** with one reference in the pass production: its harmonic part
vanishes. Here, on the pass/stop chain, the charge is `passCharge c` and the shares are equal. -/
theorem isExactAt {x : ℕ → ℝ≥0∞}
    (hx : (passChain 1).IsSolvedCharge (passCharge c) halfShares x) :
    (passChain 1).IsExactAt (passCharge c) halfShares x := by
  rw [isExactAt_iff]
  funext n
  rw [chain_harmonicPart_apply, Pi.zero_apply]
  refine le_antisymm (ge_of_tendsto (tendsto_two_inv_pow_mul (hx.ne_top n))
    (Eventually.of_forall fun j => (iInf_le _ j).trans (prod_chainMean_mul_le x n j))) bot_le

/-- **The law priced at the greatest fixed point finishes** with one reference in the pass
production. Here `c ≠ 0`, and on the pass/stop chain the charge is `passCharge c` and the shares are
equal. -/
theorem isFinishing_pricingOutput_gfp (hc : c ≠ 0) :
    (passChain 1).IsFinishing ((passChain 1).pricingOutput (passCharge c) halfShares
      ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp) := by
  have hg := isSolvedCharge_greatest (bs := 1) hc
  funext n
  have h := chain_extinctionVector_eq_of_linear hg.pricedLaw (by
    intro n p; cases p <;> simp) n
  rw [IsSolvedCharge.pricedLaw_rows] at h
  rw [h, Pi.one_apply]
  have hinf : ⨅ j, ∏ i ∈ range j, chainMean (fun _ b => 1 * b.toNat)
      ((passChain 1).pricingOutput (passCharge c) halfShares
        ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp) (n + i) = 0 := by
    refine le_antisymm (ge_of_tendsto (tendsto_two_inv_pow_mul (hg.ne_top n))
      (Eventually.of_forall fun j => (iInf_le _ j).trans ?_)) bot_le
    refine le_trans ?_ (prod_chainMean_mul_le (c := c) _ n j)
    refine le_mul_of_one_le_right' ?_
    have := le_gfp hc one_ne_zero (n + j)
    norm_num at this
    exact this
  rw [hinf, tsub_zero]

/-- **The law priced at the least fixed point does not finish** when `c > 2`: from `R_0` it survives
with positive probability. Here the grammar is the pass/stop chain with one reference in the pass
production, the charge is `passCharge c` and the shares are equal. -/
theorem extinctionVector_pricingOutput_chargedLfp_lt_one (hc : 2 < c) :
    (passChain 1).extinctionVector ((passChain 1).pricingOutput (passCharge c) halfShares
      ((passChain 1).chargedLfp (passCharge c) halfShares)) 0 < 1 := by
  have hc0 : c ≠ 0 := by rintro rfl; exact absurd hc (by simp)
  have hcr : (2 : ℝ) < c := by exact_mod_cast hc
  have hx := isSolvedCharge_least (bs := 1) hc0
  set x := (passChain 1).chargedLfp (passCharge c) halfShares with hxdef
  set mn : ℕ → ℝ≥0∞ := chainMean (fun _ b => 1 * b.toNat)
    ((passChain 1).pricingOutput (passCharge c) halfShares x) with hmn
  have hP := tsum_pricingOutput (G := passChain 1) (hx.pos 0) (hx.ne_top 0)
    (congrFun hx.fixed 0)
  -- `1 = x(i)/2 + mn_i`
  have hone : ∀ i, 2⁻¹ * x i + mn i = 1 := fun i => by
    have h := tsum_pricingOutput (G := passChain 1) (hx.pos i) (hx.ne_top i)
      (congrFun hx.fixed i)
    rw [tsum_bool, pricingOutput_false] at h
    rw [hmn, chainMean, tsum_bool]
    simpa using h
  have hmn1 : ∀ i, mn i ≤ 1 := fun i => (hone i) ▸ le_add_self
  have hmn0 : ∀ i, mn i ≠ 0 := fun i => by
    rw [hmn, chainMean, tsum_bool]
    simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, Nat.cast_zero,
      Nat.cast_one, zero_add]
    exact (pricingOutput_pos (halfShares_pos_ne_top i true).1 (hx.pos i) hx.ne_top).ne'
  -- the tail of the stopping probabilities
  set u : ℝ := 2 * c / (c - 2 * (1 : ℕ)) with hu
  have hu0 : 0 < u := div_pos (by positivity) (by push_cast; linarith)
  have hr0 : (0 : ℝ) ≤ (c : ℝ)⁻¹ := by positivity
  have hr1 : (c : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hr1) hu0) hr1
  have htail : ∀ j, ∑ i ∈ Ico N0 j, 2⁻¹ * x i ≤ 2⁻¹ := fun j => by
    calc ∑ i ∈ Ico N0 j, 2⁻¹ * x i
        ≤ ∑ i ∈ Ico N0 j, ENNReal.ofReal (u / 2 * ((c : ℝ)⁻¹) ^ i) := by
          refine sum_le_sum fun i _ => ?_
          have h := chargedLfp_le (bs := 1) (by exact_mod_cast hc) i
          rw [← hxdef] at h
          calc 2⁻¹ * x i ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (u * ((c : ℝ)⁻¹) ^ i) := by
                rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
                  one_div]
                gcongr
            _ = ENNReal.ofReal (u / 2 * ((c : ℝ)⁻¹) ^ i) := by
                rw [← ENNReal.ofReal_mul (by norm_num)]
                ring_nf
      _ = ENNReal.ofReal (∑ i ∈ Ico N0 j, u / 2 * ((c : ℝ)⁻¹) ^ i) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity).symm
      _ ≤ ENNReal.ofReal (1 / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← mul_sum]
          calc u / 2 * ∑ i ∈ Ico N0 j, ((c : ℝ)⁻¹) ^ i
              ≤ u / 2 * (((c : ℝ)⁻¹) ^ N0 / (1 - (c : ℝ)⁻¹)) := by
                gcongr
                exact geom_sum_Ico_le_of_lt_one hr0 hr1
            _ ≤ u / 2 * ((1 - (c : ℝ)⁻¹) / u / (1 - (c : ℝ)⁻¹)) := by
                gcongr
            _ = 1 / 2 := by
                have h1 : (1 : ℝ) - (c : ℝ)⁻¹ ≠ 0 := (sub_pos.mpr hr1).ne'
                field_simp
                exact div_self (ne_of_gt (by linarith))
      _ = 2⁻¹ := by rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one,
          ENNReal.ofReal_ofNat, one_div]
  have hIco : ∀ j, 2⁻¹ ≤ ∏ i ∈ Ico N0 j, mn i := fun j => by
    have h := ENNReal.one_le_prod_add_sum (Ico N0 j) mn (fun i => 2⁻¹ * x i) hmn1
      (fun i => by rw [add_comm]; exact (hone i).ge)
    have h2 : 1 ≤ ∏ i ∈ Ico N0 j, mn i + 2⁻¹ := h.trans (by gcongr; exact htail j)
    rw [← ENNReal.one_sub_inv_two]
    exact tsub_le_iff_right.mpr h2
  set P0 := ∏ i ∈ range N0, mn i with hP0
  have hP0pos : P0 ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hmn0 i
  have hlow : ∀ j, P0 * 2⁻¹ ≤ ∏ i ∈ range j, mn i := fun j => by
    rcases le_total j N0 with hj | hj
    · rw [hP0, ← prod_range_mul_prod_Ico mn hj]
      calc (∏ i ∈ range j, mn i) * (∏ i ∈ Ico j N0, mn i) * 2⁻¹
          ≤ (∏ i ∈ range j, mn i) * 1 * 1 := by
            gcongr
            · exact prod_le_one' fun i _ => hmn1 i
            · exact ENNReal.inv_le_one.mpr one_le_two
        _ = ∏ i ∈ range j, mn i := by ring
    · rw [← prod_range_mul_prod_Ico mn hj]
      gcongr
      exact hIco j
  have h := chain_extinctionVector_eq_of_linear hx.pricedLaw (by intro n p; cases p <;> simp) 0
  rw [IsSolvedCharge.pricedLaw_rows] at h
  rw [h]
  simp only [zero_add]
  refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ?_
  refine (lt_of_lt_of_le ?_ (le_iInf hlow)).ne'
  exact ENNReal.mul_pos hP0pos (by norm_num)

/-- **Every solved charge is the expected charge of its own output law** with one reference in the
pass production: the profile is exact at each of them. Here, on the pass/stop chain, the charge is
`passCharge c` and the shares are equal. -/
theorem expectedCharge_pricingOutput {x : ℕ → ℝ≥0∞}
    (hx : (passChain 1).IsSolvedCharge (passCharge c) halfShares x) :
    (passChain 1).expectedCharge (passCharge c)
      ((passChain 1).pricingOutput (passCharge c) halfShares x) = x := by
  have h := hx.expectedCharge_add_harmonicPart isShareProfile_halfShares.2
  rwa [(isExactAt hx : (passChain 1).harmonicPart (passCharge c) halfShares x = 0), add_zero] at h

/-- **Pricing after read-off is not the identity without a floor** (`c > 2`, one reference in the
pass production): the law priced at the greatest fixed point reads off, at its own expected charge,
to the equal shares, while the equal shares price the different law of the least fixed point. Here,
on the pass/stop chain, the charge is `passCharge c` and the shares are equal. -/
theorem lawFamily_pricedLaw_gfp (hc : 2 < c) :
    (passChain 1).lawFamily (passCharge c) (isSolvedCharge_greatest (bs := 1)
        (lt_trans (by norm_num) hc).ne').pricedLaw
      ((passChain 1).expectedCharge (passCharge c)
        ((passChain 1).pricingOutput (passCharge c) halfShares
          ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp)) = halfShares ∧
    (passChain 1).pricingOutput (passCharge c) halfShares
        ((passChain 1).chargedLfp (passCharge c) halfShares) ≠
      (passChain 1).pricingOutput (passCharge c) halfShares
        ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp := by
  have hc0 : c ≠ 0 := (lt_trans (by norm_num) hc).ne'
  have hg := isSolvedCharge_greatest (bs := 1) hc0
  refine ⟨?_, fun h => chargedLfp_ne_gfp (bs := 1) (by exact_mod_cast hc) one_ne_zero
    (pricingOutput_injective h)⟩
  rw [expectedCharge_pricingOutput hg]
  exact IsSolvedCharge.lawFamily_pricedLaw (G := passChain 1) (passCharge_pos hc0) hg

/-- **The root-choice law of the equal shares finishes** on the pass/stop chain with one reference
in the pass production: it stops at every rule with probability `1/2`. -/
theorem isFinishing_rootChoiceLaw :
    (passChain 1).IsFinishing (isShareProfile_halfShares (bs := 1)).rootChoiceLaw.rows := by
  funext n
  rw [chain_extinctionVector_eq_of_linear _ (by intro n p; cases p <;> simp) n, Pi.one_apply]
  have hmean : ∀ i, chainMean (fun _ b => 1 * b.toNat)
      (isShareProfile_halfShares (bs := 1)).rootChoiceLaw.rows i = 2⁻¹ := fun i => by
    rw [chainMean, tsum_bool, IsShareProfile.rootChoiceLaw_rows]
    simp [halfShares]
  simp only [hmean, prod_const, card_range]
  have h0 : ⨅ j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j = 0 := by
    refine le_antisymm (ge_of_tendsto (f := fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ j) (x := atTop)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr (by norm_num)))
      (Eventually.of_forall fun j => iInf_le _ j)) bot_le
  rw [h0, tsub_zero]

end Linear

/-! ### Brackets for the two endpoints -/

/-- **The real pricing step** of the witness at `R_n`: `t ↦ (1/2 + (1/2)/(c^{−n} + bs·t))⁻¹`; it is
`2` where `c^{−n} + bs·t = 0`, division by zero being `0`. -/
def realStep (c bs : ℝ) (n : ℕ) (t : ℝ) : ℝ := (1 / 2 + (1 / 2) / ((c⁻¹) ^ n + bs * t))⁻¹

/-- **`j` real pricing steps backward**, from a value at `R_{n+j}` to the value at `R_n`. -/
def realBack (c bs : ℝ) : ℕ → ℕ → ℝ → ℝ
  | _, 0, t => t
  | n, j + 1, t => realStep c bs n (realBack c bs (n + 1) j t)

theorem realStep_pos {c bs : ℝ} (hc : 0 < c) (hbs : 0 ≤ bs) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 < realStep c bs n t := by
  unfold realStep
  positivity

theorem realStep_le_two {c bs : ℝ} (hc : 0 < c) (hbs : 0 ≤ bs) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    realStep c bs n t ≤ 2 := by
  unfold realStep
  rw [inv_le_comm₀ (by positivity) two_pos]
  have : 0 ≤ (1 / 2) / ((c⁻¹) ^ n + bs * t) := by positivity
  linarith

theorem realStep_mono {c bs : ℝ} (hc : 0 < c) (hbs : 0 ≤ bs) (n : ℕ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : realStep c bs n s ≤ realStep c bs n t :=
  passStopStep_le_passStopStep (C := (c⁻¹) ^ n) (by norm_num) (by norm_num) hbs (by positivity)
    hst

theorem realBack_nonneg {c bs : ℝ} (hc : 0 < c) (hbs : 0 ≤ bs) (j : ℕ) :
    ∀ n {t : ℝ}, 0 ≤ t → 0 ≤ realBack c bs n j t := by
  induction j with
  | zero => intro n t ht; exact ht
  | succ j ih => intro n t ht; exact (realStep_pos hc hbs n (ih (n + 1) ht)).le

theorem realBack_mono {c bs : ℝ} (hc : 0 < c) (hbs : 0 ≤ bs) (j : ℕ) :
    ∀ n {s t : ℝ}, 0 ≤ s → s ≤ t → realBack c bs n j s ≤ realBack c bs n j t := by
  induction j with
  | zero => intro n s t _ hst; exact hst
  | succ j ih =>
    intro n s t hs hst
    exact realStep_mono hc hbs n (realBack_nonneg hc hbs j (n + 1) hs) (ih (n + 1) hs hst)

/-- A solved charge `x`, read `j` levels down: `x(R_n) = realBack c bs n j (x(R_{n+j}))`. Here the
grammar is the pass/stop chain with `bs` references in the pass production, `c ≠ 0`, the charge is
`passCharge c` and the shares are equal. -/
theorem toReal_eq_realBack (hc : c ≠ 0) {x : ℕ → ℝ≥0∞}
    (hx : (passChain bs).IsSolvedCharge (passCharge c) halfShares x) (j : ℕ) :
    ∀ n, (x n).toReal = realBack c bs n j (x (n + j)).toReal := by
  induction j with
  | zero => intro n; rfl
  | succ j ih =>
    intro n
    rw [toReal_eq hc hx n, ih (n + 1), show n + 1 + j = n + (j + 1) by omega]
    rfl

/-- **Bracket for the least fixed point at `R_0`**, `c > 2bs`: between `j` steps backward from `0`
and from `ub·c^{−j}`. Here `ub = 2c/(c − 2bs)`, and on the pass/stop chain with `bs` references in
the pass production the charge is `passCharge c` and the shares are equal. -/
theorem toReal_chargedLfp_zero_mem (hc : 2 * bs < c) (j : ℕ) :
    realBack c bs 0 j 0 ≤ ((passChain bs).chargedLfp (passCharge c) halfShares 0).toReal ∧
      ((passChain bs).chargedLfp (passCharge c) halfShares 0).toReal ≤
        realBack c bs 0 j (2 * c / (c - 2 * bs) * ((c : ℝ)⁻¹) ^ j) := by
  have hc0 : c ≠ 0 := by rintro rfl; exact absurd hc (by simp)
  have hcr : (2 * bs : ℝ) < c := by exact_mod_cast hc
  have hcpos : (0 : ℝ) < c := by positivity
  have hx := isSolvedCharge_least (bs := bs) hc0
  rw [toReal_eq_realBack hc0 hx j 0, zero_add]
  refine ⟨realBack_mono hcpos (by positivity) j 0 le_rfl ENNReal.toReal_nonneg,
    realBack_mono hcpos (by positivity) j 0 ENNReal.toReal_nonneg ?_⟩
  have hd : (0 : ℝ) < c - 2 * bs := by linarith
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (chargedLfp_le hc j)

/-- **Bracket for the greatest fixed point at `R_0`**: between `j` steps backward from
`(2bs − 1)/bs` and from `2`. Here the grammar is the pass/stop chain with `bs` references in the
pass production, `c ≠ 0`, `bs ≠ 0`, the charge is `passCharge c` and the shares are equal. -/
theorem toReal_gfp_zero_mem (hc : c ≠ 0) (hbs : bs ≠ 0) (j : ℕ) :
    realBack c bs 0 j ((2 * bs - 1) / bs) ≤
        (((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp 0).toReal ∧
      (((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp 0).toReal ≤
        realBack c bs 0 j 2 := by
  have hcpos : (0 : ℝ) < c := by positivity
  have hb : (1 : ℝ) ≤ bs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hbs
  have hx := isSolvedCharge_greatest (bs := bs) hc
  rw [toReal_eq_realBack hc hx j 0, zero_add]
  have hκ : (0 : ℝ) ≤ (2 * bs - 1) / bs := by
    have : (0 : ℝ) ≤ 2 * bs - 1 := by linarith
    positivity
  refine ⟨realBack_mono hcpos (by positivity) j 0 hκ ?_,
    realBack_mono hcpos (by positivity) j 0 ENNReal.toReal_nonneg ?_⟩
  · exact (ENNReal.ofReal_le_iff_le_toReal (hx.ne_top j)).mp (le_gfp hc hbs j)
  · rw [toReal_eq hc hx j]
    exact realStep_le_two hcpos (by positivity) j ENNReal.toReal_nonneg

/-- **The greatest fixed point at `R_n` lies between `k` real pricing steps backward from `1` and
from `2`.** Here `c ≠ 0`, and the grammar is the pass/stop chain with one reference in the pass
production, the charge `passCharge c` and the shares equal. -/
theorem toReal_gfp_mem (hc : c ≠ 0) (n k : ℕ) :
    realBack c 1 n k 1 ≤
        (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp n).toReal ∧
      (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp n).toReal ≤
        realBack c 1 n k 2 := by
  have hcpos : (0 : ℝ) < c := by positivity
  have hx := isSolvedCharge_greatest (bs := 1) hc
  have hb := toReal_eq_realBack hc hx k n
  simp only [Nat.cast_one] at hb
  rw [hb]
  refine ⟨realBack_mono hcpos zero_le_one k n zero_le_one ?_,
    realBack_mono hcpos zero_le_one k n ENNReal.toReal_nonneg ?_⟩
  · have h := le_gfp hc one_ne_zero (n + k)
    norm_num at h
    simpa using ENNReal.toReal_mono (hx.ne_top (n + k)) h
  · have h := toReal_eq hc hx (n + k)
    simp only [Nat.cast_one] at h
    rw [h]
    exact realStep_le_two hcpos zero_le_one (n + k) ENNReal.toReal_nonneg

/-- **The two endpoints at `c = 4`, one reference in the pass production**:
`1.2419 < Γ̄(R_0) < 1.2420` and `1.3598 < x^⊤(R_0) < 1.3600`. Here `Γ̄` is the least and `x^⊤` the
greatest fixed point, and on the pass/stop chain the charge is `passCharge 4` and the shares are
equal. -/
theorem endpoints_four :
    (12419 / 10000 : ℝ) <
        ((passChain 1).chargedLfp (passCharge 4) halfShares 0).toReal ∧
      ((passChain 1).chargedLfp (passCharge 4) halfShares 0).toReal < 1242 / 1000 ∧
      (13598 / 10000 : ℝ) <
        (((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp 0).toReal ∧
      (((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp 0).toReal <
        1360 / 1000 := by
  have h1 := toReal_chargedLfp_zero_mem (c := 4) (bs := 1) (by norm_num) 14
  have h2 := toReal_gfp_zero_mem (c := 4) (bs := 1) (by norm_num) one_ne_zero 14
  simp only [NNReal.coe_ofNat, Nat.cast_one] at h1 h2
  refine ⟨lt_of_lt_of_le ?_ h1.1, lt_of_le_of_lt h1.2 ?_, lt_of_lt_of_le ?_ h2.1,
    lt_of_le_of_lt h2.2 ?_⟩ <;> norm_num [realBack, realStep]

/-- **The two endpoints at `c = 5/2`, one reference in the pass production**:
`1.343 < Γ̄(R_0) < 1.349` and `1.374 < x^⊤(R_0) < 1.375`. Here `Γ̄` is the least and `x^⊤` the
greatest fixed point, and on the pass/stop chain the charge is `passCharge (5/2)` and the shares are
equal. -/
theorem endpoints_five_halves :
    (1343 / 1000 : ℝ) <
        ((passChain 1).chargedLfp (passCharge (5 / 2)) halfShares 0).toReal ∧
      ((passChain 1).chargedLfp (passCharge (5 / 2)) halfShares 0).toReal < 1349 / 1000 ∧
      (1374 / 1000 : ℝ) <
        (((passChain 1).chargedPhiAtShares (passCharge (5 / 2)) halfShares).gfp 0).toReal ∧
      (((passChain 1).chargedPhiAtShares (passCharge (5 / 2)) halfShares).gfp 0).toReal <
        1375 / 1000 := by
  have hc : (2 * (1 : ℕ) : ℝ≥0) < 5 / 2 := by
    rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  have h1 := toReal_chargedLfp_zero_mem (bs := 1) hc 10
  have h2 := toReal_gfp_zero_mem (c := 5 / 2) (bs := 1) (by norm_num) one_ne_zero 8
  have h52 : ((5 / 2 : ℝ≥0) : ℝ) = 5 / 2 := by push_cast; norm_num
  simp only [h52, Nat.cast_one] at h1 h2
  refine ⟨lt_of_lt_of_le ?_ h1.1, lt_of_le_of_lt h1.2 ?_, lt_of_lt_of_le ?_ h2.1,
    lt_of_le_of_lt h2.2 ?_⟩ <;> norm_num [realBack, realStep]

/-- **The endpoints differ at `R_0`** when `c > 2bs`: `Γ̄(R_0) < x^⊤(R_0)` for the least fixed point
`Γ̄` and the greatest `x^⊤`, so the interval of values at `R_0` is not a point. Here the grammar is
the pass/stop chain with `bs` references in the pass production, `bs ≠ 0`, the charge is
`passCharge c` and the shares are equal. -/
theorem chargedLfp_zero_lt_gfp_zero (hc : 2 * bs < c) (hbs : bs ≠ 0) :
    (passChain bs).chargedLfp (passCharge c) halfShares 0 <
      ((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp 0 := by
  have hc0 : c ≠ 0 := by rintro rfl; exact absurd hc (by simp)
  refine lt_of_le_of_ne ((passChain bs).chargedPhiAtShares (passCharge c) halfShares
    |>.lfp_le_gfp 0) fun h => chargedLfp_ne_gfp hc hbs ?_
  exact IsSolvedCharge.eq_of_apply_zero_eq_passStop (by simp) (by simp [hbs]) (passCharge_pos hc0)
    halfShares_pos_ne_top (isSolvedCharge_least hc0) (isSolvedCharge_greatest hc0) h

/-! ### The same equation at the unit charge: the pass production scaled by `4^n` -/

/-- **The scaled chain** `R_n → a | ⟨R_{n+1}⟩^{4^n}`. -/
abbrev scaledChain : CountableSkeleton ℕ := chain (fun _ => Bool) fun n b => 4 ^ n * b.toNat

/-- **The scaled shares** `(1/2, 4^n/2)`, of share scale `(1 + 4^n)/2` at `R_n`. -/
def scaledShares : ℕ → Bool → ℝ≥0∞ := fun n b => if b then 4 ^ n / 2 else 2⁻¹

theorem scaledShares_pos_ne_top (n : ℕ) (b : Bool) :
    0 < scaledShares n b ∧ scaledShares n b ≠ ⊤ := by
  cases b <;> simp [scaledShares, ENNReal.div_eq_top, ENNReal.div_pos_iff]

/-- The scaled shares have share scale `1/2 + 4^n/2` at `R_n` of the scaled chain, unbounded over
the rules (`CountableSkeleton.SolvedChargeContinuumWitness.exists_lt_shareScale_scaledShares`). -/
theorem shareScale_scaledShares (n : ℕ) :
    scaledChain.shareScale scaledShares n = 2⁻¹ + 4 ^ n / 2 := by
  change ∑' b : Bool, scaledShares n b = _
  rw [tsum_bool]
  simp [scaledShares]

/-- **The scaled chain at the unit charge has the charged operator of the pass/stop chain at
`c = 4`**: the pass production of `R_n` is scaled by `4^n` in share, charge and number of
references. Here the scaled chain has the scaled shares, and the pass/stop chain at `c = 4` has one
reference in the pass production and equal shares. -/
theorem chargedPhiAtShares_scaledChain :
    scaledChain.chargedPhiAtShares scaledChain.unitCharge scaledShares =
      (passChain 1).chargedPhiAtShares (passCharge 4) halfShares :=
  chargedPhiAtShares_scale (G := passChain 1) (γ := passCharge 4) (γ' := scaledChain.unitCharge)
    (m := halfShares) (m' := scaledShares) (b := fun n p => scaledChain.mult n p)
    (sc := fun n (b : Bool) => if b then (4 : ℝ≥0) ^ n else 1)
    (fun n b => by cases b <;> simp)
    (fun n b => by
      cases b
      · simp [unitCharge, passCharge]
      · simp [unitCharge, passCharge])
    (fun n b => by
      cases b
      · simp [scaledShares, halfShares]
      · simp [scaledShares, halfShares, div_eq_mul_inv])
    (fun n b S => by
      rw [chain_mult_apply, chain_mult_apply]
      cases b <;> split_ifs <;> simp_all)

/-- The solved charges of the scaled chain at the unit charge are those of the pass/stop chain at
`c = 4`. Here the scaled chain has the scaled shares, and the pass/stop chain at `c = 4` has one
reference in the pass production and equal shares. -/
theorem isSolvedCharge_scaledChain_iff {x : ℕ → ℝ≥0∞} :
    scaledChain.IsSolvedCharge scaledChain.unitCharge scaledShares x ↔
      (passChain 1).IsSolvedCharge (passCharge 4) halfShares x :=
  ⟨fun h => ⟨h.pos, h.ne_top, chargedPhiAtShares_scaledChain ▸ h.fixed⟩,
    fun h => ⟨h.pos, h.ne_top, chargedPhiAtShares_scaledChain.symm ▸ h.fixed⟩⟩

/-- The least fixed point of the scaled chain at the unit charge is that of the pass/stop chain at
`c = 4`. Here the scaled chain has the scaled shares, and the pass/stop chain at `c = 4` has one
reference in the pass production and equal shares. -/
theorem chargedLfp_scaledChain :
    scaledChain.chargedLfp scaledChain.unitCharge scaledShares =
      (passChain 1).chargedLfp (passCharge 4) halfShares := by
  unfold chargedLfp
  rw [chargedPhiAtShares_scaledChain]

/-- **The output rows agree**: at the unit charge the scaled chain prices at every vector the rows
of the pass/stop chain at `c = 4`. Here the scaled chain has the scaled shares, and the pass/stop
chain at `c = 4` has one reference in the pass production and equal shares. -/
theorem pricingOutput_scaledChain :
    scaledChain.pricingOutput scaledChain.unitCharge scaledShares =
      (passChain 1).pricingOutput (passCharge 4) halfShares :=
  pricingOutput_scale (G := passChain 1) (γ := passCharge 4) (γ' := scaledChain.unitCharge)
    (m := halfShares) (m' := scaledShares) (b := fun n p => scaledChain.mult n p)
    (sc := fun n (b : Bool) => if b then (4 : ℝ≥0) ^ n else 1)
    (fun n b => by cases b <;> simp)
    (fun n b => by
      cases b
      · simp [unitCharge, passCharge]
      · simp [unitCharge, passCharge])
    (fun n b => by
      cases b
      · simp [scaledShares, halfShares]
      · simp [scaledShares, halfShares, div_eq_mul_inv])
    (fun n b S => by
      rw [chain_mult_apply, chain_mult_apply]
      cases b <;> split_ifs <;> simp_all)

/-- **A continuum at the unit charge**: the values at `R_0` of the solved charges of the scaled
chain are the interval between the least and the greatest fixed point of the pass/stop chain at
`c = 4`. Here the scaled chain has the scaled shares, and the pass/stop chain at `c = 4` has one
reference in the pass production and equal shares. -/
theorem setOf_apply_zero_scaledChain :
    {v | ∃ x, scaledChain.IsSolvedCharge scaledChain.unitCharge scaledShares x ∧ x 0 = v} =
      Set.Icc ((passChain 1).chargedLfp (passCharge 4) halfShares 0)
        (((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp 0) := by
  rw [← setOf_apply_zero_eq_Icc (by norm_num) one_ne_zero]
  simp only [isSolvedCharge_scaledChain_iff]

/-- **The least pricing of the scaled chain at the unit charge and the scaled shares finishes from
`R_0` with a probability strictly between `0` and `1`.** Its rows are those of the pass/stop chain
at `c = 4`, but its passing production has `4^n` children, so its finishing probability is at most
that of the linear chain, which is below one, and at least the probability of stopping at once. -/
theorem extinctionVector_scaledChain_pos_lt_one :
    0 < scaledChain.extinctionVector (scaledChain.pricingOutput scaledChain.unitCharge
        scaledShares (scaledChain.chargedLfp scaledChain.unitCharge scaledShares)) 0 ∧
      scaledChain.extinctionVector (scaledChain.pricingOutput scaledChain.unitCharge
        scaledShares (scaledChain.chargedLfp scaledChain.unitCharge scaledShares)) 0 <
        1 := by
  have hx := isSolvedCharge_least (bs := 1) (c := 4) (by norm_num)
  rw [chargedLfp_scaledChain, pricingOutput_scaledChain]
  set P := (passChain 1).pricingOutput (passCharge 4) halfShares
    ((passChain 1).chargedLfp (passCharge 4) halfShares) with hP
  have hq1 : (passChain 1).extinctionVector P ≤ 1 := extinctionVector_le_one hx.pricedLaw
  -- the linear chain's finishing probabilities are a supersolution of the scaled tree system
  have hsuper : scaledChain.generatingMap P ((passChain 1).extinctionVector P) ≤
      (passChain 1).extinctionVector P := by
    intro n
    conv_rhs => rw [← generatingMap_extinctionVector P]
    rw [chain_generatingMap_apply, chain_generatingMap_apply]
    exact ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pow_le_pow_right_of_le_one'
      (hq1 (n + 1)) (by cases b <;> simp [Nat.one_le_pow]))
  refine ⟨?_, lt_of_le_of_lt (extinctionVector_le_of_generatingMap_le hsuper 0)
    (extinctionVector_pricingOutput_chargedLfp_lt_one (by norm_num))⟩
  have h0 : (0 : ℕ → ℝ≥0∞) ≤ scaledChain.extinctionVector P := fun _ => zero_le
  refine lt_of_lt_of_le ?_ (((scaledChain.generatingMap P).monotone h0 0).trans_eq
    (congrFun (generatingMap_extinctionVector _) 0))
  rw [chain_generatingMap_apply, tsum_bool, hP, chain_pricingOutput_apply]
  simp only [Bool.toNat_false, mul_zero, pow_zero, mul_one, Pi.zero_apply]
  refine lt_of_lt_of_le ?_ le_self_add
  simp only [halfShares, passCharge, Bool.false_eq_true, if_false, Nat.cast_zero, zero_mul,
    add_zero, ENNReal.coe_one, div_one]
  exact ENNReal.mul_pos (by simp) (hx.pos 0).ne'

/-! ### A charge floor above share scale one -/

section Floor

/-- **The charges of form (i)**: `1` on the stop production and `c` on the pass production of every
rule. -/
def rescaledCharge (c : ℝ≥0) : ℕ → Bool → ℝ≥0 := fun _ b => if b then c else 1

/-- **The shares of form (i)**: `(c^{−n}/2, c/2)` at `R_n`, of share scale `c^{−n}/2 + c/2`. -/
def rescaledShares (c : ℝ≥0) : ℕ → Bool → ℝ≥0∞ := fun n b =>
  if b then (c : ℝ≥0∞) / 2 else ((c⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) / 2

/-- **The rule scale of form (ii)**: `κ_n = (c^n(c − 2) + 1)/(c − 1)`, so `κ_0 = 1` and
`κ_{n+1} = c·κ_n − 1` when `c ≠ 1`; at `c = 1` it is `0`. -/
def kappa (c : ℝ) (n : ℕ) : ℝ := (c ^ n * (c - 2) + 1) / (c - 1)

/-- **Form (ii): charges `(1, c^{−n}κ_{n+1})`**, with a floor and bounded at `c > 2`
(`hasChargeFloor_floorCharge`, `isBoundedCharge_floorCharge`). -/
def floorCharge (c : ℝ≥0) : ℕ → Bool → ℝ≥0 := fun n b =>
  if b then Real.toNNReal (((c : ℝ)⁻¹) ^ n * kappa c (n + 1)) else 1

/-- **The shares of form (ii)**: `(1/(2κ_n), κ_{n+1}/(2κ_n))`, of share scale exactly `c/2` when
`c > 2` (`CountableSkeleton.SolvedChargeContinuumWitness.shareScale_floorShares`); a negative value
is cut to `0`. -/
def floorShares (c : ℝ≥0) : ℕ → Bool → ℝ≥0∞ := fun n b =>
  if b then ENNReal.ofReal (kappa c (n + 1) / (2 * kappa c n))
  else ENNReal.ofReal (1 / (2 * kappa c n))

variable (hc : 2 < c)
include hc

theorem one_le_kappa (n : ℕ) : 1 ≤ kappa c n := by
  have hcr : (2 : ℝ) < c := by exact_mod_cast hc
  unfold kappa
  rw [le_div_iff₀ (by linarith)]
  have : (1 : ℝ) ≤ (c : ℝ) ^ n := one_le_pow₀ (by linarith)
  nlinarith

theorem kappa_pos (n : ℕ) : 0 < kappa c n := one_pos.trans_le (one_le_kappa hc n)

theorem kappa_zero : kappa c 0 = 1 := by
  have hcr : (2 : ℝ) < c := by exact_mod_cast hc
  unfold kappa
  rw [pow_zero, one_mul, div_eq_one_iff_eq (by linarith)]
  ring

theorem kappa_succ (n : ℕ) : kappa c (n + 1) = c * kappa c n - 1 := by
  have hcr : (2 : ℝ) < c := by exact_mod_cast hc
  have h1 : (c : ℝ) - 1 ≠ 0 := by intro h; linarith
  unfold kappa
  field_simp
  ring

/-- The pass charge of form (ii) at `R_n` is `(c(c − 2) + c^{−n})/(c − 1)`, for `c > 2`. -/
theorem inv_pow_mul_kappa_succ (n : ℕ) :
    ((c : ℝ)⁻¹) ^ n * kappa c (n + 1) = ((c : ℝ) * (c - 2) + ((c : ℝ)⁻¹) ^ n) / (c - 1) := by
  have hcr : (2 : ℝ) < c := by exact_mod_cast hc
  have h1 : (c : ℝ) - 1 ≠ 0 := by intro h; linarith
  have hc0 : (c : ℝ) ≠ 0 := by intro h; linarith
  unfold kappa
  rw [pow_succ, inv_pow]
  field_simp

theorem floorCharge_pos (n : ℕ) (b : Bool) : 0 < floorCharge c n b := by
  cases b
  · simp [floorCharge]
  · have h2 : (2 : ℝ) < c := by exact_mod_cast hc
    have : (0 : ℝ) < c := by linarith
    simpa [floorCharge] using mul_pos (pow_pos (inv_pos.mpr this) n) (kappa_pos hc (n + 1))

theorem floorShares_pos_ne_top (n : ℕ) (b : Bool) :
    0 < floorShares c n b ∧ floorShares c n b ≠ ⊤ := by
  have := kappa_pos hc n
  have := kappa_pos hc (n + 1)
  cases b <;> simp only [floorShares, Bool.false_eq_true, if_false, if_true] <;>
    exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_ne_top⟩

/-- **Share scale exactly `c/2` at every rule** in form (ii) on the pass/stop chain with one
reference in the pass production, `c > 2`. -/
theorem shareScale_floorShares (n : ℕ) :
    (passChain 1).shareScale (floorShares c) n = ENNReal.ofReal (c / 2) := by
  have h0 := kappa_pos hc n
  have h1 := kappa_pos hc (n + 1)
  change ∑' b : Bool, floorShares c n b = _
  rw [tsum_bool]
  simp only [floorShares, Bool.false_eq_true, if_false, if_true]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), kappa_succ hc]
  congr 1
  field_simp
  ring

/-- **A charge floor** in form (ii) on the pass/stop chain with one reference in the pass
production, `c > 2`: every charge is at least `min(1, c(c − 2)/(c − 1)) > 0`. -/
theorem hasChargeFloor_floorCharge : (passChain 1).HasChargeFloor (floorCharge c) := by
  have hcr : (2 : ℝ) < c := by exact_mod_cast hc
  refine ⟨min 1 (Real.toNNReal ((c : ℝ) * (c - 2) / (c - 1))), lt_min one_pos
    (Real.toNNReal_pos.mpr (div_pos (by nlinarith) (by linarith))), fun n b => ?_⟩
  cases b
  · exact min_le_left _ _
  · refine (min_le_right _ _).trans (Real.toNNReal_le_toNNReal ?_)
    rw [inv_pow_mul_kappa_succ hc]
    gcongr
    · linarith
    · exact le_add_of_nonneg_right (by positivity)

/-- **Bounded charges** in form (ii) on the pass/stop chain with one reference in the pass
production, `c > 2`: every charge is at most `max(1, (c(c − 2) + 1)/(c − 1))`. -/
theorem isBoundedCharge_floorCharge : (passChain 1).IsBoundedCharge (floorCharge c) := by
  have hcr : (2 : ℝ) < c := by exact_mod_cast hc
  refine ⟨max 1 (Real.toNNReal (((c : ℝ) * (c - 2) + 1) / (c - 1))), fun n b => ?_⟩
  cases b
  · exact le_max_left _ _
  · refine (Real.toNNReal_le_toNNReal ?_).trans (le_max_right _ _)
    rw [inv_pow_mul_kappa_succ hc]
    gcongr
    · linarith
    · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))

/-- **A positive resistance floor** in form (ii), `c > 2`: the charge over the share is at least
`min(2, 2(c − 2)/(c − 1))` at every production. -/
theorem le_floorCharge_div_floorShares (n : ℕ) (b : Bool) :
    ENNReal.ofReal (min 2 (2 * (c - 2) / (c - 1))) ≤
      (floorCharge c n b : ℝ≥0∞) / floorShares c n b := by
  have hcr : (2 : ℝ) < c := by exact_mod_cast hc
  have h0 := kappa_pos hc n
  have h1 := kappa_pos hc (n + 1)
  have hk1 := one_le_kappa hc n
  cases b
  · simp only [floorCharge, floorShares, Bool.false_eq_true, if_false, ENNReal.coe_one]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans ?_)
    rw [one_div_one_div]
    linarith
  · simp only [floorCharge, floorShares, if_true]
    have hpos : 0 ≤ ((c : ℝ)⁻¹) ^ n * kappa c (n + 1) := by positivity
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hpos,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans ?_)
    have hk2 : ((c : ℝ)⁻¹) ^ n * kappa c n = ((c : ℝ) - 2 + ((c : ℝ)⁻¹) ^ n) / (c - 1) := by
      have h1' : (c : ℝ) - 1 ≠ 0 := by intro h; linarith
      have hc0 : (c : ℝ) ≠ 0 := by intro h; linarith
      unfold kappa
      rw [inv_pow]
      field_simp
    have heq : ((c : ℝ)⁻¹) ^ n * kappa c (n + 1) / (kappa c (n + 1) / (2 * kappa c n)) =
        2 * (((c : ℝ) - 2 + ((c : ℝ)⁻¹) ^ n) / (c - 1)) := by
      rw [← hk2]
      field_simp
    rw [heq, mul_div_assoc]
    gcongr
    · linarith
    · exact le_add_of_nonneg_right (by positivity)

/-- **The rescaling of form (ii)**: the real pricing step of form (ii) at `κ_{n+1}·t` is `κ_n` times
the step of the pass/stop chain at `t`, for `c > 2` and `t ≥ 0`. Here `κ_n` is the rule scale of
form (ii), and the pass/stop chain has one reference in the pass production, the charge
`passCharge c` and equal shares. -/
theorem passStopStep_floor (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    passStopStep ((floorShares c n false).toReal / floorCharge c n false)
        (floorShares c n true).toReal (floorCharge c n true) ((1 * true.toNat : ℕ) : ℝ)
        (kappa c (n + 1) * t) =
      kappa c n * passStopStep ((halfShares n false).toReal / passCharge c n false)
        (halfShares n true).toReal (passCharge c n true) ((1 * true.toNat : ℕ) : ℝ) t := by
  have hcr : (2 : ℝ) < c := by exact_mod_cast hc
  have h0 := kappa_pos hc n
  have h1 := kappa_pos hc (n + 1)
  have hpos : 0 ≤ ((c : ℝ)⁻¹) ^ n * kappa c (n + 1) := by positivity
  simp only [floorShares, floorCharge, halfShares, passCharge, Bool.false_eq_true, if_false,
    if_true, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / (2 * kappa c n)),
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ kappa c (n + 1) / (2 * kappa c n)),
    Real.coe_toNNReal _ hpos, NNReal.coe_one, div_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    NNReal.coe_pow, NNReal.coe_inv, Bool.toNat_true, mul_one, Nat.cast_one]
  unfold passStopStep
  have hc0 : (0 : ℝ) < ((c : ℝ)⁻¹) ^ n := by positivity
  field_simp

/-- **The rescaling of form (i)**: the real pricing step of form (i) at `c^{n+1}·t` is `c^n` times
the step of the pass/stop chain at `t`, for `c > 2` and `t ≥ 0`. Here the pass/stop chain has one
reference in the pass production, the charge `passCharge c` and equal shares. -/
theorem passStopStep_rescaled (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    passStopStep ((rescaledShares c n false).toReal / rescaledCharge c n false)
        (rescaledShares c n true).toReal (rescaledCharge c n true) ((1 * true.toNat : ℕ) : ℝ)
        ((c : ℝ) ^ (n + 1) * t) =
      (c : ℝ) ^ n * passStopStep ((halfShares n false).toReal / passCharge c n false)
        (halfShares n true).toReal (passCharge c n true) ((1 * true.toNat : ℕ) : ℝ) t := by
  have hcr : (2 : ℝ) < c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  simp only [rescaledShares, rescaledCharge, halfShares, passCharge, Bool.false_eq_true,
    if_false, if_true, ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.toReal_ofNat,
    NNReal.coe_one, div_one, ENNReal.toReal_inv, NNReal.coe_pow, NNReal.coe_inv,
    Bool.toNat_true, mul_one, Nat.cast_one]
  unfold passStopStep
  rw [inv_pow]
  field_simp
  ring

/-- **Form (i), `c > 2`: a charge floor** (every charge is at least `1`) on the pass/stop chain with
one reference in the pass production. -/
theorem hasChargeFloor_rescaledCharge : (passChain 1).HasChargeFloor (rescaledCharge c) :=
  ⟨1, one_pos, fun n b => by
    cases b
    · exact le_rfl
    · exact (by norm_num : (1 : ℝ≥0) ≤ 2).trans hc.le⟩

omit hc in
/-- **Form (i): share scale `c^{−n}/2 + c/2`** at `R_n` on the pass/stop chain with one reference in
the pass production, above one when `c > 2`. -/
theorem shareScale_rescaledShares (n : ℕ) :
    (passChain 1).shareScale (rescaledShares c) n =
      ((c⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) / 2 + (c : ℝ≥0∞) / 2 := by
  change ∑' b : Bool, rescaledShares c n b = _
  rw [tsum_bool]
  rfl

theorem rescaledCharge_pos (n : ℕ) (b : Bool) : 0 < rescaledCharge c n b := by
  have : (0 : ℝ≥0) < c := lt_trans (by norm_num) hc
  cases b <;> simp [rescaledCharge, this]

theorem rescaledShares_pos_ne_top (n : ℕ) (b : Bool) :
    0 < rescaledShares c n b ∧ rescaledShares c n b ≠ ⊤ := by
  have : c ≠ 0 := (lt_trans (by norm_num) hc).ne'
  cases b <;> simp [rescaledShares, ENNReal.div_eq_top, ENNReal.div_pos_iff, this]

/-- **Form (i) fills the same interval at `R_0`**: at `c > 2` the values at `R_0` of its solved
charges are the interval between the least and the greatest fixed point of the pass/stop chain at
`c`. Here the pass/stop chain has one reference in the pass production and equal shares. -/
theorem setOf_apply_zero_rescaled_eq_Icc :
    {v | ∃ y, (passChain 1).IsSolvedCharge (rescaledCharge c) (rescaledShares c) y ∧ y 0 = v} =
      Set.Icc ((passChain 1).chargedLfp (passCharge c) halfShares 0)
        (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp 0) := by
  have hc0 : c ≠ 0 := (lt_trans (by norm_num) hc).ne'
  rw [← setOf_apply_zero_eq_Icc hc0 one_ne_zero]
  exact setOf_apply_zero_passStop_rescale (k := fun _ b => 1 * b.toNat) (by simp)
    (passCharge_pos hc0) halfShares_pos_ne_top (by simp) (rescaledCharge_pos hc)
    (rescaledShares_pos_ne_top hc) (κ := fun n => (c : ℝ) ^ n) (fun n => by positivity)
    (by simp) fun n t ht => passStopStep_rescaled hc n ht

/-- **Form (ii) fills the same interval at `R_0`**: under a charge floor
(`CountableSkeleton.SolvedChargeContinuumWitness.hasChargeFloor_floorCharge`), with bounded charges
(`CountableSkeleton.SolvedChargeContinuumWitness.isBoundedCharge_floorCharge`), at share scale
`c/2 > 1` at every rule (`CountableSkeleton.SolvedChargeContinuumWitness.shareScale_floorShares`),
the values at `R_0` of the solved charges are the interval between the least and the greatest fixed
point of the pass/stop chain at `c`. Here the pass/stop chain has one reference in the pass
production and equal shares. -/
theorem setOf_apply_zero_floor_eq_Icc :
    {v | ∃ y, (passChain 1).IsSolvedCharge (floorCharge c) (floorShares c) y ∧ y 0 = v} =
      Set.Icc ((passChain 1).chargedLfp (passCharge c) halfShares 0)
        (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp 0) := by
  have hc0 : c ≠ 0 := (lt_trans (by norm_num) hc).ne'
  rw [← setOf_apply_zero_eq_Icc hc0 one_ne_zero]
  exact setOf_apply_zero_passStop_rescale (k := fun _ b => 1 * b.toNat) (by simp)
    (passCharge_pos hc0) halfShares_pos_ne_top (by simp) (floorCharge_pos hc)
    (floorShares_pos_ne_top hc) (kappa_pos hc) (kappa_zero hc)
    fun n t ht => passStopStep_floor hc n ht

/-- **Above share scale one the two limits differ, under a charge floor**: in form (ii) on the
pass/stop chain with one reference in the pass production, `c > 2` (a charge floor,
`hasChargeFloor_floorCharge`; positive finite shares, `floorShares_pos_ne_top`; share scale
`c/2 > 1` at every rule, `shareScale_floorShares`), at `R_0` the supremum of the iterates of the
charged operator from zero lies strictly below the infimum of its iterates from `∞`, and the least
fixed point lies strictly below the infimum of the iterates from the structural bound. Two solved
charges with distinct values at `R_0` lie between the two iterations, and below the greatest fixed
point, which lies below the structural bound
(`CountableSkeleton.SolvedChargeContinuumWitness.setOf_apply_zero_floor_eq_Icc`,
`CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_zero_lt_gfp_zero`,
`CountableSkeleton.gfp_le_structuralBound`). -/
theorem iSup_iterate_zero_lt_iInf_iterate_top_and_structuralBound_floor :
    ⨆ n, (⇑((passChain 1).chargedPhiAtShares (floorCharge c) (floorShares c)))^[n] 0 0 <
        ⨅ n, (⇑((passChain 1).chargedPhiAtShares (floorCharge c) (floorShares c)))^[n] ⊤ 0 ∧
      (passChain 1).chargedLfp (floorCharge c) (floorShares c) 0 <
        ⨅ n, (⇑((passChain 1).chargedPhiAtShares (floorCharge c) (floorShares c)))^[n]
          ((passChain 1).structuralBound (floorCharge c) (floorShares c)) 0 := by
  have hlt := chargedLfp_zero_lt_gfp_zero (bs := 1) (c := c) (by simpa using hc) one_ne_zero
  have h₁ := Set.left_mem_Icc.mpr hlt.le
  have h₂ := Set.right_mem_Icc.mpr hlt.le
  rw [← setOf_apply_zero_floor_eq_Icc hc] at h₁ h₂
  obtain ⟨y₁, hy₁, hy₁0⟩ := h₁
  obtain ⟨y₂, hy₂, hy₂0⟩ := h₂
  have hlt' : y₁ 0 < y₂ 0 := by rw [hy₁0, hy₂0]; exact hlt
  have hf₁ : (passChain 1).chargedPhiAtShares (floorCharge c) (floorShares c) y₁ = y₁ :=
    hy₁.fixed
  have hf₂ : (passChain 1).chargedPhiAtShares (floorCharge c) (floorShares c) y₂ = y₂ :=
    hy₂.fixed
  have hm : (passChain 1).IsUnnormalizedShares (floorShares c) :=
    fun n b => floorShares_pos_ne_top hc n b
  have hle := gfp_le_structuralBound (G := passChain 1) (floorCharge c) hm
  have hb : y₂ ≤ (passChain 1).structuralBound (floorCharge c) (floorShares c) :=
    (OrderHom.le_gfp _ hf₂.ge).trans hle
  have hl : (passChain 1).chargedLfp (floorCharge c) (floorShares c) ≤ y₁ :=
    OrderHom.lfp_le _ hf₁.le
  have hz : ∀ n,
      (⇑((passChain 1).chargedPhiAtShares (floorCharge c) (floorShares c)))^[n] 0 ≤ y₁ :=
    fun n => ((OrderHom.monotone _).iterate n zero_le).trans_eq (Function.iterate_fixed hf₁ n)
  have ht : ∀ n,
      y₂ ≤ (⇑((passChain 1).chargedPhiAtShares (floorCharge c) (floorShares c)))^[n] ⊤ :=
    fun n => (Function.iterate_fixed hf₂ n).symm.trans_le
      ((OrderHom.monotone _).iterate n le_top)
  have hbn : ∀ n, y₂ ≤ (⇑((passChain 1).chargedPhiAtShares (floorCharge c) (floorShares c)))^[n]
      ((passChain 1).structuralBound (floorCharge c) (floorShares c)) :=
    fun n => (Function.iterate_fixed hf₂ n).symm.trans_le ((OrderHom.monotone _).iterate n hb)
  exact ⟨((iSup_le fun n => hz n 0).trans_lt hlt').trans_le (le_iInf fun n => ht n 0),
    ((hl 0).trans_lt hlt').trans_le (le_iInf fun n => hbn n 0)⟩

end Floor

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars
