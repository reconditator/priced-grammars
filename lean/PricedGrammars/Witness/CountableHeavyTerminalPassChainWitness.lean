/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Countable.ChoiceChainLaw
public import PricedGrammars.Countable.DerivationLaw
public import PricedGrammars.Witness.CountableFamilyOfALawWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import PricedGrammars.Classical.InformationTheory.FiberDivergenceSandwich
import PricedGrammars.Classical.InformationTheory.NegMulLogPowerBound
import PricedGrammars.Classical.NonnegKernel.RPositivity
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Witness.CountableHeavyTerminalProductionsWitness

/-!
# A heavy terminal rule whose choice chain has infinite expected charge

On the one-rule skeleton `R → a_1 | a_2 | …` with every production terminal
(`CountableSkeleton.LeastFixedPointWitness.terminalSkeleton`, production `j` is `a_{j+1}`), the
productions of the rule are enumerated in their natural order and grouped into its choice chain
(`CountableSkeleton.choiceChain`): the pass chain `(R, 0), (R, 1), …`, where `(R, j)` chooses
`a_{j+1}` or passes to `(R, j + 1)`. Under the one-step charge of the chain — the original
productions keep their charge, a fresh production (a pass) costs one step — the production
`a_{j+1}` is reached through `j` passes.

Along the pass chain a strictly positive law `Q` of the rule is carried by its tails
(`CountableSkeleton.chainLaw`), and the expected charge at the head of the pass chain is
`Σ_j (Q(a_{j+1})·γ(a_{j+1}) + T_{j+1}·c_j)`, `T` the tails and `c` the pass charges; at the unit
charge with one step per pass it is `Σ_j (j + 1)·Q(a_{j+1})`. For the inverse-square law
`Q(a_k) = 6/(π²k²)` (`baselLaw`) this is `(6/π²)·Σ_k 1/k = ∞`: the law has expected charge one on
the rule, where it is its own pricing output, while its carried law on the pass chain has infinite
expected charge, although the pass chain's charge keeps a floor; so it lies outside the laws of
finite expected charge of the chain, and no share profile of the chain prices it.

The same law has finite entropy but infinite cross-reading `ln 2·Σ_k k·Q(a_k)` against the halving
law `2^{−k}` (`CountableSkeleton.FamilyOfALawWitness.halvingLaw`), so its divergence from that law,
a row divergence at the one rule, which every derivation visits once, is infinite: a
visit-weighted sum of row divergences between two strictly positive proper laws can be `+∞` on a
countable skeleton, here with no lifted block at all.

## Main definitions

* `CountableSkeleton.HeavyTerminalProductionsWitness.natProductionEnumeration` — the production
  enumeration of the terminal rule in its natural order (length `⊤`).
* `CountableSkeleton.HeavyTerminalProductionsWitness.passChainRule` — the rule `(R, j)` of the pass
  chain.
* `CountableSkeleton.HeavyTerminalProductionsWitness.baselMass`,
  `CountableSkeleton.HeavyTerminalProductionsWitness.baselLaw` — the inverse-square law `6/(π²k²)`.

## Main results

All names are in the witness namespace
`PricedGrammars.CountableSkeleton.HeavyTerminalProductionsWitness`.

* `rowTail_natProductionEnumeration` — the tails are `T_j = Σ_i Q(a_{j+i+1})`; any row function.
* `meanMatrix_pow_smul_passChainRule` — the `n`-step mean matrix of the pass chain moves `(R, j)` to
  `(R, j + n)` with the product of the `n` pass entries; any row function of the chain.
* `expectedCharge_passChain` — the expected charge of a carried strictly positive law at the
  head of the pass chain, at any charge `γ` and any pass charges `c`.
* `expectedCharge_passChain_unit` — at the unit charge with one step per pass it is
  `Σ_j (j + 1)·Q(a_{j+1})`.
* `expectedCharge_unitCharge_baselLaw`, `pricingOutput_baselLaw` — on the rule, at the unit charge,
  the inverse-square law has expected charge one and is its own pricing output at the share profile
  equal to it.
* `hasChargeFloor_passChainCharge`, `expectedCharge_passChain_baselLaw`,
  `chainLaw_baselLaw_notMem_lawsOfFiniteExpectedCharge`, `pricingOutput_ne_chainLaw_baselLaw` —
  on the pass chain the charge keeps the floor one, the carried law has infinite expected charge,
  lies outside the laws of finite expected charge, and is the pricing output of no share profile of
  total at most one at any solved charge.
* `passChain_expectedCharge_eq_top` — the facts on the rule and on the pass chain in one statement.
* `tsum_negMulLog_baselLaw_ne_top`, `discDiv_baselLaw_halvingLaw`,
  `discDiv_derivMass_baselLaw_halvingLaw` — the inverse-square law has finite entropy, and its
  divergence from the halving law is infinite, on the rule and on derivations.

## Modeling decisions

* The pass chain's charge is `CountableSkeleton.chainCharge` at the unit charge with the pass charge
  one ("a fresh production one step"); it is the unit charge of the chain.
* The carried law is `CountableSkeleton.chainLaw` of the rule's law: the law of the chain whose
  pass chain rows are the conditional laws of the row given the passes; nothing is edited.
* "No profile of the chain prices it" is read as: at every share profile of total at most one at
  every rule, the pricing output at every solved charge differs from the carried law.

## Scope

A witness: one rule with infinitely many terminal productions, its natural choice chain, one law.
The partial sums `(6/π²)·Σ_{k ≤ N} 1/k` at `N = 10³, 10⁵, 10⁷` (about `4.55, 7.35, 10.15`) are not
stated.

## Tags

witness, countable skeleton, infinitely many productions, choice chain, grouping, expected charge,
Basel problem
-/

@[expose] public section

noncomputable section

open Filter Topology Real

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HeavyTerminalProductionsWitness

open LeastFixedPointWitness

/-! ### The natural pass chain of the terminal rule -/

/-- **The natural order of the terminal rule**: length `⊤`, the `j`-th production `a_{j+1}`. -/
def natProductionEnumeration : terminalSkeleton.ProductionEnumeration :=
  ⟨fun _ => ⊤, fun _ => Equiv.subtypeUnivEquiv fun k => ENat.natCast_lt_top k⟩

/-- **The rule `(R, j)` of the pass chain.** -/
def passChainRule (j : ℕ) : natProductionEnumeration.ChainRule := ⟨(), j, ENat.natCast_lt_top j⟩

theorem passChainRule_zero : passChainRule 0 = natProductionEnumeration.start () := rfl

theorem eq_passChainRule (r : natProductionEnumeration.ChainRule) : r = passChainRule r.2.1 := rfl

/-- The pass of `(R, j)`. -/
def chainPass (j : ℕ) : (choiceChain natProductionEnumeration).Production (passChainRule j) :=
  some ⟨(), ENat.natCast_lt_top (j + 1)⟩

/-- **The tails of the natural pass chain**: `T_j = Σ_i Q(a_{j+i+1})`; `Q` any row function of the
terminal rule, in its natural order. -/
theorem rowTail_natProductionEnumeration (Q : ∀ R, terminalSkeleton.Production R → ℝ≥0∞) (j : ℕ) :
    rowTail natProductionEnumeration Q () j = ∑' i, Q () (j + i) := by
  classical
  rw [rowTail_eq_tsum_ite]
  refine ((Equiv.subtypeUnivEquiv (fun k => ENat.natCast_lt_top k)).tsum_eq
    (fun k : ℕ => if j ≤ k then Q () k else 0)).trans ?_
  have h := ENNReal.summable.sum_add_tsum_nat_add' (k := j)
    (f := fun k : ℕ => if j ≤ k then Q () k else 0)
  rw [Finset.sum_eq_zero fun i hi => if_neg (by simpa using hi), zero_add] at h
  rw [← h]
  exact tsum_congr fun i => by rw [if_pos (by omega), add_comm]

/-! ### The mean matrix of the pass chain -/

/-- **One step of the pass chain's mean matrix**: at `(R, j)` it reads the pass entry times the
value at `(R, j + 1)`; any row function of the chain. Here the pass chain is that of the terminal
rule in its natural order. -/
theorem meanMatrix_smul_passChainRule
    (P : ∀ r, (choiceChain natProductionEnumeration).Production r → ℝ≥0∞)
    (f : natProductionEnumeration.ChainRule → ℝ≥0∞) (j : ℕ) :
    ((choiceChain natProductionEnumeration).meanMatrix P • f) (passChainRule j) =
      P (passChainRule j) (chainPass j) * f (passChainRule (j + 1)) := by
  classical
  have hK : ∀ s, (choiceChain natProductionEnumeration).meanMatrix P (passChainRule j) s =
      if s = passChainRule (j + 1) then P (passChainRule j) (chainPass j) else 0 := by
    intro s
    rw [meanMatrix_apply]
    have key : ∀ g : Option {_u : Unit // ((j + 1 : ℕ) : ℕ∞) < (⊤ : ℕ∞)} → ℝ≥0∞,
        ∑' p, g p = g none + ∑' u, g (some u) := fun g => by
      rw [tsum_fintype, Fintype.sum_option, tsum_fintype]
    refine (key _).trans ?_
    rw [tsum_eq_single ⟨(), ENat.natCast_lt_top (j + 1)⟩ fun u hu => (hu (Subtype.ext rfl)).elim]
    by_cases h : s = passChainRule (j + 1)
    · subst h
      simp [choiceChain, chainPass, passChainRule]
      rfl
    · rw [if_neg h]
      have h' : (⟨(), j + 1, ENat.natCast_lt_top (j + 1)⟩ : natProductionEnumeration.ChainRule) ≠ s
          :=
        Ne.symm h
      simp only [choiceChain, Finsupp.single_apply, Finsupp.mapDomain_zero, Finsupp.coe_zero,
        Pi.zero_apply, CharP.cast_eq_zero, mul_zero, Nat.cast_ite, Nat.cast_one, mul_ite, mul_one,
        zero_add, ite_eq_right_iff]
      exact fun h'' => absurd h'' h'
  rw [NonnegKernel.smul_apply]
  simp_rw [hK, ite_mul, zero_mul]
  rw [tsum_ite_eq]

/-- **The `n`-step mean matrix of the pass chain** moves `(R, j)` to `(R, j + n)` with the product
of the `n` pass entries; any row function of the chain. Here the pass chain is that of the terminal
rule in its natural order. -/
theorem meanMatrix_pow_smul_passChainRule
    (P : ∀ r, (choiceChain natProductionEnumeration).Production r → ℝ≥0∞)
    (f : natProductionEnumeration.ChainRule → ℝ≥0∞) (n j : ℕ) :
    ((choiceChain natProductionEnumeration).meanMatrix P ^ n • f) (passChainRule j) =
      (∏ i ∈ Finset.range n, P (passChainRule (j + i)) (chainPass (j + i))) *
        f (passChainRule (j + n)) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [(NonnegKernel.pow_succ_smul _ n f).2, meanMatrix_smul_passChainRule, ih,
      Finset.prod_range_succ', ← mul_assoc, mul_comm (P _ _)]
    simp only [show j + 1 + n = j + (n + 1) by omega]
    congr 2
    exact Finset.prod_congr rfl fun i _ => by rw [show j + 1 + i = j + (i + 1) by omega]

/-- A series over the two productions of a pass chain rule: the choice and the pass. Here the pass
chain is that of the terminal rule in its natural order. -/
theorem tsum_production_passChainRule (j : ℕ)
    (f : (choiceChain natProductionEnumeration).Production (passChainRule j) → ℝ≥0∞) :
    ∑' p, f p = f none + f (chainPass j) := by
  classical
  have key : ∀ g : Option {_u : Unit // ((j + 1 : ℕ) : ℕ∞) < (⊤ : ℕ∞)} → ℝ≥0∞,
      ∑' p, g p = g none + ∑' u, g (some u) := fun g => by
    rw [tsum_fintype, Fintype.sum_option, tsum_fintype]
  refine (key f).trans ?_
  rw [tsum_eq_single ⟨(), ENat.natCast_lt_top (j + 1)⟩ fun u hu => (hu (Subtype.ext rfl)).elim]
  rfl

/-! ### The expected charge at the head of the pass chain -/

section Carried

variable {Q : terminalSkeleton.ProperLaw} (hQ : IsPositiveLaw Q)

include hQ in
/-- The tails of a strictly positive proper law of the terminal rule, in its natural order, are
positive and finite. -/
theorem rowTail_pos_ne_top (j : ℕ) :
    0 < rowTail natProductionEnumeration Q.rows () j ∧ rowTail natProductionEnumeration Q.rows () j
        ≠ ⊤ :=
  ⟨rowTail_pos natProductionEnumeration hQ () (ENat.natCast_lt_top j),
    ne_top_of_le_ne_top ENNReal.one_ne_top (rowTail_le_one natProductionEnumeration Q () j)⟩

/-- The head tail of a proper law of the terminal rule, in its natural order, is one. -/
theorem rowTail_zero (Q : terminalSkeleton.ProperLaw) : rowTail natProductionEnumeration Q.rows () 0
    = 1 := by
  rw [rowTail_natProductionEnumeration]
  simp

include hQ in
/-- **The pass entries telescope**: the product of the first `n` pass entries of the carried law is
the tail `T_n`. Here `T` are the tails of `Q`, a strictly positive probability law on the
productions of the terminal rule, and the pass chain is that of the rule in its natural order. -/
theorem prod_chainRows_chainPass (n : ℕ) :
    ∏ i ∈ Finset.range n, chainRows natProductionEnumeration Q.rows (passChainRule i) (chainPass i)
        =
      rowTail natProductionEnumeration Q.rows () n := by
  induction n with
  | zero => simp [rowTail_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    obtain ⟨h0, htop⟩ := rowTail_pos_ne_top hQ n
    exact ENNReal.mul_div_cancel h0.ne' htop

include hQ in
/-- **The expected charge at the head of the pass chain** of the law carried from a strictly
positive proper law `Q` of the terminal rule, at any charge `γ` of the rule and any pass charges
`c`: `Σ_j (Q(a_{j+1})·γ(a_{j+1}) + T_{j+1}·c_j)`, `T` the tails of `Q`. Here the pass chain is that
of the terminal rule in its natural order. -/
theorem expectedCharge_passChain (γ : ∀ R, terminalSkeleton.Production R → ℝ≥0)
    (c : natProductionEnumeration.ChainRule → ℝ≥0) :
    (choiceChain natProductionEnumeration).expectedCharge (chainCharge natProductionEnumeration
        γ c)
        (chainLaw natProductionEnumeration hQ).rows (passChainRule 0) =
      ∑' j, (Q.rows () j * γ () j +
        rowTail natProductionEnumeration Q.rows () (j + 1) * c (passChainRule j)) := by
  rw [expectedCharge, NonnegKernel.potential_apply]
  refine tsum_congr fun n => ?_
  rw [meanMatrix_pow_smul_passChainRule, chainLaw_rows,
    Finset.prod_congr rfl fun i _ => by rw [Nat.zero_add], Nat.zero_add,
    prod_chainRows_chainPass hQ, chargePerNode_apply, tsum_production_passChainRule]
  obtain ⟨h0, htop⟩ := rowTail_pos_ne_top hQ n
  change rowTail natProductionEnumeration Q.rows () n *
      (Q.rows () n / rowTail natProductionEnumeration Q.rows () n * γ () n +
        rowTail natProductionEnumeration Q.rows () (n + 1) / rowTail natProductionEnumeration Q.rows
            () n *
          c (passChainRule n)) = _
  rw [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.mul_div_cancel h0.ne' htop,
    ENNReal.mul_div_cancel h0.ne' htop]

include hQ in
/-- **At the unit charge with one step per pass**, the expected charge at the head of the pass chain
is `Σ_j (j + 1)·Q(a_{j+1})`: the production `a_{j+1}` gains `j` steps. Here `Q` is a strictly
positive probability law on the productions of the terminal rule, and the pass chain is that of the
rule in its natural order. -/
theorem expectedCharge_passChain_unit :
    (choiceChain natProductionEnumeration).expectedCharge
        (chainCharge natProductionEnumeration terminalSkeleton.unitCharge 1)
        (chainLaw natProductionEnumeration hQ).rows (passChainRule 0) =
      ∑' j : ℕ, ((j : ℝ≥0∞) + 1) * Q.rows () j := by
  rw [expectedCharge_passChain hQ]
  simp only [unitCharge, Pi.one_apply, ENNReal.coe_one, mul_one]
  have hT : ∀ j, rowTail natProductionEnumeration Q.rows () j = ∑' i, Q.rows () (j + i) :=
    rowTail_natProductionEnumeration Q.rows
  calc ∑' j, (Q.rows () j + rowTail natProductionEnumeration Q.rows () (j + 1))
      = ∑' j, ∑' i, Q.rows () (j + i) :=
        tsum_congr fun j =>
          (rowTail_eq_add natProductionEnumeration Q.rows () (ENat.natCast_lt_top j)).symm.trans (hT
              j)
    _ = ∑' j : ℕ, ((j : ℝ≥0∞) + 1) * Q.rows () j := ENNReal.tsum_tsum_add _

end Carried

/-! ### The inverse-square law -/

/-- **The inverse-square masses** `6/(π²k²)` of the production `a_k`, `k = j + 1`. -/
def baselMass (j : ℕ) : ℝ := 6 / (π ^ 2 * ((j : ℝ) + 1) ^ 2)

theorem baselMass_pos (j : ℕ) : 0 < baselMass j := by
  unfold baselMass
  positivity

/-- **The inverse-square masses sum to one** (the Basel problem, `Σ_k 1/k² = π²/6`). -/
theorem hasSum_baselMass : HasSum baselMass 1 := by
  have h1 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add,
    Nat.cast_one] at h1
  have h2 := h1.mul_left (6 / π ^ 2)
  have hπ : π ^ 2 ≠ 0 := by positivity
  rw [show 6 / π ^ 2 * (π ^ 2 / 6) = (1 : ℝ) by field_simp] at h2
  have he : baselMass = fun j : ℕ => 6 / π ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
    funext j
    unfold baselMass
    field_simp
  rw [he]
  exact h2

/-- **The inverse-square law** `Q(a_k) = 6/(π²k²)` on the terminal rule. -/
def baselLaw : terminalSkeleton.ProperLaw :=
  ⟨fun _ => ⟨fun j : ℕ => ENNReal.ofReal (baselMass j), by
    refine ENNReal.summable.hasSum_iff.mpr ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (baselMass_pos j).le)
      hasSum_baselMass.summable, hasSum_baselMass.tsum_eq, ENNReal.ofReal_one]⟩⟩

theorem baselLaw_rows (R : Unit) (j : ℕ) :
    baselLaw.rows R j = ENNReal.ofReal (baselMass j) := rfl

theorem isPositiveLaw_baselLaw : IsPositiveLaw baselLaw := fun _ j =>
  ENNReal.ofReal_pos.2 (baselMass_pos j)

/-- **On the row the inverse-square law is a share profile**: strictly positive, of total one. -/
theorem isShareProfile_baselLaw : terminalSkeleton.IsShareProfile baselLaw.rows :=
  ⟨fun R j => ⟨isPositiveLaw_baselLaw R j, ENNReal.ofReal_ne_top⟩, fun R => baselLaw.tsum_rows R⟩

/-- **On the row the inverse-square law has expected charge one** at the unit charge. -/
theorem expectedCharge_unitCharge_baselLaw :
    terminalSkeleton.expectedCharge terminalSkeleton.unitCharge baselLaw.rows () = 1 := by
  rw [expectedCharge_unitCharge, expectedSize_of_isTerminal (fun _ => rfl)]

/-- **On the row the inverse-square law is its own pricing output** at the unit charge and the
share profile equal to it. -/
theorem pricingOutput_baselLaw :
    terminalSkeleton.pricingOutput terminalSkeleton.unitCharge baselLaw.rows
        (terminalSkeleton.chargedLfp terminalSkeleton.unitCharge baselLaw.rows) = baselLaw.rows
            := by
  funext R j
  exact pricingOutput_of_isTerminal (fun _ => rfl) baselLaw j

/-- `Σ_j (j + 1)·Q(a_{j+1}) = (6/π²)·Σ_k 1/k = ∞` for the inverse-square law. -/
theorem tsum_succ_mul_baselLaw :
    ∑' j : ℕ, ((j : ℝ≥0∞) + 1) * baselLaw.rows () j = ⊤ := by
  have hterm : ∀ j : ℕ, ((j : ℝ≥0∞) + 1) * baselLaw.rows () j =
      ENNReal.ofReal (6 / π ^ 2 * (1 / ((j : ℝ) + 1))) := fun j => by
    rw [baselLaw_rows, show ((j : ℝ≥0∞) + 1) = ENNReal.ofReal ((j : ℝ) + 1) by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one], ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold baselMass
    have : (j : ℝ) + 1 ≠ 0 := by positivity
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
  simp_rw [hterm]
  by_contra h
  have hs := (tsum_ofReal_ne_top_iff fun j => by positivity).1 h
  have hs' : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) := by
    have hπ : π ≠ 0 := Real.pi_ne_zero
    refine (summable_congr fun j : ℕ => ?_).1 (hs.mul_left (π ^ 2 / 6))
    field_simp
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
  simpa using hs'

/-! ### The pass chain of the inverse-square law -/

/-- **The pass chain's charge**: the unit charge on the original productions and one step per
pass. -/
abbrev passChainCharge : ∀ r, (choiceChain natProductionEnumeration).Production r → ℝ≥0 :=
  chainCharge natProductionEnumeration terminalSkeleton.unitCharge 1

/-- **The pass chain's charge keeps the floor one.** Here the charge is `passChainCharge`, on the
pass chain of the terminal rule in its natural order. -/
theorem hasChargeFloor_passChainCharge :
    (choiceChain natProductionEnumeration).HasChargeFloor passChainCharge :=
  ⟨1, one_pos, fun r p => by cases p <;> simp [chainCharge, unitCharge]⟩

/-- **The carried inverse-square law has infinite expected charge** at the head of the pass chain.
Here the charge is `passChainCharge`: the unit charge on the productions of the rule and one step
per pass. The pass chain is that of the terminal rule in its natural order. -/
theorem expectedCharge_passChain_baselLaw :
    (choiceChain natProductionEnumeration).expectedCharge passChainCharge
      (chainLaw natProductionEnumeration isPositiveLaw_baselLaw).rows (passChainRule 0) = ⊤ := by
  rw [expectedCharge_passChain_unit, tsum_succ_mul_baselLaw]

/-- **The carried inverse-square law lies outside the laws of finite expected charge** of the pass
chain. Here the charge is `passChainCharge`: the unit charge on the productions of the rule and one
step per pass. The pass chain is that of the terminal rule in its natural order. -/
theorem chainLaw_baselLaw_notMem_lawsOfFiniteExpectedCharge :
    chainLaw natProductionEnumeration isPositiveLaw_baselLaw ∉
      (choiceChain natProductionEnumeration).lawsOfFiniteExpectedCharge passChainCharge :=
  fun h => h.2 (passChainRule 0) expectedCharge_passChain_baselLaw

/-- **No share profile of the pass chain prices the carried inverse-square law**: at every share
profile of total at most one at every rule and every solved charge, the pricing output differs from
it. Here the charge is `passChainCharge`: the unit charge on the productions of the rule and one
step per pass. The pass chain is that of the terminal rule in its natural order. -/
theorem pricingOutput_ne_chainLaw_baselLaw
    {m : ∀ r, (choiceChain natProductionEnumeration).Production r → ℝ≥0∞}
    {x : natProductionEnumeration.ChainRule → ℝ≥0∞}
    (hx : (choiceChain natProductionEnumeration).IsSolvedCharge passChainCharge m x)
    (hm : ∀ r, (choiceChain natProductionEnumeration).shareScale m r ≤ 1) :
    (choiceChain natProductionEnumeration).pricingOutput passChainCharge m x ≠
      (chainLaw natProductionEnumeration isPositiveLaw_baselLaw).rows := by
  intro h
  have hle := hx.expectedCharge_pricingOutput_le hm (passChainRule 0)
  rw [h, expectedCharge_passChain_baselLaw, top_le_iff] at hle
  exact hx.ne_top _ hle

/-- **Grouping a heavy rule can leave the laws of finite expected charge.** On the terminal rule
`R → a_1 | a_2 | …`, the inverse-square law `Q(a_k) = 6/(π²k²)` is a share profile of the rule,
has expected charge one there at the unit charge, and is its own pricing output at the share
profile equal to it; on its natural choice chain, charged one step per pass, the charge keeps the
floor one, but the carried law has infinite expected charge at the head of the pass chain, lies
outside the laws of finite expected charge, and no share profile of total at most one prices it at
any solved charge. -/
theorem passChain_expectedCharge_eq_top :
    terminalSkeleton.IsShareProfile baselLaw.rows ∧
      terminalSkeleton.expectedCharge terminalSkeleton.unitCharge baselLaw.rows () = 1 ∧
      terminalSkeleton.pricingOutput terminalSkeleton.unitCharge baselLaw.rows
          (terminalSkeleton.chargedLfp terminalSkeleton.unitCharge baselLaw.rows) =
        baselLaw.rows ∧
      (choiceChain natProductionEnumeration).HasChargeFloor passChainCharge ∧
      (choiceChain natProductionEnumeration).expectedCharge passChainCharge
          (chainLaw natProductionEnumeration isPositiveLaw_baselLaw).rows (passChainRule 0) = ⊤ ∧
      chainLaw natProductionEnumeration isPositiveLaw_baselLaw ∉
        (choiceChain natProductionEnumeration).lawsOfFiniteExpectedCharge passChainCharge ∧
      ∀ {m : ∀ r, (choiceChain natProductionEnumeration).Production r → ℝ≥0∞}
        {x : natProductionEnumeration.ChainRule → ℝ≥0∞},
        (choiceChain natProductionEnumeration).IsSolvedCharge passChainCharge m x →
        (∀ r, (choiceChain natProductionEnumeration).shareScale m r ≤ 1) →
        (choiceChain natProductionEnumeration).pricingOutput passChainCharge m x ≠
          (chainLaw natProductionEnumeration isPositiveLaw_baselLaw).rows :=
  ⟨isShareProfile_baselLaw, expectedCharge_unitCharge_baselLaw, pricingOutput_baselLaw,
    hasChargeFloor_passChainCharge, expectedCharge_passChain_baselLaw,
    chainLaw_baselLaw_notMem_lawsOfFiniteExpectedCharge,
    fun hx hm => pricingOutput_ne_chainLaw_baselLaw hx hm⟩

/-! ### An infinite divergence at one rule visited once -/

/-- **The inverse-square law has finite entropy** on the rule. -/
theorem tsum_negMulLog_baselLaw_ne_top :
    ∑' j, ENNReal.ofReal (Real.negMulLog (baselLaw.rows () j).toReal) ≠ ⊤ := by
  simp_rw [baselLaw_rows, ENNReal.toReal_ofReal (baselMass_pos _).le]
  refine (tsum_ofReal_ne_top_iff fun j =>
    Real.negMulLog_nonneg (baselMass_pos j).le ?_).2 ?_
  · rw [← hasSum_baselMass.tsum_eq]
    exact hasSum_baselMass.summable.le_tsum j fun i _ => (baselMass_pos i).le
  have hs : Summable fun j : ℕ => 4 * ((((j + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ))⁻¹ :=
    ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 (by norm_num))).mul_left 4
  refine Summable.of_nonneg_of_le (fun j => Real.negMulLog_nonneg (baselMass_pos j).le ?_)
    (fun j => ?_) hs
  · rw [← hasSum_baselMass.tsum_eq]
    exact hasSum_baselMass.summable.le_tsum j fun i _ => (baselMass_pos i).le
  refine (Real.negMulLog_le_four_mul_rpow (baselMass_pos j)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hle : baselMass j ≤ (((j : ℝ) + 1) ^ 2)⁻¹ := by
    unfold baselMass
    have hπ : (6 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [pow_pos hj 2]
  calc baselMass j ^ (3 / 4 : ℝ) ≤ ((((j : ℝ) + 1) ^ 2)⁻¹) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (baselMass_pos j).le hle (by norm_num)
    _ = ((((j + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hj.le]
        norm_num

/-- **The row divergence of the inverse-square law from the halving law is infinite**:
`Σ_k Q(a_k) ln(Q(a_k)/2^{−k}) = ∞`, both laws strictly positive and proper on the row; the
inverse-square law has finite entropy but infinite cross-reading `ln 2·Σ_k k·Q(a_k)`. -/
theorem discDiv_baselLaw_halvingLaw :
    InformationTheory.discDiv (baselLaw.rows ())
      (FamilyOfALawWitness.halvingLaw.rows ()) = ⊤ := by
  have h := InformationTheory.discDiv_add_tsum_negMulLog (baselLaw.rows ())
    (FamilyOfALawWitness.halvingLaw.rows ()) (baselLaw.tsum_rows ())
    (FamilyOfALawWitness.halvingLaw.tsum_rows ()) fun j _ => by
      rw [FamilyOfALawWitness.halvingLaw_rows]; simp
  have hC : ∑' j, baselLaw.rows () j * ENNReal.ofReal
      (-Real.log (FamilyOfALawWitness.halvingLaw.rows () j).toReal) = ⊤ := by
    have hterm : ∀ j : ℕ, baselLaw.rows () j * ENNReal.ofReal
        (-Real.log (FamilyOfALawWitness.halvingLaw.rows () j).toReal) =
        ENNReal.ofReal (Real.log 2) * (((j : ℝ≥0∞) + 1) * baselLaw.rows () j) := fun j => by
      rw [FamilyOfALawWitness.halvingLaw_rows, ENNReal.toReal_pow, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, Real.log_pow, Real.log_inv, mul_neg, neg_neg,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      push_cast
      ring
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, tsum_succ_mul_baselLaw,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne']
  rw [hC] at h
  exact (ENNReal.add_eq_top.1 h).resolve_right tsum_negMulLog_baselLaw_ne_top

/-- **The visit-weighted divergence can be `+∞` at one rule visited once.** On the terminal rule,
whose derivations are its productions and visit the rule once, the divergence of the
inverse-square law from the halving law, read on derivations, is `∞`. -/
theorem discDiv_derivMass_baselLaw_halvingLaw :
    InformationTheory.discDiv (terminalSkeleton.derivMass baselLaw.rows (R := ()))
      (terminalSkeleton.derivMass FamilyOfALawWitness.halvingLaw.rows (R := ())) = ⊤ := by
  rw [← discDiv_baselLaw_halvingLaw, InformationTheory.discDiv, InformationTheory.discDiv,
    ← (derivationEquivOfIsTerminal (G := terminalSkeleton) (fun _ => rfl)).symm.tsum_eq]
  refine tsum_congr fun j => ?_
  rw [derivMass_of_isTerminal (fun _ => rfl), derivMass_of_isTerminal (fun _ => rfl),
    Equiv.apply_symm_apply]

end HeavyTerminalProductionsWitness

end CountableSkeleton

end PricedGrammars

end
