/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairSkeleton
import PricedGrammars.Countable.FiniteRuleChart
import PricedGrammars.Countable.FiniteRuleFloor

/-!
# Shares on the returnable pairs reach every chain whose pair law has finite expected charge

On the skeleton of returnable pairs of a recursive Markov chain the pair law is a proper law, so the
chart applies to it. Let the charge have a floor and let the expected charge of the run from `v`,
given that it returns by `x`, be finite at every returnable pair `(v, x)`; it is when the returning
runs from every vertex have finite expected charge. Then the pair law is the pricing output of
exactly one share profile among the exact ones, and the solved charge of a pair `(v, x)` is that
expected charge.

## Main definitions

* `RecursiveMarkovChain.pairCharge` — a charge of the chain's steps, read on the returnable pairs.
* `RecursiveMarkovChain.returningCharge` — the expected charge of the returning runs from a vertex.

## Main results

* `RecursiveMarkovChain.existsUnique_shares_chart_eq_pairLaw` — the shares that price the pair law,
  and their solved charge, at a charge with a floor at which the pair law has finite expected charge
  at every returnable pair.
* `RecursiveMarkovChain.hasFiniteExpectedCharge_pairLaw` — it has when the returning runs from every
  vertex have finite expected charge.
* `RecursiveMarkovChain.existsUnique_shares_chart_eq_pairLaw_of_finite` — at finitely many vertices
  every share profile is exact, and a floor at every pair is enough.
* `RecursiveMarkovChain.bijOn_chart_returnPairSkeleton`,
  `RecursiveMarkovChain.bijOn_chart_returnPairSkeleton_of_finite` — at a charge with a floor, the
  chart is a bijection from the exact share profiles onto the strictly positive laws of finite
  expected charge on the skeleton; at finitely many vertices and a per-rule charge floor, from all
  share profiles.
* `RecursiveMarkovChain.expectedCharge_pairLaw` — the expected charge of the pair law from `(v, x)`.

## Modeling decisions

* The charge is general, on the productions at the pairs; `RecursiveMarkovChain.pairCharge` is the
  case of a charge of the chain's own steps, which does not see the outlet.
* The chain itself need not return with probability one: `returningCharge` counts the runs that
  return, and a run that does not return contributes nothing to it.
* A share profile is *exact* when the harmonic part of its solved charge vanishes
  (`CountableSkeleton.IsExactProfile`); at finitely many vertices every share profile is exact.

## Scope

Which laws on the skeleton are the pair law of a chain is not treated here, nor is the row of the
return probabilities from a start, which the pair law does not hold.

## Tags

recursive Markov chain, returnable pair, pair law, share profile, chart, expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Countable V]

/-! ### The charge of a chain, read on the returnable pairs -/

variable (𝔠) in
/-- The **charge of a chain read on its returnable pairs**: a production at `(v, x)` is charged as
the step the vertex `v` takes, whatever the outlet `x`. -/
def pairCharge (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) (r : 𝔠.ReturnPair)
    (p : 𝔠.returnPairSkeleton.Production r) : ℝ≥0 :=
  if hv : 𝔠.kind r.1.1 = .ordinary then
    match p with
    | ⟨some w, hw⟩ => γ r.1.1 ⟨w, hw.isVertexStep hv⟩
    | ⟨none, hn⟩ => absurd (show 𝔠.kind r.1.1 = .outlet from hn) (by rw [hv]; exact nofun)
  else γ r.1.1 ⟨r.1.1, Or.inr ⟨hv, rfl⟩⟩

theorem exists_pairCharge_eq (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) (r : 𝔠.ReturnPair)
    (p : 𝔠.returnPairSkeleton.Production r) : ∃ q, 𝔠.pairCharge γ r p = γ r.1.1 q := by
  unfold pairCharge
  split_ifs with hv
  · obtain ⟨s, hs⟩ := p
    cases s with
    | none => exact absurd (show 𝔠.kind r.1.1 = .outlet from hs) (by rw [hv]; exact nofun)
    | some w => exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A charge floor of the chain is a charge floor on its returnable pairs. -/
theorem hasChargeFloor_pairCharge {γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0}
    (hγ : 𝔠.vertexSkeleton.HasChargeFloor γ) :
    𝔠.returnPairSkeleton.HasChargeFloor (𝔠.pairCharge γ) := by
  obtain ⟨c, hc, h⟩ := hγ
  refine ⟨c, hc, fun r p => ?_⟩
  obtain ⟨q, hq⟩ := exists_pairCharge_eq γ r p
  rw [hq]
  exact h _ _

/-! ### The expected charge of the returning runs -/

/-- **The expected charge of a returnable pair** under the pair law, as a sum over the derivations
from it: the product of the probabilities of the steps, times the total charge of the derivation,
divided by the probability of returning by the outlet. -/
theorem expectedCharge_pairLaw (γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0)
    (r : 𝔠.ReturnPair) :
    𝔠.returnPairSkeleton.expectedCharge γ 𝔠.pairLaw.rows r =
      (∑' τ : 𝔠.returnPairSkeleton.Derivation r,
        𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable τ * τ.accumulatedCharge γ) /
        𝔠.returnProb r.1.1 r.1.2 := by
  unfold pairLaw
  rw [namedLaw_rows, expectedCharge_extinctionDualRows, extinctionVector_returnWeightTable]
  · exact fun r => by rw [extinctionVector_returnWeightTable]; exact returnProb_ne_zero_iff.2 r.2
  · exact fun r => by rw [extinctionVector_returnWeightTable]; exact returnProb_ne_top _ _

variable (𝔠) in
/-- **The expected charge of the returning runs from `v`**: the sum, over the outlets `x` returnable
from `v`, of the probability of returning by `x` times the expected charge of the run given that it
returns by `x`. -/
def returningCharge (γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0) (v : V) : ℝ≥0∞ :=
  ∑' x : {x // 𝔠.CanReturnBy v x}, 𝔠.returnProb v x.1 *
    𝔠.returnPairSkeleton.expectedCharge γ 𝔠.pairLaw.rows ⟨(v, x.1), x.2⟩

/-- The expected charge of the returning runs is the sum of the total charges of the finished runs,
each multiplied by the product of the probabilities of its steps. -/
theorem returningCharge_eq (γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0) (v : V) :
    𝔠.returningCharge γ v = ∑' x : {x // 𝔠.CanReturnBy v x},
      ∑' τ : 𝔠.returnPairSkeleton.Derivation ⟨(v, x.1), x.2⟩,
        𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable τ * τ.accumulatedCharge γ := by
  refine tsum_congr fun x => ?_
  rw [expectedCharge_pairLaw]
  exact ENNReal.mul_div_cancel (returnProb_ne_zero_iff.2 x.2) (returnProb_ne_top _ _)

/-- If the returning runs from every vertex have finite expected charge, the pair law has finite
expected charge at every returnable pair. -/
theorem hasFiniteExpectedCharge_pairLaw {γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0}
    (h : ∀ v, 𝔠.returningCharge γ v ≠ ⊤) :
    𝔠.returnPairSkeleton.HasFiniteExpectedCharge γ 𝔠.pairLaw.rows := by
  rintro ⟨⟨v, x⟩, hx⟩ htop
  refine h v (top_le_iff.1 (le_trans (le_of_eq ?_) (ENNReal.le_tsum ⟨x, hx⟩)))
  rw [htop, ENNReal.mul_top (returnProb_ne_zero_iff.2 hx)]

/-! ### The chart -/

/-- **Shares are coordinates on the laws of finite expected charge**: at every chain, with any
number of outlets, and at every charge with a charge floor on its skeleton of returnable pairs, the
pricing is a bijection from the exact share profiles onto the strictly positive laws of finite
expected charge. -/
theorem bijOn_chart_returnPairSkeleton {γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0}
    (hγ : 𝔠.returnPairSkeleton.HasChargeFloor γ) :
    Set.BijOn (𝔠.returnPairSkeleton.chart γ)
      {sp | 𝔠.returnPairSkeleton.IsShareProfile sp ∧ 𝔠.returnPairSkeleton.IsExactProfile γ sp}
      (ProperLaw.rows '' 𝔠.returnPairSkeleton.lawsOfFiniteExpectedCharge γ) :=
  bijOn_chart productive_returnPairSkeleton hγ

/-- **At finitely many vertices** every share profile is a coordinate: at every charge with a
per-rule charge floor the pricing is a bijection from the share profiles on the returnable pairs
onto the strictly positive laws of finite expected charge. -/
theorem bijOn_chart_returnPairSkeleton_of_finite [Finite V]
    {γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0}
    (hγ : 𝔠.returnPairSkeleton.HasPerRuleChargeFloor γ) :
    Set.BijOn (𝔠.returnPairSkeleton.chart γ) {sp | 𝔠.returnPairSkeleton.IsShareProfile sp}
      (ProperLaw.rows '' 𝔠.returnPairSkeleton.lawsOfFiniteExpectedCharge γ) :=
  bijOn_chart_lawsOfFiniteExpectedCharge_of_finite productive_returnPairSkeleton hγ

/-- **Every chain whose pair law has finite expected charge is priced**: at every charge with a
charge floor on the returnable pairs, if the pair law has finite expected charge at every returnable
pair, exactly one exact share profile prices the pair law, and its solved charge at `(v, x)` is the
expected charge of the run from `v` given that it returns by `x`
(`RecursiveMarkovChain.setLIntegral_returnCharge_div`). The hypothesis holds when the returning runs
from every vertex have finite expected charge
(`RecursiveMarkovChain.hasFiniteExpectedCharge_pairLaw`). -/
theorem existsUnique_shares_chart_eq_pairLaw
    {γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0}
    (hγ : 𝔠.returnPairSkeleton.HasChargeFloor γ)
    (h : 𝔠.returnPairSkeleton.HasFiniteExpectedCharge γ 𝔠.pairLaw.rows) :
    (∃! sp, (𝔠.returnPairSkeleton.IsShareProfile sp ∧ 𝔠.returnPairSkeleton.IsExactProfile γ sp) ∧
      𝔠.returnPairSkeleton.chart γ sp = 𝔠.pairLaw.rows) ∧
    ∀ sp, 𝔠.returnPairSkeleton.IsShareProfile sp → 𝔠.returnPairSkeleton.IsExactProfile γ sp →
      𝔠.returnPairSkeleton.chart γ sp = 𝔠.pairLaw.rows →
        𝔠.returnPairSkeleton.chargedLfp γ sp =
          𝔠.returnPairSkeleton.expectedCharge γ 𝔠.pairLaw.rows := by
  have hB := bijOn_chart_returnPairSkeleton hγ
  have hmem : 𝔠.pairLaw.rows ∈
      ProperLaw.rows '' 𝔠.returnPairSkeleton.lawsOfFiniteExpectedCharge γ :=
    ⟨_, ⟨isPositiveLaw_pairLaw, h⟩, rfl⟩
  constructor
  · obtain ⟨sp, hsp, heq⟩ := hB.surjOn hmem
    exact ⟨sp, ⟨hsp, heq⟩, fun sp' ⟨h', heq'⟩ => hB.injOn h' hsp (heq'.trans heq.symm)⟩
  · intro sp h1 h2 h3
    have h4 := chartInv_eq_of_isExactProfile productive_returnPairSkeleton hγ h1 h2 h3
    rw [← h4, chargedLfp_chartInv hγ h]

/-- **At finitely many vertices** exactly one share profile on the returnable pairs prices the pair
law, at every charge with a per-rule charge floor at which the pair law has finite expected charge
at every returnable pair; it is exact, and its solved charge is the expected charge of the pair law.
-/
theorem existsUnique_shares_chart_eq_pairLaw_of_finite [Finite V]
    {γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0}
    (hγ : 𝔠.returnPairSkeleton.HasPerRuleChargeFloor γ)
    (h : 𝔠.returnPairSkeleton.HasFiniteExpectedCharge γ 𝔠.pairLaw.rows) :
    (∃! sp, 𝔠.returnPairSkeleton.IsShareProfile sp ∧
      𝔠.returnPairSkeleton.chart γ sp = 𝔠.pairLaw.rows) ∧
    ∀ sp, 𝔠.returnPairSkeleton.IsShareProfile sp →
      𝔠.returnPairSkeleton.chart γ sp = 𝔠.pairLaw.rows →
        𝔠.returnPairSkeleton.IsExactProfile γ sp ∧ 𝔠.returnPairSkeleton.chargedLfp γ sp =
          𝔠.returnPairSkeleton.expectedCharge γ 𝔠.pairLaw.rows := by
  have hB := bijOn_chart_returnPairSkeleton_of_finite hγ
  obtain ⟨sp, hsp, heq⟩ := hB.surjOn (a := 𝔠.pairLaw.rows)
    ⟨_, ⟨isPositiveLaw_pairLaw, h⟩, rfl⟩
  have hE := existsUnique_shares_chart_eq_pairLaw hγ.hasChargeFloor_of_finite h
  obtain ⟨sp₀, ⟨⟨h₀, he₀⟩, hc₀⟩, -⟩ := hE.1
  refine ⟨⟨sp, ⟨hsp, heq⟩, fun sp' ⟨h', heq'⟩ => hB.injOn h' hsp (heq'.trans heq.symm)⟩,
    fun sp' h' heq' => ?_⟩
  obtain rfl := hB.injOn h' h₀ (heq'.trans hc₀.symm)
  exact ⟨he₀, hE.2 _ h' he₀ heq'⟩

end RecursiveMarkovChain

end PricedGrammars
