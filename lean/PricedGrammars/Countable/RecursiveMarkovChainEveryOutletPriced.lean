/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.FiniteRuleFloor
public import PricedGrammars.Countable.PricedLawUnderFloor
public import PricedGrammars.Countable.RecursiveMarkovChainEveryOutlet
import PricedGrammars.Classical.NonnegKernel.FosterLyapunov
import PricedGrammars.Countable.RecursiveMarkovChainEveryOutletComparison
import PricedGrammars.Countable.RecursiveMarkovChainOutcomes

/-!
# Every share profile at every outlet prices a recursive program that returns

On a recursive Markov chain in which every call's callee can return by finitely many outlets, the
vertex skeleton at every outlet prices a call as if it ran its callee and then every continuation it
could return to. When that skeleton is productive and the charge has a floor, every share profile on
it has a pricing output, a strictly positive law; read into the chain as its rows at the ordinary
vertices, it gives a recursive program that returns from every vertex with probability one, in
bounded expected charge and expected visits. The share profiles parametrise exactly the strictly
positive laws on that skeleton that finish at finite expected charge, every continuation taken.

## Main results

* `RecursiveMarkovChain.pricedLaw_everyOutlet_returns` — under `RecursiveMarkovChain.FiniteReturns`,
  a productive vertex skeleton at every outlet, a charge with a charge floor and a share profile:
  the priced law is strictly positive, and the chain with its rows, from every vertex `v`, has
  probability of no return zero, outlet probabilities summing to one, expected charge on its
  returning runs at most the solved charge `Γ̄_sp(v)`, and expected visits at most
  `Γ̄_sp(v)/γ_min`; `RecursiveMarkovChain.pricedLaw_everyOutlet_returns_of_finite` — the same at
  finitely many vertices under a per-rule charge floor.
* `RecursiveMarkovChain.everyOutlet_chart_iff` — on a productive vertex skeleton at every outlet
  under a charge floor, a law is the pricing output of a share profile exactly when it is strictly
  positive and of finite expected charge, and the chart is a bijection from the exact share
  profiles.
* `RecursiveMarkovChain.pricedLaw_everyOutlet_returns_tail` — `n` times the probability of
  returning after more than `n` visits is at most `Γ̄_sp(v)/γ_min`.
* `RecursiveMarkovChain.pricedLaw_everyOutlet_visits_le` — the expected number of visits to a
  vertex `w` is at most `Γ̄_sp(v)` over the least charge of a production of `w`.

## Modeling decisions

* **Rows read, never installed.** The chain is `RecursiveMarkovChain.ofVertexLaw` at the priced
  law read on the vertex skeleton: the pricing output at the ordinary vertices, the steps, inlets
  and return vertices of the chain; nothing edits the rows of the chain.
* **The run is read as derivations of the outcome skeleton** (the outcome probabilities and the
  finite derivations from `(v, x)`); that the run on stack configurations returns with probability
  one is `PricedGrammars.RecursiveMarkovChain.stackRun_returnPaths_pricedLaw_everyOutlet`. The
  expected charge of a run charges each visit at the vertex production it takes
  (`RecursiveMarkovChain.everyOutletOutcomeCharge`).
* **At one outlet per routine** the vertex skeleton at every outlet is the vertex skeleton on a
  productive vertex skeleton (`RecursiveMarkovChain.vertexSkeleton_eq_everyOutletSkeleton`), and
  these statements read on the chain's own encoding.

## Scope

* Formed only under `RecursiveMarkovChain.FiniteReturns`; a call whose callee can return by
  infinitely many outlets has no finite reference multiset, and the statement is not posed there.
* Productivity of the skeleton at every outlet is assumed, as for a finite solved charge; no
  statement is made on a chain whose skeleton at every outlet is not productive.
* The charge floor is assumed (a per-rule floor at finitely many vertices); whether it can be
  dropped is not settled here.
* Which returning chains are reached by a share profile at every outlet beyond those of finite
  expected charge there is not addressed here.

## Tags

recursive Markov chain, every outlet, share profile, pricing output, priced law, returning,
expected charge, chart
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}

/-- **Every share profile at every outlet prices a recursive program that returns.** Let every
call's callee return by finitely many outlets, the vertex skeleton at every outlet be productive,
`γ` a charge on it with a charge floor and `sp` a share profile on it. The priced law is strictly
positive, and the chain whose rows are its rows, from every vertex `v`: returns with probability
one; carries along its returning runs an expected charge (each visit at the charge of the vertex
production it takes) at most the solved charge `Γ̄_sp(v)`; and makes at most `Γ̄_sp(v)/γ_min`
expected visits. -/
theorem pricedLaw_everyOutlet_returns (h𝔣 : 𝔠.FiniteReturns)
    (hP : (𝔠.everyOutletSkeleton h𝔣).Productive)
    {γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0}
    (hfl : (𝔠.everyOutletSkeleton h𝔣).HasChargeFloor γ)
    {sp : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0∞}
    (hsp : (𝔠.everyOutletSkeleton h𝔣).IsShareProfile sp) :
    let h := isSolvedCharge_chargedLfp_of_hasChargeFloor hP hsp hfl
    let 𝔠' := 𝔠.ofVertexLaw (𝔠.everyOutletLawToVertex h𝔣 h.pricedLaw)
    IsPositiveLaw h.pricedLaw ∧
    ∀ v, 𝔠'.outcomeProb (𝔠'.pair v none) = 0 ∧
      ∑' x : 𝔠'.outlets (𝔠'.routine v), 𝔠'.outcomeTotal (𝔠'.pair v (some x.1)) = 1 ∧
      ∑' x : 𝔠'.outlets (𝔠'.routine v),
          ∑' τ : 𝔠'.outcomeSkeleton.Derivation (𝔠'.pair v (some x.1)),
            𝔠'.outcomeSkeleton.derivMass 𝔠'.outcomeTable τ *
              τ.accumulatedCharge (𝔠.everyOutletOutcomeCharge h𝔣 𝔠' γ) ≤
        (𝔠.everyOutletSkeleton h𝔣).chargedLfp γ sp v ∧
      ∑' x : 𝔠'.outlets (𝔠'.routine v),
          ∑' τ : 𝔠'.outcomeSkeleton.Derivation (𝔠'.pair v (some x.1)),
            𝔠'.outcomeSkeleton.derivMass 𝔠'.outcomeTable τ * (τ.nodeCount : ℝ≥0∞) ≤
        (𝔠.everyOutletSkeleton h𝔣).chargedLfp γ sp v /
          (𝔠.everyOutletSkeleton h𝔣).leastCharge γ := by
  intro h 𝔠'
  obtain ⟨hdoor, -, hsize, -, hfin⟩ := safe_pricing_finishing_of_hasChargeFloor hP hsp hfl
  refine ⟨h.isPositiveLaw_pricedLaw hsp.1, fun v => ?_⟩
  have hret : ∑' x : 𝔠'.outlets (𝔠'.routine v), 𝔠'.outcomeTotal (𝔠'.pair v (some x.1)) = 1 := by
    refine le_antisymm (tsum_outcomeTotal_le_one v) ?_
    have hle := extinctionVector_le_tsum_outcomeTotal_everyOutlet h𝔣 h.pricedLaw v
    rwa [h.pricedLaw_rows, hfin, Pi.one_apply] at hle
  refine ⟨?_, hret, ?_, ?_⟩
  · rw [outcomeProb_pair_none, hret, tsub_self]
  · refine (tsum_tsum_derivMass_mul_accumulatedCharge_le_everyOutlet h𝔣 h.pricedLaw γ v).trans ?_
    rw [h.pricedLaw_rows]
    exact hdoor v
  · refine (tsum_tsum_derivMass_mul_nodeCount_le_everyOutlet h𝔣 h.pricedLaw v).trans ?_
    rw [h.pricedLaw_rows]
    exact hsize v

/-- **Every share profile at every outlet prices a recursive program that returns, at finitely many
vertices under a per-rule charge floor**: the statement
`RecursiveMarkovChain.pricedLaw_everyOutlet_returns` with a positive floor at every vertex in place
of one floor for all. Here every call's callee returns by finitely many outlets, and the vertex
skeleton at every outlet is productive. -/
theorem pricedLaw_everyOutlet_returns_of_finite [Finite V] (h𝔣 : 𝔠.FiniteReturns)
    (hP : (𝔠.everyOutletSkeleton h𝔣).Productive)
    {γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0}
    (hfl : (𝔠.everyOutletSkeleton h𝔣).HasPerRuleChargeFloor γ)
    {sp : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0∞}
    (hsp : (𝔠.everyOutletSkeleton h𝔣).IsShareProfile sp) :
    let h := isSolvedCharge_chargedLfp_of_hasChargeFloor hP hsp
      hfl.hasChargeFloor_of_finite
    let 𝔠' := 𝔠.ofVertexLaw (𝔠.everyOutletLawToVertex h𝔣 h.pricedLaw)
    IsPositiveLaw h.pricedLaw ∧
    ∀ v, 𝔠'.outcomeProb (𝔠'.pair v none) = 0 ∧
      ∑' x : 𝔠'.outlets (𝔠'.routine v), 𝔠'.outcomeTotal (𝔠'.pair v (some x.1)) = 1 ∧
      ∑' x : 𝔠'.outlets (𝔠'.routine v),
          ∑' τ : 𝔠'.outcomeSkeleton.Derivation (𝔠'.pair v (some x.1)),
            𝔠'.outcomeSkeleton.derivMass 𝔠'.outcomeTable τ *
              τ.accumulatedCharge (𝔠.everyOutletOutcomeCharge h𝔣 𝔠' γ) ≤
        (𝔠.everyOutletSkeleton h𝔣).chargedLfp γ sp v ∧
      ∑' x : 𝔠'.outlets (𝔠'.routine v),
          ∑' τ : 𝔠'.outcomeSkeleton.Derivation (𝔠'.pair v (some x.1)),
            𝔠'.outcomeSkeleton.derivMass 𝔠'.outcomeTable τ * (τ.nodeCount : ℝ≥0∞) ≤
        (𝔠.everyOutletSkeleton h𝔣).chargedLfp γ sp v /
          (𝔠.everyOutletSkeleton h𝔣).leastCharge γ :=
  pricedLaw_everyOutlet_returns h𝔣 hP hfl.hasChargeFloor_of_finite hsp

/-- **The share settings at every outlet are exactly the strictly positive programs that finish with
every continuation taken at finite expected charge.** On a productive vertex skeleton at every
outlet, under a charge with a charge floor: a law on it is the pricing output of a share profile
exactly when it is strictly positive and of finite expected charge; and the chart is one to one from
the exact share profiles onto those laws' rows. Here every call has finitely many returnable
outlets. -/
theorem everyOutlet_chart_iff (h𝔣 : 𝔠.FiniteReturns) (hP : (𝔠.everyOutletSkeleton h𝔣).Productive)
    {γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0}
    (hfl : (𝔠.everyOutletSkeleton h𝔣).HasChargeFloor γ) :
    (∀ Q : (𝔠.everyOutletSkeleton h𝔣).ProperLaw,
      (∃ sp, (𝔠.everyOutletSkeleton h𝔣).IsShareProfile sp ∧
        (𝔠.everyOutletSkeleton h𝔣).chart γ sp = Q.rows) ↔
      Q ∈ (𝔠.everyOutletSkeleton h𝔣).lawsOfFiniteExpectedCharge γ) ∧
    Set.BijOn ((𝔠.everyOutletSkeleton h𝔣).chart γ)
      {sp | (𝔠.everyOutletSkeleton h𝔣).IsShareProfile sp ∧
        (𝔠.everyOutletSkeleton h𝔣).IsExactProfile γ sp}
      (ProperLaw.rows '' (𝔠.everyOutletSkeleton h𝔣).lawsOfFiniteExpectedCharge γ) := by
  refine ⟨fun Q => ⟨fun ⟨sp, hsp, hch⟩ => ?_, fun hQ => ?_⟩, bijOn_chart hP hfl⟩
  · have hmem : Q.rows ∈
        ProperLaw.rows '' (𝔠.everyOutletSkeleton h𝔣).lawsOfFiniteExpectedCharge γ :=
      image_chart hP hfl ▸ ⟨sp, hsp, hch⟩
    obtain ⟨Q', hQ', hrows⟩ := hmem
    rwa [← ProperLaw.rows_injective hrows]
  · have hmem : Q.rows ∈ (𝔠.everyOutletSkeleton h𝔣).chart γ '' {m | (𝔠.everyOutletSkeleton
        h𝔣).IsShareProfile m} := (image_chart hP hfl).symm ▸ ⟨Q, hQ, rfl⟩
    obtain ⟨sp, hsp, hch⟩ := hmem
    exact ⟨sp, hsp, hch⟩

/-- **Returning within `n` visits** (Markov's inequality on the expected visits): when every call
has finitely many returnable outlets, the vertex skeleton at every outlet is productive, `γ` has a
charge floor and `sp` is a share profile on it, `n` times the probability that the chain with the
priced rows returns from `v` after more than `n` visits is at most `Γ̄_sp(v)/γ_min`. -/
theorem pricedLaw_everyOutlet_returns_tail (h𝔣 : 𝔠.FiniteReturns)
    (hP : (𝔠.everyOutletSkeleton h𝔣).Productive)
    {γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0}
    (hfl : (𝔠.everyOutletSkeleton h𝔣).HasChargeFloor γ)
    {sp : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0∞}
    (hsp : (𝔠.everyOutletSkeleton h𝔣).IsShareProfile sp) (n : ℕ) (v : V) :
    let h := isSolvedCharge_chargedLfp_of_hasChargeFloor hP hsp hfl
    let 𝔠' := 𝔠.ofVertexLaw (𝔠.everyOutletLawToVertex h𝔣 h.pricedLaw)
    (n : ℝ≥0∞) * ∑' x : 𝔠'.outlets (𝔠'.routine v),
        ∑' τ : 𝔠'.outcomeSkeleton.Derivation (𝔠'.pair v (some x.1)),
          (if n < τ.nodeCount then 𝔠'.outcomeSkeleton.derivMass 𝔠'.outcomeTable τ else 0) ≤
      (𝔠.everyOutletSkeleton h𝔣).chargedLfp γ sp v /
        (𝔠.everyOutletSkeleton h𝔣).leastCharge γ := by
  intro h 𝔠'
  refine le_trans ?_ ((pricedLaw_everyOutlet_returns h𝔣 hP hfl hsp).2 v).2.2.2
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  split_ifs with hn
  · rw [mul_comm]
    exact mul_le_mul' le_rfl (by exact_mod_cast hn.le)
  · simp

open scoped Classical in
/-- **Visiting a given vertex.** When every call has finitely many returnable outlets, the vertex
skeleton at every outlet is productive, `γ` has a charge floor and `sp` is a share profile on it,
the expected number of visits to a vertex `w` along the returning runs of the chain with the priced
rows from `v` is at most `Γ̄_sp(v)` divided by the least charge of a production of `w`. -/
theorem pricedLaw_everyOutlet_visits_le (h𝔣 : 𝔠.FiniteReturns)
    (hP : (𝔠.everyOutletSkeleton h𝔣).Productive)
    {γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0}
    (hfl : (𝔠.everyOutletSkeleton h𝔣).HasChargeFloor γ)
    {sp : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0∞}
    (hsp : (𝔠.everyOutletSkeleton h𝔣).IsShareProfile sp) (w v : V) :
    let h := isSolvedCharge_chargedLfp_of_hasChargeFloor hP hsp hfl
    let 𝔠' := 𝔠.ofVertexLaw (𝔠.everyOutletLawToVertex h𝔣 h.pricedLaw)
    ∑' x : 𝔠'.outlets (𝔠'.routine v),
        ∑' τ : 𝔠'.outcomeSkeleton.Derivation (𝔠'.pair v (some x.1)),
          𝔠'.outcomeSkeleton.derivMass 𝔠'.outcomeTable τ *
            τ.accumulatedCharge (fun R _ => if R.1.1 = w then 1 else 0) ≤
      (𝔠.everyOutletSkeleton h𝔣).chargedLfp γ sp v /
        ⨅ p : (𝔠.everyOutletSkeleton h𝔣).Production w, (γ w p : ℝ≥0∞) := by
  intro h 𝔠'
  obtain ⟨hdoor, -⟩ := safe_pricing_finishing_of_hasChargeFloor hP hsp hfl
  set cw : ℝ≥0∞ := ⨅ p : (𝔠.everyOutletSkeleton h𝔣).Production w, (γ w p : ℝ≥0∞) with hcw
  set γw : ∀ u, (𝔠.everyOutletSkeleton h𝔣).Production u → ℝ≥0 :=
    fun u _ => if u = w then 1 else 0 with hγw
  have hcw0 : cw ≠ 0 := by
    obtain ⟨c, hc0, hc⟩ := hfl
    refine ne_of_gt (lt_of_lt_of_le (ENNReal.coe_pos.mpr hc0) (le_iInf fun p => ?_))
    exact_mod_cast hc w p
  have hcwtop : cw ≠ ⊤ := by
    obtain ⟨p⟩ := (𝔠.everyOutletSkeleton h𝔣).nonempty w
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (iInf_le _ p)
  have hstep := tsum_tsum_derivMass_mul_accumulatedCharge_le_of_le_everyOutlet h𝔣 h.pricedLaw γw
    (fun R _ => if R.1.1 = w then 1 else 0) (fun R p _ => by
      rw [everyOutletOutcomeCharge_ofVertexLaw]) v
  refine hstep.trans ?_
  have hcharge : (𝔠.everyOutletSkeleton h𝔣).chargePerNode γw h.pricedLaw.rows ≤
      fun u => cw⁻¹ * (𝔠.everyOutletSkeleton h𝔣).chargePerNode γ h.pricedLaw.rows u := by
    intro u
    simp only [chargePerNode_apply]
    by_cases hu : u = w
    · subst hu
      simp only [hγw, if_true, ENNReal.coe_one, mul_one, h.pricedLaw.tsum_rows]
      rw [← ENNReal.tsum_mul_left]
      calc (1 : ℝ≥0∞) = cw⁻¹ * (cw * ∑' p, h.pricedLaw.rows u p) := by
            rw [h.pricedLaw.tsum_rows, mul_one, ENNReal.inv_mul_cancel hcw0 hcwtop]
        _ = ∑' p, cw⁻¹ * (h.pricedLaw.rows u p * cw) := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, mul_comm cw]
        _ ≤ _ := ENNReal.tsum_le_tsum fun p => by
            gcongr
            exact iInf_le _ p
    · simp [hγw, hu]
  calc (𝔠.everyOutletSkeleton h𝔣).expectedCharge γw h.pricedLaw.rows v
      ≤ ((𝔠.everyOutletSkeleton h𝔣).meanMatrix h.pricedLaw.rows).potential
          (fun u => cw⁻¹ * (𝔠.everyOutletSkeleton h𝔣).chargePerNode γ h.pricedLaw.rows u) v :=
        NonnegKernel.potential_mono _ hcharge v
    _ = cw⁻¹ * (𝔠.everyOutletSkeleton h𝔣).expectedCharge γ h.pricedLaw.rows v :=
        NonnegKernel.potential_const_mul _ _ _ _
    _ ≤ cw⁻¹ * (𝔠.everyOutletSkeleton h𝔣).chargedLfp γ sp v := by
        gcongr
        rw [h.pricedLaw_rows]
        exact hdoor v
    _ = (𝔠.everyOutletSkeleton h𝔣).chargedLfp γ sp v / cw := by
        rw [div_eq_mul_inv, mul_comm]

end RecursiveMarkovChain

end PricedGrammars
