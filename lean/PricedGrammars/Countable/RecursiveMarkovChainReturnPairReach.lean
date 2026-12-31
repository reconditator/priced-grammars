/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairPrograms
import PricedGrammars.Countable.RecursiveMarkovChainOutcomes
import PricedGrammars.Countable.RecursiveMarkovChainReturnPairChart
import PricedGrammars.Countable.RecursiveMarkovChainReturnTable

/-!
# Which chains the shares on the returnable pairs reach

At a charge with a floor, the pair law of a recursive Markov chain is the pricing output of an exact
share profile on the returnable pairs exactly when it has finite expected charge. In the other
direction, a strictly positive law on the returnable pairs finishes and has a table of return
probabilities that fits it exactly when it is the pair law of a chain with the same steps that
returns with probability one from every vertex.

## Main results

* `RecursiveMarkovChain.exists_shares_chart_eq_pairLaw_iff` — at a charge with a floor, some exact
  share profile prices the pair law iff the pair law has finite expected charge.
* `RecursiveMarkovChain.isFinishing_and_isProgramTable_iff` — a strictly positive law on the
  returnable pairs finishes and satisfies `RecursiveMarkovChain.IsProgramTable` with the table `h`
  iff it is the pair law of a chain with the same steps that returns with probability one from every
  vertex with the return probabilities `h`.

## Modeling decisions

* Finishing is a conclusion of the second statement and not a hypothesis on the law.

## Scope

The vertices are countable; a routine may have any number of outlets. The first statement is at a
general charge with a floor; the second has no charge.

## Tags

recursive Markov chain, returnable pair, pair law, share profile, expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Countable V]

/-- **Which chains the exact share profiles reach**: at every charge with a charge floor on the
returnable pairs, the pair law is the pricing output of an exact share profile iff the expected
charge of the run given that it returns by `x` is finite at every returnable pair `(v, x)`. -/
theorem exists_shares_chart_eq_pairLaw_iff {γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0}
    (hγ : 𝔠.returnPairSkeleton.HasChargeFloor γ) :
    (∃ sp, (𝔠.returnPairSkeleton.IsShareProfile sp ∧ 𝔠.returnPairSkeleton.IsExactProfile γ sp) ∧
      𝔠.returnPairSkeleton.chart γ sp = 𝔠.pairLaw.rows) ↔
      𝔠.returnPairSkeleton.HasFiniteExpectedCharge γ 𝔠.pairLaw.rows := by
  have hB := bijOn_chart_returnPairSkeleton hγ
  constructor
  · rintro ⟨sp, hsp, h⟩
    obtain ⟨Q, hQ, hQe⟩ := hB.mapsTo hsp
    rw [h] at hQe
    rw [← hQe]
    exact hQ.2
  · intro h
    obtain ⟨sp, hsp, he⟩ := hB.surjOn ⟨𝔠.pairLaw, ⟨isPositiveLaw_pairLaw, h⟩, rfl⟩
    exact ⟨sp, hsp, he⟩

open scoped Classical in
/-- **A law that is the pair law of a chain finishes**: if the rows of `P` are the rows of the
pair law of a chain with the steps of `𝔠`, then `P` finishes from every returnable pair. -/
theorem isFinishing_of_forall_eq_pairProb {𝔡 : RecursiveMarkovChain V Rt} (hS : SameSteps 𝔠 𝔡)
    {P : 𝔠.returnPairSkeleton.ProperLaw}
    (hP : ∀ v x (hx : 𝔠.CanReturnBy v x) s (hs : 𝔠.IsReturnStep v x s),
      P.rows ⟨(v, x), hx⟩ (returnStep hx s hs) = 𝔡.pairProb v x s) :
    𝔠.returnPairSkeleton.IsFinishing P.rows := by
  set e := 𝔠.returnPairSkeleton.extinctionVector P.rows with he
  have hfix : 𝔠.returnPairSkeleton.generatingMap P.rows e = e := generatingMap_extinctionVector _
  set E : V × V → ℝ≥0∞ := fun q => if h : 𝔠.CanReturnBy q.1 q.2 then e ⟨q, h⟩ else 0 with hE
  have hEe : (fun q : 𝔠.ReturnPair => E q.1) = e := funext fun q => dif_pos q.2
  have hrow : ∀ v x w, 𝔠.CanReturnBy v x → 𝔠.IsReturnStep v x (some w) →
      rowAt P.rows v x (some w) = 𝔡.pairProb v x (some w) := fun v x w hx hs => by
    rw [rowAt_of_isReturnStep P.rows hx hs, hP]
  have hstep : ∀ v x, 𝔠.CanReturnBy v x → E (v, x) = rowAt P.rows v x none +
      ∑' w, rowAt P.rows v x (some w) *
        (𝔠.returnMult v x (some w)).prod fun S k => E S ^ k := by
    intro v x hx
    have h1 := generatingMap_returnPairSkeleton P.rows E ⟨(v, x), hx⟩
    rw [hEe, hfix] at h1
    rw [← h1]
    exact dif_pos hx
  have hnone : ∀ v x, 𝔠.kind v ≠ .outlet → rowAt P.rows v x none = 0 := by
    intro v x hk
    by_contra h0
    exact hk (isReturnStep_of_rowAt_ne_zero h0).2
  have hE0 : ∀ {v x}, E (v, x) ≠ 0 → 𝔠.CanReturnBy v x := fun {v x} h0 => by
    by_contra h'
    exact h0 (dif_neg h')
  have hord : ∀ v, 𝔠.kind v = .ordinary → ∀ x, E (v, x) * 𝔡.returnProb v x =
      ∑' w, 𝔡.transition v w * (E (w, x) * 𝔡.returnProb w x) := by
    intro v hk x
    by_cases hx : 𝔠.CanReturnBy v x
    · rw [hstep v x hx, hnone v x (by rw [hk]; decide), zero_add, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun w => ?_
      rw [returnMult_ordinary hk, Finsupp.prod_single_index (by simp), pow_one]
      by_cases hs : 𝔠.IsReturnStep v x (some w)
      · rw [hrow v x w hx hs, mul_right_comm, pairProb_ordinary_mul (𝔠 := 𝔡) (hS.kind ▸ hk)]
        ring
      · have h1 : rowAt P.rows v x (some w) = 0 := by
          by_contra h0
          exact hs (isReturnStep_of_rowAt_ne_zero h0).2
        rw [h1, zero_mul, zero_mul, eq_comm]
        by_contra h0
        have h2 := mul_ne_zero_iff.1 h0
        exact hs (Or.inl ⟨hk, (hS.transition v hk w).2 h2.1, hE0 (mul_ne_zero_iff.1 h2.2).1⟩)
    · rw [show E (v, x) = 0 from dif_neg hx, zero_mul, eq_comm]
      refine ENNReal.tsum_eq_zero.2 fun w => ?_
      by_contra h0
      have h2 := mul_ne_zero_iff.1 h0
      exact hx (.ordinary hk ((hS.transition v hk w).2 h2.1) (hE0 (mul_ne_zero_iff.1 h2.2).1))
  have hcall : ∀ c, 𝔠.kind c = .call → ∀ x, E (c, x) * 𝔡.returnProb c x =
      ∑' y, (E (𝔠.inlet c, y) * 𝔡.returnProb (𝔠.inlet c) y) *
        (E (𝔠.returnVertex c y, x) * 𝔡.returnProb (𝔠.returnVertex c y) x) := by
    intro c hk x
    have hstep' : ∀ {y}, 𝔠.CanReturnBy (𝔠.inlet c) y → 𝔠.CanReturnBy (𝔠.returnVertex c y) x →
        𝔠.IsReturnStep c x (some y) := fun h1 h2 =>
      Or.inr ⟨hk, mem_outlets_of_canReturnBy h1, h1, h2⟩
    by_cases hx : 𝔠.CanReturnBy c x
    · rw [hstep c x hx, hnone c x (by rw [hk]; decide), zero_add, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun y => ?_
      rw [returnMult_call hk, prod_single_add_single]
      by_cases hs : 𝔠.IsReturnStep c x (some y)
      · have h1 := pairProb_call_mul (𝔠 := 𝔡) (c := c) (hS.kind ▸ hk) y x
        rw [hS.returnProb_mul_eq hk] at h1
        rw [hrow c x y hx hs, mul_right_comm, h1]
        ring
      · have h1 : rowAt P.rows c x (some y) = 0 := by
          by_contra h0
          exact hs (isReturnStep_of_rowAt_ne_zero h0).2
        rw [h1, zero_mul, zero_mul, eq_comm]
        by_contra h0
        have h2 := mul_ne_zero_iff.1 h0
        exact hs (hstep' (hE0 (mul_ne_zero_iff.1 h2.1).1) (hE0 (mul_ne_zero_iff.1 h2.2).1))
    · rw [show E (c, x) = 0 from dif_neg hx, zero_mul, eq_comm]
      refine ENNReal.tsum_eq_zero.2 fun y => ?_
      by_contra h0
      have h2 := mul_ne_zero_iff.1 h0
      have h3 := hE0 (mul_ne_zero_iff.1 h2.1).1
      exact hx (.call hk (mem_outlets_of_canReturnBy h3) h3 (hE0 (mul_ne_zero_iff.1 h2.2).1))
  have hu : 𝔡.IsReturnTable fun v x => E (v, x) * 𝔡.returnProb v x := by
    refine ⟨⟨fun v hv x _ => hord v (hS.kind ▸ hv) x, fun x hx => ?_, fun x hx y _ hne => ?_,
      fun c hc x _ => ?_⟩, fun v x h => returnProb_ne_zero_iff.1 (mul_ne_zero_iff.1 h).2⟩
    · have hk : 𝔠.kind x = .outlet := hS.kind ▸ hx
      have hxx : 𝔠.CanReturnBy x x := .outlet hk
      have h1 : ∀ w, rowAt P.rows x x (some w) = 0 := by
        intro w
        by_contra h0
        have := (isReturnStep_of_rowAt_ne_zero h0).2
        simp [IsReturnStep, hk] at this
      have h2 := tsum_rowAt P hxx
      have h3 := hstep x x hxx
      simp only [h1, zero_mul, tsum_zero, add_zero] at h2 h3
      rw [h3, h2, one_mul, returnProb_outlet hx, if_pos rfl]
    · rw [returnProb_outlet hx, if_neg hne, mul_zero]
    · have hc' : 𝔠.kind c = .call := hS.kind ▸ hc
      rw [hcall c hc' x, hS.inlet c hc']
      refine (tsum_congr fun y => ?_).trans (tsum_subtype_eq_of_support_subset
        (f := fun y => (E (𝔡.inlet c, y) * 𝔡.returnProb (𝔡.inlet c) y) *
          (E (𝔡.returnVertex c y, x) * 𝔡.returnProb (𝔡.returnVertex c y) x)) fun y hy =>
        mem_outlets_of_canReturnBy (returnProb_ne_zero_iff.1
          (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hy).1).2)).symm
      by_cases hy : 𝔡.CanReturnBy (𝔡.inlet c) y
      · rw [hS.returnVertex c hc' y (by
          rw [hS.inlet c hc']; exact mem_outlets_of_canReturnBy (hS.canReturnBy_iff.2 hy))]
      · rw [returnProb_eq_zero hy, mul_zero, zero_mul, zero_mul]
  have h1 : ∀ r : 𝔠.ReturnPair, 1 ≤ e r := by
    rintro ⟨⟨v, x⟩, hx⟩
    have h2 := hu.returnProb_le v x
    have hne := returnProb_ne_zero_iff.2 (hS.canReturnBy hx)
    have h3 : E (v, x) = e ⟨(v, x), hx⟩ := dif_pos hx
    rw [← h3]
    refine (ENNReal.mul_le_mul_iff_left hne (returnProb_ne_top (𝔠 := 𝔡) v x)).1 ?_
    rwa [one_mul]
  exact funext fun r => le_antisymm (extinctionVector_le_one P r) (h1 r)

/-- **Which laws on the returnable pairs are the pair law of a chain**: a strictly positive law `P`
finishes from every returnable pair and satisfies `IsProgramTable` with the table `h` iff some chain
with the steps of `𝔠` returns with probability one from every vertex, returns by each outlet with
the probabilities `h`, and has the pair law `P`. -/
theorem isFinishing_and_isProgramTable_iff {P : 𝔠.returnPairSkeleton.ProperLaw}
    (hP : IsPositiveLaw P) (h : V → V → ℝ≥0∞) :
    (𝔠.returnPairSkeleton.IsFinishing P.rows ∧ IsProgramTable P.rows h) ↔
      ∃ 𝔡 : RecursiveMarkovChain V Rt, SameSteps 𝔠 𝔡 ∧
        (∀ v, ∑' x, 𝔡.returnProb v x = 1) ∧ (∀ v x, 𝔡.returnProb v x = h v x) ∧
        ∀ v x (hx : 𝔠.CanReturnBy v x) s (hs : 𝔠.IsReturnStep v x s),
          P.rows ⟨(v, x), hx⟩ (returnStep hx s hs) = 𝔡.pairProb v x s := by
  constructor
  · rintro ⟨hfin, hh⟩
    exact (exists_program_iff hP hfin h).1 hh
  · rintro ⟨𝔡, hS, h1, h2, h3⟩
    have hfin := isFinishing_of_forall_eq_pairProb hS h3
    exact ⟨hfin, (exists_program_iff hP hfin h).2 ⟨𝔡, hS, h1, h2, h3⟩⟩

end RecursiveMarkovChain

end PricedGrammars
