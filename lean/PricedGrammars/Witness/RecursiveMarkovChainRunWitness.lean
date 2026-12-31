/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Countable.RecursiveMarkovChainRunLaw
public import PricedGrammars.Witness.RecursiveMarkovChainOutcomeWitness
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.RecurrenceCommunicatingClass
import PricedGrammars.Countable.RecursiveMarkovChainNoReturn

/-!
# A recursive Markov chain with two outlets: its rows, its second fixed point and its line

The chain `RecursiveMarkovChain.TwoOutletWitness.chain` of one routine with the inlet `e`, the
outlets `x₁`, `x₂` and the call vertices `c`, `c₂` (the vertices `0, 3, 4, 1, 2` of `Fin 5`). This
module states the facts of the chain not stated in
`PricedGrammars/Witness/RecursiveMarkovChainOutcomeWitness.lean`: the two productions of `(c, x₁)`
with their references; the second root `u₁ = (5 − √5)/4`, `u₂ = (√5 − 1)/4` as a fixed point of the
tree system of the outcome table whose coordinates on the outlets sum to one at `e`, `c` and `c₂`;
the law `(3/7, 3/7, 1/7)` on `{e, c, c₂}` invariant under the kernel of the no-return line; the
recurrence of that kernel on `{e, c, c₂}` (a run of the line from `e` returns to `e` with
probability one); the line step from `c` to `c₂`, whose production carries a returned call from
`(e, x₁)` that ends at `x₁` almost surely.

## Main definitions

* `RecursiveMarkovChain.TwoOutletWitness.rootVector` — the vector on the pairs with the values
  `(a, b)` at `e` and `c₂`, `(a² + b, ab)` at `c`, the outlets' own, and zero at no return.
* `RecursiveMarkovChain.TwoOutletWitness.invariantLaw` — the law `(3/7, 3/7, 1/7)` on
  `{e, c, c₂}`.

## Main results

* `RecursiveMarkovChain.TwoOutletWitness.outcomeTable_call_first` — the two productions of
  `(c, x₁)`, `⟨(e, x₁)⟩⟨(c₂, x₁)⟩` and `⟨(e, x₂)⟩⟨(x₁, x₁)⟩`, each of weight one.
* `RecursiveMarkovChain.TwoOutletWitness.generatingMap_rootVector` — the vector is a fixed point
  of the tree system of the outcome table whenever `(a, b)` solves the chain's two equations at `e`.
* `RecursiveMarkovChain.TwoOutletWitness.second_fixed_point` — at the second root the vector is a
  fixed point, its coordinates on the outlets sum to one at `e`, `c` and `c₂`, and it differs from
  the outcome probabilities.
* `RecursiveMarkovChain.TwoOutletWitness.invariantLaw_invariant` — the law `(3/7, 3/7, 1/7)` is
  invariant under the kernel of the no-return line.
* `RecursiveMarkovChain.TwoOutletWitness.noReturnKernel_recurrent` — the first-return series of the
  kernel at `e` sums to one at `1`, and the kernel is recurrent at `e`, `c` and `c₂`.
* `RecursiveMarkovChain.TwoOutletWitness.lineStep_returnedCall` — the only production of `(c, nr)`
  with the child `(c₂, nr)` is `⟨(e, x₁)⟩⟨(c₂, nr)⟩`; the tree from `(e, x₁)` ends at `x₁` almost
  surely; the outlets are not vertices of the line.

## Modeling decisions

* As in `PricedGrammars/Witness/RecursiveMarkovChainOutcomeWitness.lean`: `e = 0`, `c = 1`,
  `c₂ = 2`, `x₁ = 3`, `x₂ = 4`; values are `ℝ≥0` numbers read in `[0, ∞]`.
* The second root is entered as `ℝ≥0` numbers whose real values are `(5 − √5)/4` and
  `(√5 − 1)/4`; the vector is a fixed point of the tree system of the whole outcome table (zero at
  no return), the outlet part's equations included.
* Invariance is stated as `nkᵀ • π = π` for the kernel of the no-return line.

## Scope

* Values of this one chain only: a witness.
* Not stated here: the expected sizes `26` from `(e, x₁)` and `17` from `(e, x₂)` of the chain
  conditioned on its outlet.

## Tags

witness, recursive Markov chain, second fixed point, invariant law, recurrence, no-return line
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace PricedGrammars

namespace RecursiveMarkovChain

namespace TwoOutletWitness

open CountableSkeleton VertexTree

/-! ### The two productions of `(c, x₁)` -/

/-- **The two productions of `(c, x₁)` in the two-outlet chain**: `⟨(e, x₁)⟩⟨(c₂, x₁)⟩` and
`⟨(e, x₂)⟩⟨(x₁, x₁)⟩`, each of weight one. -/
theorem outcomeTable_call_first
    (p : chain.outcomeSkeleton.Production (outletPair 1 3 (Or.inl rfl))) :
    (p.1 = some 3 ∧ chain.outcomeTable (outletPair 1 3 (Or.inl rfl)) p = 1 ∧
      chain.outcomeSkeleton.mult (outletPair 1 3 (Or.inl rfl)) p =
        Finsupp.single (chain.pair 0 (some 3)) 1 + Finsupp.single (chain.pair 2 (some 3)) 1) ∨
    (p.1 = some 4 ∧ chain.outcomeTable (outletPair 1 3 (Or.inl rfl)) p = 1 ∧
      chain.outcomeSkeleton.mult (outletPair 1 3 (Or.inl rfl)) p =
        Finsupp.single (chain.pair 0 (some 4)) 1 + Finsupp.single (chain.pair 3 (some 3)) 1) := by
  have hk : chain.kind (outletPair 1 3 (Or.inl rfl)).1.1 = .call := rfl
  have hs : chain.IsOutcomeStep 1 (some 3) p.1 := p.2
  cases hp : p.1 with
  | none =>
    rw [hp] at hs
    simp only [IsOutcomeStep] at hs
    change some 3 = none ∨ chain.outlets () = ∅ at hs
    rcases hs with h | h
    · exact absurd h (by simp)
    · exact absurd (h ▸ mem_outlets_three ()) (Set.notMem_empty _)
  | some w =>
    obtain ⟨hw, ht, hb⟩ := outcomeTable_call_some hk p hp
    rcases mem_outlets_iff.1 hw with rfl | rfl
    · exact Or.inl ⟨rfl, ht, hb⟩
    · exact Or.inr ⟨rfl, ht, hb⟩

/-! ### The kernel of the no-return line: invariance and recurrence -/

/-- **The invariant law** `(3/7, 3/7, 1/7)` on `{e, c, c₂}`, zero at the outlets, of the no-return
line of the two-outlet chain. -/
def invariantLaw : Fin 5 → ℝ≥0∞ :=
  fun v => ((![3 / 7, 3 / 7, 1 / 7, 0, 0] : Fin 5 → ℝ≥0) v : ℝ≥0∞)

/-- The entries of the kernel of the no-return line of the two-outlet chain from `e`, `c`, `c₂`. -/
theorem noReturnKernel_rows :
    (∀ w, chain.noReturnKernel 0 w = if w = 1 then 1 else 0) ∧
    (∀ w, chain.noReturnKernel 1 w =
      if w = 0 then ((2 / 3 : ℝ≥0) : ℝ≥0∞) else if w = 2 then ((1 / 3 : ℝ≥0) : ℝ≥0∞) else 0) ∧
    (∀ w, chain.noReturnKernel 2 w = if w = 0 then 1 else 0) := by
  obtain ⟨h01, h10, h12, h20⟩ := noReturnKernel_values
  obtain ⟨-, -, h0n, -, -, h1n, -, -, h2n⟩ := outcomeProb_values
  have r0 := tsum_noReturnKernel (𝔠 := chain) (v := 0) (by rw [h0n]; simp)
  have r1 := tsum_noReturnKernel (𝔠 := chain) (v := 1) (by rw [h1n]; simp)
  have r2 := tsum_noReturnKernel (𝔠 := chain) (v := 2) (by rw [h2n]; simp)
  have s0 : ∑ x ∈ ({1} : Finset (Fin 5)), chain.noReturnKernel 0 x = 1 := by simp [h01]
  have s1 : ∑ x ∈ ({0, 2} : Finset (Fin 5)), chain.noReturnKernel 1 x = 1 := by
    rw [Finset.sum_pair (by decide), h10, h12]
    norm_cast
    norm_num
  have s2 : ∑ x ∈ ({0} : Finset (Fin 5)), chain.noReturnKernel 2 x = 1 := by simp [h20]
  refine ⟨fun w => ?_, fun w => ?_, fun w => ?_⟩
  · split_ifs with h
    · rw [h, h01]
    · exact eq_zero_of_tsum_eq_one r0 (by simpa using h) s0
  · split_ifs with h h'
    · rw [h, h10]
    · rw [h', h12]
    · exact eq_zero_of_tsum_eq_one r1 (by simp [h, h']) s1
  · split_ifs with h
    · rw [h, h20]
    · exact eq_zero_of_tsum_eq_one r2 (by simpa using h) s2

/-- **The law `(3/7, 3/7, 1/7)` is invariant** under the kernel of the no-return line of the
two-outlet chain: `nkᵀ • π = π`. -/
theorem invariantLaw_invariant :
    NonnegKernel.transpose chain.noReturnKernel • invariantLaw = invariantLaw := by
  obtain ⟨k0, k1, k2⟩ := noReturnKernel_rows
  funext w
  rw [NonnegKernel.smul_apply, tsum_fintype, Fin.sum_univ_five]
  simp only [NonnegKernel.transpose_apply, k0, k1, k2, invariantLaw]
  fin_cases w <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, mul_zero,
      zero_mul, add_zero, zero_add, ENNReal.coe_zero] <;>
    norm_cast <;> norm_num

/-- The rows of the outlets of the kernel of the no-return line of the two-outlet chain vanish. -/
theorem noReturnKernel_outlet (x : Fin 5) (hx : x = 3 ∨ x = 4) (w : Fin 5) :
    chain.noReturnKernel x w = 0 := by
  have hk : chain.kind x = .outlet := by rcases hx with rfl | rfl <;> rfl
  simp [noReturnKernel, hk]

/-- The rows of the powers of the kernel of the two-outlet chain avoiding `e`, from `e`: `δ_e`,
`δ_c`, `δ_{c₂}/3`, then zero. -/
theorem taboo_pow_row (n : ℕ) (j : Fin 5) :
    ((NonnegKernel.taboo chain.noReturnKernel {0}) ^ n) 0 j =
      if n = 0 then (if j = 0 then 1 else 0) else if n = 1 then (if j = 1 then 1 else 0)
      else if n = 2 then (if j = 2 then ((1 / 3 : ℝ≥0) : ℝ≥0∞) else 0) else 0 := by
  obtain ⟨k0, k1, k2⟩ := noReturnKernel_rows
  have hT : ∀ i j : Fin 5, NonnegKernel.taboo chain.noReturnKernel {0} i j =
      if j = 0 then 0 else chain.noReturnKernel i j := fun i j => by
    split_ifs with h
    · exact NonnegKernel.taboo_apply_of_mem _ (by simp [h]) i
    · exact NonnegKernel.taboo_apply_of_notMem _ (by simpa using h) i
  induction n generalizing j with
  | zero =>
    simp only [pow_zero, NonnegKernel.one_apply, if_true]
    fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, NonnegKernel.mul_apply, tsum_fintype, Fin.sum_univ_five]
    simp only [ih, hT, k0, k1, k2, noReturnKernel_outlet 3 (Or.inl rfl),
      noReturnKernel_outlet 4 (Or.inr rfl)]
    rcases n with _ | _ | _ | n <;> fin_cases j <;> simp

/-- **The kernel of the no-return line of the two-outlet chain returns to `e` with probability
one**: its first-return series at `e` sums to one at `1` (`e → c → e` with probability `2/3`,
`e → c → c₂ → e` with probability `1/3`). -/
theorem evalENNReal_firstReturnSeries_entry :
    PowerSeries.evalENNReal (NonnegKernel.firstReturnSeries chain.noReturnKernel 0) 1 = 1 := by
  obtain ⟨k0, k1, k2⟩ := noReturnKernel_rows
  have hc : ∀ n, PowerSeries.coeff n (NonnegKernel.firstReturnSeries chain.noReturnKernel 0) =
      if n = 2 then ((2 / 3 : ℝ≥0) : ℝ≥0∞) else if n = 3 then ((1 / 3 : ℝ≥0) : ℝ≥0∞) else 0 := by
    intro n
    rcases n with _ | m
    · simp [NonnegKernel.firstReturnSeries, NonnegKernel.firstPassageSeries]
    · rw [NonnegKernel.firstReturnSeries, NonnegKernel.firstPassageSeries,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, NonnegKernel.mul_apply, tsum_fintype,
        Fin.sum_univ_five]
      simp only [taboo_pow_row, k0, k1, k2,
        noReturnKernel_outlet 3 (Or.inl rfl), noReturnKernel_outlet 4 (Or.inr rfl)]
      rcases m with _ | _ | _ | m <;> simp
  rw [PowerSeries.evalENNReal_apply]
  simp only [one_pow, mul_one, hc]
  rw [tsum_eq_sum (s := {2, 3}) (fun n hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [hn.1, hn.2])]
  rw [Finset.sum_pair (by decide)]
  rw [if_pos rfl, if_neg (by decide), if_pos rfl]
  rw [← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj, ← NNReal.coe_inj]
  push_cast
  norm_num

/-- **The kernel of the no-return line of the two-outlet chain is recurrent on `{e, c, c₂}`**: a run
of the line from `e` returns to `e` with probability one, and the kernel is recurrent at `e`, `c`
and `c₂`. -/
theorem noReturnKernel_recurrent :
    PowerSeries.evalENNReal (NonnegKernel.firstReturnSeries chain.noReturnKernel 0) 1 = 1 ∧
    ∀ v ∈ ({0, 1, 2} : Set (Fin 5)), chain.noReturnKernel.IsRRecurrent v := by
  obtain ⟨h01, h10, h12, h20⟩ := noReturnKernel_values
  have h0 := NonnegKernel.isRRecurrent_of_evalENNReal_firstReturnSeries_eq_one
    evalENNReal_firstReturnSeries_entry
  have e01 : chain.noReturnKernel 0 1 ≠ 0 := by
    rw [h01]; exact one_ne_zero
  have e10 : chain.noReturnKernel 1 0 ≠ 0 := by
    rw [h10]; simp
  have e12 : chain.noReturnKernel 1 2 ≠ 0 := by
    rw [h12]; simp
  have e20 : chain.noReturnKernel 2 0 ≠ 0 := by
    rw [h20]; exact one_ne_zero
  have hcyc : Relation.TransGen (fun a b => chain.noReturnKernel a b ≠ 0) 0 0 :=
    (Relation.TransGen.single (r := fun a b => chain.noReturnKernel a b ≠ 0) e01).tail e10
  refine ⟨evalENNReal_firstReturnSeries_entry, fun v hv => h0.of_mem_communicatingClass hcyc ?_⟩
  rcases hv with rfl | rfl | rfl
  · exact chain.noReturnKernel.self_mem_communicatingClass 0
  · exact ⟨Relation.ReflTransGen.single e01, Relation.ReflTransGen.single e10⟩
  · exact ⟨(Relation.ReflTransGen.single
      (r := fun a b => chain.noReturnKernel a b ≠ 0) e01).tail e12,
      Relation.ReflTransGen.single e20⟩

/-! ### The line step from `c` to `c₂` -/

/-- **The line step from `c` to `c₂` carries a returned call ending at `x₁`**: a production of
`(c, nr)` has the child `(c₂, nr)` exactly when it is `⟨(e, x₁)⟩⟨(c₂, nr)⟩`; under the outcome law
the tree from `(e, x₁)` read on vertex labels ends at `x₁` almost surely; and the outlets are not
vertices of the line (`ot(x₁, nr) = ot(x₂, nr) = 0`), though the run visits them. Here the chain is
the two-outlet chain. -/
theorem lineStep_returnedCall :
    (∀ p : chain.outcomeSkeleton.Production (chain.pair 1 none),
      chain.outcomeSkeleton.mult (chain.pair 1 none) p (chain.pair 2 none) ≠ 0 ↔
        p.1 = some 3) ∧
    (∀ p : chain.outcomeSkeleton.Production (chain.pair 1 none), p.1 = some 3 →
      chain.outcomeSkeleton.mult (chain.pair 1 none) p =
        Finsupp.single (chain.pair 0 (some 3)) 1 + Finsupp.single (chain.pair 2 none) 1) ∧
    chain.pairVertexTreeLaw (chain.pair 0 (some 3)) (EndsAt 3)ᶜ = 0 ∧
    chain.outcomeProb (chain.pair 3 none) = 0 ∧ chain.outcomeProb (chain.pair 4 none) = 0 := by
  have hk : chain.kind (chain.pair 1 none).1.1 = .call := by rw [pair_fst]; rfl
  have hb : ∀ p : chain.outcomeSkeleton.Production (chain.pair 1 none), p.1 = some 3 →
      chain.outcomeSkeleton.mult (chain.pair 1 none) p =
        Finsupp.single (chain.pair 0 (some 3)) 1 + Finsupp.single (chain.pair 2 none) 1 :=
    fun p hp => by
      rw [(outcomeTable_call_some hk p hp).2.2, pair_none]
      rfl
  refine ⟨fun p => ⟨fun h => ?_, fun h => ?_⟩, hb,
    pairVertexTreeLaw_compl_endsAt (pair_snd_some (mem_outlets_three _)),
    outcomeProb_noReturn_outlet rfl, outcomeProb_noReturn_outlet rfl⟩
  · have hne : ∀ x', chain.pair (chain.inlet (chain.pair 1 none).1.1) x' ≠ chain.pair 2 none :=
      fun x' he => by
        have := congrArg (fun R : chain.OutcomePair => R.1.1) he
        simp only [pair_fst] at this
        exact absurd this (by decide)
    cases hp : p.1 with
    | none =>
      rcases outcomeTable_call_none hk p hp with h' | h'
      · rw [h'.2.2, Finsupp.single_eq_of_ne (hne none).symm] at h
        exact absurd rfl h
      · rw [h'.2.2.2] at h
        exact absurd rfl h
    | some w =>
      obtain ⟨hw, -, hbw⟩ := outcomeTable_call_some hk p hp
      rcases mem_outlets_iff.1 hw with rfl | rfl
      · rfl
      · have e₂ : chain.pair (chain.returnVertex (chain.pair 1 none).1.1 4)
            (chain.pair 1 none).1.2 ≠ chain.pair 2 none := fun he => by
          have := congrArg (fun R : chain.OutcomePair => R.1.1) he
          simp only [pair_fst] at this
          exact absurd this (by decide)
        rw [hbw, Finsupp.add_apply, Finsupp.single_eq_of_ne (hne _).symm,
          Finsupp.single_eq_of_ne e₂.symm] at h
        exact absurd rfl h
  · rw [hb p h, Finsupp.add_apply, Finsupp.single_eq_same]
    simp

/-! ### The second fixed point -/

/-- The table of a vector on the outlet outcomes of the two-outlet chain: `(a, b)` at `e` and `c₂`,
`(a² + b, ab)` at `c`, `(1, 0)` at `x₁`, `(0, 1)` at `x₂` on `(x₁, x₂)`; zero at no return. -/
def rootTable (a b : ℝ≥0) (v : Fin 5) : Option (Fin 5) → ℝ≥0
  | none => 0
  | some x => if x = 3 then (![a, a ^ 2 + b, a, 1, 0] : Fin 5 → ℝ≥0) v
      else if x = 4 then (![b, a * b, b, 0, 1] : Fin 5 → ℝ≥0) v else 0

/-- **The vector of a root** `(a, b)` of the two-outlet chain's equations at `e`, read on the pairs.
-/
def rootVector (a b : ℝ≥0) (R : chain.OutcomePair) : ℝ≥0∞ := rootTable a b R.1.1 R.1.2

theorem rootVector_pair (a b : ℝ≥0) (w : Fin 5) (o : Option (Fin 5)) :
    rootVector a b (chain.pair w o) = rootTable a b w o := by
  unfold pair rootVector
  split_ifs with h
  · rfl
  · cases o with
    | none => rfl
    | some x =>
      rw [isOutcome_iff] at h
      simp only [reduceCtorEq, Option.some.injEq, false_or, not_or] at h
      simp [rootTable, h.1, h.2]

/-- **A root of the two-outlet chain's equations at `e` is a fixed point** of the tree system of the
outcome table: when `a = 1/6 + (2/3)(a² + b)` and `b = 1/6 + (2/3)ab`, the vector with `(a, b)` at
`e` and `c₂`, `(a² + b, ab)` at `c` and the outlets' own values is a fixed point. -/
theorem generatingMap_rootVector (a b : ℝ≥0) (ha : (a : ℝ) = 1 / 6 + 2 / 3 * ((a : ℝ) ^ 2 + b))
    (hb : (b : ℝ) = 1 / 6 + 2 / 3 * ((a : ℝ) * b)) :
    chain.outcomeSkeleton.generatingMap chain.outcomeTable (rootVector a b) = rootVector a b := by
  funext R
  obtain ⟨⟨v, o⟩, h⟩ := R
  have h' : o = none ∨ o = some 3 ∨ o = some 4 := (isOutcome_iff v o).1 h
  have hil : ∀ c, chain.inlet c = 0 := fun _ => rfl
  have hr13 : chain.returnVertex 1 3 = 2 := rfl
  have hr14 : chain.returnVertex 1 4 = 3 := rfl
  have hr23 : chain.returnVertex 2 3 = 3 := rfl
  have hr24 : chain.returnVertex 2 4 = 4 := rfl
  fin_cases v
  · rw [generatingMap_outcomeTable_ordinary rfl, tsum_fintype, Fin.sum_univ_five]
    simp only [rootVector_pair]
    rcases h' with rfl | rfl | rfl
    · simp [rootTable, rootVector]
    all_goals
      simp only [chain, Fin.isValue, Fin.zero_eta, entryRow_apply, Matrix.cons_val_zero,
        rootTable, ↓reduceIte, Fin.reduceEq, Matrix.cons_val_one, Matrix.cons_val, rootVector]
      norm_cast
      rw [← NNReal.coe_inj]
      push_cast
      linarith
  · rw [generatingMap_outcomeTable_call rfl]
    dsimp only
    rw [tsum_outlets _ fun y => rootVector a b (chain.pair (chain.inlet _) (some y)) *
      rootVector a b (chain.pair (chain.returnVertex _ y) o)]
    simp only [rootVector_pair, hil, Fin.mk_one, Fin.isValue, hr13, hr14]
    rcases h' with rfl | rfl | rfl
    · simp [rootTable, rootVector]
    all_goals
      simp only [rootTable, rootVector, Fin.isValue, ↓reduceIte, Fin.reduceEq, reduceCtorEq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_cast
      ring
  · rw [generatingMap_outcomeTable_call rfl]
    dsimp only
    rw [tsum_outlets _ fun y => rootVector a b (chain.pair (chain.inlet _) (some y)) *
      rootVector a b (chain.pair (chain.returnVertex _ y) o)]
    simp only [rootVector_pair, hil, Fin.reduceFinMk, Fin.isValue, hr23, hr24]
    rcases h' with rfl | rfl | rfl
    · simp [rootTable, rootVector]
    all_goals
      simp only [rootTable, rootVector, Fin.isValue, ↓reduceIte, Fin.reduceEq, reduceCtorEq,
        Matrix.cons_val_zero, Matrix.cons_val]
      norm_cast
      ring
  · rw [generatingMap_outcomeTable_outlet rfl]
    rcases h' with rfl | rfl | rfl <;> simp [rootTable, rootVector]
  · rw [generatingMap_outcomeTable_outlet rfl]
    rcases h' with rfl | rfl | rfl <;> simp [rootTable, rootVector]

/-- The first coordinate of the second root of the two-outlet chain's equations, `(5 − √5)/4`. -/
def secondRootFirst : ℝ≥0 := ⟨(5 - Real.sqrt 5) / 4, by
  have : Real.sqrt 5 ≤ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith⟩

/-- The second coordinate of the second root of the two-outlet chain's equations, `(√5 − 1)/4`. -/
def secondRootSecond : ℝ≥0 := ⟨(Real.sqrt 5 - 1) / 4, by
  have : 1 ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith⟩

/-- **The second fixed point**: at `u₁ = (5 − √5)/4`, `u₂ = (√5 − 1)/4` the vector is a fixed point
of the tree system of the outcome table of the two-outlet chain, its coordinates on the outlets sum
to one at `e`, `c` and `c₂`, and it differs from the outcome probabilities (its value at `(e, x₁)`
is not `1/2`). -/
theorem second_fixed_point :
    chain.outcomeSkeleton.generatingMap chain.outcomeTable
        (rootVector secondRootFirst secondRootSecond) =
      rootVector secondRootFirst secondRootSecond ∧
    (∀ v ∈ ({0, 1, 2} : Set (Fin 5)),
      rootVector secondRootFirst secondRootSecond (chain.pair v (some 3)) +
        rootVector secondRootFirst secondRootSecond (chain.pair v (some 4)) = 1) ∧
    rootVector secondRootFirst secondRootSecond (chain.pair 0 (some 3)) ≠
      chain.outcomeProb (chain.pair 0 (some 3)) := by
  obtain ⟨-, h1, h2, hsum, hne⟩ := other_fixed_point
  have ha : (secondRootFirst : ℝ) = (5 - Real.sqrt 5) / 4 := rfl
  have hb : (secondRootSecond : ℝ) = (Real.sqrt 5 - 1) / 4 := rfl
  have hab : secondRootFirst + secondRootSecond = 1 := by
    rw [← NNReal.coe_inj]
    push_cast
    rw [ha, hb]
    exact hsum
  refine ⟨generatingMap_rootVector _ _ (by rw [ha, hb]; exact h1) (by rw [ha, hb]; exact h2),
    fun v hv => ?_, ?_⟩
  · have hsum' : ∀ x y : ℝ≥0, x + y = 1 → (x : ℝ≥0∞) + y = 1 := fun x y h => by
      rw [← ENNReal.coe_add, h, ENNReal.coe_one]
    rcases hv with rfl | rfl | rfl <;>
      simp only [rootVector_pair, rootTable, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact hsum' _ _ hab
    · exact hsum' _ _ (by rw [show secondRootFirst ^ 2 + secondRootSecond +
        secondRootFirst * secondRootSecond = secondRootFirst * (secondRootFirst +
          secondRootSecond) + secondRootSecond by ring, hab, mul_one, hab])
    · exact hsum' _ _ hab
  · rw [rootVector_pair, (outcomeProb_values).1]
    intro h
    have h' := ENNReal.coe_inj.1 h
    simp only [rootTable, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero] at h'
    apply hne
    rw [← ha, h']
    norm_num

end TwoOutletWitness

end RecursiveMarkovChain

end PricedGrammars
