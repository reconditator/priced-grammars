/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CumulantSourceWitnesses
import PricedGrammars.DerivationLaw.Moments.CardinalMomentCumulants
import PricedGrammars.DerivationLaw.Moments.CumulantRecursion
import PricedGrammars.DerivationLaw.Moments.CumulantVectorGrammar
import PricedGrammars.DerivationLaw.Moments.FifthPartitionSource
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.PricedChargeVariance

/-!
# The cumulant sources of orders four through twelve at an equal-expected-charge rule, the fifth not
  of share-gap form

On the five-rule skeleton `CumulantSourceWitness.fiveRule` priced at
`CumulantSourceWitness.fourthCharge` and equal shares, rule `2` (`2 → ⟨0⟩ | ⟨1⟩`, both
productions charged `1`) has solved charge `5/2` through both productions, and its children
are the terminal rules `0` (row `(1/4, 3/4)` on charges `(3, 1)`) and `1` (row `(3/8, 5/8)` on
charges `(2, 6/5)`). Every share gap vanishes at rule `2`, yet the sources of the accumulated
charge do not: the fifth is `b₅(2) = 10·Cov_2(U₂, U₃) = 27/25`, and computing the cumulants of
the three rules exactly up to order twelve gives `b_6(2) = 27/50`, `b_7(2) = −86373/6250`,
`b_8(2) = −7347753/125000`, and `b_k(2) ≠ 0` for every `4 ≤ k ≤ 12`. So no source of these
orders is of share-gap form at this priced grammar.

## Main definitions

* `CumulantSourceWitness.zeroCumulants`, `CumulantSourceWitness.oneCumulants`,
  `CumulantSourceWitness.twoCumulants` — the tables of cumulants of the accumulated charge at
  rules `0`, `1` and `2`.

## Main results

### The fifth source

* `CumulantSourceWitness.fifth_values` — at every priced grammar on
  `CumulantSourceWitness.fiveRule` with charge `CumulantSourceWitness.fourthCharge` and equal
  shares: `b₅(2) = 27/25`, and there is no production function `g` with
  `b₅(R) = Γ̄(R) · Gap^m_R(g R)` at every rule `R`.
* `CumulantSourceWitness.fifthSource_witness` — the same, together with the existence of such a
  priced grammar.

### Orders four through twelve

* `CumulantSourceWitness.highSource_values` — at every priced grammar on
  `CumulantSourceWitness.fiveRule` with charge `CumulantSourceWitness.fourthCharge` and equal
  shares: the values of `b_6(2)`, `b_7(2)`, `b_8(2)` above, and for every `4 ≤ k ≤ 12`,
  `b_k(2) ≠ 0` and no production function `g` gives `b_k(R) = Γ̄(R) · Gap^m_R(g R)` at every
  rule.

## Modeling decisions

* The witness is a priced grammar at a fixed positive charge and the equal shares `m ≡ 1`; the
  solved charges, the solved charges through the productions, the rows and the sources are
  outputs of that pricing. The values are stated at every priced grammar with that charge and
  those shares, and the existence of one (`CumulantSourceWitness.exists_fourth`) keeps them from
  being vacuous.
* The fifth source is read through
  `Skeleton.partitionSource_charge_five_of_prodSolvedCharge_const`: at a rule whose
  solved charges through the productions agree, every share gap vanishes and
  `b₅ = 10·Cov_R(U₂, U₃)`, with `U_j` the offspring aggregate of the cumulants of order `j`. The
  cumulants of the terminal rules `0` and `1` come from `CumulantSourceWitness.leaf_values`.
* For the higher orders, the cumulants at the terminal rules come from
  `Skeleton.cumulantVector_of_forall_mult_eq_zero`; the moments at rule `2` from
  `Skeleton.momentSet_eq_sum_expSum`, whose block quantities are the solved charge
  `5/2` through the production and the children's cumulants. Each finite table of cumulants is
  checked against the one-variable moment–cumulant recursion
  (`SetPartition.logSum_card_eq_of_recursion`); no set partition is enumerated.
* The sources are read off row `2` of the cumulant system
  (`Skeleton.one_sub_meanMatrix_mulVec_cumulantVector`):
  `b_k(2) = cum_k(2) − ½·cum_k(0) − ½·cum_k(1)`.
* "Of share-gap form" at a priced grammar is written out: some production function `g` with
  `b_k(R) = Γ̄(R) · Gap^m_R(g R)` at every rule `R`. Its failure at one priced grammar is what the
  witness exhibits.

## Scope

* Everything here is about the literal skeleton `fiveRule`, the charge `fourthCharge` and equal
  shares, at orders four through twelve; no general lemma is stated, and orders beyond twelve are
  not computed.
* The witness shows that the share-gap form fails at these orders for one priced grammar; it gives
  no characterisation of the rules or the grammars where a source vanishes.

## Tags

cumulant, source, share gap, witness, accumulated charge, moment–cumulant recursion

-/

@[expose] public section
section FifthSource

namespace PricedGrammars

namespace CumulantSourceWitness

open Skeleton Skeleton.PricedGrammar

/-- **The fifth source survives equal solved charges through the productions.** At `fourthCharge`
and equal shares the fifth source of the accumulated charge at rule `2` is `27/25`, while every
share gap at rule `2` vanishes; so no production function `g` gives `b₅ = Γ̄ · Gap^m(g)` at every
rule. -/
theorem fifth_values (P : fiveRule.PricedGrammar) (hc : P.charge = fourthCharge)
    (hs : P.shares = fiveRule.equalShares) :
    P.partitionSource P.charge 5 2 = 27 / 25 ∧
      ¬ ∃ g : fiveRule.ProdFun, ∀ R, P.partitionSource P.charge 5 R =
        P.solvedCharge R * fiveRule.shareGap P.charge P.shares P.solvedCharge R (g R) := by
  obtain ⟨p2t, p2f, -⟩ := fourth_values P hc hs
  obtain ⟨-, -, k0, k1, c0, c1⟩ := leaf_values P hs
    (fun p => by rw [hc]; simp [fourthCharge]) (fun p => by rw [hc]; simp [fourthCharge])
  have hw : ∀ p q : Bool, P.prodSolvedCharge 2 p = P.prodSolvedCharge 2 q := by
    intro p q
    cases p <;> cases q <;> simp [p2t, p2f]
  have hgap := P.shareGap_eq_zero_of_prodSolvedCharge_const 2 hw
  have hfive :=
    partitionSource_charge_five_of_prodSolvedCharge_const fiveRule P 2 hw
  have w2 : P.solvedCharge 2 = 5 / 2 := by
    rw [fiveRule_solvedCharge_eq P hs, p2t, p2f]; norm_num
  obtain ⟨u2t, u2f, -⟩ := fiveRule_offspring (P.cumulantVector P.charge 2)
  obtain ⟨v2t, v2f, -⟩ := fiveRule_offspring (P.cumulantVector P.charge 3)
  have hb2 : P.offspringAggregate P.charge 2 2 = fun p => if p then 3 / 4 else 3 / 20 := by
    funext p
    cases p
    · rw [offspringAggregate_eq, offspringAggregate_apply, ← cumulantVector_eq, u2f, k1]; rfl
    · rw [offspringAggregate_eq, offspringAggregate_apply, ← cumulantVector_eq, u2t, k0]; rfl
  have hb3 : P.offspringAggregate P.charge 3 2 = fun p => if p then 3 / 4 else 3 / 100 := by
    funext p
    cases p
    · rw [offspringAggregate_eq, offspringAggregate_apply, ← cumulantVector_eq, v2f, c1]; rfl
    · rw [offspringAggregate_eq, offspringAggregate_apply, ← cumulantVector_eq, v2t, c0]; rfl
  have e : P.partitionSource P.charge 5 2 = 27 / 25 := by
    rw [hfive, hb2, hb3]
    simp only [pricedCov, pricedAvg, Fintype.sum_bool, fiveRule_output P hs, p2t, p2f, w2,
      if_true, Bool.false_eq_true, if_false]
    norm_num
  refine ⟨e, fun ⟨g, hg⟩ => ?_⟩
  have h := hg 2
  rw [e, hgap] at h
  norm_num at h

/-- **Witness: the fifth source is not of share-gap form.** The five-rule skeleton is priced at
`fourthCharge` and equal shares, and at every such priced grammar `b₅(2) = 27/25` with no
production function `g` giving `b₅ = Γ̄ · Gap^m(g)` at every rule. -/
theorem fifthSource_witness :
    (∃ P : fiveRule.PricedGrammar,
      P.charge = fourthCharge ∧ P.shares = fiveRule.equalShares) ∧
    ∀ P : fiveRule.PricedGrammar, P.charge = fourthCharge →
      P.shares = fiveRule.equalShares →
      P.partitionSource P.charge 5 2 = 27 / 25 ∧
        ¬ ∃ g : fiveRule.ProdFun, ∀ R, P.partitionSource P.charge 5 R =
          P.solvedCharge R * fiveRule.shareGap P.charge P.shares P.solvedCharge R (g R) :=
  ⟨exists_fourth, fifth_values⟩

end CumulantSourceWitness

end PricedGrammars

end FifthSource

section HighOrderSources

namespace PricedGrammars

namespace CumulantSourceWitness

open PricedGrammars.SetPartition _root_.SetPartition Skeleton
    Skeleton.PricedGrammar

/-- **The cumulants at rule `0`**, orders `1` to `12`, of the row `(1/4, 3/4)` on the charges
`(3, 1)` (and `0` beyond). -/
noncomputable def zeroCumulants : ℕ → ℝ :=
  fun n => if n = 1 then 3 / 2 else if n = 2 then 3 / 4 else if n = 3 then 3 / 4 else
  if n = 4 then -(3 / 8) else if n = 5 then -(15 / 4) else if n = 6 then -(39 / 8) else
  if n = 7 then 231 / 8 else if n = 8 then 2469 / 16 else if n = 9 then -(375 / 4) else
  if n = 10 then -(34779 / 8) else if n = 11 then -(113619 / 8) else
  if n = 12 then 1771419 / 16 else 0

/-- **The cumulants at rule `1`**, orders `1` to `12`, of the row `(3/8, 5/8)` on the charges
`(2, 6/5)` (and `0` beyond). -/
noncomputable def oneCumulants : ℕ → ℝ :=
  fun n => if n = 1 then 3 / 2 else if n = 2 then 3 / 20 else if n = 3 then 3 / 100 else
  if n = 4 then -(39 / 1000) else if n = 5 then -(87 / 2500) else
  if n = 6 then 861 / 25000 else if n = 7 then 10311 / 125000 else
  if n = 8 then -(55743 / 1250000) else if n = 9 then -(500847 / 1562500) else
  if n = 10 then -(468759 / 15625000) else if n = 11 then 140490141 / 78125000 else
  if n = 12 then 1409734767 / 781250000 else 0

/-- **The cumulants at rule `2`**, orders `1` to `12`, of the accumulated charge from rule `2`
(and `0` beyond). -/
noncomputable def twoCumulants : ℕ → ℝ :=
  fun n => if n = 1 then 5 / 2 else if n = 2 then 9 / 20 else if n = 3 then 39 / 100 else
  if n = 4 then 63 / 1000 else if n = 5 then -(2031 / 2500) else
  if n = 6 then -(47007 / 25000) else if n = 7 then 82383 / 125000 else
  if n = 8 then 22939911 / 1250000 else if n = 9 then 76626309 / 1562500 else
  if n = 10 then -(1669930227 / 15625000) else
  if n = 11 then -(104443166487 / 78125000) else
  if n = 12 then -(2497854529629 / 781250000) else 0

/-- The cumulants at rule `0` satisfy the moment recursion below order twelve. -/
lemma zeroCumulants_recursion : ∀ n < 12, (1 / 4 : ℝ) * 3 ^ (n + 1) + 3 / 4 =
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * zeroCumulants (i + 1) *
      ((1 / 4 : ℝ) * 3 ^ (n - i) + 3 / 4) := by
  intro n hn
  interval_cases n <;> simp [zeroCumulants, Finset.sum_range_succ, Nat.choose] <;> norm_num

/-- The cumulants at rule `1` satisfy the moment recursion below order twelve. -/
lemma oneCumulants_recursion : ∀ n < 12, (3 / 8 : ℝ) * 2 ^ (n + 1) + 5 / 8 * (6 / 5) ^ (n + 1) =
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * oneCumulants (i + 1) *
      ((3 / 8 : ℝ) * 2 ^ (n - i) + 5 / 8 * (6 / 5) ^ (n - i)) := by
  intro n hn
  interval_cases n <;> simp [oneCumulants, Finset.sum_range_succ, Nat.choose] <;> norm_num

/-- Through production `true` of rule `2` (charge `1`, then rule `0`) the cumulants satisfy the
moment recursion below order twelve. -/
lemma zeroCumulants_shift_recursion : ∀ n < 12,
    (1 / 4 : ℝ) * 4 ^ (n + 1) + 3 / 4 * 2 ^ (n + 1) =
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      (if i + 1 = 1 then 5 / 2 else zeroCumulants (i + 1)) *
      ((1 / 4 : ℝ) * 4 ^ (n - i) + 3 / 4 * 2 ^ (n - i)) := by
  intro n hn
  interval_cases n <;> simp [zeroCumulants, Finset.sum_range_succ, Nat.choose] <;> norm_num

/-- Through production `false` of rule `2` (charge `1`, then rule `1`) the cumulants satisfy the
moment recursion below order twelve. -/
lemma oneCumulants_shift_recursion : ∀ n < 12,
    (3 / 8 : ℝ) * 3 ^ (n + 1) + 5 / 8 * (11 / 5) ^ (n + 1) =
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      (if i + 1 = 1 then 5 / 2 else oneCumulants (i + 1)) *
      ((3 / 8 : ℝ) * 3 ^ (n - i) + 5 / 8 * (11 / 5) ^ (n - i)) := by
  intro n hn
  interval_cases n <;> simp [oneCumulants, Finset.sum_range_succ, Nat.choose] <;> norm_num

/-- The cumulants at rule `2` satisfy the moment recursion below order twelve. -/
lemma twoCumulants_recursion : ∀ n < 12,
    (1 / 2 : ℝ) * ((1 / 4) * 4 ^ (n + 1) + 3 / 4 * 2 ^ (n + 1)) +
      1 / 2 * ((3 / 8) * 3 ^ (n + 1) + 5 / 8 * (11 / 5) ^ (n + 1)) =
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * twoCumulants (i + 1) *
      ((1 / 2 : ℝ) * ((1 / 4) * 4 ^ (n - i) + 3 / 4 * 2 ^ (n - i)) +
        1 / 2 * ((3 / 8) * 3 ^ (n - i) + 5 / 8 * (11 / 5) ^ (n - i))) := by
  intro n hn
  interval_cases n <;> simp [twoCumulants, Finset.sum_range_succ, Nat.choose] <;> norm_num


/-- **The cumulants at a rule with no references, from the moment recursion.** At a proper
subcritical law `Q` and a rule `R` with no references, let `μ n = ∑_p Q_R(p)·f_R(p)^n` and let `κ`
satisfy the moment recursion for `μ` below order `N`. Then the cumulants of `f` from `R` of orders
`1` to `N` are `κ`. -/
private theorem cumulantVector_eq_of_moment_recursion {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (f : G.ProdFun) {R : V} (href : ∀ (p : G.Production R) (S : V), G.mult R p S = 0)
    (κ μ : ℕ → ℝ) (N : ℕ) (hμ : ∀ n, ∑ p, Q R p * f R p ^ n = μ n)
    (hrec : ∀ n < N, μ (n + 1) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * κ (i + 1) * μ (n - i))
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) : G.cumulantVector Q hQ f j R = κ j := by
  rw [cumulantVector_of_forall_mult_eq_zero hQ hsub f href]
  have hfun : (fun B : Finset (Fin j) => ∑ p, Q R p * f R p ^ B.card) = fun B => μ B.card := by
    funext B
    exact hμ _
  have h0 : μ 0 = 1 := by
    rw [← hμ 0]
    simpa using hQ.2 R
  rw [hfun, logSum_card_eq_of_recursion κ μ N h0 hrec _
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (by simpa using hjN), Finset.card_univ, Fintype.card_fin]

/-- **The sources at rule `2` through order twelve.** At `fourthCharge` and equal shares, for
`2 ≤ k ≤ 12`, `b_k(2) = twoCumulants k − (zeroCumulants k + oneCumulants k)/2`. -/
private theorem partitionSource_two_eq (P : fiveRule.PricedGrammar) (hc : P.charge = fourthCharge)
    (hs : P.shares = fiveRule.equalShares) {k : ℕ} (hk2 : 2 ≤ k) (hk12 : k ≤ 12) :
    P.partitionSource P.charge k 2 =
      twoCumulants k - (zeroCumulants k + oneCumulants k) / 2 := by
  have hQ := P.output_isProperLaw
  have hsub := P.isSubcriticalLaw_output
  obtain ⟨p2t, p2f, -⟩ := fourth_values P hc hs
  obtain ⟨w0, w1, -⟩ := leaf_values P hs
    (fun p => by rw [hc]; simp [fourthCharge]) (fun p => by rw [hc]; simp [fourthCharge])
  obtain ⟨a0, b0, a1, b1, -⟩ := fiveRule_prodChargeFun P.charge P.solvedCharge
  have w2 : P.solvedCharge 2 = 5 / 2 := by
    rw [fiveRule_solvedCharge_eq P hs, p2t, p2f]; norm_num
  have g0 : ∀ p, P.charge 0 p = if p then 3 else 1 := fun p => by rw [hc]; simp [fourthCharge]
  have g1 : ∀ p, P.charge 1 p = if p then 2 else 6 / 5 := fun p => by
    rw [hc]; simp [fourthCharge]
  have hp0 : ∀ p, P.prodSolvedCharge 0 p = P.charge 0 p := fun p => by
    cases p
    · exact b0
    · exact a0
  have hp1 : ∀ p, P.prodSolvedCharge 1 p = P.charge 1 p := fun p => by
    cases p
    · exact b1
    · exact a1
  have o0 : ∀ p, P.output 0 p = if p then 1 / 4 else 3 / 4 := fun p => by
    rw [fiveRule_output P hs, w0, hp0, g0]
    cases p <;> norm_num
  have o1 : ∀ p, P.output 1 p = if p then 3 / 8 else 5 / 8 := fun p => by
    rw [fiveRule_output P hs, w1, hp1, g1]
    cases p <;> norm_num
  have o2 : ∀ p, P.output 2 p = 1 / 2 := fun p => by
    rw [fiveRule_output P hs, w2]
    cases p
    · rw [p2f]; norm_num
    · rw [p2t]; norm_num
  -- the terminal rules
  have c0 : ∀ j, 1 ≤ j → j ≤ 12 → P.cumulantVector P.charge j 0 = zeroCumulants j := by
    intro j hj1 hj12
    rw [cumulantVector_eq]
    exact cumulantVector_eq_of_moment_recursion hQ hsub _ (fiveRule_terminal (Or.inl rfl))
      zeroCumulants (fun n => (1 / 4 : ℝ) * 3 ^ n + 3 / 4) 12 (fun n => by simp [o0, g0])
      zeroCumulants_recursion hj1 hj12
  have c1 : ∀ j, 1 ≤ j → j ≤ 12 → P.cumulantVector P.charge j 1 = oneCumulants j := by
    intro j hj1 hj12
    rw [cumulantVector_eq]
    exact cumulantVector_eq_of_moment_recursion hQ hsub _ (fiveRule_terminal (Or.inr rfl))
      oneCumulants (fun n => (3 / 8 : ℝ) * 2 ^ n + 5 / 8 * (6 / 5) ^ n) 12
      (fun n => by simp [o1, g1]) oneCumulants_recursion hj1 hj12
  -- the block quantities of rule `2`
  have hy : fiveRule.condStat P.output hQ P.charge = P.prodSolvedCharge :=
    P.condStat_charge_eq_prodSolvedCharge
  have bq : ∀ (p : Bool) (n : ℕ), 1 ≤ n → n ≤ 12 →
      fiveRule.blockQuantity (fiveRule.condStat P.output hQ P.charge)
        (fiveRule.offspringAggregate P.output hQ P.charge) n 2 p =
        if n = 1 then 5 / 2 else if p then zeroCumulants n else oneCumulants n := by
    intro p n h1 h12
    by_cases hn : n = 1
    · subst hn
      rw [blockQuantity_one, hy]
      cases p
      · simpa using p2f
      · simpa using p2t
    · rw [blockQuantity_of_ne_one _ _ _ hn, offspringAggregate_apply, if_neg hn]
      obtain ⟨u, v, -⟩ := fiveRule_offspring (fiveRule.cumulantVector P.output hQ P.charge n)
      cases p
      · rw [v, ← cumulantVector_eq, c1 n h1 h12]
        rfl
      · rw [u, ← cumulantVector_eq, c0 n h1 h12]
        rfl
  -- the moments of rule `2`
  obtain ⟨ct, hct⟩ : ∃ ct : ℕ → ℝ, ct = fun n => if n = 1 then 5 / 2 else zeroCumulants n :=
    ⟨_, rfl⟩
  obtain ⟨cf, hcf⟩ : ∃ cf : ℕ → ℝ, cf = fun n => if n = 1 then 5 / 2 else oneCumulants n :=
    ⟨_, rfl⟩
  obtain ⟨νt, hνt⟩ : ∃ νt : ℕ → ℝ, νt = fun n => (1 / 4 : ℝ) * 4 ^ n + 3 / 4 * 2 ^ n :=
    ⟨_, rfl⟩
  obtain ⟨νf, hνf⟩ : ∃ νf : ℕ → ℝ, νf = fun n => (3 / 8 : ℝ) * 3 ^ n + 5 / 8 * (11 / 5) ^ n :=
    ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M2 : ℕ → ℝ, M2 = fun n => (1 / 2 : ℝ) * νt n + 1 / 2 * νf n := ⟨_, rfl⟩
  have hM : ∀ {k : ℕ}, k ≤ 12 → ∀ B : Finset (Fin k),
      SetPartition.momentSet (fiveRule.derivationMeasure P.output hQ 2) (fun τ => τ.pathStat
          P.charge) B =
        M2 B.card := by
    intro k hk B
    have hB : B.card ≤ 12 := (Finset.card_le_univ B).trans (by simpa using hk)
    have hexp : ∀ p : Bool, SetPartition.expSum (fun C => fiveRule.blockQuantity
        (fiveRule.condStat P.output hQ P.charge) (fiveRule.offspringAggregate P.output hQ P.charge)
          C.card 2 p) B = SetPartition.expSum (fun C => (if p then ct else cf) C.card) B := fun p =>
      SetPartition.expSum_congr fun t ht htn => by
        rw [bq p t.card (Finset.card_pos.mpr htn) ((Finset.card_le_card ht).trans hB)]
        cases p <;> simp [hct, hcf]
    rw [momentSet_eq_sum_expSum hQ hsub, Fintype.sum_bool, o2, o2, hexp, hexp]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [expSum_card_eq_of_recursion ct νt 12 (by simp [hνt]; norm_num) ?_ B hB,
      expSum_card_eq_of_recursion cf νf 12 (by simp [hνf]; norm_num) ?_ B hB, hM2]
    · intro n hn
      subst hcf hνf
      exact oneCumulants_shift_recursion n hn
    · intro n hn
      subst hct hνt
      exact zeroCumulants_shift_recursion n hn
  have c2 : ∀ j, 1 ≤ j → j ≤ 12 → P.cumulantVector P.charge j 2 = twoCumulants j := by
    intro j hj1 hj12
    rw [cumulantVector_eq, cumulantVector_apply, cumulant_eq_logSum,
      SetPartition.logSum_congr fun t _ _ => hM hj12 t,
      logSum_card_eq_of_recursion twoCumulants M2 12 (by simp [hM2, hνt, hνf]; norm_num) ?_ _
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (by simpa using hj12), Finset.card_univ,
      Fintype.card_fin]
    intro n hn
    subst hM2 hνt hνf
    exact twoCumulants_recursion n hn
  -- the sources of rule `2`, from row `2` of the cumulant system
  have h := congrFun (one_sub_meanMatrix_mulVec_cumulantVector hQ hsub P.charge hk2) 2
  obtain ⟨u, v, -⟩ := fiveRule_offspring (fiveRule.cumulantVector P.output hQ P.charge k)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, ← pricedAvg_offspringAggregate,
    pricedAvg, Fintype.sum_bool, o2, o2, offspringAggregate_apply, offspringAggregate_apply, u, v]
        at h
  change fiveRule.partitionSource P.output hQ P.charge k 2 = _
  rw [← h]
  have e0 := c0 k (by omega) hk12
  have e1 := c1 k (by omega) hk12
  have e2 := c2 k (by omega) hk12
  simp only [cumulantVector_eq] at e0 e1 e2
  rw [e0, e1, e2]
  ring

/-- **The sources of orders four through twelve at rule `2`.** At `fourthCharge` and equal shares,
`b_6(2) = 27/50`, `b_7(2) = −86373/6250`, `b_8(2) = −7347753/125000`, and for every order
`4 ≤ k ≤ 12` the source `b_k(2)` is nonzero while every share gap at rule `2` vanishes, so no
production function `g` gives `b_k = Γ̄ · Gap^m(g)` at every rule. -/
theorem highSource_values (P : fiveRule.PricedGrammar) (hc : P.charge = fourthCharge)
    (hs : P.shares = fiveRule.equalShares) :
    P.partitionSource P.charge 6 2 = 27 / 50 ∧
      P.partitionSource P.charge 7 2 = -(86373 / 6250) ∧
      P.partitionSource P.charge 8 2 = -(7347753 / 125000) ∧
      ∀ k : ℕ, 4 ≤ k → k ≤ 12 →
        P.partitionSource P.charge k 2 ≠ 0 ∧
        ¬ ∃ g : fiveRule.ProdFun, ∀ R, P.partitionSource P.charge k R =
          P.solvedCharge R * fiveRule.shareGap P.charge P.shares P.solvedCharge R (g R) := by
  obtain ⟨p2t, p2f, -⟩ := fourth_values P hc hs
  have hw : ∀ p q : Bool, P.prodSolvedCharge 2 p = P.prodSolvedCharge 2 q := by
    intro p q
    cases p <;> cases q <;> simp [p2t, p2f]
  have hgap := P.shareGap_eq_zero_of_prodSolvedCharge_const 2 hw
  have hne : ∀ k : ℕ, 4 ≤ k → k ≤ 12 → P.partitionSource P.charge k 2 ≠ 0 := by
    intro k hk4 hk12
    rw [partitionSource_two_eq P hc hs (by omega) hk12]
    interval_cases k <;> norm_num [zeroCumulants, oneCumulants, twoCumulants]
  refine ⟨?_, ?_, ?_, fun k hk4 hk12 => ⟨hne k hk4 hk12, fun ⟨g, hg⟩ => ?_⟩⟩
  · rw [partitionSource_two_eq P hc hs (by norm_num) (by norm_num)]
    norm_num [zeroCumulants, oneCumulants, twoCumulants]
  · rw [partitionSource_two_eq P hc hs (by norm_num) (by norm_num)]
    norm_num [zeroCumulants, oneCumulants, twoCumulants]
  · rw [partitionSource_two_eq P hc hs (by norm_num) (by norm_num)]
    norm_num [zeroCumulants, oneCumulants, twoCumulants]
  · have h := hg 2
    rw [hgap, mul_zero] at h
    exact hne k hk4 hk12 h

end CumulantSourceWitness

end PricedGrammars

end HighOrderSources
