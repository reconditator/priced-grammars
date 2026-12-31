/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Order.MonomialBounds
public import PricedGrammars.DerivationLaw.BranchingProcess.DualWeights
public import PricedGrammars.DerivationLaw.Visitation.LawVisits
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.Classical.NonnegMatrix.BlockClass
import PricedGrammars.Classical.NonnegMatrix.ClassBlockDual
import PricedGrammars.DerivationLaw.BranchingProcess.SurvivalCertificate
import PricedGrammars.DerivationLaw.Moments.VarianceReal

/-!
# When a derivation finishes almost surely: critical laws whose every rule can finish

A derivation from a start `s` finishes with probability one (`q_s = 1`; a law with this property
at every rule is called consistent by Booth and Thompson and tight by Chi and Geman, and both
names allow critical laws) at every subcritical law. This file proves the critical companion: at
proper rows `Q` whose mean matrix has spectral radius at most one, if every rule finishes with
positive probability (`q_R > 0` for every `R`), then every rule finishes with probability one.

## Main results

* `LawVisitsFinishing.one_sub_le_mulVec`, `LawVisitsFinishing.one_sub_add_le_mulVec` — at a solution
  `q ∈ [0, 1]` of the finishing equations, `1 − q` at a rule is at most its mean-matrix average over
  the rule's references, with a strictly positive surplus at a production of positive probability
  that references two rules with `q < 1`.
* `DerivationLaw.massReal_eq_one_of_spectralRadius_le_one`,
  `DerivationLaw.mass_eq_one_of_spectralRadius_le_one` — **critical finishing for an
  offspring law**: if the mean matrix of an offspring law has spectral radius at most one and the
  total weight of the complete derivations from every rule is positive, it is one from every rule.
* `LawVisitation.finishProb_eq_one_of_spectralRadius_le_one` — the same for proper rows `Q`:
  spectral radius at most one and `0 < finishProb Q R` at every rule give
  `finishProb Q s = 1` at every start.

The union bound on a monomial of values in `[0, 1]` and its strict form at a production with two
occurrences kept (`Finset.one_sub_sum_mul_le_prod_pow`, `Finset.one_sub_sum_mul_add_le_prod_pow`)
are proved in `PricedGrammars.Classical.Order.MonomialBounds`.

## Modeling decisions

* **The finishing probability is the one.** `LawVisitation.finishProb Q s` is the total
  probability of the complete derivations from `s`; it is the total weight of the offspring law of
  the rows (`LawVisitation.finishProb_eq_mass`), and the core theorem is stated for an arbitrary
  offspring law through `DerivationLaw.mass` and its real reading `DualWeights.massReal`.
* **Spectral radius as in subcriticality.** The radius is read through the complexification,
  `spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal)`, exactly as
  `Skeleton.IsSubcriticalLaw` reads it; "at most one" covers the critical laws and, again,
  the subcritical ones.
* **Positive finishing at every rule, not only at the start.** The hypothesis
  `∀ R, 0 < finishProb Q R` is read over every rule of the skeleton. It is what excludes the
  rules that never finish (a rule whose every production of positive probability keeps exactly
  one reference that cannot finish).
* **The proof route**, in one line: a smallest nonempty set of rules with `q < 1` closed under
  references is strongly connected, and a left eigenvector of its block at a root at most one
  forces every rule of largest `1 − q` there to keep one unfinishable reference.
* **The rows are an input.** Nothing here builds, edits or reweights a row: `Q` is any proper
  row assignment and the theorems measure the law it defines.

## Scope

* The critical statement assumes that every rule of the skeleton finishes with positive
  probability, and that hypothesis cannot be dropped: on the chain witness of
  `LawVisitsFinishingWitness`, at spectral radius one
  (`LawVisitsFinishingWitness.chainRows_spectralRadius`), one rule never finishes
  (`LawVisitsFinishingWitness.chainRows_finishProb_one`) and the other finishes with probability
  `1/2` (`LawVisitsFinishingWitness.chainRows_finishProb_zero`).
* The statement is one-directional: no converse is stated, nothing here computes a finishing
  probability below one, and laws of spectral radius above one are not treated (that some rule
  then fails to finish is `DerivationLaw.exists_mass_lt_one_of_spectralRadius`).
* No skeleton hypothesis is assumed: unreachable rules and
  unproductive rules are allowed, the latter excluded only through the positivity hypothesis.

## Tags

finishing probability, extinction, critical law, spectral radius, union bound,
strongly connected block, left eigenvector
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

open Matrix

namespace PricedGrammars

namespace LawVisitsFinishing

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The inequality for `1 − q` at a solution of the finishing equations -/

omit [DecidableEq V] in
/-- The mean-matrix average of `1 − q` minus `1 − q`, production by production. Here `P` has rows
that sum to one, and `q` solves the finishing equations `q_R = Σ_p P(p|R)·∏_S q_S^{c_p(S)}`. -/
theorem mulVec_one_sub_sub_eq {P : ∀ R : V, G.Production R → ℝ} {q : V → ℝ}
    (hPsum : ∀ R : V, ∑ p : G.Production R, P R p = 1)
    (hfix : ∀ R : V, q R = ∑ p : G.Production R, P R p * ∏ S, (q S) ^ (G.mult R p S))
    {R : V} :
    (G.meanMatrix P *ᵥ fun S => 1 - q S) R - (1 - q R)
      = ∑ p : G.Production R, P R p * (∑ S, (G.mult R p S : ℝ) * (1 - q S)
          - (1 - ∏ S, (q S) ^ (G.mult R p S))) := by
  rw [← DualWeights.sum_assign_mul_sum_mult, hfix R]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hPsum R]

omit [DecidableEq V] in
/-- **The inequality for `1 − q`.** At a solution `q ∈ [0, 1]` of the finishing equations, `1 − q`
at a rule is at most its mean-matrix average: `1 − q_R ≤ (M·(1 − q))_R`. -/
theorem one_sub_le_mulVec {P : ∀ R : V, G.Production R → ℝ} {q : V → ℝ}
    (hP0 : ∀ R p, 0 ≤ P R p) (hq0 : ∀ S, 0 ≤ q S) (hq1 : ∀ S, q S ≤ 1)
    (hPsum : ∀ R : V, ∑ p : G.Production R, P R p = 1)
    (hfix : ∀ R : V, q R = ∑ p : G.Production R, P R p * ∏ S, (q S) ^ (G.mult R p S))
    {R : V} :
    1 - q R ≤ (G.meanMatrix P *ᵥ fun S => 1 - q S) R := by
  have h := mulVec_one_sub_sub_eq (R := R) hPsum hfix
  have hnn : 0 ≤ ∑ p : G.Production R, P R p * (∑ S, (G.mult R p S : ℝ) * (1 - q S)
      - (1 - ∏ S, (q S) ^ (G.mult R p S))) :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hP0 R p)
      (by linarith [Finset.one_sub_sum_mul_le_prod_pow hq0 hq1 (G.mult R p)])
  linarith

/-- **The inequality for `1 − q` with a surplus.** At a production `p₀` of `R` whose exponent holds
one occurrence at `S₁` and one at `S₂`, the surplus `P(p₀|R)·(1 − q_{S₁})·(1 − q_{S₂})` survives:
`1 − q_R + P(p₀|R)·(1 − q_{S₁})·(1 − q_{S₂}) ≤ (M·(1 − q))_R`, `M` the mean matrix of `P`. Here the
rows `P` are nonnegative and sum to one, and `q`, with values in `[0, 1]`, solves the finishing
equations `q_R = Σ_p P(p|R)·∏_S q_S^{c_p(S)}`. -/
theorem one_sub_add_le_mulVec {P : ∀ R : V, G.Production R → ℝ} {q : V → ℝ}
    (hP0 : ∀ R p, 0 ≤ P R p) (hq0 : ∀ S, 0 ≤ q S) (hq1 : ∀ S, q S ≤ 1)
    (hPsum : ∀ R : V, ∑ p : G.Production R, P R p = 1)
    (hfix : ∀ R : V, q R = ∑ p : G.Production R, P R p * ∏ S, (q S) ^ (G.mult R p S))
    {R : V} (p₀ : G.Production R) (S₁ S₂ : V)
    (hec : ∀ i, Finset.twoSlot S₁ S₂ i ≤ G.mult R p₀ i) :
    1 - q R + P R p₀ * ((1 - q S₁) * (1 - q S₂))
      ≤ (G.meanMatrix P *ᵥ fun S => 1 - q S) R := by
  have h := mulVec_one_sub_sub_eq (R := R) hPsum hfix
  set f : G.Production R → ℝ := fun p => P R p * (∑ S, (G.mult R p S : ℝ) * (1 - q S)
      - (1 - ∏ S, (q S) ^ (G.mult R p S))) with hf
  have hnn : ∀ p ∈ (Finset.univ : Finset (G.Production R)), 0 ≤ f p := fun p _ =>
    mul_nonneg (hP0 R p) (by linarith [Finset.one_sub_sum_mul_le_prod_pow hq0 hq1 (G.mult R p)])
  have hsingle : f p₀ ≤ ∑ p, f p := Finset.single_le_sum hnn (Finset.mem_univ p₀)
  have hp₀ : P R p₀ * ((1 - q S₁) * (1 - q S₂)) ≤ f p₀ :=
    mul_le_mul_of_nonneg_left
      (by linarith [Finset.one_sub_sum_mul_add_le_prod_pow hq0 hq1 (G.mult R p₀) S₁ S₂ hec])
      (hP0 R p₀)
  linarith

end LawVisitsFinishing

namespace DerivationLaw

open PricedGrammars.LawVisitsFinishing PricedGrammars.DualWeights

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **The largest value propagates along every production.** Let `d ≥ 0` satisfy `M d = d` on a
set `K` of rules, `M` the mean matrix of the rows `P`, where `K` contains every rule `j` with
`d(j) > 0` referenced by a production of positive probability of a rule of `K`, and every such
production has at most one reference to the rules with `d > 0`. If `d` is positive somewhere on
`K` and `i ∈ K` has `d(i)` equal to the largest value of `d` on `K`, then every production of
positive probability of `i` references a rule of `K` with that value. -/
private theorem exists_reference_eq_max_of_sum_mult_le_one {P : ∀ R : V, G.Production R → ℝ}
    (hP0 : ∀ R p, 0 ≤ P R p) (hPsum : ∀ R : V, ∑ p : G.Production R, P R p = 1) {d : V → ℝ}
    (hd : ∀ S, 0 ≤ d S) {U K : Finset V} (hmemU : ∀ S, S ∈ U ↔ 0 < d S)
    (hclos : ∀ i ∈ K, ∀ j, 0 < d j → 0 < G.meanMatrix P i j → j ∈ K)
    (heq : ∀ i ∈ K, (G.meanMatrix P *ᵥ d) i = d i)
    (hone : ∀ i ∈ K, ∀ p : G.Production i, 0 < P i p → ∑ j ∈ U, G.mult i p j ≤ 1)
    {m : ℝ} (hm : 0 < m) (hmax : ∀ j ∈ K, d j ≤ m) :
    ∀ i ∈ K, d i = m → ∀ p : G.Production i, 0 < P i p →
      ∃ j ∈ K, 0 < G.mult i p j ∧ d j = m := by
  intro i hi hdi p hp
  set M := G.meanMatrix P with hMdef
  have hdpos : ∀ S ∈ U, 0 < d S := fun S hS => (hmemU S).mp hS
  have hdU : ∀ S, S ∉ U → d S = 0 := fun S hS =>
    le_antisymm (not_lt.mp fun h => hS ((hmemU S).mpr h)) (hd S)
  -- a positive entry of the mean matrix comes from a production of positive probability
  have hMpos : ∀ i (p : G.Production i) j, 0 < P i p → 0 < G.mult i p j → 0 < M i j := by
    intro i p j hp hc
    rw [hMdef]
    exact Skeleton.meanMatrix_pos_of_pos_of_mult_ne_zero (hP0 i) hp hc.ne'
  have hoff : ∀ p' : G.Production i, ∑ j, (G.mult i p' j : ℝ) * d j
      = ∑ j ∈ U, (G.mult i p' j : ℝ) * d j := fun p' =>
    (Finset.sum_subset (Finset.subset_univ U) fun j _ hj => by rw [hdU j hj, mul_zero]).symm
  have hXle : ∀ p' : G.Production i, 0 < P i p' →
      ∑ j, (G.mult i p' j : ℝ) * d j ≤ m := by
    intro p' hp'
    rw [hoff p']
    calc ∑ j ∈ U, (G.mult i p' j : ℝ) * d j
        ≤ ∑ j ∈ U, (G.mult i p' j : ℝ) * m := by
          refine Finset.sum_le_sum fun j hj => ?_
          rcases Nat.eq_zero_or_pos (G.mult i p' j) with h0 | h0
          · rw [h0]; simp
          · exact mul_le_mul_of_nonneg_left
              (hmax j (hclos i hi j (hdpos j hj) (hMpos i p' j hp' h0))) (Nat.cast_nonneg _)
      _ = (∑ j ∈ U, (G.mult i p' j : ℝ)) * m := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * m := by
          refine mul_le_mul_of_nonneg_right ?_ hm.le
          exact_mod_cast hone i hi p' hp'
      _ = m := one_mul _
  have hrow : d i = ∑ p' : G.Production i, P i p' * ∑ j, (G.mult i p' j : ℝ) * d j := by
    rw [DualWeights.sum_assign_mul_sum_mult, heq i hi]
  have hfg : ∀ p' ∈ (Finset.univ : Finset (G.Production i)),
      P i p' * ∑ j, (G.mult i p' j : ℝ) * d j ≤ P i p' * m := by
    intro p' _
    rcases lt_or_eq_of_le (hP0 i p') with hp' | hp'
    · exact mul_le_mul_of_nonneg_left (hXle p' hp') (hP0 i p')
    · rw [← hp', zero_mul, zero_mul]
  have hsums : ∑ p' : G.Production i, P i p' * ∑ j, (G.mult i p' j : ℝ) * d j
      = ∑ p' : G.Production i, P i p' * m := by
    rw [← hrow, hdi, ← Finset.sum_mul, hPsum i, one_mul]
  have hX : ∑ j, (G.mult i p j : ℝ) * d j = m :=
    mul_left_cancel₀ hp.ne' ((Finset.sum_eq_sum_iff_of_le hfg).mp hsums p (Finset.mem_univ p))
  by_contra hc
  push Not at hc
  have hlt0 : ∑ _j : V, (0 : ℝ) < ∑ j, (G.mult i p j : ℝ) * d j := by
    rw [Finset.sum_const_zero, hX]; exact hm
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_lt_of_sum_lt hlt0
  obtain ⟨hc₀, hd₀⟩ := (Real.mul_pos_iff_of_nonneg (Nat.cast_nonneg _)).mp hj₀
  have hj₀U : j₀ ∈ U := by
    by_contra h
    rw [hdU j₀ h] at hd₀
    exact lt_irrefl 0 hd₀
  have hc₀' : 0 < G.mult i p j₀ := Nat.cast_pos.mp hc₀
  have hj₀K : j₀ ∈ K := hclos i hi j₀ (hdpos j₀ hj₀U) (hMpos i p j₀ hp hc₀')
  have hstrict : ∑ j ∈ U, (G.mult i p j : ℝ) * d j < ∑ j ∈ U, (G.mult i p j : ℝ) * m := by
    refine Finset.sum_lt_sum (fun j hj => ?_) ⟨j₀, hj₀U, ?_⟩
    · rcases Nat.eq_zero_or_pos (G.mult i p j) with h0 | h0
      · rw [h0]; simp
      · exact mul_le_mul_of_nonneg_left
          (hmax j (hclos i hi j (hdpos j hj) (hMpos i p j hp h0))) (Nat.cast_nonneg _)
    · exact mul_lt_mul_of_pos_left
        (lt_of_le_of_ne (hmax j₀ hj₀K) (hc j₀ hj₀K hc₀')) hc₀
  have hcap : ∑ j ∈ U, (G.mult i p j : ℝ) * m ≤ m := by
    rw [← Finset.sum_mul]
    calc (∑ j ∈ U, (G.mult i p j : ℝ)) * m ≤ 1 * m :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hone i hi p hp) hm.le
      _ = m := one_mul _
  rw [hoff p] at hX
  linarith

/-- **Critical finishing, real form.** If the mean matrix of an offspring law has spectral radius
at most one and the complete derivations from every rule carry positive total weight, the real
extinction vector is one at every rule. -/
theorem massReal_eq_one_of_spectralRadius_le_one (L : ProperLaw G)
    (hρ : spectralRadius ℂ ((G.meanMatrix (prodProb L)).map Complex.ofReal) ≤ 1)
    (hpos : ∀ R, mass L R ≠ 0) (R : V) : massReal L R = 1 := by
  classical
  have hP0 : ∀ R p, 0 ≤ prodProb L R p := prodProb_nonneg L
  have hq0 : ∀ S, 0 < massReal L S := massReal_pos L hpos
  have hq1 : ∀ S, massReal L S ≤ 1 := massReal_le_one L
  have hPsum : ∀ R : V, ∑ p : G.Production R, prodProb L R p = 1 :=
    fun R => sum_prodProb L
  have hfix : ∀ R : V,
      massReal L R = ∑ p : G.Production R, prodProb L R p * ∏ S, (massReal L S) ^ (G.mult R p S) :=
    fun R => massReal_fix L
  set M := G.meanMatrix (prodProb L) with hMdef
  set d : V → ℝ := fun S => 1 - massReal L S with hddef
  have hMnn : ∀ i j, 0 ≤ M i j := G.meanMatrix_nonneg fun U p => hP0 U p
  by_contra hR1
  set U : Finset V := Finset.univ.filter fun S => massReal L S < 1 with hUdef
  have hmemU : ∀ S, S ∈ U ↔ 0 < d S := fun S => by simp [hUdef, hddef]
  have hdnn : ∀ S, 0 ≤ d S := fun S => sub_nonneg.mpr (hq1 S)
  have hdpos : ∀ S ∈ U, 0 < d S := fun S hS => (hmemU S).mp hS
  have hle : ∀ S, d S ≤ (M *ᵥ d) S := fun S =>
    one_sub_le_mulVec hP0 (fun S => (hq0 S).le) hq1 hPsum hfix
  obtain ⟨K, hKne, hKpos, hclos, hconn⟩ :=
    Matrix.exists_stronglyConnectedOn_blockOn_of_mulVec_pos hMnn
      ⟨R, sub_pos.mpr (lt_of_le_of_ne (hq1 R) hR1)⟩ fun S hS => lt_of_lt_of_le hS (hle S)
  have heq : ∀ i ∈ K, (M *ᵥ d) i = d i :=
    Matrix.mulVec_eq_of_le_of_spectralRadius_le_one hMnn hρ hdnn hclos hconn fun i _ => hle i
  -- no production of positive probability on the set references two rules with `q < 1`
  have hone : ∀ i ∈ K, ∀ p : G.Production i, 0 < prodProb L i p → ∑ j ∈ U, G.mult i p j ≤ 1 := by
    intro i hi p hp
    by_contra hc
    obtain ⟨S₁, hS₁, S₂, hS₂, hec⟩ := Finset.exists_twoSlot_le (G.mult i p) U (by omega)
    have h := one_sub_add_le_mulVec hP0 (fun S => (hq0 S).le) hq1
      hPsum hfix p S₁ S₂ hec
    have h' : d i + prodProb L i p * (d S₁ * d S₂) ≤ d i := by
      have := heq i hi
      simp only [hddef] at this h ⊢
      linarith
    have hpos' : 0 < prodProb L i p * (d S₁ * d S₂) :=
      mul_pos hp (mul_pos (hdpos S₁ hS₁) (hdpos S₂ hS₂))
    linarith
  -- a rule of largest `1 − q`: every production of positive probability keeps one
  obtain ⟨R₁, hR₁K, hmax⟩ := Finset.exists_max_image K d hKne
  have hm : 0 < d R₁ := hKpos R₁ hR₁K
  have hstep := exists_reference_eq_max_of_sum_mult_le_one hP0 hPsum hdnn hmemU hclos heq hone
    hm hmax
  -- so no finite approximation of the mass of a rule of largest `1 − q` is positive
  have hzero : ∀ n : ℕ, ∀ i ∈ K, d i = d R₁ → massAt L n i = 0 := by
    intro n
    induction n with
    | zero => exact fun i hi _ => massAt_zero L
    | succ n ih =>
        intro i hi hdi
        rw [massAt_succ L]
        refine Finset.sum_eq_zero fun p _ => ?_
        rcases eq_or_ne (L.productionLaw i p) 0 with hw | hw
        · rw [hw, zero_mul]
        · have hp : 0 < prodProb L i p := by
            rw [prodProb_eq_toReal]
            exact ENNReal.toReal_pos hw (PMF.apply_ne_top _ _)
          obtain ⟨j, hjK, hjc, hjd⟩ := hstep i hi hdi p hp
          rw [Finset.prod_eq_zero (Finset.mem_univ j)
            (by rw [ih j hjK hjd]; exact zero_pow hjc.ne'), mul_zero]
  have hmass : mass L R₁ = 0 :=
    le_antisymm (mass_le_of_massAt_le L fun n => le_of_eq (hzero n R₁ hR₁K rfl)) (zero_le)
  exact hpos R₁ hmass

/-- **Critical finishing.** If the mean matrix of an offspring law has spectral radius at most one
and the complete derivations from every rule carry positive total weight, they carry total weight
one from every rule. -/
theorem mass_eq_one_of_spectralRadius_le_one (L : ProperLaw G)
    (hρ : spectralRadius ℂ ((G.meanMatrix (prodProb L)).map Complex.ofReal) ≤ 1)
    (hpos : ∀ R, mass L R ≠ 0) (R : V) : mass L R = 1 := by
  have h := massReal_eq_one_of_spectralRadius_le_one L hρ hpos R
  rwa [massReal, ENNReal.toReal_eq_one_iff] at h

end DerivationLaw

namespace LawVisitation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A critical law whose every rule can finish finishes.** At proper rows `Q` whose mean
matrix has spectral radius at most one, if every rule finishes with positive probability, a
derivation from every start finishes with probability one. -/
theorem finishProb_eq_one_of_spectralRadius_le_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hρ : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ 1)
    (hpos : ∀ R : V, 0 < finishProb Q R) (s : V) : finishProb Q s = 1 := by
  rw [finishProb_eq_mass hQ]
  refine DerivationLaw.mass_eq_one_of_spectralRadius_le_one (G.rowsLaw Q hQ) ?_
    (fun R => ?_) s
  · rwa [Skeleton.meanMatrix_prodProb_rowsLaw hQ]
  · rw [← finishProb_eq_mass hQ]
    exact (hpos R).ne'


end LawVisitation

end PricedGrammars
