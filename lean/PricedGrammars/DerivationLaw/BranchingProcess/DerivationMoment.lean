/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.Expectation
public import PricedGrammars.DerivationLaw.BranchingProcess.Derivation
public import PricedGrammars.DerivationLaw.BranchingProcess.Extinction
import PricedGrammars.Classical.Topology.PiTsum

/-!
# First moments of the random tree

Expectations of depth-indexed functionals of the *random complete derivation* — the
tree-valued random variable whose law is `derivPMF` — against the mean
matrix, for a subcritical offspring law.

The mean matrix is the one of `PricedGrammars.DerivationLaw.BranchingProcess.Census`. A
single
probability measure on a single space of trees carries every generation at once, so the
statements are about one random object.

Two functionals are treated, and they are genuinely different:

* `derivMoment` counts the depth-`k` individuals **by type**. Its mean-matrix
  identity is `derivMoment_eq`.
* `depthStat` sums an arbitrary per-production **statistic** over the depth-`k` individuals; at
  `r p = 1 + κ_p`, `κ_p` the cost of `p`, it is the step-charge reading. Its identity is
  `depthStat_eq`, against the statistic mean `statRowMean`.

## Main definitions

* `derivMoment` — the expected number of depth-`k` individuals of type `S` in the
  random complete derivation from `R`.
* `nodeStat`, `statRowMean`, `depthStat` — the statistic reading: the
  statistic collected at depth `k`, the mean statistic of one expansion, and its
  expectation.
* `derivTotalCensus`, `derivSize`, `derivVisits`, `derivTotalStat` — totals over all
  generations: the `y`-weighted census, the number of individuals, the visits to
  one rule, and the accumulated statistic.

## Main results

The step at a rule that finishes with probability one, stated for any law:

* `LawVisitation.tsum_weight_step_of_mass_eq_one` — the weighted sum over the derivations from `R`
  resolves into the production weights and the offspring; only `R` is assumed to finish with
  probability one.
* `LawVisitation.mass_eq_one_of_production` — finishing propagates along used productions.

Every statement below assumes `IsSubcritical L`.

* `tsum_weight_step`, `tsum_weight_step_mulVec` — the induction step for a pair of
  depth-adjacent functionals, in offspring form and in mean-matrix form.
* `tsum_weight_pair` — two distinguished children of the same node contribute
  independently.
* `derivMoment_eq` — `𝔼_R[#{depth-k nodes of type S}] = (Mᵏ)(R,S)`.
* `depthStat_eq` — the same identity for the statistic functional, with
  `statRowMean` in place of the indicator.
* `expect_derivTotalCensus`, `expect_derivSize`, `expect_derivVisits`,
  `expect_derivTotalStat` — the four summed readings as `ℝ≥0∞` Neumann series.

## Modeling decisions

* `IsSubcritical L` is decay of `Mⁿ` against the all-ones vector
  (`PricedGrammars.DerivationLaw.IsSubcritical`); it is what makes `derivPMF`
  a probability law on complete derivations.
* All expectations and Neumann series are in `ℝ≥0∞`, so interchanging the sum over
  generations with the sum over trees needs no summability hypothesis, and the totals may
  be `⊤`.
* The statistic `r` is an arbitrary `ℝ≥0∞`-valued function of the production; no particular charge
  is assumed.

## Scope

* The proofs use subcriticality only through total mass one (`mass_eq_one`), but apart from the step
  at a rule that finishes with probability one the statements here assume `IsSubcritical L`. Forms
  of the step and the derivation law at total mass one at every rule are in
  `PricedGrammars.DerivationLaw.Moments.ConsistentFirstMoment` (`tsum_weight_step_of_consistent`,
  `derivPMFOfConsistent`).
* Only first moments are identified; second moments are in
  `PricedGrammars.DerivationLaw.Moments.Variance`.
* Finiteness of the summed readings is not claimed here.

## Implementation notes

Both identities rest on one induction step, `tsum_weight_step`, stated for an arbitrary
pair of depth-adjacent functionals; the offspring factors through `ENNReal.tsum_pi_prod`, and
the undistinguished factors are total masses, equal to one by `mass_eq_one`.

## Tags

branching process, multitype, mean matrix, first moment, random tree
-/

@[expose] public section

open scoped ENNReal Matrix
open PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- Swap a tsum with a finite sum in `ℝ≥0∞`. -/
lemma tsum_finsetSum {ι β : Type*} (s : Finset ι) (F : ι → β → ℝ≥0∞) :
    ∑' b, ∑ i ∈ s, F i b = ∑ i ∈ s, ∑' b, F i b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [ENNReal.tsum_add, ih]

omit [DecidableEq V] in
/-- Resolving one application of the mean matrix into the production distribution and
the offspring multiplicities. -/
lemma sum_productionLaw_mul_sum (L : ProperLaw G) {R : V}
    (x : V → ℝ≥0∞) :
    ∑ p : G.Production R, L.productionLaw R p * ∑ T : V, (G.mult R p T : ℝ≥0∞) * x T
      = ∑ T : V, lawMeanMatrix L R T * x T := by
  calc ∑ p : G.Production R, L.productionLaw R p * ∑ T : V, (G.mult R p T : ℝ≥0∞) * x T
      = ∑ p : G.Production R, ∑ T : V,
          L.productionLaw R p * ((G.mult R p T : ℝ≥0∞) * x T) :=
        Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    _ = ∑ T : V, ∑ p : G.Production R,
          L.productionLaw R p * ((G.mult R p T : ℝ≥0∞) * x T) := Finset.sum_comm
    _ = ∑ T : V, lawMeanMatrix L R T * x T := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [lawMeanMatrix_apply L T, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => by ring

omit [DecidableEq V] in
/-- One application of the mean matrix, in `mulVec` form. -/
lemma mulVec_apply_lawMeanMatrix (L : ProperLaw G) (x : V → ℝ≥0∞) (R : V) :
    (lawMeanMatrix L *ᵥ x) R = ∑ T : V, lawMeanMatrix L R T * x T := by
  simp [Matrix.mulVec, dotProduct]

/-! ### The induction step, once

`ψ` is the functional at the current depth and `φ` the one a level down; the
only hypothesis is that `ψ` at a node is the sum of `φ` over the offspring. -/

end PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace LawVisitation

open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **Finishing propagates along used productions.** If the derivations from `T` carry total
weight one, so do those from every rule referenced by a production of `T` of nonzero weight. -/
theorem mass_eq_one_of_production (L : ProperLaw G) {T : V} (hT : mass L T = 1)
    (p : G.Production T) (hp : L.productionLaw T p ≠ 0) {S : V} (hS : G.mult T p S ≠ 0) :
    mass L S = 1 := by
  classical
  by_contra hne
  have hlt : mass L S < 1 := lt_of_le_of_ne (mass_le_one L S) hne
  have hprod : ∏ U : V, mass L U ^ G.mult T p U < 1 := by
    rw [← Finset.mul_prod_erase _ (fun U => mass L U ^ G.mult T p U) (Finset.mem_univ S)]
    calc mass L S ^ G.mult T p S * ∏ U ∈ Finset.univ.erase S, mass L U ^ G.mult T p U
        ≤ mass L S * 1 := by
          gcongr
          · exact pow_le_of_le_one zero_le (mass_le_one L S) hS
          · exact Finset.prod_le_one' fun U _ => pow_le_one₀ zero_le (mass_le_one L U)
      _ < 1 := by rw [mul_one]; exact hlt
  have hT' := hT
  rw [mass_recursion L (R := T)] at hT'
  have hsum := sum_productionLaw L (R := T)
  have hwtop : L.productionLaw T p ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← hsum]
    exact Finset.single_le_sum (f := fun q => L.productionLaw T q) (fun _ _ => zero_le)
      (Finset.mem_univ p)
  have hle : ∀ q : G.Production T,
      L.productionLaw T q * ∏ U : V, mass L U ^ G.mult T q U ≤ L.productionLaw T q := fun q => by
    calc L.productionLaw T q * ∏ U : V, mass L U ^ G.mult T q U
        ≤ L.productionLaw T q * 1 := by
          gcongr
          exact Finset.prod_le_one' fun U _ => pow_le_one₀ zero_le (mass_le_one L U)
      _ = L.productionLaw T q := mul_one _
  have hlt' : ∑ q : G.Production T, L.productionLaw T q * ∏ U : V, mass L U ^ G.mult T q U
      < ∑ q : G.Production T, L.productionLaw T q := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ (fun q => L.productionLaw T q) (Finset.mem_univ p)]
    have hrest : ∑ q ∈ Finset.univ.erase p, L.productionLaw T q * ∏ U : V, mass L U ^ G.mult T q U
        ≤ ∑ q ∈ Finset.univ.erase p, L.productionLaw T q := Finset.sum_le_sum fun q _ => hle q
    refine ENNReal.add_lt_add_of_lt_of_le ?_ ?_ hrest
    · refine ne_top_of_le_ne_top ENNReal.one_ne_top (hrest.trans ?_)
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    · calc L.productionLaw T p * ∏ U : V, mass L U ^ G.mult T p U
          = (∏ U : V, mass L U ^ G.mult T p U) * L.productionLaw T p := mul_comm _ _
        _ < 1 * L.productionLaw T p := ENNReal.mul_lt_mul_left hp hwtop hprod
        _ = L.productionLaw T p := one_mul _
  rw [hT', hsum] at hlt'
  exact lt_irrefl _ hlt'

omit [DecidableEq V] in
/-- **The one-level step at a rule that finishes with probability one**: for depth-adjacent
functionals `φ`, `ψ`, the weighted sum over the derivations from `R` resolves into the production
weights and the offspring. Only `R` is assumed to finish with probability one. -/
theorem tsum_weight_step_of_mass_eq_one (L : ProperLaw G)
    (φ ψ : ∀ T : V, G.Derivation T → ℝ≥0∞)
    (hnode : ∀ (T : V) (p : G.Production T)
        (ch : ∀ U, Fin (G.mult T p U) → G.Derivation U),
      ψ T (.node p ch)
        = ∑ c : Σ U : V, Fin (G.mult T p U), φ c.1 (ch c.1 c.2))
    {R : V} (hR : mass L R = 1) :
    (∑' w : G.Derivation R, derivMass L w * ψ R w)
      = ∑ p : G.Production R, L.productionLaw R p *
          ∑ T : V, (G.mult R p T : ℝ≥0∞)
            * (∑' w : G.Derivation T, derivMass L w * φ T w) := by
  classical
  rw [← (derivationEquiv R).symm.tsum_eq (fun w => derivMass L w * ψ R w)]
  rw [ENNReal.tsum_sigma (fun p ch =>
        derivMass L ((derivationEquiv R).symm ⟨p, ch⟩)
          * ψ R ((derivationEquiv R).symm ⟨p, ch⟩)), tsum_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (∑' ch : (∀ T, Fin (G.mult R p T) → G.Derivation T),
      derivMass L (.node p ch) * ψ R (.node p ch)) = _
  rw [← (Equiv.piCurry (fun (T : V) (_ : Fin (G.mult R p T)) =>
        G.Derivation T)).tsum_eq
        (fun ch => derivMass L (.node p ch) * ψ R (.node p ch))]
  set C := (i : V) × Fin (G.mult R p i) with hC
  have hw : ∀ c : (x : C) → G.Derivation x.fst,
      derivMass L (.node p ((Equiv.piCurry fun (T : V) (_ : Fin (G.mult R p T)) =>
          G.Derivation T) c))
        = L.productionLaw R p * ∏ y : C, derivMass L (c y) := fun c =>
    congrArg _ (Finset.prod_congr rfl fun y _ => by cases y; rfl)
  have hc : ∀ c : (x : C) → G.Derivation x.fst,
      ψ R (.node p ((Equiv.piCurry fun (T : V) (_ : Fin (G.mult R p T)) =>
          G.Derivation T) c))
        = ∑ y : C, φ y.1 (c y) := by
    intro c
    rw [hnode]
    exact Finset.sum_congr rfl fun y _ => by cases y; rfl
  simp only [hw, hc]
  have hdist : ∀ c : (x : C) → G.Derivation x.fst,
      (L.productionLaw R p * ∏ y : C, derivMass L (c y)) * (∑ y : C, φ y.1 (c y))
        = L.productionLaw R p
            * ∑ y : C, ((∏ z : C, derivMass L (c z)) * φ y.1 (c y)) :=
    fun c => by rw [mul_assoc, Finset.mul_sum]
  simp only [hdist]
  rw [ENNReal.tsum_mul_left]
  by_cases hp : L.productionLaw R p = 0
  · rw [hp, zero_mul, zero_mul]
  congr 1
  rw [DerivationLaw.tsum_finsetSum]
  have key : ∀ y : C,
      (∑' c : (x : C) → G.Derivation x.fst,
        (∏ z : C, derivMass L (c z)) * φ y.1 (c y))
      = ∑' w : G.Derivation y.1, derivMass L w * φ y.1 w := by
    intro y
    have hrw : ∀ c : (x : C) → G.Derivation x.fst,
        (∏ z : C, derivMass L (c z)) * φ y.1 (c y)
          = ∏ z : C, (if z = y then derivMass L (c z) * φ z.1 (c z)
                      else derivMass L (c z)) := by
      intro c
      rw [← Finset.mul_prod_erase _ (fun z : C => derivMass L (c z)) (Finset.mem_univ y),
        ← Finset.mul_prod_erase _ (fun z : C => if z = y then
            derivMass L (c z) * φ z.1 (c z) else derivMass L (c z))
          (Finset.mem_univ y), if_pos rfl,
        Finset.prod_congr rfl (fun z hz => if_neg (Finset.ne_of_mem_erase hz))]
      ring
    simp only [hrw]
    rw [ENNReal.tsum_pi_prod (β := fun x : C => G.Derivation x.fst)
      (fun z w => if z = y then derivMass L w * φ z.1 w else derivMass L w)]
    rw [Finset.prod_eq_single y]
    · simp
    · intro z _ hz
      simp only [if_neg hz]
      exact mass_eq_one_of_production L hR p hp z.2.pos.ne'
    · intro hy; exact absurd (Finset.mem_univ y) hy
  rw [Finset.sum_congr rfl fun y _ => key y, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun T _ => by simp [Finset.sum_const, nsmul_eq_mul]

end LawVisitation

end PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The step.** For depth-adjacent functionals, the weighted sum over trees resolves into the
production distribution and the offspring. Here `L` is subcritical, and `ψ` at a derivation is the
sum of `φ` over the sub-derivations directly below its root. -/
lemma tsum_weight_step (L : ProperLaw G) (hsub : IsSubcritical L)
    (φ ψ : ∀ T : V, G.Derivation T → ℝ≥0∞)
    (hnode : ∀ (T : V) (p : G.Production T)
        (ch : ∀ U, Fin (G.mult T p U) → G.Derivation U),
      ψ T (.node p ch)
        = ∑ c : Σ U : V, Fin (G.mult T p U), φ c.1 (ch c.1 c.2))
    {R : V} :
    (∑' w : G.Derivation R, derivMass L w * ψ R w)
      = ∑ p : G.Production R, L.productionLaw R p *
          ∑ T : V, (G.mult R p T : ℝ≥0∞)
            * (∑' w : G.Derivation T, derivMass L w * φ T w) :=
  LawVisitation.tsum_weight_step_of_mass_eq_one L φ ψ hnode (mass_eq_one L hsub R)

/-- The step, in mean-matrix form. Here `L` is subcritical, and `ψ` at a derivation is the sum of
`φ` over the sub-derivations directly below its root. -/
lemma tsum_weight_step_mulVec (L : ProperLaw G) (hsub : IsSubcritical L)
    (φ ψ : ∀ T : V, G.Derivation T → ℝ≥0∞)
    (hnode : ∀ (T : V) (p : G.Production T)
        (ch : ∀ U, Fin (G.mult T p U) → G.Derivation U),
      ψ T (.node p ch)
        = ∑ c : Σ U : V, Fin (G.mult T p U), φ c.1 (ch c.1 c.2))
    {R : V} :
    (∑' w : G.Derivation R, derivMass L w * ψ R w)
      = ∑ T : V, lawMeanMatrix L R T
          * (∑' w : G.Derivation T, derivMass L w * φ T w) :=
  (tsum_weight_step L hsub φ ψ hnode).trans (sum_productionLaw_mul_sum L _)

/-- **Two distinguished coordinates.** Distinct children of the same node contribute independently,
so the weighted sum over offspring tuples factors into the two single-child expectations. This is
the cross-term lemma a second moment needs. Here `L` is subcritical. -/
theorem tsum_weight_pair (L : ProperLaw G) (hsub : IsSubcritical L)
    {R : V} (p : G.Production R) (φ φ' : ∀ T : V, G.Derivation T → ℝ≥0∞)
    (y y' : Σ U : V, Fin (G.mult R p U)) (hyy' : y ≠ y') :
    (∑' c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.fst),
        (∏ z, derivMass L (c z)) * (φ y.1 (c y) * φ' y'.1 (c y')))
      = (∑' w : G.Derivation y.1, derivMass L w * φ y.1 w)
        * (∑' w : G.Derivation y'.1, derivMass L w * φ' y'.1 w) := by
  classical
  set g : ∀ z : (Σ U : V, Fin (G.mult R p U)), G.Derivation z.fst → ℝ≥0∞ :=
    fun z w =>
      if z = y then derivMass L w * φ z.1 w
      else if z = y' then derivMass L w * φ' z.1 w
      else derivMass L w with hg
  have hy'mem : y' ∈ (Finset.univ :
      Finset (Σ U : V, Fin (G.mult R p U))).erase y :=
    Finset.mem_erase.mpr ⟨fun h => hyy' h.symm, Finset.mem_univ y'⟩
  have hrw : ∀ c : (x : (Σ U : V, Fin (G.mult R p U))) → G.Derivation x.fst,
      (∏ z, derivMass L (c z)) * (φ y.1 (c y) * φ' y'.1 (c y'))
        = ∏ z, g z (c z) := by
    intro c
    rw [← Finset.mul_prod_erase _ (fun z => derivMass L (c z)) (Finset.mem_univ y),
      ← Finset.mul_prod_erase _ (fun z => derivMass L (c z)) hy'mem,
      ← Finset.mul_prod_erase _ (fun z => g z (c z)) (Finset.mem_univ y),
      ← Finset.mul_prod_erase _ (fun z => g z (c z)) hy'mem]
    have h1 : g y (c y) = derivMass L (c y) * φ y.1 (c y) := by simp [hg]
    have h2 : g y' (c y') = derivMass L (c y') * φ' y'.1 (c y') := by
      simp [hg, Ne.symm hyy']
    have h3 : ∀ z ∈ ((Finset.univ :
        Finset (Σ U : V, Fin (G.mult R p U))).erase y).erase y',
        g z (c z) = derivMass L (c z) := by
      intro z hz
      have hzy : z ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
      have hzy' : z ≠ y' := (Finset.mem_erase.mp hz).1
      simp [hg, hzy, hzy']
    rw [h1, h2, Finset.prod_congr rfl h3]
    ring
  rw [tsum_congr hrw]
  rw [ENNReal.tsum_pi_prod
    (β := fun x : (Σ U : V, Fin (G.mult R p U)) => G.Derivation x.fst) g]
  rw [← Finset.mul_prod_erase _ (fun z => ∑' w, g z w) (Finset.mem_univ y),
    ← Finset.mul_prod_erase _ (fun z => ∑' w, g z w) hy'mem]
  have hrest : ∏ z ∈ ((Finset.univ :
      Finset (Σ U : V, Fin (G.mult R p U))).erase y).erase y',
      (∑' w, g z w) = 1 := by
    refine Finset.prod_eq_one fun z hz => ?_
    have hzy : z ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
    have hzy' : z ≠ y' := (Finset.mem_erase.mp hz).1
    simp only [hg, if_neg hzy, if_neg hzy']
    exact mass_eq_one L hsub z.1
  rw [hrest, mul_one]
  congr 1
  · exact tsum_congr fun w => by simp [hg]
  · exact tsum_congr fun w => by simp [hg, Ne.symm hyy']

/-! ### The census moment -/

/-- The expected number of type-`S` individuals at depth `k` of the random
complete derivation from `R`. -/
noncomputable def derivMoment (L : ProperLaw G) (k : ℕ) (R S : V) : ℝ≥0∞ :=
  ∑' w : G.Derivation R, derivMass L w * (derivCensus w k S : ℝ≥0∞)

/-- The generation census at a node, summed over the offspring, after casting. -/
lemma derivCensus_node_succ_cast {R : V} (p : G.Production R)
    (ch : ∀ U, Fin (G.mult R p U) → G.Derivation U) (k : ℕ) (S : V) :
    ((derivCensus (.node p ch) (k + 1) S : ℕ) : ℝ≥0∞)
      = ∑ c : Σ U : V, Fin (G.mult R p U),
          ((derivCensus (ch c.1 c.2) k S : ℕ) : ℝ≥0∞) := by
  rw [Fintype.sum_sigma, derivCensus_node_succ]
  simp only [Finset.sum_apply, Nat.cast_sum]

/-- **First moment of the random tree.** The expected number of type-`S` individuals at depth `k` of
the random complete derivation from `R` is `(Mᵏ) R S`. Here `L` is subcritical. -/
theorem derivMoment_eq (L : ProperLaw G) (hsub : IsSubcritical L)
    (k : ℕ) (R S : V) : derivMoment L k R S = (lawMeanMatrix L ^ k) R S := by
  classical
  induction k generalizing R with
  | zero =>
      rw [pow_zero, Matrix.one_apply, derivMoment]
      have hw : ∀ w : G.Derivation R,
          derivMass L w * (derivCensus w 0 S : ℝ≥0∞)
            = derivMass L w * (if R = S then 1 else 0) := by
        intro w
        rw [derivCensus_zero]
        by_cases hRS : R = S
        · subst hRS; simp [single]
        · simp [single, hRS, Ne.symm hRS]
      rw [tsum_congr hw, ENNReal.tsum_mul_right, ← mass, mass_eq_one L hsub R,
        one_mul]
  | succ k ih =>
      rw [derivMoment,
        tsum_weight_step_mulVec L hsub (fun T w => (derivCensus w k S : ℝ≥0∞))
          (fun T w => (derivCensus w (k + 1) S : ℝ≥0∞))
          (fun T p ch => derivCensus_node_succ_cast p ch k S)]
      have hI : ∀ T, (∑' w : G.Derivation T, derivMass L w * (derivCensus w k S : ℝ≥0∞))
          = (lawMeanMatrix L ^ k) T S := fun T => ih T
      simp only [hI]
      rw [pow_succ' (lawMeanMatrix L) k, Matrix.mul_apply]

/-! ### The statistic moment -/

/-- The statistic collected at depth `k`: the sum of `r p` over the depth-`k` individuals, `p` being
the production each of them expands by. A node with no references collects `r` of its production
like any other. -/
noncomputable def nodeStat (r : ∀ T : V, G.Production T → ℝ≥0∞) :
    ∀ {R : V}, G.Derivation R → ℕ → ℝ≥0∞
  | R, .node p _, 0 => r R p
  | R, .node p ch, k + 1 =>
      ∑ c : Σ U : V, Fin (G.mult R p U), nodeStat r (ch c.1 c.2) k

omit [DecidableEq V] in
/-- Unfolding `nodeStat` at a node one level down: the depth-`k+1` statistic of a
node is the sum of the depth-`k` statistics of its offspring. -/
lemma nodeStat_node_succ (r : ∀ T : V, G.Production T → ℝ≥0∞) {R : V}
    (p : G.Production R) (ch : ∀ U, Fin (G.mult R p U) → G.Derivation U) (k : ℕ) :
    nodeStat r (.node p ch) (k + 1)
      = ∑ c : Σ U : V, Fin (G.mult R p U), nodeStat r (ch c.1 c.2) k := rfl

/-- The mean statistic of one expansion at `R` — the `ℝ≥0∞` analogue of the mean step-charge vector
`d(R) = Σ_p P(p∣R)·(1 + κ_p)`, `κ_p` the cost of `p`. -/
noncomputable def statRowMean (L : ProperLaw G)
    (r : ∀ T : V, G.Production T → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑ p : G.Production R, L.productionLaw R p * r R p

/-- The expected statistic collected at depth `k` of the random complete derivation. -/
noncomputable def depthStat (L : ProperLaw G)
    (r : ∀ T : V, G.Production T → ℝ≥0∞) (k : ℕ) (R : V) : ℝ≥0∞ :=
  ∑' w : G.Derivation R, derivMass L w * nodeStat r w k

/-- **First moment of the statistic.** The expected statistic collected at depth `k`
is `(Mᵏ ·ᵥ r̄) R`, where `r̄` is the mean statistic of one expansion.

At the step charge `r p = 1 + κ_p`, `r̄` is the mean step-charge vector, and summing over `k` gives
the expected step charge. Here `L` is subcritical. -/
theorem depthStat_eq (L : ProperLaw G) (hsub : IsSubcritical L)
    (r : ∀ T : V, G.Production T → ℝ≥0∞) (k : ℕ) (R : V) :
    depthStat L r k R = ((lawMeanMatrix L ^ k) *ᵥ statRowMean L r) R := by
  classical
  induction k generalizing R with
  | zero =>
      rw [pow_zero, Matrix.one_mulVec, depthStat]
      rw [tsum_derivation
        (fun w => derivMass L w * nodeStat r w 0) (fun T w => derivMass L w)
        (fun p => L.productionLaw R p * r R p)
        (fun p ch => by
          change (L.productionLaw R p * ∏ c : Σ U : V, Fin (G.mult R p U),
              derivMass L (ch c.1 c.2)) * r R p = _
          ring)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.prod_congr rfl fun T _ => by
        rw [show (∑' w : G.Derivation T, derivMass L w) = 1 from
          mass_eq_one L hsub T]]
      simp
  | succ k ih =>
      rw [depthStat,
        tsum_weight_step_mulVec L hsub (fun T w => nodeStat r w k)
          (fun T w => nodeStat r w (k + 1))
          (fun T p ch => nodeStat_node_succ r p ch k)]
      have hI : ∀ T, (∑' w : G.Derivation T, derivMass L w * nodeStat r w k)
          = ((lawMeanMatrix L ^ k) *ᵥ statRowMean L r) T := fun T => ih T
      simp only [hI]
      rw [pow_succ' (lawMeanMatrix L) k, ← Matrix.mulVec_mulVec,
        mulVec_apply_lawMeanMatrix]

/-! ### Totals over all generations

Summing the per-generation moments over `k`. In `ℝ≥0∞` the interchange is
unconditional (`ENNReal.tsum_comm`), so no summability hypothesis appears.

The census total is stated once against an arbitrary nonnegative weight vector
`y`; derivation *size* is the case `y = fun _ => 1`, and the *visitation*
count of a single rule is the case `y = Pi.single`. -/

omit [DecidableEq V] in
/-- A matrix applied to a one-hot vector reads off an entry. -/
lemma mulVec_single_apply {α : Type*} [NonAssocSemiring α] [DecidableEq V]
    (M : Matrix V V α) (T s : V) : (M *ᵥ Pi.single T 1) s = M s T := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The census of a complete derivation across all generations, weighted by `y`. -/
noncomputable def derivTotalCensus (G : Skeleton V) {R : V}
    (w : G.Derivation R) (y : V → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k, ∑ S, (derivCensus w k S : ℝ≥0∞) * y S

/-- **Expected total census.** The expectation of the `y`-weighted total census of the random
complete derivation is the Neumann series of the mean matrix against `y`. Here `L` is subcritical.
-/
theorem expect_derivTotalCensus (L : ProperLaw G) (hsub : IsSubcritical L)
    (y : V → ℝ≥0∞) (R : V) :
    PMF.expect (derivPMF L hsub R) (fun w => derivTotalCensus G w y)
      = ∑' k, ((lawMeanMatrix L ^ k) *ᵥ y) R := by
  classical
  rw [PMF.expect_def]
  have h1 : ∀ w : G.Derivation R,
      derivPMF L hsub R w * derivTotalCensus G w y
        = ∑' k, ∑ S, derivMass L w * ((derivCensus w k S : ℝ≥0∞) * y S) := by
    intro w
    rw [derivPMF_apply, derivTotalCensus, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun k => Finset.mul_sum _ _ _
  rw [tsum_congr h1, ENNReal.tsum_comm]
  refine tsum_congr fun k => ?_
  rw [tsum_finsetSum]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h2 : ∀ w : G.Derivation R,
      derivMass L w * ((derivCensus w k S : ℝ≥0∞) * y S)
        = (derivMass L w * (derivCensus w k S : ℝ≥0∞)) * y S :=
    fun w => (mul_assoc _ _ _).symm
  rw [tsum_congr h2, ENNReal.tsum_mul_right, ← derivMoment, derivMoment_eq L hsub]

/-- The size of a complete derivation: its number of individuals. -/
noncomputable def derivSize (G : Skeleton V) {R : V}
    (w : G.Derivation R) : ℝ≥0∞ :=
  derivTotalCensus G w (fun _ => 1)

/-- **Expected derivation size.** Here `L` is subcritical. -/
theorem expect_derivSize (L : ProperLaw G) (hsub : IsSubcritical L) (R : V) :
    PMF.expect (derivPMF L hsub R) (fun w => derivSize G w)
      = ∑' k, ((lawMeanMatrix L ^ k) *ᵥ fun _ => (1 : ℝ≥0∞)) R :=
  expect_derivTotalCensus L hsub _ R

/-- The number of visits the derivation makes to a single rule `T`, across all
generations. -/
noncomputable def derivVisits (G : Skeleton V) {R : V}
    (w : G.Derivation R) (T : V) : ℝ≥0∞ :=
  derivTotalCensus G w (Pi.single T 1)

/-- **Expected visitation.** The expected number of type-`T` individuals in the random complete
derivation from `s`, across all generations, is the entrywise Neumann series `Σ_k (Mᵏ)(s,T)`. Here
`L` is subcritical. -/
theorem expect_derivVisits (L : ProperLaw G) (hsub : IsSubcritical L)
    (s T : V) :
    PMF.expect (derivPMF L hsub s) (fun w => derivVisits G w T)
      = ∑' k, (lawMeanMatrix L ^ k) s T :=
  (expect_derivTotalCensus L hsub (Pi.single T 1) s).trans
    (tsum_congr fun _ => mulVec_single_apply _ T s)

/-- The total statistic collected along a complete derivation. -/
noncomputable def derivTotalStat (r : ∀ T : V, G.Production T → ℝ≥0∞) {R : V}
    (w : G.Derivation R) : ℝ≥0∞ :=
  ∑' k, nodeStat r w k

/-- **Expected accumulated statistic.** At `r p = 1 + κ_p` this is the expected step charge, and the
right-hand side is the Neumann series of the mean step-charge vector. Here `L` is subcritical. -/
theorem expect_derivTotalStat (L : ProperLaw G) (hsub : IsSubcritical L)
    (r : ∀ T : V, G.Production T → ℝ≥0∞) (R : V) :
    PMF.expect (derivPMF L hsub R) (fun w => derivTotalStat r w)
      = ∑' k, ((lawMeanMatrix L ^ k) *ᵥ statRowMean L r) R := by
  classical
  rw [PMF.expect_def]
  have h1 : ∀ w : G.Derivation R,
      derivPMF L hsub R w * derivTotalStat r w
        = ∑' k, derivMass L w * nodeStat r w k := by
    intro w
    rw [derivPMF_apply, derivTotalStat, ← ENNReal.tsum_mul_left]
  rw [tsum_congr h1, ENNReal.tsum_comm]
  exact tsum_congr fun k => by rw [← depthStat, depthStat_eq L hsub]

end PricedGrammars.DerivationLaw
