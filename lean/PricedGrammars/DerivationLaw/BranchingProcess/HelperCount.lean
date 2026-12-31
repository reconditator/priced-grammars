/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.PolynomialSystem.MarkedAlgebraic
import PricedGrammars.Classical.PolynomialSystem.MarkedRational
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.DerivationLaw.BranchingProcess.SurvivalCertificate

/-!
# Poisson and logarithmic counts against finite helper grammars that finish almost surely

A *finite helper grammar* is a skeleton `G` (every helper rule has a production)
read at proper rows `Q` (`Skeleton.rowsLaw`: the probabilities of the productions of each rule,
read as given), together with *emission data* `e R p ∈ ℕ`: the number of children of the original
rule that the production `p` of the helper `R` emits beside its references to helper rules. The
*count* of a complete derivation is the total number of children emitted at its nodes
(`DerivationLaw.emittedCount`), and its law from `R` is the mass of the derivations from `R`
with each count (`DerivationLaw.emittedCountLaw`). Branching helpers are allowed.

This module reads the count's law off the offspring system `Skeleton.offspringSystem` marked by the
emission data: its generating function is the formal least solution
(`MonotonePolySystem.markedLeastSolution`). When the helper grammar finishes almost surely, the
general mathematics of the marked system gives: the count's generating function is algebraic over
`ℝ[X]`; the count's law is neither a Poisson law at a rate `a > 0` nor the logarithmic law at
`0 < c < 1`; and when every production of positive probability carries at most one helper reference
(a discrete phase-type count) the generating function is rational.

## Main definitions

* `PricedGrammars.DerivationLaw.emittedCount` — the count of a derivation.
* `PricedGrammars.DerivationLaw.emittedCountLaw` — the count's law: the mass of the derivations
  from `R` with count `k`.

## Main results

Throughout, `Q` is proper on a skeleton, and `e` is any
emission data.

* `PricedGrammars.Skeleton.tsum_height_le_emittedCount_rowsLaw` — at finite depth: the mass of the
  derivations of height at most `n` with count `k` is the `k`-th coefficient of the `n`-th iterate
  of the marked offspring system.
* `PricedGrammars.Skeleton.emittedCountLaw_rowsLaw` — **the bridge identity**: the count's law at
  `k` is the `k`-th coefficient of the formal least solution;
  `PricedGrammars.Skeleton.mk_toReal_emittedCountLaw_rowsLaw` — the same as an identity of power
  series.
* `PricedGrammars.Skeleton.mass_rowsLaw_eq_leastSolution`,
  `PricedGrammars.Skeleton.forall_mass_rowsLaw_eq_one_iff` — the mass of the derivations from `R`
  is the least solution of the offspring system at `R`; finishing almost surely from every helper
  is the least solution `𝟙`.
* `PricedGrammars.Skeleton.isAlgebraic_emittedCountLaw` — when every helper finishes almost
  surely, the count's generating function from every helper is algebraic over `ℝ[X]`.
* `PricedGrammars.Skeleton.emittedCountLaw_ne_poissonMeasure`,
  `PricedGrammars.Skeleton.emittedCountLaw_ne_ofReal_pow_div_neg_mul_log` — **no finite helper
  grammar that finishes almost surely produces a Poisson count (rate `a > 0`) or a logarithmic
  count (`0 < c < 1`)**: for every such grammar, emission data and helper, the count's law is
  neither.
* `PricedGrammars.Skeleton.exists_mul_mk_emittedCountLaw_eq_of_linear` — when every helper finishes
  almost surely and every production of positive probability carries at most one helper reference,
  `q · Σ_k P(count = k) X^k = p` for polynomials with `q(0) ≠ 0`.
* `PricedGrammars.DerivationLaw.tsum_emittedCountLaw` — the count's law sums to the mass (any
  offspring law, any skeleton).

## Modeling decisions

* The helper grammar is the finite library's `Skeleton` with proper rows `Q`, read through
  `Skeleton.rowsLaw` and `Skeleton.offspringSystem`: these carry the derivation masses
  (`DerivationLaw.derivMass`), the finite-depth masses (`DerivationLaw.truncMass`) and the
  offspring system that the marked system extends, so the bridge needs only the emission data.
  The probabilities are read, never changed.
* The emission data is a function on productions beside the skeleton, mirroring the mark of the
  marked system; the emitted children are not rules of the helper grammar (they are the original
  rule's children, read as marked leaves), so they add nothing to the derivation.
* "Finishes almost surely" is the mass one of the derivations from every helper rule; helpers that
  no derivation from the start reaches are removed beforehand.
* The count's law is valued in `[0, ∞]` (a mass); the excluded laws are compared as functions of
  `k`: the Poisson masses `poissonMeasure a {k}` and the logarithmic masses
  `ENNReal.ofReal (c^k / (−k log(1 − c)))` (`0` at `k = 0`). The generating functions are read
  through `ENNReal.toReal`.

## Scope

* The algebraicity, Poisson, logarithmic and rationality theorems assume that the derivations from
  EVERY helper rule have mass one; a grammar in which only the start helper finishes almost surely
  is not treated here.
* Helper grammars with countably many productions, and counts of several kinds of children, are
  not covered.
* The rational form gives some `p / q` with `q(0) ≠ 0`; no minimal form and no explicit automaton
  is claimed. A phase-type count produced by helper rules is exhibited by the witness
  `PricedGrammars.GeometricCountWitness.emittedCountLaw_eq`.
* Nothing here concerns charges or shares: the statements hold at every proper row assignment.

## References

* N. Chomsky and M.-P. Schützenberger, *The algebraic theory of context-free languages*, in
  Computer Programming and Formal Systems, North-Holland, 1963.
* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, ch. II.

## Tags

helper rules, derivation count, generating function, algebraic power series, Poisson law,
logarithmic law, phase-type count
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The **count of a derivation**: given, for every production, the number `e R p` of children
it emits, the count of a complete derivation is the total number of children emitted by the
productions at its nodes. -/
def emittedCount (e : ∀ R, G.Production R → ℕ) : ∀ {R : V}, G.Derivation R → ℕ
  | R, .node p ch => e R p + ∑ c : Σ S : V, Fin (G.mult R p S), emittedCount e (ch c.1 c.2)

/-- The **count's law** from `R` at an offspring law `L`: the mass of the complete derivations from
`R` whose count is `k`. -/
def emittedCountLaw (L : ProperLaw G) (e : ∀ R, G.Production R → ℕ) (R : V) (k : ℕ) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R, if emittedCount e τ = k then derivMass L τ else 0

/-- **The count's law sums to the total mass**: summed over `k`, the masses of the derivations
from `R` with count `k` give the mass of all complete derivations from `R`. -/
theorem tsum_emittedCountLaw (L : ProperLaw G) (e : ∀ R, G.Production R → ℕ) (R : V) :
    ∑' k, emittedCountLaw L e R k = mass L R := by
  simp only [emittedCountLaw, mass]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun τ ↦ ?_
  rw [tsum_eq_single (emittedCount e τ) fun k hk ↦ if_neg (Ne.symm hk), if_pos rfl]

end PricedGrammars.DerivationLaw

namespace PricedGrammars.Skeleton

open DerivationLaw PowerSeries

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The count at finite depth is read off the iterates of the marked offspring system**: for
proper rows `Q` on a skeleton, the mass of the derivations from `R` of height at
most `n` whose count is `k` is the `k`-th coefficient of the `n`-th iterate from zero of the
offspring system marked by the emitted counts. -/
theorem tsum_height_le_emittedCount_rowsLaw {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (e : ∀ R, G.Production R → ℕ) (n : ℕ) (R : V) (k : ℕ) :
    (∑' τ : G.Derivation R, if height τ ≤ n ∧ emittedCount e τ = k then
        derivMass (G.rowsLaw Q hQ) τ else 0) =
      ENNReal.ofReal (coeff k ((G.offspringSystem Q hQ.1).markedIterate e X n R)) := by
  generalize hQ.1 = hQ0
  induction n generalizing R k with
  | zero =>
    change _ = ENNReal.ofReal (coeff k ((0 : V → PowerSeries ℝ) R))
    simp only [Pi.zero_apply, map_zero, ENNReal.ofReal_zero]
    refine ENNReal.tsum_eq_zero.2 fun τ ↦ ?_
    cases τ with
    | node p ch => exact if_neg fun h ↦ height_node_ne_zero p ch h.1
  | succ n ih =>
    rw [tsum_derivation_offspring _
      (fun p ch ↦ (G.rowsLaw Q hQ).productionLaw R p *
        if e R p + ∑ c, emittedCount e (ch c) = k then
          ∏ c, (if height (ch c) ≤ n then derivMass (G.rowsLaw Q hQ) (ch c) else 0) else 0)
      (fun p ch ↦ ?_)]
    swap
    · simp only [height_node_le_succ, emittedCount, derivMass]
      by_cases h1 : ∀ c : Σ S : V, Fin (G.mult R p S), height (ch c.1 c.2) ≤ n
      · by_cases h2 : e R p + ∑ c : Σ S : V, Fin (G.mult R p S), emittedCount e (ch c.1 c.2) = k
        · simp [h1, h2]
        · simp [h1, h2]
      · obtain ⟨c, hc⟩ := not_forall.1 h1
        simp only [h1, false_and, if_false]
        split_ifs
        · rw [Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc), mul_zero]
        · rw [mul_zero]
    simp_rw [ENNReal.tsum_mul_left]
    have hit : (G.offspringSystem Q hQ0).markedIterate e X (n + 1) R =
        ∑ p : G.Production R, C (Q R p) * X ^ e R p *
          ∏ c : Σ S : V, Fin (G.mult R p S),
            (G.offspringSystem Q hQ0).markedIterate e X n c.1 := by
      refine (congrFun (MonotonePolySystem.markedIterate_succ
        (F := G.offspringSystem Q hQ0) (m := e) X n) R).trans ?_
      refine (MonotonePolySystem.markedEval_eq_sum_C (F := G.offspringSystem Q hQ0) (m := e) _ _
        R).trans ?_
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change C (Q R p) * X ^ e R p * ∏ S, (G.offspringSystem Q hQ0).markedIterate e X n S ^
        G.mult R p S = _
      rw [Fintype.prod_sigma]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnn : ∀ S j, 0 ≤ coeff j
        ((G.offspringSystem Q hQ0).markedIterate e (X : PowerSeries ℝ) n S) :=
      fun S j ↦ MonotonePolySystem.coeff_markedIterate_nonneg n S j
    rw [hit, map_sum, ENNReal.ofReal_sum_of_nonneg fun p _ ↦ ?_]
    swap
    · exact PowerSeries.coeff_mul_nonneg (PowerSeries.coeff_C_mul_X_pow_nonneg (hQ0 R p) _)
        (PowerSeries.coeff_prod_nonneg _ fun c _ ↦ hnn c.1) k
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [rowsLaw_productionLaw_apply, mul_assoc, coeff_C_mul, ENNReal.ofReal_mul (hQ0 R p),
      coeff_X_pow_mul']
    congr 1
    by_cases hek : e R p ≤ k
    · rw [if_pos hek]
      have key : ∀ x : ℕ, (e R p + x = k) = (x = k - e R p) := fun x ↦ propext (by omega)
      simp_rw [key]
      rw [ENNReal.tsum_pi_ite_sum_eq (fun c τ ↦ emittedCount e τ)
        (fun c τ ↦ if height τ ≤ n then derivMass (G.rowsLaw Q hQ) τ else 0),
        PowerSeries.ofReal_coeff_prod fun c j ↦ hnn c.1 j]
      refine tsum_congr fun z ↦ ?_
      split_ifs
      · refine Finset.prod_congr rfl fun c _ ↦ ?_
        rw [← ih c.1 (z c)]
        refine tsum_congr fun τ ↦ ?_
        by_cases h1 : height τ ≤ n <;> by_cases h2 : emittedCount e τ = z c <;> simp [h1, h2]
      · rfl
    · rw [if_neg hek, ENNReal.ofReal_zero]
      exact ENNReal.tsum_eq_zero.2 fun ch ↦ if_neg (by omega)

/-- **The bridge identity**: for proper rows `Q` on a skeleton, the mass of the
complete derivations from `R` whose count is `k` is the `k`-th coefficient of the formal least
solution of the offspring system marked by the emitted counts. -/
theorem emittedCountLaw_rowsLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (e : ∀ R, G.Production R → ℕ) (R : V) (k : ℕ) :
    emittedCountLaw (G.rowsLaw Q hQ) e R k =
      ENNReal.ofReal (coeff k ((G.offspringSystem Q hQ.1).markedLeastSolution e R)) := by
  set A : ℕ → ℝ≥0∞ := fun n ↦ ∑' τ : G.Derivation R,
    if height τ ≤ n ∧ emittedCount e τ = k then derivMass (G.rowsLaw Q hQ) τ else 0 with hAdef
  have hA : ∀ n, A n = ENNReal.ofReal
      (coeff k ((G.offspringSystem Q hQ.1).markedIterate e (X : PowerSeries ℝ) n R)) :=
    fun n ↦ tsum_height_le_emittedCount_rowsLaw hQ e n R k
  have hAle : ∀ n, A n ≤ emittedCountLaw (G.rowsLaw Q hQ) e R k := fun n ↦
    ENNReal.tsum_le_tsum fun τ ↦ by
      by_cases h1 : height τ ≤ n <;> by_cases h2 : emittedCount e τ = k <;> simp [h1, h2]
  have hA1 : ∀ n, A n ≤ 1 := fun n ↦ (ENNReal.tsum_le_tsum fun τ ↦ by
      by_cases h1 : height τ ≤ n <;> by_cases h2 : emittedCount e τ = k <;> simp [h1, h2]).trans
    (massAt_le_one (G.rowsLaw Q hQ) n R)
  have hbdd : BddAbove (Set.range fun n ↦
      coeff k ((G.offspringSystem Q hQ.1).markedIterate e (X : PowerSeries ℝ) n R)) := by
    refine ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩
    have h := hA1 n
    rw [hA n, ENNReal.ofReal_le_one] at h
    exact h
  refine le_antisymm ?_ ?_
  · rw [emittedCountLaw, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    calc ∑ τ ∈ s, (if emittedCount e τ = k then derivMass (G.rowsLaw Q hQ) τ else 0)
        ≤ A (s.sup height) := by
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun τ hτ ↦ ?_))
            (ENNReal.sum_le_tsum s)
          simp [Finset.le_sup hτ]
      _ ≤ _ := by
          rw [hA]
          exact ENNReal.ofReal_le_ofReal
            (MonotonePolySystem.coeff_markedIterate_le_coeff_markedLeastSolution hbdd _)
  · refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp
      (MonotonePolySystem.tendsto_coeff_markedIterate hbdd)) fun n ↦ ?_
    rw [Function.comp_apply, ← hA]
    exact hAle n

/-- **The total mass of the derivations is the least solution of the offspring system**: for
proper rows `Q` on a skeleton, the probability that a derivation from `R`
finishes is the least solution at `R`. -/
theorem mass_rowsLaw_eq_leastSolution {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (R : V) : mass (G.rowsLaw Q hQ) R = (G.offspringSystem Q hQ.1).leastSolution R := by
  have hit : ∀ n, massAt (G.rowsLaw Q hQ) n R = (G.offspringSystem Q hQ.1).iterate n R :=
    fun n ↦ by
      rw [← truncMass_eq_massAt, truncMass_rowsLaw_eq_ofReal hQ,
        MonotonePolySystem.iterate_eq_ofReal]
  rw [← MonotonePolySystem.iSup_iterate, iSup_apply]
  refine le_antisymm (mass_le_of_massAt_le _ fun n ↦ (hit n).trans_le
    (le_iSup (fun i ↦ (G.offspringSystem Q hQ.1).iterate i R) n))
    (iSup_le fun n ↦ (hit n).symm.trans_le ?_)
  rw [← truncMass_eq_massAt]
  exact truncMass_le_mass _ n R

/-- **Finishing almost surely is a least solution `𝟙`**: for proper rows `Q` on a skeleton,
the derivations from every rule carry total mass one exactly when the least
solution of the offspring system is `𝟙`. -/
theorem forall_mass_rowsLaw_eq_one_iff {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    (∀ R, mass (G.rowsLaw Q hQ) R = 1) ↔ (G.offspringSystem Q hQ.1).leastSolution = 1 := by
  simp_rw [mass_rowsLaw_eq_leastSolution hQ, funext_iff, Pi.one_apply]

/-- The generating function of the count's law is the formal least solution of the marked
offspring system (proper rows). -/
theorem mk_toReal_emittedCountLaw_rowsLaw {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (e : ∀ R, G.Production R → ℕ) (R : V) :
    PowerSeries.mk (fun k ↦ (emittedCountLaw (G.rowsLaw Q hQ) e R k).toReal) =
      (G.offspringSystem Q hQ.1).markedLeastSolution e R := by
  ext k
  rw [coeff_mk, emittedCountLaw_rowsLaw hQ e R k]
  exact ENNReal.toReal_ofReal (MonotonePolySystem.coeff_markedLeastSolution_nonneg _ _)

/-- **The count of a finite helper grammar that finishes has an algebraic generating
function**: for proper rows `Q` on a skeleton whose derivations from every rule
carry total mass one, and any emission data, `Σ_k P(count = k) X^k` is algebraic over `ℝ[X]`. -/
theorem isAlgebraic_emittedCountLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, mass (G.rowsLaw Q hQ) R = 1) (e : ∀ R, G.Production R → ℕ) (R : V) :
    IsAlgebraic (Polynomial ℝ)
      (PowerSeries.mk fun k ↦ (emittedCountLaw (G.rowsLaw Q hQ) e R k).toReal) := by
  rw [mk_toReal_emittedCountLaw_rowsLaw hQ]
  exact MonotonePolySystem.isAlgebraic_markedLeastSolution
    ((forall_mass_rowsLaw_eq_one_iff hQ).1 hfin) R

open ProbabilityTheory in
/-- **No finite helper grammar that finishes produces a Poisson count**: for proper rows `Q` on a
skeleton whose derivations from every rule carry total mass one, any emission data,
any rule `R` and any rate `a > 0`, the count's law from `R` is not the Poisson law. -/
theorem emittedCountLaw_ne_poissonMeasure {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hfin : ∀ R, mass (G.rowsLaw Q hQ) R = 1)
    (e : ∀ R, G.Production R → ℕ) (R : V) {a : NNReal} (ha : 0 < a) :
    emittedCountLaw (G.rowsLaw Q hQ) e R ≠ fun k ↦ poissonMeasure a {k} := by
  intro h
  refine MonotonePolySystem.coeff_markedLeastSolution_ne_poissonMeasure_real (m := e)
    ((forall_mass_rowsLaw_eq_one_iff hQ).1 hfin) R ha (funext fun k ↦ ?_)
  have hk := emittedCountLaw_rowsLaw hQ e R k
  rw [h] at hk
  simp only at hk
  rw [MeasureTheory.measureReal_def, hk]
  exact (ENNReal.toReal_ofReal (MonotonePolySystem.coeff_markedLeastSolution_nonneg _ _)).symm

/-- **No finite helper grammar that finishes produces a logarithmic count**: for proper rows `Q`
on a skeleton whose derivations from every rule carry total mass one, any emission
data, any rule `R` and any `0 < c < 1`, the count's law from `R` is not the logarithmic law
`k ↦ c^k / (−k log(1 − c))` (which is `0` at `k = 0`). -/
theorem emittedCountLaw_ne_ofReal_pow_div_neg_mul_log {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hfin : ∀ R, mass (G.rowsLaw Q hQ) R = 1)
    (e : ∀ R, G.Production R → ℕ) (R : V) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    emittedCountLaw (G.rowsLaw Q hQ) e R ≠
      fun k : ℕ ↦ ENNReal.ofReal (c ^ k / (-(k : ℝ) * Real.log (1 - c))) := by
  intro h
  have hlog : Real.log (1 - c) < 0 := Real.log_neg (by linarith) (by linarith)
  refine MonotonePolySystem.coeff_markedLeastSolution_ne_pow_div_neg_mul_log (m := e)
    ((forall_mass_rowsLaw_eq_one_iff hQ).1 hfin) R hc0 hc1 (funext fun k ↦ ?_)
  have hk := emittedCountLaw_rowsLaw hQ e R k
  rw [h] at hk
  simp only at hk
  have hnn : 0 ≤ c ^ k / (-(k : ℝ) * Real.log (1 - c)) :=
    div_nonneg (pow_nonneg hc0.le k) (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  rw [← ENNReal.toReal_ofReal hnn, hk]
  exact (ENNReal.toReal_ofReal (MonotonePolySystem.coeff_markedLeastSolution_nonneg
    (F := G.offspringSystem Q hQ.1) (m := e) R k)).symm

/-- **The count of a right-linear helper grammar that finishes is rational**: for proper rows `Q` on
a skeleton whose derivations from every rule carry total mass one, if every production of positive
probability carries at most one reference (a discrete phase-type count), then
`q · Σ_k P(count = k) X^k = p` for polynomials `p`, `q` with `q(0) ≠ 0`. -/
theorem exists_mul_mk_emittedCountLaw_eq_of_linear {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hfin : ∀ R, mass (G.rowsLaw Q hQ) R = 1)
    (hlin : ∀ R (p : G.Production R), Q R p ≠ 0 → ∑ S, G.mult R p S ≤ 1)
    (e : ∀ R, G.Production R → ℕ) (R : V) :
    ∃ p q : Polynomial ℝ, q.coeff 0 ≠ 0 ∧ (q : PowerSeries ℝ) *
      PowerSeries.mk (fun k ↦ (emittedCountLaw (G.rowsLaw Q hQ) e R k).toReal) = p := by
  rw [mk_toReal_emittedCountLaw_rowsLaw hQ]
  exact MonotonePolySystem.exists_mul_markedLeastSolution_eq_of_linear
    ((forall_mass_rowsLaw_eq_one_iff hQ).1 hfin) hlin R

end PricedGrammars.Skeleton

end
