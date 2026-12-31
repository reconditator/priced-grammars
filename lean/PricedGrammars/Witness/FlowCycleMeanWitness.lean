/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.FlowPolytopePressure
public import PricedGrammars.Estimation.BranchingDivergenceWitness
import PricedGrammars.DerivationLaw.Census.FlowPolytopeReadings
import PricedGrammars.DerivationLaw.Enumeration.DerivationCount

/-!
# Witness: the greatest mean log-probability of a flow table need not be a cycle mean

The rate at which the greatest probability of a derivation of size `n` falls is the greatest mean
log-probability `ℓ*` over the flow tables. On the one-rule skeleton `A → ⟨A⟩⟨A⟩ | ε` there is one
flow table, the one that gives each production mass one half: a derivation uses the two productions
almost equally often. So `ℓ*` is the average of the two log-probabilities. A closed walk in the
reference graph uses the branching production alone, and its mean is the log-probability of that
production. The two agree only where the two productions are equally likely.

## Main results

* `FlowCycleMeanWitness.isFlowTable_iff` — the flow polytope is one point, `(1/2, 1/2)`.
* `FlowCycleMeanWitness.flowLogMean_eq` — its mean log-probability.
* `FlowCycleMeanWitness.closedWalkMean_eq` — every closed walk in the reference graph has the
  log-probability of the branching production as its mean.
* `FlowCycleMeanWitness.maxFlowLogMean_ne_closedWalkMean` — the greatest mean log-probability is the
  mean of no closed walk when the rows are strictly positive and the two entries differ.
* `FlowCycleMeanWitness.tendsto_realPressure_div` — at strictly positive rows the pressure per order
  tends to that value.

## Modeling decisions

* A closed walk of length `k + 1` in the reference graph is a family of productions indexed by
  `Fin (k + 1)`, read cyclically, each of which references the rule of the next one. A cycle is a
  closed walk, simple or not.
* The rows are strictly positive; that they sum to one is not used.

## Scope

* The one-rule skeleton `A → ⟨A⟩⟨A⟩ | ε`, at strictly positive rows. Where every production has at
  most one reference to a cyclic component the question is not treated here.

## Tags

flow polytope, pressure, cycle mean, reference graph, witness
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace FlowCycleMeanWitness

open Skeleton BranchingDivergence

/-- The table that gives each of the two productions mass one half, on `A → ⟨A⟩⟨A⟩ | ε`. -/
noncomputable def halfTable : (Σ R : Unit, treeSkeleton.Production R) → ℝ := fun _ => 1 / 2

/-- A sum over the productions of `A → ⟨A⟩⟨A⟩ | ε` is a sum of two terms. -/
theorem sum_production (f : (Σ R : Unit, treeSkeleton.Production R) → ℝ) :
    ∑ e, f e = f ⟨(), (true : Bool)⟩ + f ⟨(), (false : Bool)⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_unique]
  change ∑ p : Bool, f ⟨(), p⟩ = _
  exact Fintype.sum_bool _

/-- **The flow polytope is one point**: a table on the two productions of `A → ⟨A⟩⟨A⟩ | ε` is a flow
table exactly when it gives each of them mass one half. -/
theorem isFlowTable_iff (μ : (Σ R : Unit, treeSkeleton.Production R) → ℝ) :
    IsFlowTable treeSkeleton () μ ↔ μ = halfTable := by
  constructor
  · rintro ⟨-, h1, -, h2⟩
    have h3 := h2 ()
    rw [sum_production] at h1 h3
    have h4 : ∑ p : treeSkeleton.Production (), μ ⟨(), p⟩ =
        μ ⟨(), (true : Bool)⟩ + μ ⟨(), (false : Bool)⟩ := by
      change ∑ p : Bool, μ ⟨(), p⟩ = _
      exact Fintype.sum_bool _
    have h5 : (treeSkeleton.mult () (true : Bool) () : ℝ) = 2 := by
      change ((2 : ℕ) : ℝ) = 2
      norm_num
    have h6 : (treeSkeleton.mult () (false : Bool) () : ℝ) = 0 := by
      change ((0 : ℕ) : ℝ) = 0
      norm_num
    rw [h4, h5, h6] at h3
    funext ⟨_, p⟩
    cases p
    · change μ ⟨(), (false : Bool)⟩ = 1 / 2
      linarith
    · change μ ⟨(), (true : Bool)⟩ = 1 / 2
      linarith
  · rintro rfl
    refine ⟨fun _ => by unfold halfTable; norm_num, ?_, fun e _ => Or.inl rfl, fun S => ?_⟩
    · rw [sum_production]
      unfold halfTable
      norm_num
    · rw [sum_production]
      change ∑ _p : Bool, (1 / 2 : ℝ) = 1 / 2 * ((2 : ℕ) : ℝ) + 1 / 2 * ((0 : ℕ) : ℝ)
      rw [Fintype.sum_bool]
      norm_num

/-- **The mean log-probability of the one flow table of `A → ⟨A⟩⟨A⟩ | ε`** is the average of the two
log-probabilities. -/
theorem flowLogMean_eq (Q : treeSkeleton.ProdFun) :
    flowLogMean Q halfTable =
      (Real.log (Q () (true : Bool)) + Real.log (Q () (false : Bool))) / 2 := by
  rw [flowLogMean, sum_production]
  change 1 / 2 * Real.log (Q () (true : Bool)) + 1 / 2 * Real.log (Q () (false : Bool)) = _
  ring

/-- **Every closed walk in the reference graph of `A → ⟨A⟩⟨A⟩ | ε` has the log-probability of the
branching production as its mean**: for productions `e 0, …, e k`, each of which references the rule
of the next one and `e k` that of `e 0`, the mean of `ln Q(e i)` is `ln Q(A → ⟨A⟩⟨A⟩)`. -/
theorem closedWalkMean_eq (Q : treeSkeleton.ProdFun) (k : ℕ)
    (e : Fin (k + 1) → Σ R : Unit, treeSkeleton.Production R)
    (he : ∀ i, treeSkeleton.mult (e i).1 (e i).2 (e (i + 1)).1 ≠ 0) :
    (∑ i, Real.log (Q (e i).1 (e i).2)) / (k + 1) = Real.log (Q () (true : Bool)) := by
  have h : ∀ i, Real.log (Q (e i).1 (e i).2) = Real.log (Q () (true : Bool)) := fun i => by
    have hi := he i
    generalize e i = x at hi ⊢
    obtain ⟨⟨⟩, p⟩ := x
    cases p
    · exact (hi rfl).elim
    · rfl
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- **The greatest mean log-probability is not a cycle mean.** On `A → ⟨A⟩⟨A⟩ | ε`, at strictly
positive rows with different entries, the mean log-probability of a flow table that maximises it
over the flow polytope is the mean of no closed walk in the reference graph. -/
theorem maxFlowLogMean_ne_closedWalkMean {Q : treeSkeleton.ProdFun}
    (hQ : treeSkeleton.IsPositiveLaw Q) (hne : Q () (true : Bool) ≠ Q () (false : Bool))
    {μ : (Σ R : Unit, treeSkeleton.Production R) → ℝ} (hμ : IsFlowTable treeSkeleton () μ)
    (k : ℕ) (e : Fin (k + 1) → Σ R : Unit, treeSkeleton.Production R)
    (he : ∀ i, treeSkeleton.mult (e i).1 (e i).2 (e (i + 1)).1 ≠ 0) :
    flowLogMean Q μ ≠ (∑ i, Real.log (Q (e i).1 (e i).2)) / (k + 1) := by
  rw [closedWalkMean_eq Q k e he, (isFlowTable_iff μ).1 hμ, flowLogMean_eq]
  intro h
  exact hne (Real.log_injOn_pos (hQ () _) (hQ () _) (by linarith))

/-- **The pressure per order tends to the average of the two log-probabilities**: at strictly
positive rows on `A → ⟨A⟩⟨A⟩ | ε`, `𝒫(β)/β → (ln Q(A → ⟨A⟩⟨A⟩) + ln Q(A → ε))/2` as `β → ∞`. -/
theorem tendsto_realPressure_div {Q : treeSkeleton.ProdFun}
    (hQ : treeSkeleton.IsPositiveLaw Q) :
    Tendsto (fun β => treeSkeleton.realPressure Q () β / β) atTop
      (𝓝 ((Real.log (Q () (true : Bool)) + Real.log (Q () (false : Bool))) / 2)) := by
  have hhalf : ∀ ν, IsFlowTable treeSkeleton () ν → ν = halfTable := fun ν h =>
    (isFlowTable_iff ν).1 h
  have href : Condensation.ReachByStep treeSkeleton () () :=
    .single ⟨(true : Bool), two_ne_zero⟩
  have hinf : Infinite (treeSkeleton.Derivation ()) :=
    DerivationCount.infinite_derivation_of_cyclic
      ((Skeleton.absorbing_iff_productive treeSkeleton).2 treeSkeleton_productive)
      ⟨(), href, href⟩
  have h := (pressure_extremeRates treeSkeleton_productive hQ hinf).2.2 halfTable halfTable
    ((isFlowTable_iff _).2 rfl) (fun ν hν => by rw [hhalf ν hν])
    ((isFlowTable_iff _).2 rfl) (fun ν hν => by rw [hhalf ν hν])
  rw [← flowLogMean_eq]
  exact h.2.1

end FlowCycleMeanWitness

end PricedGrammars
