/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.ComponentSystems
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.Classical.Analysis.FinitePositiveLowerBound
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.Classical.NonnegMatrix.SubstochasticLeak
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.Estimation.CorpusCounts
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The occupancy of a component block and its in-component row sums

Convergence, the linear equation, the one-rule closed form, the radius certified.

For a nonnegative matrix `M` and a set `C` of rules, the component occupancy
`componentOccupancy M C = Σ_k (M_C)^k 𝟙` is the Neumann series of the zero-padded principal block
`M_C` of `M` on `C`, applied to the all-ones vector.

This module shows that whenever the whole matrix has spectral radius below one the occupancy is an
honest finite quantity on every component: its series converges at every rule, it solves
`occ(S) = 1 + Σ_{T ∈ C} M(S,T) · occ(T)` at every rule `S` of `C`, and on a one-rule component
`{R}` it is `1 / (1 − ρ)`, with `ρ` the component radius, which is then the self-entry `M(R,R)`.
The one general statement is then read at the mean matrix of every priced grammar and at the mean
matrix on the skeleton of the drawn rows of every cut pricing, on a skeleton.

Alongside it the module computes the in-component row sum of a mean matrix — restricting the row at
a rule `R` to the rules of `R`'s own component of the dependency graph leaves the expected number of
children that STAY in the component — and bounds it in a linear component. In a linear component
every production keeps at most one occurrence inside the component, so a proper nonnegative row of
an assignment has in-component row sum at most one there; at a rule with a production that leaves
the component the bound is strict at strictly positive rows, because that production carries
positive mass and keeps no occurrence at all. For the component block of the mean matrix the radius
conclusion needs no row-sum input: a principal block never has the larger radius, so subcriticality
of the whole mean matrix already puts every component block strictly below one. Conversely, the row
sums alone bound the block of a component that is not branching, at proper strictly positive rows of
a productive skeleton: a production leaving the component makes every nonempty subset of it leak.

## Main results

### In-component row sums of a linear component

* `Condensation.sum_component_meanMatrix_le_one_of_isLinearComponent` — on a skeleton,
  in a
  linear component a proper nonnegative assignment has in-component row sums at most one, at every
  rule of the component.
* `Condensation.sum_component_meanMatrix_lt_one_of_hasExit` — strictly below one at a rule with a
  production that leaves the component (in a linear component), when the assignment is strictly
  positive on every production of the grammar and sums to one at every rule.
* `Skeleton.PricedGrammar.rowSums_and_componentRadius_of_isLinearComponent` — the row-sum statements
  together with the class-block radius bound, in a linear component at the output of a priced
  grammar on a skeleton.
* `NaturalDomain.sum_meanMatrix_le_one_sub_of_leak` — on a skeleton, at proper rows,
  in a component every production of which keeps at most one occurrence inside, a production
  keeping no occurrence inside a subset `D` of the component leaks: the row sum over `D` at its
  rule is at most one minus the row entry of that production.
* `NaturalDomain.spectralRadius_blockOn_component_lt_one` — on a productive skeleton, at
  proper strictly positive rows, the block of the mean matrix on a component that is not branching
  has spectral radius below one; no subcriticality of the whole mean matrix is assumed.

### The component occupancy

* The radius of a one-rule block of a nonnegative matrix is its self-entry
  (`Matrix.componentRadius_singleton`, proved in
  `PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries`).
* `summable_componentOccupancy`, `componentOccupancy_eq_one_add_sum`,
  `componentOccupancy_eq_one_div_of_eq_singleton` — convergence, the linear equation on the
  component, and the one-rule closed form, for a nonnegative matrix of spectral radius below one; at
  the mean matrix of a priced grammar, or on the skeleton of the drawn rows of a cut pricing, on a
  skeleton, these apply as they stand (the mean matrices are nonnegative and
  subcritical).
* `Skeleton.PricedGrammar.summable_componentOccupancy`,
  `Skeleton.PricedGrammar.componentOccupancy_eq_one_add_sum`,
  `Skeleton.PricedGrammar.componentOccupancy_eq_one_div`,
  `Skeleton.PricedGrammar.sum_component_meanMat_le_one_of_isLinearComponent` and the
  `Skeleton.CutPricing` forms — the occupancy of a component and the row sums of a linear
  component.

## Modeling decisions

* **Components are the dependency graph's**, `Condensation.component`; the in-component row sum at
  a rule `S`
  of the component of `R` is the sum over `Condensation.component G R`, which equals the component
  of `S` itself (`Condensation.component_eq_of_mem`), so the two readings agree. The general
  occupancy statement asks nothing of `C`; the readings on a grammar take `C` to be the component
  `Condensation.component G R` of a rule.
* **The row-sum bound is on the assignment, not on the skeleton.** The `≤ 1` statement asks only
  that the assignment be nonnegative and sum to one at every rule; the strict statement asks in
  addition that it be strictly positive on every production. The mean matrix of a priced
  grammar is one instance and is never assumed.
* **Finite means summable.** The occupancy is defined as a `tsum` with junk value `0`; its
  finiteness is stated as summability of the series at every rule, together with the linear
  equation that the `tsum` then satisfies.
* **The radius input of the priced readings is global.** The radius is read through
  `Matrix.componentRadius`, the real radius of the zero-padded principal block; subcriticality of
  the whole mean matrix bounds every principal block
  (`Matrix.componentRadius_lt_one_of_spectralRadius_lt_one`) by entrywise monotonicity of the
  radius, which needs no irreducibility; no component radius is computed.
* **The non-branching bound reads the rows instead.** On an acyclic component the block is the
  self-entry `0`. On a linear cyclic one the in-component row sums are at most one, and every
  nonempty subset of the component has a rule with a production keeping no occurrence inside the
  subset (a production leaving the component, which productivity provides, or one leaving the
  subset), so that row sum falls below one by at least the least row entry; this bounds the block
  below one (`Matrix.spectralRadius_lt_one_of_deficient`).

## Scope

* The radius clause does not use linearity and is not a consequence of the row-sum clauses: it is
  proved from subcriticality of the whole mean matrix.
* The one-rule closed form needs no cyclicity: on an acyclic one-rule component the self-entry is
  `0` and the formula reads `1`.
* Nothing here computes a component radius of a component with more than one rule, gives a lower
  bound for it, or claims that a component with an in-component row sum above one has radius above
  one — in a branching component it need not
  (`BranchingRowSum.rowSum_above_one_with_subcritical_outputs`). Nothing is said about a component
  radius at or above one.
* The occupancy is not identified with a count of derivation nodes nor bounded in terms of the
  grammar; no statement is made about derivations, and the acyclic and branching modalities enter
  only through the radius bound of a component that is not branching.

## Tags

skeleton, mean matrix, component, stay multiplicity, row sum, occupancy, Neumann series,
spectral radius, principal block

-/

@[expose] public section
section LinearClassRowSums

open scoped BigOperators ENNReal

namespace PricedGrammars

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Condensation

/-! ### The in-component row sum -/

/-- **In a linear component the in-component row sums are at most one.** At every rule of the
component each production keeps at most one occurrence inside it, so the in-component row sum is
dominated by the total probability of the rule's productions. Here the assignment is nonnegative and
sums to one at every rule. -/
theorem sum_component_meanMatrix_le_one_of_isLinearComponent (G : Skeleton V)
    {P : ∀ R : V, G.Production R → ℝ} (hP0 : ∀ (R : V) (p : G.Production R), 0 ≤ P R p)
    (hP1 : ∀ R : V, ∑ p : G.Production R, P R p = 1) {R : V} (hlin :
        IsLinearComponent G R)
    {S : V} (hS : S ∈ component G R) :
    ∑ T ∈ component G R, G.meanMatrix P S T ≤ 1 := by
  rw [← component_eq_of_mem G hS, sum_component_meanMatrix_eq, ← hP1 S]
  refine Finset.sum_le_sum fun p _ => ?_
  have hmul : (stayMult G S p : ℝ) ≤ 1 := by
    exact_mod_cast hlin.2 S hS p
  calc P S p * (stayMult G S p : ℝ) ≤ P S p * 1 :=
        mul_le_mul_of_nonneg_left hmul (hP0 S p)
    _ = P S p := mul_one _

/-- **At a rule with an exit the in-component row sum is strictly below one.** A production that
leaves the component keeps no occurrence inside it, and it carries positive probability, so the
row's total mass is not all accounted for by the in-component occurrences. Here the component of the
rule is linear, and the assignment gives every production positive probability and sums to one at
every rule. -/
theorem sum_component_meanMatrix_lt_one_of_hasExit (G : Skeleton V)
    {P : ∀ R : V, G.Production R → ℝ} (hPpos : ∀ (R : V) (p : G.Production R), 0 < P R p)
    (hP1 : ∀ R : V, ∑ p : G.Production R, P R p = 1) {R : V} (hlin :
        IsLinearComponent G R)
    {S : V} (hS : S ∈ component G R) (hexit : HasExit G S) :
    ∑ T ∈ component G R, G.meanMatrix P S T < 1 := by
  obtain ⟨p₀, hp₀⟩ := hexit
  rw [← component_eq_of_mem G hS, sum_component_meanMatrix_eq, ← hP1 S]
  refine Finset.sum_lt_sum (fun p _ => ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
  · have hmul : (stayMult G S p : ℝ) ≤ 1 := by
      exact_mod_cast hlin.2 S hS p
    calc P S p * (stayMult G S p : ℝ) ≤ P S p * 1 :=
          mul_le_mul_of_nonneg_left hmul (hPpos S p).le
      _ = P S p := mul_one _
  · rw [(isExit_iff_stayMult_eq_zero G S p₀).mp hp₀, Nat.cast_zero, mul_zero]
    exact hPpos S p₀

end Condensation

/-! ### Row sums and radius at a pricing output -/

namespace Skeleton

namespace PricedGrammar

/-- **Row sums and radius in a linear component, at a pricing output.** On a skeleton, the mean
matrix of a priced grammar has, in a linear component: in-component row sums at most one at every
rule of the component; in-component row sums strictly below one at every rule of the component with
a production that leaves it; and a component block strictly below one in radius.

The third clause is not a consequence of the first two and does not use linearity: it holds in
every component, branching ones included, because the output of a priced grammar is subcritical and
a principal block never has the larger radius. -/
theorem rowSums_and_componentRadius_of_isLinearComponent (G : Skeleton V)
    (P : G.PricedGrammar) (R : V) (hlin : Condensation.IsLinearComponent G R) :
    (∀ S ∈ Condensation.component G R, ∑ T ∈ Condensation.component G R, P.meanMat S T ≤ 1) ∧
    (∀ S ∈ Condensation.component G R, Condensation.HasExit G S →
      ∑ T ∈ Condensation.component G R, P.meanMat S T < 1) ∧
    Matrix.componentRadius P.meanMat (Condensation.component G R) < 1 := by
  refine ⟨fun S hS => ?_, fun S hS hexit => ?_, ?_⟩
  · exact Condensation.sum_component_meanMatrix_le_one_of_isLinearComponent G
      P.output_isProperLaw.1 P.output_isProperLaw.2 hlin hS
  · exact Condensation.sum_component_meanMatrix_lt_one_of_hasExit G
      (P.output_pos) P.output_isProperLaw.2 hlin hS hexit
  · exact Matrix.componentRadius_lt_one_of_spectralRadius_lt_one
      (G.meanMatrix_nonneg P.output_isProperLaw.1) (P.isSubcriticalLaw_output) _

end PricedGrammar

end Skeleton

end PricedGrammars

end LinearClassRowSums

section ClassOccupancy

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The component occupancy series converges.** If `M` is nonnegative with spectral radius below
one, then on every set `C` of rules the Neumann series of the block `M_C` applied to `𝟙` converges
at every rule. -/
theorem summable_componentOccupancy {M : Matrix V V ℝ} (hM : ∀ i j : V, 0 ≤ M i j)
    (hrho : spectralRadius ℂ (M.map Complex.ofReal) < 1) (C : Finset V) (S : V) :
    Summable fun k : ℕ => ((M.blockOn (↑C : Set V) ^ k) *ᵥ (1 : V → ℝ)) S := by
  have hC : spectralRadius ℂ ((M.blockOn (↑C : Set V)).map Complex.ofReal) < 1 := by
    rw [← realRadius_lt_one_iff, ← componentRadius_eq]
    exact componentRadius_lt_one_of_spectralRadius_lt_one hM hrho C
  exact (Matrix.hasSum_neumannSolve hC 1 S).summable

/-- **The component occupancy solves its linear equation.** If `M` is nonnegative with spectral
radius below one, then on every set `C` of rules the occupancy solves `occ = 𝟙 + M_C occ` on `C`. -/
theorem componentOccupancy_eq_one_add_sum {M : Matrix V V ℝ} (hM : ∀ i j : V, 0 ≤ M i j)
    (hrho : spectralRadius ℂ (M.map Complex.ofReal) < 1) (C : Finset V) (S : V) (hS : S ∈ C) :
    componentOccupancy M C S = 1 + ∑ T ∈ C, M S T * componentOccupancy M C T := by
  have hC : spectralRadius ℂ ((M.blockOn (↑C : Set V)).map Complex.ofReal) < 1 := by
    rw [← realRadius_lt_one_iff, ← componentRadius_eq]
    exact componentRadius_lt_one_of_spectralRadius_lt_one hM hrho C
  have h := congrFun (Matrix.neumannSolve_affine hC 1) S
  change componentOccupancy M C S = 1 + ((M.blockOn (↑C : Set V)) *ᵥ componentOccupancy M C) S
    at h
  rw [h]
  congr 1
  change ∑ T, M.blockOn (↑C : Set V) S T * componentOccupancy M C T = _
  rw [← Finset.sum_subset (Finset.subset_univ C)]
  · refine Finset.sum_congr rfl fun T hT => ?_
    rw [blockOn_of_mem (Finset.mem_coe.2 hS) (Finset.mem_coe.2 hT)]
  · intro T _ hT
    rw [blockOn_of_notMem_right (fun h => hT (Finset.mem_coe.1 h)), zero_mul]

/-- **The occupancy of a one-rule component.** If `M` is nonnegative with spectral radius below one,
then on a one-rule component `{R}` the occupancy at `R` is `1 / (1 − ρ)` with `ρ` the component
radius. -/
theorem componentOccupancy_eq_one_div_of_eq_singleton {M : Matrix V V ℝ} (hM : ∀ i j : V, 0 ≤ M i j)
    (hrho : spectralRadius ℂ (M.map Complex.ofReal) < 1) (C : Finset V) (R : V) (hR : C = {R}) :
    componentOccupancy M C R = 1 / (1 - componentRadius M C) := by
  subst hR
  have hlt : M R R < 1 := by
    rw [← componentRadius_singleton hM R]
    exact componentRadius_lt_one_of_spectralRadius_lt_one hM hrho {R}
  have hval : ∀ k : ℕ, ((M.blockOn (↑({R} : Finset V) : Set V) ^ k) *ᵥ 1) R = M R R ^ k := by
    intro k
    rw [Finset.coe_singleton]
    change ∑ j, (M.blockOn ({R} : Set V) ^ k) R j * (1 : V → ℝ) j = _
    rw [Finset.sum_eq_single R (fun j _ hj => by
        rw [Matrix.blockOn_singleton_pow_apply, if_neg hj, zero_mul])
        (fun h => absurd (Finset.mem_univ R) h),
      Matrix.blockOn_singleton_pow_apply, if_pos rfl, Pi.one_apply, mul_one]
  rw [componentOccupancy_apply, tsum_congr hval, tsum_geometric_of_lt_one (hM R R) hlt,
    componentRadius_singleton hM R, one_div]

namespace Skeleton

namespace PricedGrammar

variable {G : Skeleton V}


end PricedGrammar

namespace CutPricing

variable {G : Skeleton V}


end CutPricing

open MeasureTheory Filter Topology in
/-- **The occupancy series of a priced grammar converges.** For a priced grammar `P` and every set
`C` of rules, the Neumann series of the block on `C` of the mean matrix of the output of `P`,
applied to the all-ones vector, converges at every rule. -/
theorem PricedGrammar.summable_componentOccupancy {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (P : G.PricedGrammar)
    (C : Finset V) (S : V) : Summable fun k ↦ (P.meanMat.blockOn (↑C : Set V) ^ k).mulVec (1 : V
        → ℝ)
    S :=
  PricedGrammars.summable_componentOccupancy (G.meanMatrix_nonneg P.output_isProperLaw.1)
    (P.isSubcriticalLaw_output) C S

open MeasureTheory Filter Topology in
/-- **The occupancy of a priced grammar solves its linear equation.** For a priced grammar `P`, a
set `C` of rules and `M` the mean matrix of the output of `P`, the occupancy of `M` on `C` satisfies
`occ(S) = 1 + Σ_{T ∈ C} M(S,T)·occ(T)` at every rule `S` of `C`. -/
theorem PricedGrammar.componentOccupancy_eq_one_add_sum {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    (P : G.PricedGrammar) (C : Finset V) (S : V) (hS : S ∈ C) :
    PricedGrammars.componentOccupancy P.meanMat C S = (1 : ℝ) + ∑ T ∈ C, P.meanMat S T *
    PricedGrammars.componentOccupancy P.meanMat C T :=
  PricedGrammars.componentOccupancy_eq_one_add_sum (G.meanMatrix_nonneg P.output_isProperLaw.1)
    (P.isSubcriticalLaw_output) C S hS

open MeasureTheory Filter Topology in
/-- **The occupancy of a one-rule set at a priced grammar.** For a priced grammar `P`, `M` the mean
matrix of its output and `C = {R}`, the occupancy of `M` on `C` at `R` is `1 / (1 − ρ)`, `ρ` the
component radius of `M` on `C`. -/
theorem PricedGrammar.componentOccupancy_eq_one_div {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    (P : G.PricedGrammar) (C : Finset V) (R : V) (hR : C = {R}) :
    PricedGrammars.componentOccupancy P.meanMat C R = (1 : ℝ) / ((1 : ℝ) -
    P.meanMat.componentRadius C) :=
  componentOccupancy_eq_one_div_of_eq_singleton (G.meanMatrix_nonneg P.output_isProperLaw.1)
    (P.isSubcriticalLaw_output) C R hR

open MeasureTheory Filter Topology in
/-- At a priced grammar on a skeleton, every row of a linear component sends at most
mean mass one into the component. -/
theorem PricedGrammar.sum_component_meanMat_le_one_of_isLinearComponent {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    (P : G.PricedGrammar) {R : V}
    (hlin : PricedGrammars.Condensation.IsLinearComponent G R) (S : V) : S ∈
    PricedGrammars.Condensation.component G R → ∑ T ∈
    PricedGrammars.Condensation.component G R, P.meanMat S T ≤ (1 : ℝ) :=
  (rowSums_and_componentRadius_of_isLinearComponent G P R hlin).1 S

open MeasureTheory Filter Topology in
/-- **The occupancy series of a cut pricing converges.** For a cut pricing and every set `C` of
rules, the Neumann series of the block on `C` of the mean matrix of its drawn rows, applied to the
all-ones vector, converges at every rule. -/
theorem CutPricing.summable_componentOccupancy {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (cp : G.CutPricing)
    (C : Finset V) (S : V) : Summable fun k ↦ (cp.drawnMean.blockOn (↑C : Set V) ^ k).mulVec (1 : V
    → ℝ) S :=
  PricedGrammars.summable_componentOccupancy (G.meanMatrix_nonneg cp.drawnRows_isProperLaw.1)
    (isSubcriticalLaw_drawnRows cp) C S

open MeasureTheory Filter Topology in
/-- **The occupancy of a cut pricing solves its linear equation.** For a cut pricing, a set `C` of
rules and `M` the mean matrix of its drawn rows, the occupancy of `M` on `C` satisfies
`occ(S) = 1 + Σ_{T ∈ C} M(S,T)·occ(T)` at every rule `S` of `C`. -/
theorem CutPricing.componentOccupancy_eq_one_add_sum {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    (cp : G.CutPricing) (C : Finset V) (S : V) (hS : S ∈ C) :
    PricedGrammars.componentOccupancy cp.drawnMean C S = (1 : ℝ) + ∑ T ∈ C, cp.drawnMean S
    T * PricedGrammars.componentOccupancy cp.drawnMean C T :=
  PricedGrammars.componentOccupancy_eq_one_add_sum (G.meanMatrix_nonneg cp.drawnRows_isProperLaw.1)
    (isSubcriticalLaw_drawnRows cp) C S hS

open MeasureTheory Filter Topology in
/-- **The occupancy of a one-rule set at a cut pricing.** For a cut pricing, `M` the mean matrix of
its drawn rows and `C = {R}`, the occupancy of `M` on `C` at `R` is `1 / (1 − ρ)`, `ρ` the component
radius of `M` on `C`. -/
theorem CutPricing.componentOccupancy_eq_one_div {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (cp : G.CutPricing)
    (C : Finset V) (R : V) (hR : C = {R}) : PricedGrammars.componentOccupancy cp.drawnMean
    C R = (1 : ℝ) / ((1 : ℝ) - cp.drawnMean.componentRadius C) :=
  componentOccupancy_eq_one_div_of_eq_singleton (G.meanMatrix_nonneg cp.drawnRows_isProperLaw.1)
    (isSubcriticalLaw_drawnRows cp) C R hR

open MeasureTheory Filter Topology in
/-- At the drawn rows of a cut pricing on a skeleton, every row of a linear component
sends at most mean mass one into the component. -/
theorem CutPricing.sum_component_drawnMean_le_one_of_isLinearComponent {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    (cp : G.CutPricing) {R : V} (hlin : PricedGrammars.Condensation.IsLinearComponent G R)
    (S : V) : S ∈ PricedGrammars.Condensation.component G R → ∑ T ∈
    PricedGrammars.Condensation.component G R, cp.drawnMean S T ≤ (1 : ℝ) :=
  fun hS => Condensation.sum_component_meanMatrix_le_one_of_isLinearComponent G
    cp.drawnRows_isProperLaw.1 cp.drawnRows_isProperLaw.2 hlin hS

end Skeleton

open Filter Topology PricedGrammars.Skeleton PricedGrammars.DerivationLaw
    PricedGrammars.BranchingGap in
/-- In a component every production of which keeps at most one occurrence inside, a production
keeping no occurrence inside a subset `D` of the component leaks: the row sum of the mean matrix
over `D` at its rule is at most one minus its probability. Here `Q` is proper and the rule of the
production lies in `D`. -/
theorem NaturalDomain.sum_meanMatrix_le_one_sub_of_leak {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V] {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {x : V}
    (hlin : ∀ S ∈ PricedGrammars.Condensation.component G x, ∀ (p : G.Production S),
        PricedGrammars.Condensation.stayMult G S p ≤ (1 : ℕ))
    {D : Finset V} (hD : D ⊆ PricedGrammars.Condensation.component G x) {R : V} (hR : R ∈ D)
    {p : G.Production R} (hp : ∑ T ∈ D, G.mult R p T = (0 : ℕ)) : ∑ T ∈ D, G.meanMatrix Q R T ≤ (1 :
    ℝ) - Q R p := by
  classical
  have hRC : R ∈ Condensation.component G x := hD hR
  have hcomp := Condensation.component_eq_of_mem G hRC
  have hle : ∀ q, Q R q * ∑ T ∈ D, (G.mult R q T : ℝ) ≤ Q R q * (if q = p then 0 else 1) := by
    intro q
    refine mul_le_mul_of_nonneg_left ?_ (hQ.1 R q)
    split_ifs with hq
    · subst hq
      exact_mod_cast hp.le
    · have h1 := hlin R hRC q
      rw [Condensation.stayMult, hcomp] at h1
      have h2 : ∑ T ∈ D, G.mult R q T ≤ ∑ T ∈ Condensation.component G x, G.mult R q T :=
        Finset.sum_le_sum_of_subset hD
      exact_mod_cast h2.trans h1
  have hite : ∀ q, Q R q * (if q = p then 0 else 1) = Q R q - if q = p then Q R q else 0 := by
    intro q
    split_ifs <;> ring
  calc ∑ T ∈ D, G.meanMatrix Q R T
      = ∑ q, Q R q * ∑ T ∈ D, (G.mult R q T : ℝ) := by
        simp only [meanMatrix_apply, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ q, Q R q * (if q = p then 0 else 1) := Finset.sum_le_sum fun q _ => hle q
    _ = 1 - Q R p := by
        rw [Finset.sum_congr rfl fun q _ => hite q, Finset.sum_sub_distrib, hQ.2 R]
        simp

open Filter Topology PricedGrammars.Skeleton PricedGrammars.DerivationLaw
    PricedGrammars.BranchingGap in
/-- **A non-branching component has a block of radius below one**: on a productive
skeleton, at proper strictly positive rows, the block of the mean matrix on the component of a
rule whose component is not branching has spectral radius below one. -/
theorem NaturalDomain.spectralRadius_blockOn_component_lt_one {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V] (hG : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) (x : V)
    (hx : ¬PricedGrammars.Condensation.IsBranchingComponent G x) : spectralRadius ℂ (((G.meanMatrix
    Q).blockOn (↑(PricedGrammars.Condensation.component G x) : Set V)).map Complex.ofReal) < (1 :
    ENNReal) := by
  have : Nonempty V := ⟨x⟩
  have hM := G.meanMatrix_nonneg hQ.1
  set C := Condensation.component G x with hCdef
  by_cases hac : Condensation.IsAcyclicComponent G x
  · rw [← Matrix.realRadius_lt_one_iff, ← Matrix.componentRadius_eq, show C = {x} from hac.1,
      Matrix.componentRadius_singleton hM, meanMatrix_apply]
    have h0 : ∀ p : G.Production x, G.mult x p x = 0 := fun p => by
      by_contra h
      exact hac.2 ⟨p, h⟩
    simp [h0]
  have hlin : ∀ S ∈ C, ∀ p : G.Production S, Condensation.stayMult G S p ≤ 1 := by
    intro S hS p
    by_contra h
    exact hx ⟨S, hS, p, by omega⟩
  obtain ⟨δ, hδ, hδ'⟩ := Finite.exists_pos_le_of_forall_pos
    (f := fun a : Σ R, G.Production R => Q a.1 a.2) fun a => hpos _ _
  have hδQ : ∀ R (p : G.Production R), δ ≤ Q R p := fun R p => hδ' ⟨R, p⟩
  have hB0 : ∀ i j, 0 ≤ (G.meanMatrix Q).blockOn ↑C i j := fun i j => by
    simp only [Matrix.blockOn, Matrix.of_apply]
    split_ifs
    · exact hM i j
    · exact le_rfl
  have hBsum : ∀ (D : Finset V) (i : V), i ∈ C → D ⊆ C →
      ∑ j ∈ D, (G.meanMatrix Q).blockOn ↑C i j = ∑ j ∈ D, G.meanMatrix Q i j := by
    intro D i hi hD
    exact Finset.sum_congr rfl fun j hj =>
      Matrix.blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 (hD hj))
  refine Matrix.spectralRadius_lt_one_of_deficient hB0 (fun i => ?_) (lt_min hδ one_pos)
    (min_le_right _ _) fun D hDne => ?_
  · by_cases hi : i ∈ C
    · have hsplit : ∑ j, (G.meanMatrix Q).blockOn ↑C i j = ∑ j ∈ C, G.meanMatrix Q i j := by
        rw [← hBsum C i hi subset_rfl]
        refine (Finset.sum_subset (Finset.subset_univ C) fun j _ hj => ?_).symm
        simp [Matrix.blockOn, hj]
      rw [hsplit]
      have hcomp := Condensation.component_eq_of_mem G hi
      have h := Condensation.sum_component_meanMatrix_le_one_of_isLinearComponent G hQ.1
        hQ.2 (R := x) ⟨hac, hlin⟩ hi
      exact h
    · have : ∀ j, (G.meanMatrix Q).blockOn ↑C i j = 0 := fun j => by
        simp [Matrix.blockOn, hi]
      simp [this]
  · by_cases hout : ∃ R ∈ D, R ∉ C
    · obtain ⟨R, hR, hRC⟩ := hout
      refine ⟨R, hR, ?_⟩
      have : ∀ j, (G.meanMatrix Q).blockOn ↑C R j = 0 := fun j => by
        simp [Matrix.blockOn, hRC]
      simp only [this, Finset.sum_const_zero, sub_nonneg]
      exact min_le_right _ _
    simp only [not_exists, not_and, not_not] at hout
    have hDC : D ⊆ C := fun R hR => hout R hR
    obtain ⟨R, hR, p, hp⟩ : ∃ R ∈ D, ∃ p : G.Production R, ∑ T ∈ D, G.mult R p T = 0 := by
      by_cases hCD : C ⊆ D
      · obtain ⟨S, hS, p, hexit⟩ := Condensation.exists_isExit_of_productive G hG x
        refine ⟨S, hCD hS, p, ?_⟩
        have h1 := (Condensation.isExit_iff_stayMult_eq_zero G S p).1 hexit
        rw [Condensation.stayMult, Condensation.component_eq_of_mem G hS, ← hCdef] at h1
        have h2 : ∑ T ∈ D, G.mult S p T ≤ ∑ T ∈ C, G.mult S p T :=
          Finset.sum_le_sum_of_subset hDC
        omega
      · obtain ⟨T, hTC, hTD⟩ := Finset.not_subset.1 hCD
        obtain ⟨R₀, hR₀⟩ := hDne
        have hR₀C : Condensation.component G R₀ = C :=
          Condensation.component_eq_of_mem G (hDC hR₀)
        have claim : ∀ U, G.Reach R₀ U → U ∈ C → U ∉ D →
            ∃ R' ∈ D, ∃ p : G.Production R', ∃ S ∈ C, S ∉ D ∧ G.mult R' p S ≠ 0 := by
          intro U h
          induction h with
          | refl => exact fun _ h => absurd hR₀ h
          | @step T' U h q _ hm ih =>
            intro hU hUD
            by_cases hT' : T' ∈ D
            · exact ⟨T', hT', q, U, hU, hUD, hm⟩
            · refine ih ?_ hT'
              rw [← hR₀C, Condensation.mem_component_iff_reach_and_reach]
              rw [← hR₀C, Condensation.mem_component_iff_reach_and_reach] at hU
              exact ⟨h, CountFlow.UsedReaches.trans
                (CountFlow.UsedReaches.refl.step q trivial hm) hU.2⟩
        have hreach : G.Reach R₀ T := by
          rw [← hR₀C, Condensation.mem_component_iff_reach_and_reach] at hTC
          exact hTC.1
        obtain ⟨R', hR', p, S, hSC, hSD, hm⟩ := claim T hreach hTC hTD
        refine ⟨R', hR', p, ?_⟩
        have h1 := hlin R' (hDC hR') p
        rw [Condensation.stayMult, Condensation.component_eq_of_mem G (hDC hR'), ← hCdef] at h1
        have h2 : ∑ T ∈ insert S D, G.mult R' p T ≤ ∑ T ∈ C, G.mult R' p T :=
          Finset.sum_le_sum_of_subset (Finset.insert_subset hSC hDC)
        rw [Finset.sum_insert hSD] at h2
        omega
    refine ⟨R, hR, ?_⟩
    rw [hBsum D R (hDC hR) hDC]
    calc ∑ T ∈ D, G.meanMatrix Q R T ≤ 1 - Q R p :=
          sum_meanMatrix_le_one_sub_of_leak hQ hlin hDC hR hp
      _ ≤ 1 - min δ 1 := by
          have := hδQ R p
          have := min_le_left δ 1
          linarith

end PricedGrammars

end ClassOccupancy
