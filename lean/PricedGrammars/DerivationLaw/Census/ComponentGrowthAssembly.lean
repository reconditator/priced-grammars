/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusRegularityBelow
public import PricedGrammars.DerivationLaw.Census.ComponentStrataTransfer
public import PricedGrammars.DerivationLaw.Census.DominantComponentPressure
public import PricedGrammars.DerivationLaw.Census.ReturnSpliceInjective
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.CensusTangentBounds
import PricedGrammars.DerivationLaw.Census.ComponentPressureMaximum
import PricedGrammars.DerivationLaw.Census.ComponentPressureRuleFree
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan

/-!
# The span, the occupied sizes and the growth rate at a lowest dominant component, with the weighted
  return sums that carry the rate

At a start from which a cyclic component is reachable, at an order where the growth rate from the
start is finite, a *lowest dominant* component realises that growth rate and every component
strictly below it realises strictly less. This module assembles what the span layer, the occupancy
layer and the growth rate layer give at such a component into the shape a census-regularity
statement consumes: the span of the component is positive and rule-free, every rule of the component
is occupied by some size from the start, the sizes above a threshold whose residue modulo the span
is occupied have bounded gaps, and along those sizes the normalised logarithms of the graded sums
converge to the growth rate.

The convergence is split by one combinatorial dichotomy on the component: either some production of
some rule of the component carries two distinct child occurrences whose rules lie in the component,
or none does. In the first case the convergence is proved outright, from the rejoining partial
derivation such a production builds at every rule of the component. The second case — every
production of every rule of the component carries at most one reference back into it, with arbitrary
branching into the components below — is carried as a named hypothesis,
`Skeleton.LinearDominantReturnSumFloor`, which `Skeleton.linearDominantReturnSumFloor` (in
`PricedGrammars.DerivationLaw.Census.LinearComponentReturnFloor`) discharges, so both cases hold
outright at the drawn rows of a productive grammar.

The second case is reached through the weighted return sums. At a rule of a set of rules that no
production of the set re-enters twice, splicing a complete derivation into a completed return of a
fixed size is injective in the pair, so the weighted return sums multiply into the graded sums: the
graded sum at a size reached from a realised size by a return's size is at least the return sum at
that size times the graded sum at the realised size. Hence one statement about the return sums
alone — that past every slack they reach the exponential of the growth rate along the sizes they
realise — delivers the floor on the graded sums that the transport to the start consumes.

## Main definitions

* `Skeleton.ReturnSumFloor` — past every slack the weighted return sums reach the exponential
  of the growth rate along the sizes the completed returns realise.
* `Skeleton.LinearDominantReturnSumFloor` — the named hypothesis: at a lowest dominant
  component no production of which re-enters it twice, the weighted sums of the completed returns at
  each of its rules reach the exponential of the growth rate past every slack.

## Main results

### The weighted return sums carry the rate

* `Skeleton.strataFloorAlongReturns_of_returnSumFloor` — **the delivery**: for a set of rules
  no production of which re-enters it twice, strictly positive rows and a nonnegative order,
  `Skeleton.ReturnSumFloor` gives the floor on the graded sums along the return sizes, the
  constant at the realised size being absorbed by the threshold.

### The assembly at a lowest dominant component

* `Skeleton.strataConvergeAlong_at_lowestDominant` — at a lowest dominant component, at a
  nonnegative order where the growth rate from the start is finite, for strictly positive rows on a
  skeleton where every rule has a complete derivation: convergence of the normalised logarithms of
  the graded sums from the start along the occupied residues of any of its rules — proved outright
  when the component is re-entered twice, and from the named hypothesis otherwise.
* `Skeleton.exists_hasBoundedGaps_strataConvergeAlong` — **the assembled clause**: for a
  productive skeleton and drawn rows, at every nonnegative order where the growth rate
  from the start is finite, at every lowest dominant component and every rule of it, bounded gaps
  and the convergence (the named hypothesis an argument); the positive rule-free span, the rule-free
  reading at every rule and nonempty occupancy are
  `Skeleton.componentReturnSpan_pos`,
  `Skeleton.returnSpan_eq_componentReturnSpan` and
  `Skeleton.occupiedSizes_nonempty_of_reach`.
* `Skeleton.censusRegularBelow_of_linearDominant` — **the consequence**: at a start whose
  census grows and from which a cyclic component is reachable, census regularity below the discovery
  exponent (same standing hypotheses, the named hypothesis an argument).

## Modeling decisions

* **Pricing coordinates.** Every quantity is a graded sum of derivation likelihoods, a sum of
  fragment factors at an order, or a span read off the skeleton; the rows are the caller's and the
  only hypotheses on them are strict positivity or that they are the rows of a priced law. No
  probability row is formed, tilted, floored or edited, and no family of laws is indexed
  by the order.
* **The order is nonnegative** where a power of a product is split, which is the nonnegative-order
  rule in the extended nonnegative reals.
* **Branching components are not excluded, and the dichotomy is the reason.** The first branch of
  the dichotomy is a *branching* condition inside the component and is handled in full; the second
  branch is linear *inside* the component only — its productions may reference any number of rules
  of the components below. Neither branch reads the period of the in-component dependency graph,
  which ignores the finished branches a size counts, and neither is a narrowing of the class of
  grammars: together they are exhaustive by excluded middle.
* **The constant at the realised size is absorbed, not estimated.** The return-sum floor is asked
  past a threshold that depends on the realised size, which is legitimate because the transport
  uses finitely many realised sizes — one per occupied residue.
* **The threshold in the set of sizes is `0`.** The convergence is asserted along the occupied
  residues above the threshold `0`; largeness is carried by the filter. The clause is stated with
  an existential threshold, which the value `0` witnesses.
* **Lowest dominance is used through two facts only.** That the component realises the growth rate
  from the start, and — inside the named hypothesis, where it is what a renewal argument needs —
  that the components strictly below realise strictly less (`Skeleton.belowCap_lt`).
* **The second case is a hypothesis, not a weakened statement.** No statement here is narrowed to
  the components that are re-entered twice: the assembled clause quantifies over every lowest
  dominant component and takes the remaining case as an explicit hypothesis, visible in the
  signature and discharged by `Skeleton.linearDominantReturnSumFloor`.

## Scope

* The convergence statements and the census regularity of this module take
  `Skeleton.LinearDominantReturnSumFloor` as an argument; its proof is
  `Skeleton.linearDominantReturnSumFloor` in
  `PricedGrammars.DerivationLaw.Census.LinearComponentReturnFloor`, by supermultiplicativity of the
  weighted return sums under grafting (from `BlockLift.Fragment.spliceAt_graft` and the injectivity
  of splicing in `PricedGrammars.DerivationLaw.Census.ReturnSpliceInjective`) together with the
  identification of the resulting Fekete limit with the growth rate
  (`Skeleton.returnSumFloor_of_realPressure_le`, using `Skeleton.exists_exitCut`,
  `Skeleton.belowCap`, `Skeleton.exists_const_strataSum_le` and `OffspringProfile.tsum_profile_le`).
* `Skeleton.ReturnSumFloor` is not proved in this module; it is used as a hypothesis of the
  delivery.
* Not proved: uniqueness of a lowest dominant component; any rate in the floor or in the
  convergence.

## Tags

cyclic component, dominant component, span, occupied residues, growth rate, census regularity,
completed return, weighted return sums, graded sums, floor

-/

@[expose] public section
section ReturnSumDelivery

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The return sums reach the growth rate**: past every slack, at every large enough size realised
by a completed return at the rule inside the set, the weighted return sum at that size is at least
the exponential of the growth rate times the size, less the slack times the size. -/
def ReturnSumFloor (G : Skeleton V) (Q : G.ProdFun) (C : Finset V) (R : V) (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ a ∈ G.returnSizes C R, N ≤ a →
    G.realPressure Q R β * a - ε * a ≤ Real.log (G.returnSum Q C R a β).toReal

/-- **The delivery.** With no production of the set re-entering it twice, the return sums reaching
the growth rate gives the floor on the graded sums along the return sizes: the graded sum at a
realised size is a fixed positive constant, and the return sum supplies the growth. Here `Q` is
strictly positive and the order `β` is nonnegative. -/
theorem strataFloorAlongReturns_of_returnSumFloor {C : Finset V} (hE : ¬ G.EntersTwice C)
    {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {R : V} {β : ℝ} (hβ : 0 ≤ β)
    (h : G.ReturnSumFloor Q C R β) : G.StrataFloorAlongReturns Q C R β := by
  intro t ht ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
  obtain ⟨τ, hτ⟩ := id ht
  have hSt : 0 < G.strataSum Q R t β := strataSum_pos_of_derivation Q β τ hτ
      (RootConditioning.prob_pos hQ τ)
  have hStne : G.strataSum Q R t β ≠ ⊤ := strataSum_ne_top_of_isPositiveLaw hQ R t β
  have hStr : 0 < (G.strataSum Q R t β).toReal := ENNReal.toReal_pos hSt.ne' hStne
  refine ⟨max N ⌈(G.realPressure Q R β * t
      - Real.log (G.strataSum Q R t β).toReal) * 2 / ε⌉₊, fun j hj hNj => ?_⟩
  have hNle : N ≤ j := le_trans (le_max_left _ _) hNj
  have hceil : ⌈(G.realPressure Q R β * t
      - Real.log (G.strataSum Q R t β).toReal) * 2 / ε⌉₊ ≤ j := le_trans (le_max_right _ _) hNj
  have hconst : G.realPressure Q R β * t - Real.log (G.strataSum Q R t β).toReal
      ≤ ε / 2 * j := by
    have h1 : (G.realPressure Q R β * t - Real.log (G.strataSum Q R t β).toReal) * 2 / ε
        ≤ (j : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    rw [div_le_iff₀ hε] at h1
    linarith
  -- the return sum at `j`
  have hrpos : 0 < G.returnSum Q C R j β := returnSum_pos hQ hj β
  have hrne : G.returnSum Q C R j β ≠ ⊤ := returnSum_ne_top hE hQ hβ j τ
  have hrr : 0 < (G.returnSum Q C R j β).toReal := ENNReal.toReal_pos hrpos.ne' hrne
  have hsum : G.returnSum Q C R j β * G.strataSum Q R t β ≤ G.strataSum Q R (t + j) β := by
    have := returnSum_mul_strataSum_le hE hQ hβ (R := R) j t
    rwa [Nat.add_comm j t] at this
  have hnetop : G.strataSum Q R (t + j) β ≠ ⊤ :=
    strataSum_ne_top_of_isPositiveLaw hQ R (t + j) β
  have hreal : (G.returnSum Q C R j β).toReal * (G.strataSum Q R t β).toReal
      ≤ (G.strataSum Q R (t + j) β).toReal := by
    have h2 := ENNReal.toReal_mono hnetop hsum
    rwa [ENNReal.toReal_mul] at h2
  have hlog : Real.log (G.returnSum Q C R j β).toReal
      + Real.log (G.strataSum Q R t β).toReal
      ≤ Real.log (G.strataSum Q R (t + j) β).toReal := by
    rw [← Real.log_mul hrr.ne' hStr.ne']
    exact Real.log_le_log (mul_pos hrr hStr) hreal
  have hfloor := hN j hj hNle
  have htnn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  nlinarith [hlog, hfloor, hconst, htnn, hjnn, hε.le]

end Skeleton

end PricedGrammars

end ReturnSumDelivery

section LowestDominantAssembly

namespace PricedGrammars

namespace Skeleton

open Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The floor on the completed returns at a lowest dominant component that is not re-entered
twice**, a statement the theorems of this module take as an argument;
`Skeleton.linearDominantReturnSumFloor` proves it at the drawn rows of a productive grammar. At
every nonnegative order at which the growth rate from the start is finite, at every lowest dominant
cyclic component no production of which carries two distinct child occurrences whose rules lie in
the component, and at every rule of that component: the weighted sums of the completed returns at
that rule reach the exponential of the growth rate past every slack. -/
def LinearDominantReturnSumFloor (G : Skeleton V) (Q : G.ProdFun) (s : V) : Prop :=
  ∀ β : ℝ, 0 ≤ β → G.pressure Q s β ≠ ⊥ → G.pressure Q s β ≠ ⊤ →
    ∀ C : G.CycComponent, G.IsLowestDominantComponent Q s C β → ¬ G.EntersTwice C.1 →
      ∀ R ∈ C.1, G.ReturnSumFloor Q C.1 R β

/-- **Convergence along the occupied residues at a lowest dominant component.** When a production
re-enters the component twice no further hypothesis is used; otherwise it is
`LinearDominantReturnSumFloor`, transported from the rule to the start. Here `Q` is strictly
positive, every rule has a complete derivation, `β ≥ 0`, and the pressure at the start and `β` is
finite. -/
theorem strataConvergeAlong_at_lowestDominant (w : ∀ U : V, G.Derivation U) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (habs : G.Absorbing) {s : V}
    (hgap : G.LinearDominantReturnSumFloor Q s) {β : ℝ} (hβ : 0 ≤ β)
    (hbot : G.pressure Q s β ≠ ⊥) (htop : G.pressure Q s β ≠ ⊤) (C : G.CycComponent)
    (hC : G.IsLowestDominantComponent Q s C β) {R : V} (hR : R ∈ C.1) :
    G.StrataConvergeAlong Q s (G.occupiedClasses C.1 s R 0) β := by
  have heq : G.pressure Q R β = G.pressure Q s β := by
    rw [pressure_eq_componentPressure hQ habs C β hR]
    exact hC.1.2
  by_cases hE : G.EntersTwice C.1
  · exact strataConvergeAlong_of_entersTwice w hQ C.2 hR hE hβ hbot htop heq
  · exact strataConvergeAlong_of_strataFloor w hQ C.2 hR hβ hbot htop heq
      (strataFloorAlongReturns_of_returnSumFloor hE hQ hβ (hgap β hβ hbot htop C hC hE R hR))

/-- **The graded sums converge along occupied sizes with bounded gaps.** At a skeleton where every
rule has a complete derivation, at the rows of a priced law, at every nonnegative order at which the
growth rate from the start is finite, at every lowest dominant component at that order and every
rule of it: above some threshold the sizes whose residue modulo the span is occupied — a set with
bounded gaps — carry convergence of the normalised logarithms of the graded sums to the growth rate.
Here the floor on the completed returns is assumed at every lowest dominant component that is not
re-entered twice. -/
theorem exists_hasBoundedGaps_strataConvergeAlong (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (hgap : G.LinearDominantReturnSumFloor Q s) (β : ℝ) (hβ : 0 ≤ β)
    (hbot : G.pressure Q s β ≠ ⊥) (htop : G.pressure Q s β ≠ ⊤) (C : G.CycComponent)
    (hC : G.IsLowestDominantComponent Q s C β) (R : V) (hR : R ∈ C.1) :
    ∃ n₀ : ℕ, HasBoundedGaps (G.occupiedClasses C.1 s R n₀) ∧
      G.StrataConvergeAlong Q s (G.occupiedClasses C.1 s R n₀) β := by
  have habs : G.Absorbing := G.absorbing_iff_productive.mpr hprod
  have w : ∀ U : V, G.Derivation U := fun U => (habs U).some
  have hQp : G.IsPositiveLaw Q := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  obtain ⟨T, hT, hTs⟩ := hC.1.1
  exact ⟨0, hasBoundedGaps_occupiedClasses_of_mem_cycComponents w C.2 hR
      (mem_downClosure_of_mem_cycComponents C.2 hT hTs hR) 0,
    strataConvergeAlong_at_lowestDominant w hQp habs hgap hβ hbot htop C hC hR⟩

/-- **The consequence.** At a productive skeleton, at the rows of a priced law, at a start whose
census grows and from which a cyclic component is reachable: census regularity below the discovery
exponent holds. Here the floor on the completed returns is assumed at every lowest dominant
component that is not re-entered twice. -/
theorem censusRegularBelow_of_linearDominant (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (hgap : G.LinearDominantReturnSumFloor Q s) (hgrow : 0 < G.censusGrowth Q s)
    (hcyc : ¬ IsAcyclicBelow G s) : G.CensusRegularBelow Q s := by
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  have hproper : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  obtain ⟨hγpos, -, -, -⟩ := G.discoveryExponent_root hQ hgrow hcyc
  obtain ⟨hfin, -⟩ := G.pressure_shape_of_censusGrowth_pos hQ hgrow
  refine ⟨hgrow, hcyc, ⟨G.discoveryExponent Q s, hγpos, ?_⟩⟩
  intro β hβ
  have hβ0 : 0 ≤ β := by
    simp only [Set.mem_Ioo] at hβ
    linarith [hβ.1]
  obtain ⟨D, hD⟩ :=
    exists_isLowestDominantComponent_of_not_isAcyclicBelow
      (Skeleton.isPositiveLaw_of_isDrawnRows hQ) (G.absorbing_iff_productive.mpr hprod)
      hcyc β
  obtain ⟨R, hR⟩ := PoweredComponent.nonempty_of_mem_cycComponents D.2
  obtain ⟨n₀, hgaps, hconv⟩ := exists_hasBoundedGaps_strataConvergeAlong G hprod Q hQ s hgap
    β hβ0 (hfin β).1 (hfin β).2 D hD R hR
  exact ⟨_, hgaps, hconv⟩

end Skeleton

end PricedGrammars

end LowestDominantAssembly
