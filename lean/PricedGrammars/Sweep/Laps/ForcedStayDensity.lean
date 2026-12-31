/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Visitation.CriticalVisits
public import PricedGrammars.StructureChange.ReplicatingLaw
public import PricedGrammars.Sweep.Laps.ForcedStayBound
public import PricedGrammars.Sweep.StageDrawRepeats
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Combinatorics.FinCardSum
import PricedGrammars.Classical.Probability.DiscoveryDraws
import PricedGrammars.DerivationLaw.Divergence.TreeTotalJacobianInstances
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Estimation.CountDivergenceProjection
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.Skeleton.DownClosureSize
import PricedGrammars.Sweep.Laps.ForcedEntryDetour
import PricedGrammars.Sweep.Laps.ForcedStaySegments
import PricedGrammars.Sweep.Laps.ForcedSupport
import PricedGrammars.Sweep.Laps.LapsSpine
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# A bounded forced-stay count: the density of the forced law against the base, its finite-horizon
  exponent and its critical order

Fix a grammar `G` and a setting `σ` of the decorated skeleton
(`PricedGrammars.Sweep.Laps.DecoratedSkeleton`). A *forced stay* of a cyclic component `C` is an
application, in a labelled derivation, at an exit rule of `C` (a rule of `C` that offers an exit)
carrying a positive remaining count (`Laps.IsForcedStayAt`). This module proves four things about
the forced law `μ = σ.forcedLaw P hPp s` against the base law `G.derivationMeasure P hPp s`, the
last three for a proper, strictly positive, subcritical law `P`.

First, when no exit-free rule of `C` lies on a cycle of exit-free rules through a production with
a second in-component child (no fresh reference on a *pass loop*, a cycle of exit-free rules:
`Laps.NoFreshOnPassLoop`), the forced stays of `C` in a labelled
derivation of positive likelihood rooted at an entry label are bounded by a number that depends
on the setting and the skeleton only, not on the law. Second, if every derivation from the start
enters every forced component at most `K` times and the forced stays per entry are at most `R_C`,
the forced law gives every derivation at most `e^{D̄}` times its base mass,
`D̄ = Σ_C K · R_C · ln(1/π_C) + S_sw` (`Laps.forcedStayDensityExponent`). Third, at every
real horizon the forced law's counting exponent is bounded through `D̄` and the base powered sum.
Fourth, under bounded entries and the pass-loop clause, the forced and base laws have the same
law-level critical order (`StageClock.lawCriticalOrder`: the abscissa of convergence of the
powered sums `β ↦ Σ_τ μ{τ}^β` of a law).

## Main definitions

* `Laps.exitFreeReach` — the exit-free rules reached from a rule by exit-free steps.
* `Laps.forcedStayBudget` — the forced-stay bound at a count, `0` at `0` and `1 + a · b` one
  count up.
* `Laps.DecoratedSkeleton.forcedStayDensityFactor`, `Laps.DecoratedSkeleton.bitFactor` — the
  forced-stay density factor of a copy (the inverse least stays-mass of the components it is a
  forced-stay copy of), and the inverse kept mass of a copy of an acyclic rule carrying the reach
  bit.

## Main results

### The forced-stay bound

* `Laps.DecoratedSkeleton.exists_isForcedStayBound` — if every cyclic component with largest count
  `L_C + W_C − 1 ≥ 2` (`L_C` its minimum, `W_C` its width) has no fresh reference on a pass loop,
  one bound `R` serves every law `P` (`Laps.IsForcedStayBound σ P R`). No hypothesis on `P` is read.
* `Laps.DecoratedSkeleton.forcedStayCount_le_forcedStayBudget` — the bound for a labelled derivation
  of nonzero likelihood from a rule of a cyclic component, by the count at its root, under the
  pass-loop clause when the count is at least `2`.
* `Laps.DecoratedSkeleton.forcedStayCount_le_mul_entryCount` — the forced stays of `C` in a labelled
  derivation of nonzero likelihood, with an entry label at its root when the root rule lies in `C`,
  are at most the per-entry bound times the entries into `C` of the forgotten derivation.
* `Laps.DecoratedSkeleton.card_bitUses_le` — in a labelled derivation of nonzero likelihood an
  acyclic rule carries the reach bit at most once.

### The density of the forced law

* `Laps.DecoratedSkeleton.prob_rows_le_exp_mul` — under the entry and forced-stay bounds, for a
  proper, strictly positive law, the likelihood of a labelled derivation from a start label of
  positive weight is at most `e^{D̄}` times the product of the base rows and the label factors.
* `Laps.DecoratedSkeleton.forcedLaw_singleton_le_exp_mul` — for a proper, strictly positive,
  subcritical law, `μ(τ) ≤ e^{D̄} P(τ)` for every derivation `τ` from `s`, under the entry bound
  `Laps.EntriesAtMost σ s K` and the forced-stay bound `Laps.IsForcedStayBound σ P R`.
* `Laps.DecoratedSkeleton.forcedStayDensityExponent_nonneg`,
  `Laps.DecoratedSkeleton.switchTerm_nonneg` — `D̄ ≥ 0` for a proper, strictly positive law, and
  `S_sw ≥ 0` for a proper law.

### The finite-horizon counting exponent

* `Laps.DecoratedSkeleton.log_lawCountingFunction_div_le` — for a proper, strictly positive,
  subcritical law `P`, under `Laps.EntriesAtMost σ s K` and
  `Laps.IsForcedStayBound σ P R`, at every real horizon `x ≥ 1` and every order
  `β ∈ (β*(P), 1]`, `ln ν_μ(x) / ln x ≤ β (1 + D̄ / ln x) + ln Y_β(P) / ln x`, with `ν_μ` the
  counting function `StageClock.lawCountingFunction`, `Y_β(P)` the powered sum
  `Skeleton.poweredSum` and `β*(P)` the discovery exponent
  `Skeleton.discoveryExponent`.

### The critical order

* `Laps.DecoratedSkeleton.lawCriticalOrder_forcedLaw_le_derivationMeasure` — for a proper,
  strictly positive, subcritical `P`, under bounded entries and the pass-loop clause for every
  component whose minimum plus width minus one is at least `2`, the critical order of the forced law
  is at most that of the base law.
* `Laps.DecoratedSkeleton.lawCriticalOrder_forcedLaw_eq_derivationMeasure` — under the same
  hypotheses the two critical orders are equal.

## Modeling decisions

* **Forced stays are counted on the labelled derivation.** `Laps.forcedStayCount` counts
  applications; positive likelihood under `σ.rows P` makes every application allowed
  (`Laps.DecoratedSkeleton.allowed_of_rows_ne_zero`), which is all the forced-stay bound reads.
* **The bound is explicit.** `R_C = forcedStayBudget ((|V| + 1) · |V| · multBound G) K_σ` with
  `K_σ` the setting's largest count (`Laps.DecoratedSkeleton.bound`): one count of the continuation
  path passes each branching exit-free rule at most once (the pass-loop clause), so the side
  children, each at a smaller count, number at most `(|V| + 1) · |V| · multBound G`. At counts at
  most `1` the side children are spent and the clause is not needed.
* **The density is compared through the fibres.** The forced mass of `τ` is a start-weighted sum
  over the labelled derivations forgetting to `τ`; each is compared, application by application,
  with the product of the base row and the label factor, whose fiber sums to the base likelihood
  (`Laps.DecoratedSkeleton.fiberMass_eq_prob`). The comparison table is read through a hypothesis,
  not built as a law; nothing here installs or edits a row.
* **The switch term is read generously.** At a copy of an acyclic rule carrying the reach bit the
  kept mass is the mass `P` puts on `σ.keptSet R (0, true)`; each such rule is met at most once,
  and the switch term sums over every such rule reachable from `s`.
* **Real horizons.** The counting exponent is the bare quotient `ln ν_μ(x) / ln x` at a real
  `x ≥ 1`; at `x = 1` both quotients read `0` (Lean's division by zero), and the bound then reads
  `0 ≤ β`.
* **`Y_β(P)` through `toReal`.** Above the discovery exponent the powered sum is finite
  (`Skeleton.poweredSum_ne_top_of_discoveryExponent_lt`) and at least `1` at orders at most
  `1`, so its logarithm is the true one and nonnegative.
* **No productivity hypothesis in the horizon bound.** Its route is the density bound, the
  comparison of counting functions `StageClock.lawCountingFunction_le_of_le_mul` and the counting
  ceiling `ProbabilityTheory.Occupancy.nu_le_rpow_mul_tsum` at the base derivation law; none of
  them reads a productivity hypothesis.
* **The critical orders are the objects.** The forced law, the base law and the critical
  order are `Laps.DecoratedSkeleton.forcedLaw`, `Skeleton.derivationMeasure` and
  `StageClock.lawCriticalOrder` (in `EReal`); nothing here builds or changes a law. The upper
  bound reads the density bound with the forced-stay bound of
  `Laps.DecoratedSkeleton.exists_isForcedStayBound`; the lower bound is
  `Laps.lawCriticalOrder_derivationMeasure_le_forcedLaw`.
* **Orders `β ≤ 0`.** There a pointwise upper bound on the forced law says nothing about its
  powered sum. When the derivations from `s` are infinitely many, the base powered sum is infinite
  at those orders, so nothing is to be shown; when they are finitely many, the start is acyclic
  below, every derivation lies in the forced support
  (`Laps.DecoratedSkeleton.entriesMeet_of_isAcyclicBelow`), and the forced atoms are positive.

## Scope

* The forced-stay bound is not claimed tight: `forcedStayBudget` grows geometrically in the count.
* The density bound needs a strictly positive, proper, subcritical law and both the entry bound
  and a forced-stay bound as hypotheses; it says nothing when no finite `K` exists (the witness in
  `PricedGrammars.Witness.ForcedDensityWitness` has a density ratio growing with the number
  of
  entries).
* No lower bound on the density is proved here.
* The horizon bound is one-sided and holds at each horizon separately; it reads `D̄`, not the
  forced law's own divergence from the base.
* The equality of critical orders needs both hypotheses: bounded entries for the lower bound and
  for the density exponent, and the pass-loop clause for a forced-stay bound uniform in the law. It
  is stated for proper, strictly positive, subcritical laws only. Nothing here compares the forced
  and base laws beyond their densities, their counting exponents and their critical orders.

## Tags

decorated skeleton, forced stay, exit rule, pass loop, entry, density, forced law, counting
function, discovery exponent, powered sum, critical order

-/

@[expose] public section
section ForcedLawDensity

open scoped BigOperators

namespace PricedGrammars

namespace Laps

open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

open Classical in
/-- **The exit-free rules reached by exit-free steps** from `R` (`IsExitFreeStep`, reflexively):
empty at a rule that is not exit-free, and containing `R` when `R` is exit-free. -/
noncomputable def exitFreeReach (G : Skeleton V) (R : V) : Finset V :=
  Finset.univ.filter fun X => Relation.ReflTransGen (IsExitFreeStep G) R X ∧ IsExitFree G X

theorem mem_exitFreeReach {R X : V} :
    X ∈ exitFreeReach G R ↔ Relation.ReflTransGen (IsExitFreeStep G) R X ∧ IsExitFree G X := by
  classical
  simp [exitFreeReach]

theorem exitFreeReach_eq_empty {R : V} (hR : ¬ IsExitFree G R) : exitFreeReach G R = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun X hX => ?_
  obtain ⟨hRX, hX⟩ := mem_exitFreeReach.mp hX
  rcases Relation.ReflTransGen.cases_head hRX with rfl | ⟨Y, hRY, -⟩
  · exact hR hX
  · exact hR hRY.1

theorem exitFreeReach_subset {R S : V} (h : IsExitFreeStep G R S) :
    exitFreeReach G S ⊆ exitFreeReach G R := fun X hX => by
  obtain ⟨hSX, hX⟩ := mem_exitFreeReach.mp hX
  exact mem_exitFreeReach.mpr ⟨Relation.ReflTransGen.head h hSX, hX⟩

/-- **The forced-stay budget** of a derivation at count `n`: `0` at count `0`, and `1 + a · b` one
count above a count with budget `b`. -/
def forcedStayBudget (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + a * forcedStayBudget a n

theorem forcedStayBudget_mono (a : ℕ) : Monotone (forcedStayBudget a) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change 1 + a * forcedStayBudget a n ≤ 1 + a * forcedStayBudget a (n + 1)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left a ih) 1

namespace DecoratedSkeleton

variable {σ : DecoratedSkeleton G}

open Classical in
/-- The forced stays of a labelled node: one at a forced-stay copy, plus those of its children. -/
theorem forcedStayCount_node (C : Finset V) {x : Σ _ : V, σ.Label} (e : σ.replicate.Production x)
    (ch : ∀ y, Fin (σ.replicate.mult x e y) → σ.replicate.Derivation y) :
    forcedStayCount σ C (Derivation.node e ch) = (if IsForcedStayAt σ C x then 1 else 0) +
      ∑ z : Σ y, Fin (σ.replicate.mult x e y), forcedStayCount σ C (ch z.1 z.2) := by
  unfold forcedStayCount
  rw [Derivation.uses_node, Multiset.filter_cons, Multiset.card_add]
  congr 1
  · split_ifs <;> rfl
  · rw [← Multiset.countP_eq_card_filter, ← Multiset.coe_countPAddMonoidHom, map_sum]
    simp only [Multiset.coe_countPAddMonoidHom, Multiset.countP_eq_card_filter]

/-- **No forced stay of `C` below a copy that cannot reach `C`.** -/
theorem forcedStayCount_eq_zero_of_not_reach {C : Finset V} {x : Σ _ : V, σ.Label}
    (u : σ.replicate.Derivation x) (hx : x.1 ∉ C)
    (hC : ∀ T ∈ C, ¬ Condensation.ReachByStep G x.1 T) :
    forcedStayCount σ C u = 0 := by
  induction u with
  | @node x e ch ih =>
    rw [forcedStayCount_node, if_neg fun h => hx h.1, zero_add]
    refine Finset.sum_eq_zero fun z _ => ?_
    have href : Refs G x.1 z.1.1 := refs_of_mult_ne_zero (Fin.pos z.2).ne'
    exact ih z.1 z.2 (fun hS => hC _ hS (Relation.TransGen.single href))
      fun T hT hr => hC T hT (Relation.TransGen.head href hr)

/-- The children of a labelled node of nonzero likelihood have nonzero likelihood, and its
production has nonzero row. -/
theorem rows_ne_zero_of_prob_node_ne_zero {P : G.ProdFun} {x : Σ _ : V, σ.Label}
    {e : σ.replicate.Production x} {ch : ∀ y, Fin (σ.replicate.mult x e y) → σ.replicate.Derivation
        y}
    (hu : (Derivation.node e ch).prob (σ.rows P) ≠ 0) :
    σ.rows P x e ≠ 0 ∧ ∀ z : Σ y, Fin (σ.replicate.mult x e y), (ch z.1 z.2).prob (σ.rows P) ≠ 0 :=
  by
  rw [Derivation.prob_node] at hu
  exact ⟨left_ne_zero_of_mul hu, fun z h =>
    hu (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ z) h))⟩

/-- A labelled derivation rooted at a child, outside `C`, of a rule of the cyclic component `C` has
no forced stay of `C`: such a child cannot reach `C`. -/
theorem forcedStayCount_child_eq_zero_of_not_mem {C : Finset V} (hC : C ∈ cycComponents G)
    {x : Σ _ : V, σ.Label} (hx : x.1 ∈ C) {S : V} (href : Refs G x.1 S) (hS : S ∉ C)
    {y : Σ _ : V, σ.Label} (hy : y.1 = S) (t : σ.replicate.Derivation y) :
    forcedStayCount σ C t = 0 := by
  have hcomp : component G x.1 = C := CensusShape.component_eq_of_mem_cycComponents hC hx
  subst hy
  exact forcedStayCount_eq_zero_of_not_reach t hS fun T hT hr =>
    not_reach_component_of_not_mem G (hcomp ▸ hS) (Relation.TransGen.single href) (hcomp ▸ hT) hr

/-- **A spent copy takes no forced stay**: a labelled derivation of nonzero likelihood rooted at a
copy of a rule of the cyclic component `C` with count `0` has no forced stay of `C`. -/
theorem forcedStayCount_eq_zero_of_spent {P : G.ProdFun} {C : Finset V} (hC : C ∈ cycComponents G)
    {x : Σ _ : V, σ.Label} (u : σ.replicate.Derivation x) (hu : u.prob (σ.rows P) ≠ 0)
    (hx : x.1 ∈ C) (h0 : (x.2.1 : ℕ) = 0) : forcedStayCount σ C u = 0 := by
  induction u with
  | @node x e ch ih =>
    obtain ⟨hrow, hch⟩ := rows_ne_zero_of_prob_node_ne_zero hu
    have he := allowed_of_rows_ne_zero hrow
    have hcomp : component G x.1 = C := CensusShape.component_eq_of_mem_cycComponents hC hx
    have hcyc : ¬ IsAcyclicComponent G x.1 :=
      CensusShape.not_isAcyclicComponent_of_mem_cycComponents hC hx
    rw [forcedStayCount_node, if_neg fun h => h.2.2 h0, zero_add]
    refine Finset.sum_eq_zero fun z _ => ?_
    have href : Refs G x.1 z.1.1 := refs_of_mult_ne_zero (Fin.pos z.2).ne'
    by_cases hS : z.1.1 ∈ C
    · obtain ⟨i', hi'⟩ := (occIndex (Φ := fun _ => σ.Label) e.2 z.1.1 z.1.2).symm z.2
      have hz := count_eq_zero_of_allowed_of_spent (o := ⟨z.1.1, i'⟩) he hcyc h0 (hcomp ▸ hS)
      simp only at hz
      rw [hi'] at hz
      exact ih z.1 z.2 (hch z) hS hz
    · exact forcedStayCount_child_eq_zero_of_not_mem hC hx href hS rfl _

omit [DecidableEq V] in
/-- The in-component children of a production number at most `|V| · multBound G`. -/
theorem inComponentChildren_le (C : Finset V) {R : V} (p : G.Production R) :
    inComponentChildren G C R p ≤ Fintype.card V * CriticalVisits.multBound G := by
  unfold inComponentChildren
  calc ∑ S ∈ C, G.mult R p S ≤ ∑ _S ∈ C, CriticalVisits.multBound G :=
        Finset.sum_le_sum fun S _ => CriticalVisits.mult_le_multBound G p S
    _ = C.card * CriticalVisits.multBound G := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card V * CriticalVisits.multBound G :=
        Nat.mul_le_mul_right _ (Finset.card_le_univ C)

/-- **The forced stays at a fixed count**: in a labelled derivation of nonzero likelihood rooted at
a copy of a rule of the cyclic component `C` with count `n ≠ 0`, if every such derivation at a count
below `n` has at most `b` forced stays of `C`, and either `b = 0` or `C` has no fresh reference on a
pass loop, then the derivation has at most `1 + (|E(R)| + 1) · M · b` forced stays of `C`, with
`E(R)` the exit-free rules reached from the root rule by exit-free steps and
`M = |V| · multBound G`. -/
theorem forcedStayCount_le_of_count_eq {P : G.ProdFun} (C : G.CycComponent) {n b : ℕ} (hn : n ≠ 0)
    (hside : ∀ {y : Σ _ : V, σ.Label} (t : σ.replicate.Derivation y),
      t.prob (σ.rows P) ≠ 0 → y.1 ∈ C.1 → (y.2.1 : ℕ) < n → forcedStayCount σ C.1 t ≤ b)
    (hfresh : b = 0 ∨ NoFreshOnPassLoop G C) {x : Σ _ : V, σ.Label}
    (u : σ.replicate.Derivation x) (hu : u.prob (σ.rows P) ≠ 0) (hx : x.1 ∈ C.1)
    (hxn : (x.2.1 : ℕ) = n) :
    forcedStayCount σ C.1 u ≤
      1 + ((exitFreeReach G x.1).card + 1) * (Fintype.card V * CriticalVisits.multBound G) * b := by
  induction u with
  | @node x e ch ih =>
    obtain ⟨hrow, hch⟩ := rows_ne_zero_of_prob_node_ne_zero hu
    have he := allowed_of_rows_ne_zero hrow
    have hcomp : component G x.1 = C.1 := CensusShape.component_eq_of_mem_cycComponents C.2
        hx
    have hcyc : ¬ IsAcyclicComponent G x.1 :=
      CensusShape.not_isAcyclicComponent_of_mem_cycComponents C.2 hx
    have hj : (x.2.1 : ℕ) ≠ 0 := hxn ▸ hn
    set M := Fintype.card V * CriticalVisits.multBound G with hM
    set k := inComponentChildren G C.1 x.1 e.1 with hk
    have hkM : k ≤ M := inComponentChildren_le C.1 e.1
    let f : (Σ S, Fin (G.mult x.1 e.1 S)) → ℕ := fun o =>
      forcedStayCount σ C.1 (ch (occEquiv (Φ := fun _ => σ.Label) x.2 e.2 o).1
        (occEquiv (Φ := fun _ => σ.Label) x.2 e.2 o).2)
    have hsum : ∑ z : Σ y, Fin (σ.replicate.mult x e y), forcedStayCount σ C.1 (ch z.1 z.2) =
        ∑ o, f o :=
      (Fintype.sum_equiv (occEquiv (Φ := fun _ => σ.Label) x.2 e.2) f _ fun _ => rfl).symm
    have hout : ∀ o : Σ S, Fin (G.mult x.1 e.1 S), o.1 ∉ C.1 → f o = 0 := fun o ho =>
      forcedStayCount_child_eq_zero_of_not_mem C.2 hx ⟨e.1, (Fin.pos o.2).ne'⟩ ho rfl _
    have hlow : ∀ o : Σ S, Fin (G.mult x.1 e.1 S), o.1 ∈ C.1 → ((e.2 o).1 : ℕ) < n → f o ≤ b :=
      fun o ho hlt => hside _ (hch _) ho hlt
    have hcount : ∀ A : Finset (Σ S, Fin (G.mult x.1 e.1 S)),
        ∑ o ∈ A, (if o.1 ∈ C.1 then b else 0) = (A.filter fun o => o.1 ∈ C.1).card * b := by
      intro A
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have hcard : (Finset.univ.filter fun o : Σ S, Fin (G.mult x.1 e.1 S) => o.1 ∈ C.1).card = k :=
      card_filter_mem_eq_inComponentChildren C.1 e.1
    -- If every in-component child falls below the count, the bound is `M · b`.
    have hbelow : (∀ o : Σ S, Fin (G.mult x.1 e.1 S), o.1 ∈ C.1 → ((e.2 o).1 : ℕ) < n) →
        ∑ o, f o ≤ M * b := by
      intro hall
      calc ∑ o, f o ≤ ∑ o, (if o.1 ∈ C.1 then b else 0) := Finset.sum_le_sum fun o _ => by
            split_ifs with ho
            · exact hlow o ho (hall o ho)
            · exact (hout o ho).le
        _ = k * b := by rw [hcount, hcard]
        _ ≤ M * b := Nat.mul_le_mul_right _ hkM
    have hfin : M * b ≤ ((exitFreeReach G x.1).card + 1) * M * b :=
      calc M * b ≤ ((exitFreeReach G x.1).card + 1) * (M * b) :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        _ = ((exitFreeReach G x.1).card + 1) * M * b := by ring
    rw [forcedStayCount_node, hsum]
    by_cases hex : HasExit G x.1
    · -- An exit rule: every in-component child falls below the count.
      have hexitRule : IsCyclicExitRule G x.1 := ⟨hcyc, hex⟩
      rw [if_pos ⟨hx, hexitRule, hj⟩]
      have := hbelow fun o ho => hxn ▸ count_lt_of_allowed_of_isCyclicExitRule he hexitRule hj
          (hcomp ▸ ho)
      omega
    · -- An exit-free rule.
      have hfree : IsExitFree G x.1 := ⟨hcyc, hex⟩
      rw [if_neg fun h => hex h.2.1.2, zero_add]
      obtain ⟨d, -, hd⟩ := he.2
      have hnd : ∀ o : Σ S, Fin (G.mult x.1 e.1 S), o.1 ∈ C.1 → d ≠ some o →
          ((e.2 o).1 : ℕ) < n := by
        intro o ho hdo
        have h := hd o
        unfold occFactor at h
        rw [if_neg hcyc, if_pos (hcomp ▸ ho : o.1 ∈ component G x.1), if_neg hj, if_neg hdo,
          labelWindow_ne_zero_iff] at h
        omega
      by_cases hd₀ : ∃ o₀, d = some o₀ ∧ o₀.1 ∈ C.1
      · obtain ⟨o₀, rfl, ho₀⟩ := hd₀
        have hle₀ := (count_le_of_allowed he hcyc (o := o₀) (hcomp ▸ ho₀)).1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o₀)]
        have hrest : ∑ o ∈ Finset.univ.erase o₀, f o ≤ (k - 1) * b := by
          calc ∑ o ∈ Finset.univ.erase o₀, f o ≤
                ∑ o ∈ Finset.univ.erase o₀, (if o.1 ∈ C.1 then b else 0) :=
                Finset.sum_le_sum fun o hoe => by
                  split_ifs with ho
                  · exact hlow o ho (hnd o ho fun h => (Finset.ne_of_mem_erase hoe)
                      (Option.some_injective _ h).symm)
                  · exact (hout o ho).le
            _ = (k - 1) * b := by
                rw [hcount, Finset.filter_erase, Finset.card_erase_of_mem
                  (s := Finset.univ.filter fun o : Σ S, Fin (G.mult x.1 e.1 S) => o.1 ∈ C.1)
                  (a := o₀) (by simp [ho₀]), hcard]
        have hk1 : 1 ≤ k := by
          rw [← hcard]
          exact Finset.card_pos.mpr ⟨o₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho₀⟩⟩
        rcases Nat.lt_or_eq_of_le hle₀ with hlt | heq
        · -- The designated child falls below the count too.
          have h₀ := hlow o₀ ho₀ (hxn ▸ hlt)
          have : b + (k - 1) * b ≤ M * b := by
            have : b + (k - 1) * b = k * b := by
              obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hk1
              rw [hk', Nat.add_sub_cancel_left]
              ring
            rw [this]
            exact Nat.mul_le_mul_right _ hkM
          omega
        · -- The designated child keeps the count: the induction hypothesis.
          set S := o₀.1 with hSdef
          have hS : S ∈ C.1 := ho₀
          have hScyc : ¬ IsAcyclicComponent G S :=
            CensusShape.not_isAcyclicComponent_of_mem_cycComponents C.2 hS
          have hih : f o₀ ≤ 1 + ((exitFreeReach G S).card + 1) * M * b :=
            ih (occEquiv (Φ := fun _ => σ.Label) x.2 e.2 o₀).1
              (occEquiv (Φ := fun _ => σ.Label) x.2 e.2 o₀).2 (hch _) hS (heq.trans hxn)
          have hmult : G.mult x.1 e.1 S ≠ 0 := (Fin.pos o₀.2).ne'
          -- The reach of `S` lies in the reach of the root rule.
          have hsub : (exitFreeReach G S).card ≤ (exitFreeReach G x.1).card := by
            by_cases hSf : IsExitFree G S
            · exact Finset.card_le_card (exitFreeReach_subset ⟨hfree, hSf, e.1, hmult⟩)
            · rw [exitFreeReach_eq_empty hSf, Finset.card_empty]
              exact Nat.zero_le _
          by_cases hk2 : 2 ≤ k
          · rcases hfresh with hb | hNF
            · subst hb
              simp only [mul_zero, add_zero] at hih hrest ⊢
              omega
            · have hstrict : (exitFreeReach G S).card + 1 ≤ (exitFreeReach G x.1).card := by
                have hR : x.1 ∈ exitFreeReach G x.1 :=
                  mem_exitFreeReach.mpr ⟨Relation.ReflTransGen.refl, hfree⟩
                by_cases hSf : IsExitFree G S
                · have hnot : x.1 ∉ exitFreeReach G S := fun h =>
                    hNF x.1 hx hfree e.1 hk2 S hmult hSf (mem_exitFreeReach.mp h).1
                  exact Finset.card_lt_card ⟨exitFreeReach_subset ⟨hfree, hSf, e.1, hmult⟩,
                    fun h => hnot (h hR)⟩
                · rw [exitFreeReach_eq_empty hSf, Finset.card_empty, zero_add]
                  exact Finset.card_pos.mpr ⟨_, hR⟩
              have h1 : (k - 1) * b ≤ M * b := Nat.mul_le_mul_right _ (by omega)
              have h2 : ((exitFreeReach G S).card + 1) * M * b + M * b ≤
                  ((exitFreeReach G x.1).card + 1) * M * b := by
                have : ((exitFreeReach G S).card + 1) * M * b + M * b =
                    ((exitFreeReach G S).card + 1 + 1) * M * b := by ring
                rw [this]
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
              omega
          · have hk0 : k - 1 = 0 := by omega
            rw [hk0, zero_mul] at hrest
            have : ((exitFreeReach G S).card + 1) * M * b ≤
                ((exitFreeReach G x.1).card + 1) * M * b :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
            omega
      · have := hbelow fun o ho => hnd o ho fun h => hd₀ ⟨o, h, ho⟩
        omega

/-- **The forced stays up to a count**: a labelled derivation of nonzero likelihood rooted at a copy
of a rule of the cyclic component `C` with count at most `n` has at most
`forcedStayBudget ((|V| + 1) · |V| · multBound G) n` forced stays of `C`, provided `C` has no fresh
reference on a pass loop when `2 ≤ n`. -/
theorem forcedStayCount_le_forcedStayBudget {P : G.ProdFun} (C : G.CycComponent) (n : ℕ)
    (hfresh : 2 ≤ n → NoFreshOnPassLoop G C) {x : Σ _ : V, σ.Label}
    (u : σ.replicate.Derivation x) (hu : u.prob (σ.rows P) ≠ 0) (hx : x.1 ∈ C.1)
    (hxn : (x.2.1 : ℕ) ≤ n) :
    forcedStayCount σ C.1 u ≤
      forcedStayBudget ((Fintype.card V + 1) * (Fintype.card V * CriticalVisits.multBound G)) n
          := by
  induction n generalizing x with
  | zero => exact (forcedStayCount_eq_zero_of_spent C.2 u hu hx (by omega)).le
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hxn with hlt | heq
    · exact (ih (fun h => hfresh (by omega)) u hu hx (by omega)).trans
        (forcedStayBudget_mono _ (Nat.le_succ n))
    · have hside : ∀ {y : Σ _ : V, σ.Label} (t : σ.replicate.Derivation y),
          t.prob (σ.rows P) ≠ 0 → y.1 ∈ C.1 → (y.2.1 : ℕ) < n + 1 → forcedStayCount σ C.1 t ≤
            forcedStayBudget ((Fintype.card V + 1) * (Fintype.card V * CriticalVisits.multBound G))
              n :=
        fun t ht hy hlt => ih (fun h => hfresh (by omega)) t ht hy (by omega)
      have hfr : forcedStayBudget ((Fintype.card V + 1) * (Fintype.card V *
          CriticalVisits.multBound G)) n = 0 ∨ NoFreshOnPassLoop G C := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exact Or.inl rfl
        · exact Or.inr (hfresh (by omega))
      refine (forcedStayCount_le_of_count_eq C (Nat.succ_ne_zero n) hside hfr u hu hx heq).trans ?_
      change _ ≤ 1 + _ * _
      refine Nat.add_le_add_left ?_ 1
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Finset.card_le_univ _) 1))

/-- The count of an entry label of a rule `T` of a cyclic component `C` is at least the minimum
`L_C` of `C` and at most `L_C + W_C − 1`, `W_C` the width of `C`. -/
theorem count_le_of_entryFactor_ne_zero (C : G.CycComponent) {T : V} (hT : T ∈ C.1) {v : σ.Label}
    (hv : σ.entryFactor T v ≠ 0) : (v.1 : ℕ) ≤ σ.minimum C + σ.width C - 1 ∧
      σ.minimum C ≤ (v.1 : ℕ) := by
  have hcyc : ¬ IsAcyclicComponent G T
      := CensusShape.not_isAcyclicComponent_of_mem_cycComponents C.2 hT
  have hC : cycComponentOf G hcyc = C :=
    Subtype.ext (CensusShape.component_eq_of_mem_cycComponents C.2 hT)
  unfold entryFactor at hv
  rw [labelWindow_ne_zero_iff] at hv
  unfold entryMin entryWidth at hv
  rw [dif_neg hcyc, dif_neg hcyc, hC] at hv
  omega

/-- **A bounded forced-stay count per forced prefix**: if every cyclic component `C` whose largest
count `L_C + W_C − 1` (`L_C` its minimum, `W_C` its width) is at least `2` has no fresh reference on
a pass loop, one bound `R`, set by the setting and the skeleton alone, bounds the forced stays of
every labelled derivation of positive likelihood rooted at an entry label, for every law `P`. -/
theorem exists_isForcedStayBound
    (hpass : ∀ C : G.CycComponent, 2 ≤ σ.minimum C + σ.width C - 1 → NoFreshOnPassLoop G C) :
    ∃ R : G.CycComponent → ℕ, ∀ P : G.ProdFun, IsForcedStayBound σ P R := by
  refine ⟨fun _ => forcedStayBudget ((Fintype.card V + 1) *
    (Fintype.card V * CriticalVisits.multBound G)) σ.bound, fun P C T hT v hv u hu => ?_⟩
  have hle := (count_le_of_entryFactor_ne_zero C hT hv).1
  refine (forcedStayCount_le_forcedStayBudget C _ (hpass C) u hu hT hle).trans ?_
  refine forcedStayBudget_mono _ ?_
  have := σ.minimum_add_width_le C
  omega

/-- A child occurrence of an allowed production that leaves its parent's component for a cyclic
component carries an entry label. -/
theorem entryFactor_ne_zero_of_allowed {x : Σ _ : V, σ.Label} {e : σ.replicate.Production x}
    (he : σ.Allowed x e) {o : Σ S, Fin (G.mult x.1 e.1 S)} (ho : o.1 ∉ component G x.1)
    (hcyc : ¬ IsAcyclicComponent G o.1) : σ.entryFactor o.1 (e.2 o) ≠ 0 := by
  obtain ⟨d, -, hd⟩ := he.2
  have h := hd o
  unfold occFactor at h
  by_cases hx : IsAcyclicComponent G x.1
  · rwa [if_pos hx, if_neg fun h' => hcyc h'.2] at h
  · rwa [if_neg hx, if_neg ho] at h

/-- **Forced stays against entries**: if every labelled derivation of nonzero likelihood rooted at
an entry label of a rule of the cyclic component `C` has at most `r` forced stays of `C`, then a
labelled derivation of nonzero likelihood (with an entry label at its root when the root rule lies
in `C`) has at most `r · E` forced stays of `C`, `E` the number of entries into `C` of its forgotten
derivation. -/
theorem forcedStayCount_le_mul_entryCount {P : G.ProdFun} (C : G.CycComponent) (r : ℕ)
    (hr : ∀ T ∈ C.1, ∀ v : σ.Label, σ.entryFactor T v ≠ 0 →
      ∀ t : σ.replicate.Derivation ⟨T, v⟩, t.prob (σ.rows P) ≠ 0 → forcedStayCount σ C.1 t ≤ r)
    {x : Σ _ : V, σ.Label} (u : σ.replicate.Derivation x) (hu : u.prob (σ.rows P) ≠ 0)
    (hx : x.1 ∈ C.1 → σ.entryFactor x.1 x.2 ≠ 0) :
    forcedStayCount σ C.1 u ≤ r * ∑ T ∈ C.1, G.entryCount C.1 T (eraseValues u) := by
  have hin : ∀ {y : Σ _ : V, σ.Label} (t : σ.replicate.Derivation y),
      t.prob (σ.rows P) ≠ 0 → y.1 ∈ C.1 → σ.entryFactor y.1 y.2 ≠ 0 →
      forcedStayCount σ C.1 t ≤ r * ∑ T ∈ C.1, G.entryCount C.1 T (eraseValues t) := by
    intro y t ht hy hv
    have h1 : 1 ≤ ∑ T ∈ C.1, G.entryCount C.1 T (eraseValues t) := by
      refine le_trans ?_ (Finset.single_le_sum (fun T _ => Nat.zero_le _) hy)
      rw [entryCount_eq, if_pos hy, if_pos rfl]
      exact Nat.le_add_right _ _
    exact (hr y.1 hy y.2 hv t ht).trans (Nat.le_mul_of_pos_right _ h1)
  by_cases hxC : x.1 ∈ C.1
  · exact hin u hu hxC (hx hxC)
  induction u with
  | @node x e ch ih =>
    obtain ⟨hrow, hch⟩ := rows_ne_zero_of_prob_node_ne_zero hu
    have he := allowed_of_rows_ne_zero hrow
    rw [forcedStayCount_node, if_neg fun h => hxC h.1, zero_add]
    let g : (o : Σ S, Fin (G.mult x.1 e.1 S)) →
        σ.replicate.Derivation (occEquiv (Φ := fun _ => σ.Label) x.2 e.2 o).1 := fun o =>
      ch (occEquiv (Φ := fun _ => σ.Label) x.2 e.2 o).1
        (occEquiv (Φ := fun _ => σ.Label) x.2 e.2 o).2
    have hsum : ∑ z : Σ y, Fin (σ.replicate.mult x e y), forcedStayCount σ C.1 (ch z.1 z.2) =
        ∑ o, forcedStayCount σ C.1 (g o) :=
      (Fintype.sum_equiv (occEquiv (Φ := fun _ => σ.Label) x.2 e.2) _ _ fun _ => rfl).symm
    have hE : ∑ T ∈ C.1, G.entryCount C.1 T (eraseValues (Derivation.node e ch)) =
        ∑ o, ∑ T ∈ C.1, G.entryCount C.1 T (eraseValues (g o)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun T hT => entryCount_node_of_not_mem hT hxC _ _
    rw [hsum, hE, Finset.mul_sum]
    refine Finset.sum_le_sum fun o _ => ?_
    by_cases ho : o.1 ∈ C.1
    · refine hin (g o) (hch _) ho ?_
      have hcomp : component G o.1 = C.1 := CensusShape.component_eq_of_mem_cycComponents
          C.2 ho
      refine entryFactor_ne_zero_of_allowed he (fun h => hxC ?_)
        (CensusShape.not_isAcyclicComponent_of_mem_cycComponents C.2 ho)
      rw [← hcomp, component_eq_of_mem G h]
      exact mem_component_self G _
    · exact ih _ _ (hch _) (fun h => absurd h ho) ho

/-- **At most one child carries the reach bit**: on an allowed production, a child occurrence
whose label carries the bit is the designated child of a node of an acyclic component that carries
the bit itself. -/
theorem exists_eq_of_bit {x : Σ _ : V, σ.Label} {e : σ.replicate.Production x}
    (he : σ.Allowed x e) : ∃ d : Option (Σ S, Fin (G.mult x.1 e.1 S)),
      ∀ o, (e.2 o).2 = true → IsAcyclicComponent G x.1 ∧ x.2.2 = true ∧ d = some o := by
  obtain ⟨d, hdm, hd⟩ := he.2
  refine ⟨d, fun o hbit => ?_⟩
  have h := hd o
  unfold occFactor entryFactor at h
  split_ifs at h with h1 h2 h3 h4 h5
  · have hdes := σ.mem_designations_some.mp (h2.1 ▸ hdm)
    rcases hdes with hd' | hd'
    · exact ⟨h1, hd'.2.1, h2.1⟩
    · exact absurd h1 hd'.1
  all_goals
    rw [labelWindow_ne_zero_iff] at h
    rw [h.1] at hbit
    exact absurd hbit Bool.false_ne_true

open Classical in
/-- **An acyclic rule carries the reach bit at most once**: in a labelled derivation of nonzero
likelihood, the applications at a copy of an acyclic rule `R` carrying the bit number at most
one, and none unless the root carries the bit at an acyclic rule from which `R` is reached
(reflexively). -/
theorem card_bitUses_le {P : G.ProdFun} (R : V) {x : Σ _ : V, σ.Label}
    (u : σ.replicate.Derivation x) (hu : u.prob (σ.rows P) ≠ 0) :
    Multiset.card (u.uses.filter fun q => q.1.1 = R ∧ IsAcyclicComponent G R ∧ q.1.2.2 = true) ≤
      if x.2.2 = true ∧ IsAcyclicComponent G x.1 ∧
      (x.1 = R ∨ Condensation.ReachByStep G x.1 R) then 1
      else 0 := by
  induction u with
  | @node x e ch ih =>
    obtain ⟨hrow, hch⟩ := rows_ne_zero_of_prob_node_ne_zero hu
    have he := allowed_of_rows_ne_zero hrow
    obtain ⟨d, hd⟩ := exists_eq_of_bit he
    have hs : ∑ z : Σ y, Fin (σ.replicate.mult x e y), Multiset.card ((ch z.1 z.2).uses.filter
        fun q => q.1.1 = R ∧ IsAcyclicComponent G R ∧ q.1.2.2 = true) =
        ∑ o, Multiset.card ((ch (occEquiv (Φ := fun _ => σ.Label) x.2 e.2 o).1
          (occEquiv (Φ := fun _ => σ.Label) x.2 e.2 o).2).uses.filter
            fun q => q.1.1 = R ∧ IsAcyclicComponent G R ∧ q.1.2.2 = true) :=
      (Fintype.sum_equiv (occEquiv (Φ := fun _ => σ.Label) x.2 e.2) _ _ fun _ => rfl).symm
    rw [Derivation.card_filter_uses_node, hs]
    set A : (Σ S, Fin (G.mult x.1 e.1 S)) → Prop := fun o =>
      (e.2 o).2 = true ∧ (o.1 = R ∨ Condensation.ReachByStep G o.1 R) with hA
    have hchild : ∀ o : Σ S, Fin (G.mult x.1 e.1 S),
        Multiset.card ((ch (occEquiv (Φ := fun _ => σ.Label) x.2 e.2 o).1
          (occEquiv (Φ := fun _ => σ.Label) x.2 e.2 o).2).uses.filter
            fun q => q.1.1 = R ∧ IsAcyclicComponent G R ∧ q.1.2.2 = true) ≤ if A o then 1 else 0
                := by
      intro o
      refine (ih _ _ (hch _)).trans ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.1, h1.2.2⟩ h2
      · exact Nat.zero_le _
      · exact le_rfl
    have hsum := Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) => hchild o
    by_cases hex : ∃ o, A o
    · obtain ⟨o, hbit, hreach⟩ := hex
      obtain ⟨hacyc, hxb, hdo⟩ := hd o hbit
      have href : Refs G x.1 o.1 := ⟨e.1, (Fin.pos o.2).ne'⟩
      have hxR : Condensation.ReachByStep G x.1 R := by
        rcases hreach with h | h
        · exact h ▸ Relation.TransGen.single href
        · exact Relation.TransGen.head href h
      have hone : ∑ o' : Σ S, Fin (G.mult x.1 e.1 S), (if A o' then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single o]
        · exact if_pos ⟨hbit, hreach⟩
        · intro o' _ ho'
          refine if_neg fun h => ho' ?_
          exact Option.some_injective _ ((hd o' h.1).2.2.symm.trans hdo)
        · exact fun h => absurd (Finset.mem_univ o) h
      have hnot : ¬ ((⟨x, e⟩ : Σ y, σ.replicate.Production y).1.1 = R ∧ IsAcyclicComponent G R ∧
          (⟨x, e⟩ : Σ y, σ.replicate.Production y).1.2.2 = true) := by
        rintro ⟨h, -, -⟩
        exact (isAcyclicComponent_iff_not_reach_self G x.1).mp hacyc (h ▸ hxR)
      have hyes : x.2.2 = true ∧ IsAcyclicComponent G x.1 ∧
          (x.1 = R ∨ Condensation.ReachByStep G x.1 R)
          :=
        ⟨hxb, hacyc, Or.inr hxR⟩
      rw [if_neg hnot, if_pos hyes]
      omega
    · have h0 : ∑ o' : Σ S, Fin (G.mult x.1 e.1 S), (if A o' then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun o' _ => if_neg fun h => hex ⟨o', h⟩
      by_cases h1 : (⟨x, e⟩ : Σ y, σ.replicate.Production y).1.1 = R ∧ IsAcyclicComponent G R ∧
          (⟨x, e⟩ : Σ y, σ.replicate.Production y).1.2.2 = true
      · have hyes : x.2.2 = true ∧ IsAcyclicComponent G x.1 ∧
            (x.1 = R ∨ Condensation.ReachByStep G x.1 R) := ⟨h1.2.2, h1.1 ▸ h1.2.1, Or.inl h1.1⟩
        rw [if_pos h1, if_pos hyes]
        omega
      · rw [if_neg h1]
        omega

/-! ### The least stays-mass and the kept masses -/

open Classical in
/-- The stays of a rule of a cyclic component are a nonempty set of productions. -/
theorem filter_isStay_nonempty {R : V} (hR : ¬ IsAcyclicComponent G R) :
    (Finset.univ.filter fun q => IsStay G R q).Nonempty := by
  classical
  obtain ⟨p, S, hS, hm⟩ := PoweredComponent.exists_stay_of_mem_cycComponents
    ((mem_cycComponents G _).mpr ⟨R, hR, rfl⟩) (mem_component_self G R)
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hS, hm⟩⟩

omit [DecidableEq V] in
/-- On a nonempty finset of productions of a rule, a proper strictly positive law has
mass in `(0, 1]`. -/
theorem sum_pos_le_one {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    {R : V} {A : Finset (G.Production R)} (hA : A.Nonempty) :
    0 < ∑ p ∈ A, P R p ∧ ∑ p ∈ A, P R p ≤ 1 :=
  ⟨Finset.sum_pos (fun p _ => hPpos R p) hA, (hPp.2 R) ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun p _ _ => hPp.1 R p⟩

open Classical in
/-- **The least stays-mass of an exit rule**: for a strictly positive law and a set `C` of rules
holding an exit rule, it is positive and at most the stays-mass of every exit rule in `C`. -/
theorem leastExitRuleStayMass_pos_and_le {P : G.ProdFun} (hPpos : G.IsPositiveLaw P) {C : Finset V}
    {R : V} (hR : R ∈ C) (hg : IsCyclicExitRule G R) :
    0 < leastExitRuleStayMass G P C ∧
      leastExitRuleStayMass G P C ≤ ∑ p ∈ Finset.univ.filter (fun q => IsStay G R q), P R p := by
  have : Nonempty {R : V // R ∈ C ∧ IsCyclicExitRule G R} := ⟨⟨R, hR, hg⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun R : {R : V // R ∈ C ∧ IsCyclicExitRule G R}
      =>
    ∑ p ∈ Finset.univ.filter (fun q => IsStay G R.1 q), P R.1 p)
  refine ⟨?_, ?_⟩
  · unfold leastExitRuleStayMass
    rw [← hi]
    exact Finset.sum_pos (fun p _ => hPpos _ p) (filter_isStay_nonempty i.2.2.1)
  · exact ciInf_le (Set.finite_range _).bddBelow (⟨R, hR, hg⟩ : {R : V // R ∈ C ∧ IsCyclicExitRule G
        R})

open Classical in
/-- **The least stays-mass lies in `[0, 1]`** for a proper, strictly positive law (it is the junk
value `0` when the component has no exit rule). -/
theorem leastExitRuleStayMass_mem_Icc {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos :
    G.IsPositiveLaw P)
    (C : Finset V) : 0 ≤ leastExitRuleStayMass G P C ∧ leastExitRuleStayMass G P C ≤ 1 := by
  refine ⟨Real.iInf_nonneg fun R => Finset.sum_nonneg fun p _ => hPp.1 _ p, ?_⟩
  rcases isEmpty_or_nonempty {R : V // R ∈ C ∧ IsCyclicExitRule G R} with h | ⟨⟨R, hR, hg⟩⟩
  · unfold leastExitRuleStayMass
    rw [Real.iInf_of_isEmpty]
    exact zero_le_one
  · exact (leastExitRuleStayMass_pos_and_le hPpos hR hg).2.trans
      (sum_pos_le_one hPp hPpos (filter_isStay_nonempty hg.1)).2

/-- `ln(1/π)` is nonnegative for `π ∈ [0, 1]` (it reads `0` at `π = 0`). -/
theorem log_one_div_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ Real.log (1 / t) := by
  rcases h0.eq_or_lt with h | h
  · rw [← h, div_zero, Real.log_zero]
  · exact Real.log_nonneg (one_le_one_div h h1)

open Classical in
/-- At a copy of an exit rule carrying a positive count (a forced stay) the kept productions are the
stays. -/
theorem keptSet_of_isCyclicExitRule {R : V} (hg : IsCyclicExitRule G R) {j : σ.Label} (hj : (j.1 :
    ℕ) ≠ 0) :
    σ.keptSet R j = Finset.univ.filter fun q => IsStay G R q := by
  have hc : σ.keptCandidates R j = Finset.univ.filter fun q => IsStay G R q := by
    unfold keptCandidates
    rw [if_pos ⟨hg.1, hj, hg.2⟩]
  rw [keptSet_eq_ite_keptCandidates]
  rw [hc]
  exact if_pos (filter_isStay_nonempty hg.1)

/-- At a node of an acyclic component carrying the bit, the kept productions do not depend on the
count. -/
theorem keptSet_of_bit {R : V} (hR : IsAcyclicComponent G R) {j : σ.Label} (hj : j.2 = true) :
    σ.keptSet R j = σ.keptSet R ((0 : Fin (σ.bound + 1)), true) := by
  have hc : σ.keptCandidates R j = σ.keptCandidates R ((0 : Fin (σ.bound + 1)), true) := by
    simp [keptCandidates, hR, hj]
  rw [keptSet_eq_ite_keptCandidates, keptSet_eq_ite_keptCandidates]
  rw [hc]

open Classical in
/-- **The forced-stay density factor** of a labelled copy `x` under a law `P`: the product, over the
cyclic components `C` of which `x` is a forced-stay copy, of one over the least stays-mass `π_C`.
JUNK VALUE: a component with `π_C = 0` contributes the factor `0`. -/
noncomputable def forcedStayDensityFactor (σ : DecoratedSkeleton G) (P : G.ProdFun) (x : Σ _ : V,
    σ.Label) : ℝ
    :=
  ∏ C : G.CycComponent, if IsForcedStayAt σ C.1 x then (leastExitRuleStayMass G P C.1)⁻¹ else 1

open Classical in
/-- **The reach-bit factor** of a labelled copy `x` under a law `P`: one over the mass `P` puts
on the kept productions `σ.keptSet R (0, true)` when `x` is a copy of an acyclic rule `R`
carrying the reach bit, and `1` otherwise. JUNK VALUE: `0` where `P` puts mass `0` on the kept
productions of such a copy. -/
noncomputable def bitFactor (σ : DecoratedSkeleton G) (P : G.ProdFun) (x : Σ _ : V, σ.Label) : ℝ :=
  ∏ R : V, if x.1 = R ∧ IsAcyclicComponent G R ∧ x.2.2 = true then
    (∑ p ∈ σ.keptSet R ((0 : Fin (σ.bound + 1)), true), P R p)⁻¹ else 1

theorem one_le_forcedStayDensityFactor {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (x : Σ _ : V, σ.Label) : 1 ≤ forcedStayDensityFactor σ P x := by
  classical
  refine Finset.one_le_prod fun C _ => ?_
  split_ifs with h
  · exact one_le_inv_iff₀.mpr ⟨(leastExitRuleStayMass_pos_and_le hPpos h.1 h.2.1).1,
      (leastExitRuleStayMass_mem_Icc hPp hPpos C.1).2⟩
  · exact le_rfl

theorem one_le_bitFactor {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    {x : Σ _ : V, σ.Label} : 1 ≤ bitFactor σ P x := by
  classical
  refine Finset.one_le_prod fun R _ => ?_
  split_ifs with h
  · obtain ⟨hpos, hle⟩ := sum_pos_le_one hPp hPpos
      (σ.keptSet_nonempty ((0 : Fin (σ.bound + 1)), true))
    exact one_le_inv_iff₀.mpr ⟨hpos, hle⟩
  · exact le_rfl

/-- A factor of a product of factors at least one is at most the product. -/
theorem le_prod_of_one_le {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, 1 ≤ f i) (i : ι) : f i ≤ ∏ k, f k := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  exact le_mul_of_one_le_right (zero_le_one.trans (hf i))
    (Finset.one_le_prod fun k _ => hf k)

/-- **One over the kept mass is at most the forced-stay density factor times the reach-bit
factor**, at every copy of a rule, for a proper, strictly positive law. -/
theorem inv_sum_keptSet_le {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    {x : Σ _ : V, σ.Label} :
    (∑ p ∈ σ.keptSet x.1 x.2, P x.1 p)⁻¹ ≤ forcedStayDensityFactor σ P x * bitFactor σ P x := by
  classical
  have hr1 := one_le_forcedStayDensityFactor hPp hPpos x
  have hb1 := one_le_bitFactor (x := x) hPp hPpos
  by_cases href : ¬ IsAcyclicComponent G x.1 ∧ (x.2.1 : ℕ) ≠ 0 ∧ HasExit G x.1
  · have hg : IsCyclicExitRule G x.1 := ⟨href.1, href.2.2⟩
    set C₀ : G.CycComponent := cycComponentOf G href.1
    have hmem : x.1 ∈ C₀.1 := mem_component_self G x.1
    obtain ⟨hpos, hle⟩ := leastExitRuleStayMass_pos_and_le (P := P) hPpos hmem hg
    rw [keptSet_of_isCyclicExitRule hg href.2.1]
    calc (∑ p ∈ Finset.univ.filter (fun q => IsStay G x.1 q), P x.1 p)⁻¹
        ≤ (leastExitRuleStayMass G P C₀.1)⁻¹ := inv_anti₀ hpos hle
      _ ≤ forcedStayDensityFactor σ P x := by
          refine le_trans (le_of_eq ?_) (le_prod_of_one_le (f := fun C : G.CycComponent =>
            if IsForcedStayAt σ C.1 x then (leastExitRuleStayMass G P C.1)⁻¹ else 1) (fun C => by
              split_ifs with h
              · exact one_le_inv_iff₀.mpr ⟨(leastExitRuleStayMass_pos_and_le hPpos h.1 h.2.1).1,
                  (leastExitRuleStayMass_mem_Icc hPp hPpos C.1).2⟩
              · exact le_rfl) C₀)
          exact (if_pos ⟨hmem, hg, href.2.1⟩).symm
      _ ≤ forcedStayDensityFactor σ P x * bitFactor σ P x := le_mul_of_one_le_right (by linarith)
          hb1
  · by_cases hbit : IsAcyclicComponent G x.1 ∧ x.2.2 = true
    · rw [keptSet_of_bit hbit.1 hbit.2]
      calc (∑ p ∈ σ.keptSet x.1 ((0 : Fin (σ.bound + 1)), true), P x.1 p)⁻¹
          ≤ bitFactor σ P x := by
            refine le_trans (le_of_eq ?_) (le_prod_of_one_le (f := fun R : V =>
              if x.1 = R ∧ IsAcyclicComponent G R ∧ x.2.2 = true then
                (∑ p ∈ σ.keptSet R ((0 : Fin (σ.bound + 1)), true), P R p)⁻¹ else 1)
              (fun R => by
                split_ifs with h
                · obtain ⟨hpos, hle⟩ := sum_pos_le_one hPp hPpos
                    (σ.keptSet_nonempty ((0 : Fin (σ.bound + 1)), true))
                  exact one_le_inv_iff₀.mpr ⟨hpos, hle⟩
                · exact le_rfl) x.1)
            exact (if_pos ⟨rfl, hbit.1, hbit.2⟩).symm
        _ ≤ forcedStayDensityFactor σ P x * bitFactor σ P x := le_mul_of_one_le_left (by linarith)
            hr1
    · rw [keptSet_eq_univ (not_or.mpr ⟨href, hbit⟩), hPp.2 _, inv_one]
      nlinarith

/-! ### The likelihood of a labelled derivation against the base -/

/-- **The likelihood against the kept masses**: for a proper, strictly positive law, the
likelihood of a labelled derivation under the decorated skeleton's rows is at most the product, over
its applications, of one over the kept mass, times the product of the base row and the label
factor. -/
theorem prob_rows_le_prod_mul {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) {x : Σ _ : V, σ.Label} (u : σ.replicate.Derivation x) :
    u.prob (σ.rows P) ≤
      (u.uses.map fun q => (∑ p ∈ σ.keptSet q.1.1 q.1.2, P q.1.1 p)⁻¹).prod *
        (u.uses.map fun q => P q.1.1 q.2.1 * σ.labelFactor q.1.1 q.1.2 q.2.1 q.2.2).prod := by
  rw [Derivation.prob_eq, ← Multiset.prod_map_mul]
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun q _ => rows_nonneg hPp.1 _ _) fun q _ => ?_
  obtain ⟨⟨R, j⟩, ⟨p, c⟩⟩ := q
  change keepRow (P R) (σ.keptSet R j) p * σ.labelFactor R j p c ≤
    (∑ k ∈ σ.keptSet R j, P R k)⁻¹ * (P R p * σ.labelFactor R j p c)
  by_cases hp : p ∈ σ.keptSet R j
  · have hs : 0 < ∑ k ∈ σ.keptSet R j, P R k := Finset.sum_pos (fun k _ => hPpos R k) ⟨p, hp⟩
    unfold keepRow
    rw [if_pos hp, if_neg hs.ne', div_eq_inv_mul, mul_assoc, mul_comm (P R p)]
  · rw [keepRow_of_not_mem hp, zero_mul]
    exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun k _ => hPp.1 R k))
      (mul_nonneg (hPp.1 R p) (σ.labelFactor_nonneg R j p c))

/-- The kept-mass product is at most the product of the forced-stay density factors times the
product of the reach-bit factors, over the applications of a labelled derivation. Here `P` is proper
and strictly positive. -/
theorem prod_inv_sum_keptSet_le {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) {x : Σ _ : V, σ.Label} (u : σ.replicate.Derivation x) :
    (u.uses.map fun q => (∑ p ∈ σ.keptSet q.1.1 q.1.2, P q.1.1 p)⁻¹).prod ≤
      (u.uses.map fun q => forcedStayDensityFactor σ P q.1).prod *
        (u.uses.map fun q => bitFactor σ P q.1).prod := by
  rw [← Multiset.prod_map_mul]
  refine Multiset.prod_map_le_prod_map₀ _ _
    (fun q _ => inv_nonneg.mpr (Finset.sum_nonneg fun p _ => hPp.1 _ p)) fun q _ => ?_
  exact inv_sum_keptSet_le hPp hPpos

open Classical in
/-- The product of the forced-stay density factors over the applications of a labelled derivation is
`∏_C π_C^{-(forced stays of C)}`, over the cyclic components `C`, `π_C` the least stays-mass of an
exit rule of `C`. -/
theorem prod_forcedStayDensityFactor {P : G.ProdFun} {x : Σ _ : V, σ.Label}
    (u : σ.replicate.Derivation x) :
    (u.uses.map fun q => forcedStayDensityFactor σ P q.1).prod =
      ∏ C : G.CycComponent, (leastExitRuleStayMass G P C.1)⁻¹ ^ forcedStayCount σ C.1 u := by
  unfold forcedStayDensityFactor
  rw [Multiset.prod_map_prod]
  exact Finset.prod_congr rfl fun C _ => Multiset.prod_map_ite_eq_pow_card_filter _ _ _

open Classical in
/-- The product of the reach-bit factors over the applications of a labelled derivation is
`∏_R κ_R^{(bit applications at R)}`, over the rules `R`: `κ_R` is one over the mass `P` puts on the
kept productions `σ.keptSet R (0, true)`, and the bit applications at `R` are those at a copy of `R`
carrying the reach bit, counted when `R` is acyclic. -/
theorem prod_bitFactor {P : G.ProdFun} {x : Σ _ : V, σ.Label}
    (u : σ.replicate.Derivation x) :
    (u.uses.map fun q => bitFactor σ P q.1).prod =
      ∏ R : V, (∑ p ∈ σ.keptSet R ((0 : Fin (σ.bound + 1)), true), P R p)⁻¹ ^
        Multiset.card (u.uses.filter fun q => q.1.1 = R ∧ IsAcyclicComponent G R ∧ q.1.2.2 = true)
            := by
  unfold bitFactor
  rw [Multiset.prod_map_prod]
  exact Finset.prod_congr rfl fun R _ => Multiset.prod_map_ite_eq_pow_card_filter _ _ _

/-- **Forced stays per component**: under the entry bound `K` and the forced-stay bound `R`, a
labelled derivation of nonzero likelihood from a start label of positive weight has at most
`K · R_C` forced stays of every cyclic component `C`. -/
theorem forcedStayCount_le_mul {P : G.ProdFun} {s : V} {K : ℕ} (hK : EntriesAtMost σ s K)
    {R : G.CycComponent → ℕ} (hR : IsForcedStayBound σ P R) {v : σ.Label}
    (hv : σ.startLaw s v ≠ 0) (u : σ.replicate.Derivation ⟨s, v⟩)
    (hu : u.prob (σ.rows P) ≠ 0) (C : G.CycComponent) : forcedStayCount σ C.1 u ≤ K * R C := by
  have hroot : (⟨s, v⟩ : Σ _ : V, σ.Label).1 ∈ C.1 →
      σ.entryFactor (⟨s, v⟩ : Σ _ : V, σ.Label).1 (⟨s, v⟩ : Σ _ : V, σ.Label).2 ≠ 0 := by
    intro hs
    have hcyc := CensusShape.not_isAcyclicComponent_of_mem_cycComponents C.2 hs
    unfold startLaw at hv
    rwa [if_neg hcyc] at hv
  by_cases hf : IsForcedComponent σ C
  · refine (forcedStayCount_le_mul_entryCount C (R C) (hR C) u hu hroot).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (hK C hf (eraseValues u))
  · have hm : σ.minimum C = 0 ∧ σ.width C = 1 := by
      unfold IsForcedComponent at hf
      push Not at hf
      exact hf
    have h0 := forcedStayCount_le_mul_entryCount C 0 (fun T hT w hw t ht => by
      have := (count_le_of_entryFactor_ne_zero C hT hw).1
      rw [hm.1, hm.2] at this
      exact (forcedStayCount_eq_zero_of_spent C.2 t ht hT (show (w.1 : ℕ) = 0 by omega)).le) u hu
        hroot
    rw [zero_mul] at h0
    exact h0.trans (Nat.zero_le _)

/-- **The product of the forced-stay density factors is bounded**:
`∏_C π_C^{-(forced stays of C)} ≤ exp(Σ_C K · R_C · ln(1/π_C))`. Here `P` is proper and strictly
positive, every derivation from `s` enters each forced component at most `K` times, `R` bounds the
forced stays of every forced prefix, `v` has positive start probability and `u` has positive
probability under the decorated rows. -/
theorem prod_inv_leastExitRuleStayMass_pow_le {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) {s : V} {K : ℕ} (hK : EntriesAtMost σ s K)
    {R : G.CycComponent → ℕ} (hR : IsForcedStayBound σ P R) {v : σ.Label}
    (hv : σ.startLaw s v ≠ 0) (u : σ.replicate.Derivation ⟨s, v⟩)
    (hu : u.prob (σ.rows P) ≠ 0) :
    ∏ C : G.CycComponent, (leastExitRuleStayMass G P C.1)⁻¹ ^ forcedStayCount σ C.1 u ≤
      Real.exp (∑ C : G.CycComponent, (K : ℝ) * (R C : ℝ) * Real.log (1 / leastExitRuleStayMass G P
          C.1))
          := by
  classical
  rw [Real.exp_sum]
  refine Finset.prod_le_prod (fun C _ => pow_nonneg (inv_nonneg.mpr
    (leastExitRuleStayMass_mem_Icc hPp hPpos C.1).1) _) fun C _ => ?_
  obtain ⟨h0, h1⟩ := leastExitRuleStayMass_mem_Icc hPp hPpos C.1
  have hlog := log_one_div_nonneg h0 h1
  by_cases hrc : forcedStayCount σ C.1 u = 0
  · rw [hrc, pow_zero]
    exact Real.one_le_exp (mul_nonneg (by positivity) hlog)
  · obtain ⟨q, hq⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hrc)
    have hq' := (Multiset.mem_filter.mp hq).2
    have hpos := (leastExitRuleStayMass_pos_and_le (P := P) hPpos hq'.1 hq'.2.1).1
    have hone : 1 ≤ (leastExitRuleStayMass G P C.1)⁻¹ := one_le_inv_iff₀.mpr ⟨hpos, h1⟩
    calc (leastExitRuleStayMass G P C.1)⁻¹ ^ forcedStayCount σ C.1 u
        ≤ (leastExitRuleStayMass G P C.1)⁻¹ ^ (K * R C) :=
          pow_le_pow_right₀ hone (forcedStayCount_le_mul hK hR hv u hu C)
      _ = Real.exp ((K : ℝ) * (R C : ℝ) * Real.log (1 / leastExitRuleStayMass G P C.1)) := by
          rw [one_div, show (K : ℝ) * (R C : ℝ) = ((K * R C : ℕ) : ℝ) by push_cast; ring,
            ← Real.log_pow, Real.exp_log (pow_pos (inv_pos.mpr hpos) _)]

open Classical in
/-- **The switch factor**: `∏_R κ_R^{(bit applications at R)} ≤ exp(S_sw)`, for a labelled
derivation of nonzero likelihood from a start label of positive weight. Here `P` is proper and
strictly positive. -/
theorem prod_bit_pow_le {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    {s : V} {v : σ.Label} (hv : σ.startLaw s v ≠ 0) (u : σ.replicate.Derivation ⟨s, v⟩)
    (hu : u.prob (σ.rows P) ≠ 0) :
    ∏ R : V, (∑ p ∈ σ.keptSet R ((0 : Fin (σ.bound + 1)), true), P R p)⁻¹ ^
        Multiset.card (u.uses.filter fun q => q.1.1 = R ∧ IsAcyclicComponent G R ∧ q.1.2.2 = true) ≤
      Real.exp (switchTerm σ P s) := by
  set κ : V → ℝ := fun R => (∑ p ∈ σ.keptSet R ((0 : Fin (σ.bound + 1)), true), P R p)⁻¹
    with hκ
  set Ssw := (downClosure G s).filter fun R => IsAcyclicComponent G R ∧ ¬ IsAcyclicBelow G R
    with hSsw
  have hbc := fun R => card_bitUses_le R u hu
  have hvb : v.2 = true → σ.switch = true := by
    intro hb
    unfold startLaw entryFactor at hv
    split_ifs at hv
    · exact ((labelWindow_ne_zero_iff _ _ _ _).mp hv).1 ▸ hb
    · rw [((labelWindow_ne_zero_iff _ _ _ _).mp hv).1] at hb
      exact absurd hb Bool.false_ne_true
  have hpos_bc : ∀ R, Multiset.card (u.uses.filter fun q =>
      q.1.1 = R ∧ IsAcyclicComponent G R ∧ q.1.2.2 = true) ≠ 0 →
      σ.switch = true ∧ IsAcyclicComponent G R ∧ R ∈ downClosure G s ∧
      Multiset.card (u.uses.filter fun q => q.1.1 = R ∧ IsAcyclicComponent G R ∧ q.1.2.2 = true)
        = 1 := by
    intro R hne
    have h := hbc R
    split_ifs at h with hc
    · obtain ⟨q, hq⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hne)
      refine ⟨hvb hc.1, (Multiset.mem_filter.mp hq).2.2.1, ?_, by omega⟩
      rcases hc.2.2 with h' | h'
      · exact (mem_downClosure G s R).mpr (Or.inl h'.symm)
      · exact (mem_downClosure G s R).mpr (Or.inr h')
    · omega
  have hκ1 : ∀ R ∈ Ssw, 0 < κ R ∧ 1 ≤ κ R := by
    intro R hR
    have hR' := (Finset.mem_filter.mp hR).2
    obtain ⟨p, S, hm, -⟩ := Laps.exists_child_not_isAcyclicBelow _ hR'.2
    obtain ⟨hp, hl⟩ := sum_pos_le_one hPp hPpos (σ.keptSet_nonempty
      ((0 : Fin (σ.bound + 1)), true))
    exact ⟨inv_pos.mpr hp, one_le_inv_iff₀.mpr ⟨hp, hl⟩⟩
  have hκ0 : ∀ R, 0 ≤ κ R := fun R => inv_nonneg.mpr (Finset.sum_nonneg fun p _ => hPp.1 R p)
  by_cases hsw : σ.switch = true
  · unfold switchTerm
    rw [if_pos hsw, Real.exp_sum]
    have hexp : ∏ R ∈ Ssw, Real.exp (Real.log
        (1 / ∑ p ∈ σ.keptSet R ((0 : Fin (σ.bound + 1)), true), P R p)) = ∏ R ∈ Ssw, κ R :=
      Finset.prod_congr rfl fun R hR => by rw [one_div, Real.exp_log (hκ1 R hR).1]
    rw [hexp]
    calc ∏ R : V, κ R ^ Multiset.card (u.uses.filter fun q =>
          q.1.1 = R ∧ IsAcyclicComponent G R ∧ q.1.2.2 = true)
        ≤ ∏ R : V, (if R ∈ Ssw then κ R else 1) := by
          refine Finset.prod_le_prod (fun R _ => pow_nonneg (hκ0 R) _) fun R _ => ?_
          by_cases hb0 : Multiset.card (u.uses.filter fun q =>
              q.1.1 = R ∧ IsAcyclicComponent G R ∧ q.1.2.2 = true) = 0
          · rw [hb0, pow_zero]
            split_ifs with hR
            · exact (hκ1 R hR).2
            · exact le_rfl
          · obtain ⟨-, hacyc, hdown, h1⟩ := hpos_bc R hb0
            rw [h1, pow_one]
            by_cases hab : IsAcyclicBelow G R
            · rw [if_neg fun h => (Finset.mem_filter.mp h).2.2 hab]
              have hkept : σ.keptSet R ((0 : Fin (σ.bound + 1)), true) = Finset.univ := by
                have hc : σ.keptCandidates R ((0 : Fin (σ.bound + 1)), true) = ∅ := by
                  unfold keptCandidates
                  rw [if_neg fun h => h.1 hacyc, if_pos ⟨hacyc, rfl⟩]
                  exact Finset.filter_eq_empty_iff.mpr fun p _ ⟨S, hm, hS⟩ =>
                    hS (Laps.isAcyclicBelow_of_mult_ne_zero hab hm)
                rw [keptSet_eq_ite_keptCandidates]
                rw [hc, if_neg Finset.not_nonempty_empty]
              change (∑ p ∈ σ.keptSet R ((0 : Fin (σ.bound + 1)), true), P R p)⁻¹ ≤ 1
              rw [hkept]
              rw [hPp.2 R, inv_one]
            · rw [if_pos (Finset.mem_filter.mpr ⟨hdown, hacyc, hab⟩)]
      _ = ∏ R ∈ Ssw, κ R := by rw [Finset.prod_ite_mem, Finset.univ_inter]
  · unfold switchTerm
    rw [if_neg hsw, Real.exp_zero]
    refine le_of_eq (Finset.prod_eq_one fun R _ => ?_)
    by_cases hb0 : Multiset.card (u.uses.filter fun q =>
        q.1.1 = R ∧ IsAcyclicComponent G R ∧ q.1.2.2 = true) = 0
    · rw [hb0, pow_zero]
    · exact absurd (hpos_bc R hb0).1 hsw

/-- **The likelihood of a labelled derivation against the base**: under the entry bound `K` and the
forced-stay bound `R`, for a proper, strictly positive law, a labelled derivation from a start label
of positive weight has likelihood under the decorated skeleton's rows at most `e^{D̄}` times the
product, over its applications, of the base row and the label factor, `D̄` the forced-stay density
exponent (`Laps.forcedStayDensityExponent`). -/
theorem prob_rows_le_exp_mul {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) {s : V} {K : ℕ} (hK : EntriesAtMost σ s K)
    {R : G.CycComponent → ℕ} (hR : IsForcedStayBound σ P R) {v : σ.Label}
    (hv : σ.startLaw s v ≠ 0) (u : σ.replicate.Derivation ⟨s, v⟩) :
    u.prob (σ.rows P) ≤ Real.exp (forcedStayDensityExponent σ P s K R) *
      (u.uses.map fun q => P q.1.1 q.2.1 * σ.labelFactor q.1.1 q.1.2 q.2.1 q.2.2).prod := by
  have hbase : 0 ≤
      (u.uses.map fun q => P q.1.1 q.2.1 * σ.labelFactor q.1.1 q.1.2 q.2.1 q.2.2).prod :=
    Multiset.prod_nonneg fun a ha => by
      obtain ⟨q, -, rfl⟩ := Multiset.mem_map.mp ha
      exact mul_nonneg (hPp.1 _ _) (σ.labelFactor_nonneg _ _ _ _)
  by_cases hu : u.prob (σ.rows P) = 0
  · rw [hu]
    exact mul_nonneg (Real.exp_pos _).le hbase
  refine (prob_rows_le_prod_mul hPp hPpos u).trans (mul_le_mul_of_nonneg_right ?_ hbase)
  refine (prod_inv_sum_keptSet_le hPp hPpos u).trans ?_
  rw [prod_forcedStayDensityFactor, prod_bitFactor, forcedStayDensityExponent, Real.exp_add]
  exact mul_le_mul (prod_inv_leastExitRuleStayMass_pow_le hPp hPpos hK hR hv u hu)
    (prod_bit_pow_le hPp hPpos hv u hu)
    (Finset.prod_nonneg fun R _ => pow_nonneg (inv_nonneg.mpr
      (Finset.sum_nonneg fun p _ => hPp.1 R p)) _) (Real.exp_pos _).le

/-- **The fiber of the base rows times the label factors**: for a table `Q'` of the duplication
by the labels giving `⟨p, c⟩` at `⟨R, j⟩` the base row `P(p)` times the label factor of `c`,
the fiber mass of every derivation is its base likelihood. -/
theorem fiberMass_eq_prob {P : G.ProdFun} {Q' : σ.replicate.ProdFun}
    (hQ' : ∀ R (j : σ.Label) (p : G.Production R) (c : ValueTuple G (fun _ => σ.Label) p),
      Q' ⟨R, j⟩ ⟨p, c⟩ = P R p * σ.labelFactor R j p c) {R : V} (τ : G.Derivation R)
    (j : σ.Label) : fiberMass Q' τ j = τ.prob P := by
  induction τ generalizing j with
  | @node R p ch ih =>
    rw [fiberMass.eq_1, Derivation.prob_node]
    simp_rw [hQ', ih]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_labelFactor, mul_one]

/-- **The density bound**: for a proper, strictly positive, subcritical law `P`, if every derivation
from `s` enters every forced component at most `K` times and every forced prefix in `C` carries at
most `R_C` forced stays, then the forced law gives every derivation at most `e^{D̄}` times its base
mass, `D̄ = Σ_C K · R_C · ln(1/π_C) + S_sw` (`Laps.forcedStayDensityExponent`), `π_C` the least
stays-mass of an exit rule of `C` and `S_sw` the switch term. -/
theorem forcedLaw_singleton_le_exp_mul (G : Skeleton V) (s : V) (P : G.ProdFun)
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (σ : DecoratedSkeleton G) (K : ℕ) (hK : EntriesAtMost σ s K) (R : G.CycComponent → ℕ)
    (hR : IsForcedStayBound σ P R) (τ : G.Derivation s) :
    σ.forcedLaw P hPp s {τ} ≤
      ENNReal.ofReal (Real.exp (forcedStayDensityExponent σ P s K R)) *
        G.derivationMeasure P hPp s {τ} := by
  classical
  set E := Real.exp (forcedStayDensityExponent σ P s K R) with hE
  set Q' : σ.replicate.ProdFun := fun x e => P x.1 e.1 * σ.labelFactor x.1 x.2 e.1 e.2 with hQ'
  have hQ'0 : ∀ x e, 0 ≤ Q' x e := fun x e => mul_nonneg (hPp.1 _ _) (σ.labelFactor_nonneg _ _ _ _)
  rw [forcedLaw_singleton hPp (isSubcriticalLaw_rows hPp hPsub) τ,
    RootConditioning.derivationMeasure_singleton G hPp hPsub τ]
  have key : ∀ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) *
      (∑' u : σ.replicate.Derivation ⟨s, v⟩,
        if (eraseValues u : G.Derivation s) = τ then ENNReal.ofReal (u.prob (σ.rows P))
        else 0) ≤
      ENNReal.ofReal (σ.startLaw s v) * (ENNReal.ofReal E * ENNReal.ofReal (τ.prob P)) := by
    intro v
    by_cases hv : σ.startLaw s v = 0
    · simp [hv]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    calc (∑' u : σ.replicate.Derivation ⟨s, v⟩,
          if (eraseValues u : G.Derivation s) = τ then ENNReal.ofReal (u.prob (σ.rows P))
          else 0)
        ≤ ∑' u : σ.replicate.Derivation ⟨s, v⟩, ENNReal.ofReal E *
          (if (eraseValues u : G.Derivation s) = τ then ENNReal.ofReal (u.prob Q') else 0) := by
          refine ENNReal.tsum_le_tsum fun u => ?_
          split_ifs
          · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact ENNReal.ofReal_le_ofReal (prob_rows_le_exp_mul hPp hPpos hK hR hv u)
          · rw [mul_zero]
      _ = ENNReal.ofReal E * ENNReal.ofReal (τ.prob P) := by
          rw [ENNReal.tsum_mul_left, tsum_fiber_eq_fiberMass hQ'0 τ v,
            fiberMass_eq_prob (fun _ _ _ _ => rfl) τ v]
  refine (Finset.sum_le_sum fun v _ => key v).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun v _ => σ.startLaw_nonneg s v,
    sum_startLaw, ENNReal.ofReal_one, one_mul]

end DecoratedSkeleton

end Laps

end PricedGrammars

end ForcedLawDensity

section HorizonExponent

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

open Skeleton Condensation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

namespace DecoratedSkeleton

variable {σ : DecoratedSkeleton G}

open Classical in
/-- **The switch term is nonnegative** for a proper law: every kept mass is at most one. -/
theorem switchTerm_nonneg {P : G.ProdFun} (hPp : G.IsProperLaw P) (s : V) :
    0 ≤ switchTerm σ P s := by
  unfold switchTerm
  split_ifs
  · refine Finset.sum_nonneg fun R _ => log_one_div_nonneg
      (Finset.sum_nonneg fun p _ => hPp.1 R p) ?_
    exact (hPp.2 R) ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun p _ _ => hPp.1 R p
  · exact le_rfl

/-- **The forced-stay density exponent is nonnegative** for a proper, strictly positive law. -/
theorem forcedStayDensityExponent_nonneg {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (s : V) (K : ℕ) (R : G.CycComponent → ℕ) :
    0 ≤ forcedStayDensityExponent σ P s K R := by
  unfold forcedStayDensityExponent
  refine add_nonneg (Finset.sum_nonneg fun C _ => mul_nonneg (by positivity) ?_)
    (switchTerm_nonneg hPp s)
  obtain ⟨h0, h1⟩ := leastExitRuleStayMass_mem_Icc hPp hPpos C.1
  exact log_one_div_nonneg h0 h1

/-- **The finite-horizon exponent at a setting under a bounded forced-stay count**: for a proper,
strictly positive, subcritical law `P`, if every derivation from `s` enters every forced component
at most `K` times and every forced prefix in `C` carries at most `R_C` forced stays, then at every
real horizon `x ≥ 1` and every order `β ∈ (β*(P), 1]` the forced law's counting exponent satisfies
`ln ν_μ(x) / ln x ≤ β (1 + D̄ / ln x) + ln Y_β(P) / ln x`, with `ν_μ` the counting function of the
forced law, `Y_β(P)` the powered sum and `β*(P)` the discovery exponent of `P` from `s`, and `D̄`
the forced-stay density exponent; at `x = 1` the quotients read `0`. -/
theorem log_lawCountingFunction_div_le (G : Skeleton V) (s : V) (P : G.ProdFun)
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (σ : DecoratedSkeleton G) (K : ℕ) (hK : EntriesAtMost σ s K) (R : G.CycComponent → ℕ)
    (hR : IsForcedStayBound σ P R) (β : ℝ) (hβ : G.discoveryExponent P s < β) (hβ1 : β ≤ 1)
    (x : ℝ) (hx : 1 ≤ x) :
    Real.log (StageClock.lawCountingFunction (σ.forcedLaw P hPp s) x) / Real.log x ≤
      β * (1 + forcedStayDensityExponent σ P s K R / Real.log x) +
        Real.log (G.poweredSum P β s).toReal / Real.log x := by
  set D := forcedStayDensityExponent σ P s K R with hDdef
  have hD : 0 ≤ D := forcedStayDensityExponent_nonneg hPp hPpos s K R
  have hγ0 : 0 ≤ G.discoveryExponent P s := by
    rw [discoveryExponent_eq]
    exact Real.sInf_nonneg fun k hk => hk.1
  have hβ0 : 0 < β := hγ0.trans_lt hβ
  have hYtop : G.poweredSum P β s ≠ ⊤ := poweredSum_ne_top_of_discoveryExponent_lt hPp hβ
  have hY1 : 1 ≤ G.poweredSum P β s :=
    one_le_poweredSum_of_finishProb_eq_one G hPp
      (Skeleton.tsum_ofReal_prob_eq_one hPp hPsub s) hβ1
  have hY1' : 1 ≤ (G.poweredSum P β s).toReal := by
    have := ENNReal.toReal_mono hYtop hY1
    rwa [ENNReal.toReal_one] at this
  have hlogY : 0 ≤ Real.log (G.poweredSum P β s).toReal := Real.log_nonneg hY1'
  rcases hx.eq_or_lt with rfl | hx1
  · simp only [Real.log_one, div_zero, add_zero, mul_one]
    exact hβ0.le
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have : IsProbabilityMeasure (G.derivationMeasure P hPp s) :=
    isProbabilityMeasure_derivationMeasure hPp hPsub s
  -- The counting function of the forced law against the base at the stretched horizon.
  have hdom := StageClock.lawCountingFunction_le_of_le_mul (σ.forcedLaw P hPp s)
    (G.derivationMeasure P hPp s) (Real.exp_pos D)
    (forcedLaw_singleton_le_exp_mul G s P hPp hPpos hPsub σ K hK R hR) hx0
  have hceil := ProbabilityTheory.Occupancy.nu_le_rpow_mul_tsum (G.derivationMeasure P hPp s)
    (mul_pos (Real.exp_pos D) hx0) hβ0.le
  have hsum : ∑' τ : G.Derivation s, G.derivationMeasure P hPp s {τ} ^ β =
      G.poweredSum P β s := by
    rw [poweredSum_eq]
    exact tsum_congr fun τ => by rw [RootConditioning.derivationMeasure_singleton G hPp hPsub τ]
  rw [hsum] at hceil
  set ν := StageClock.lawCountingFunction (σ.forcedLaw P hPp s) x with hν
  have hνle : (ν : ℝ) ≤ (Real.exp D * x) ^ β * (G.poweredSum P β s).toReal := by
    have h1 : (ν : ℝ≥0∞) ≤ ENNReal.ofReal ((Real.exp D * x) ^ β * (G.poweredSum P β s).toReal) := by
      refine (Nat.cast_le.mpr hdom).trans ?_
      refine hceil.trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos (Real.exp_pos D) hx0).le _),
        ENNReal.ofReal_toReal hYtop,
        ENNReal.ofReal_rpow_of_nonneg (mul_pos (Real.exp_pos D) hx0).le hβ0.le]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (mul_nonneg
      (Real.rpow_nonneg (mul_pos (Real.exp_pos D) hx0).le _) (zero_le_one.trans hY1'))] at this
  have hrhs : β * (1 + D / Real.log x) + Real.log (G.poweredSum P β s).toReal / Real.log x =
      (β * D + β * Real.log x + Real.log (G.poweredSum P β s).toReal) / Real.log x := by
    field_simp
    ring
  rw [hrhs]
  refine div_le_div_of_nonneg_right ?_ hlx.le
  rcases Nat.eq_zero_or_pos ν with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    positivity
  · have hνpos : (0 : ℝ) < ν := by exact_mod_cast hpos
    calc Real.log ν ≤ Real.log ((Real.exp D * x) ^ β * (G.poweredSum P β s).toReal) :=
          Real.log_le_log hνpos hνle
      _ = β * D + β * Real.log x + Real.log (G.poweredSum P β s).toReal := by
          rw [Real.log_mul (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos D) hx0) _).ne'
            (zero_lt_one.trans_le hY1').ne', Real.log_rpow (mul_pos (Real.exp_pos D) hx0),
            Real.log_mul (Real.exp_pos D).ne' hx0.ne', Real.log_exp]
          ring

end DecoratedSkeleton

end Laps

end PricedGrammars

end HorizonExponent

section CriticalOrder

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

namespace DecoratedSkeleton

open Skeleton Condensation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The forced law never raises the critical order above the base's** under bounded entries and
the pass-loop clause: for a proper, strictly positive, subcritical law, if every derivation from `s`
enters every forced component at most `K` times and every cyclic component whose minimum plus width
minus one is at least `2` has no fresh reference on a pass loop. -/
theorem lawCriticalOrder_forcedLaw_le_derivationMeasure (G : Skeleton V) (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (σ : DecoratedSkeleton G) (K : ℕ) (hK : EntriesAtMost σ s K)
    (hpass : ∀ C : G.CycComponent, 2 ≤ σ.minimum C + σ.width C - 1 → NoFreshOnPassLoop G C) :
    StageClock.lawCriticalOrder (σ.forcedLaw P hPp s) ≤
      StageClock.lawCriticalOrder (G.derivationMeasure P hPp s) := by
  classical
  obtain ⟨R, hR⟩ := exists_isForcedStayBound (σ := σ) hpass
  have := isProbabilityMeasure_derivationMeasure hPp hPsub s
  have := isProbabilityMeasure_forcedLaw (σ := σ) hPp s (isSubcriticalLaw_rows hPp hPsub)
  set E := ENNReal.ofReal (Real.exp (forcedStayDensityExponent σ P s K R)) with hE
  have hE0 : E ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hEt : E ≠ ⊤ := ENNReal.ofReal_ne_top
  refine StageClock.lawCriticalOrder_le_of_le_mul_of_injOn (φ := id) Set.finite_empty
    (fun _ h => absurd h id) (Set.injOn_id _) (ENNReal.inv_ne_zero.2 hEt) (fun τ _ => ?_) ?_
  · rw [ENNReal.inv_mul_le_iff hE0 hEt]
    exact forcedLaw_singleton_le_exp_mul G s P hPp hPpos hPsub σ K hK R (hR P) τ
  · intro β hβ hμ
    by_cases hinf : Infinite (G.Derivation s)
    · exact absurd (StageClock.tsum_rpow_eq_top_of_nonpos _ hβ) hμ
    · have hfin : Finite (G.Derivation s) := not_infinite_iff_finite.1 hinf
      have hG : G.Absorbing := fun S => nonempty_derivation_of_isSubcriticalLaw hPp hPsub S
      have hs : IsAcyclicBelow G s := (isAcyclicBelow_iff_forall_isAcyclicComponent G s).2
        ((DerivationCount.finite_derivation_iff_acyclicBelow hG s).1 hfin)
      have := Fintype.ofFinite (G.Derivation s)
      rw [tsum_fintype]
      refine ENNReal.sum_ne_top.2 fun τ _ => ENNReal.rpow_ne_top_of_ne_zero ?_
        (measure_ne_top _ _)
      refine ((forcedLaw_singleton_pos_iff hPp hPpos hPsub τ).2 ?_).ne'
      exact (σ.mem_forcedSupport_iff τ).2 ⟨entriesMeet_of_isAcyclicBelow σ hs τ,
        fun h => absurd (hs s ((mem_downClosure G _ _).2 (Or.inl rfl))) h,
        fun _ _ h => absurd hs h⟩

/-- **Bounded entries and the pass-loop clause keep the exponent**: for a proper, strictly
positive, subcritical law `P`, if every derivation from `s` enters every forced component at most
`K` times and no fresh reference lies on a pass loop of a component with `L_C + W_C − 1 ≥ 2`, the
forced law and the base law have the same law-level critical order. -/
theorem lawCriticalOrder_forcedLaw_eq_derivationMeasure (G : Skeleton V) (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (σ : DecoratedSkeleton G) (K : ℕ) (hK : EntriesAtMost σ s K)
    (hpass : ∀ C : G.CycComponent, 2 ≤ σ.minimum C + σ.width C - 1 → NoFreshOnPassLoop G C) :
    StageClock.lawCriticalOrder (σ.forcedLaw P hPp s) =
      StageClock.lawCriticalOrder (G.derivationMeasure P hPp s) :=
  le_antisymm
    (lawCriticalOrder_forcedLaw_le_derivationMeasure G s P hPp hPpos hPsub σ K hK hpass)
    (lawCriticalOrder_derivationMeasure_le_forcedLaw G s P hPp hPpos hPsub σ K hK)

end DecoratedSkeleton

end Laps

end PricedGrammars

end CriticalOrder
