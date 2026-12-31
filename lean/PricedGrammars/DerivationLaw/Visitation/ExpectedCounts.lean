/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.CountFlow
public import PricedGrammars.Skeleton.ObservedSupport

/-!
# Expected counts of a tree law

`PricedGrammars.DerivationLaw.Visitation.CountFlow` states three pathwise identities for
complete derivations
(count balance, flow conservation, anchoring). This file shows that they survive an arbitrary
`ℝ≥0∞`-valued superposition of complete derivations, and records the finiteness bookkeeping
that relates the expected statistics to one another.

A *target law* here is a function `ν : G.Derivation s → ℝ≥0∞` on the
complete derivations from a fixed start `s`. No normalization is assumed: the
statements are homogeneous in `ν`, so a probability law, a counting measure on
a corpus, and any positive multiple of either are covered alike.

## Main definitions

* `expVisits`, `expCount`, `totalMass` — the expected statistics of a target
  law, as `ℝ≥0∞` sums over the (possibly infinite) tree type.

## Main results

* `expVisits_eq_single_add_expCount` — **count balance at the expectation
  level**: `𝔼[cnt S] = mass·1[S = s] + Σ_{T,q} 𝔼[cnt q]·c_q(S)`.
* `sum_expCount_eq_expVisits` — **flow conservation at the expectation level**.
* `usedReaches_of_expVisits_ne_zero` — **anchoring at the expectation level**:
  a rule of positive expected count is reached from the start along productions
  of positive expected count. It is inherited from the pathwise statement
  because it holds tree by tree and superposition only enlarges the used set.
* `expCount_le_expVisits`, `totalMass_le_expVisits_start` — the finiteness
  bookkeeping: every production count is dominated by its rule's visit count,
  and the total mass by the start rule's.
* `derivProductionCount_le_node`, `exists_subderivation_of_derivVisits_ne_zero` — pathwise facts: a
  child's production counts are dominated by its parent's, and a rule a derivation visits is
  the root of a subtree using only productions the whole derivation uses.
* `Skeleton.isSupported_of_derivProductionCount_ne_zero` — a complete derivation is
  supported by any mask containing every production it uses.

## Modeling decisions

* A target law is a function `ν : G.Derivation s → ℝ≥0∞` on complete derivations from a
  fixed start `s`, not necessarily normalised; `totalMass`, `expCount` and `expVisits` are the
  `tsum`s of `ν` against the constant `1`, the production count and the visit count. They are
  expectations when `ν` has mass `1`, and `ν`-weighted totals otherwise.
* Every statistic is valued in `ℝ≥0∞`, so every sum is defined; finiteness is a hypothesis
  only where a statement names it.

## Scope

* The module states the expected-level identities and the domination bookkeeping only. No
  assignment of probabilities is computed from the counts here, and no subcriticality or
  productivity statement about such an assignment is made.

## Tags

expected counts, count flow, skeleton, target law
-/

@[expose] public section

open scoped BigOperators Topology ENNReal

open Matrix Filter

namespace PricedGrammars

namespace ExpectedCounts

open PricedGrammars PricedGrammars.Skeleton
open CountFlow
open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The expected statistics -/

/-- The total mass of a target law. -/
noncomputable def totalMass (G : Skeleton V) {s : V}
    (ν : G.Derivation s → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t : G.Derivation s, ν t

/-- The expected number of uses of a production under a target law. -/
noncomputable def expCount (G : Skeleton V) {s : V}
    (ν : G.Derivation s → ℝ≥0∞) {T : V} (q : G.Production T) : ℝ≥0∞ :=
  ∑' t : G.Derivation s, ν t * derivProductionCount G q t

/-- The expected number of visits to a rule under a target law. -/
noncomputable def expVisits (G : Skeleton V) {s : V}
    (ν : G.Derivation s → ℝ≥0∞) (S : V) : ℝ≥0∞ :=
  ∑' t : G.Derivation s, ν t * derivVisits G t S

/-! ### The three identities, superposed -/

/-- **The count balance at the expectation level.** Taking the `ν`-superposition
of the pathwise count balance: every node of every derivation is either that
derivation's root or the child of exactly one production instance. -/
theorem expVisits_eq_single_add_expCount (G : Skeleton V) {s : V}
    (ν : G.Derivation s → ℝ≥0∞) (S : V) :
    expVisits G ν S
      = (if S = s then totalMass G ν else 0)
        + ∑ T : V, ∑ q : G.Production T, expCount G ν q * (G.mult T q S : ℝ≥0∞) := by
  have hpt : ∀ t : G.Derivation s, ν t * derivVisits G t S
      = ν t * (if S = s then 1 else 0)
        + ∑ T : V, ∑ q : G.Production T,
            ν t * derivProductionCount G q t * (G.mult T q S : ℝ≥0∞) := by
    intro t
    rw [derivVisits_eq_single_add_productionCount G t S, mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => (mul_assoc _ _ _).symm
  rw [expVisits, tsum_congr hpt, ENNReal.tsum_add]
  congr 1
  · rw [ENNReal.tsum_mul_right, totalMass]
    by_cases hS : S = s
    · rw [if_pos hS, if_pos hS, mul_one]
    · rw [if_neg hS, if_neg hS, mul_zero]
  · rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact Finset.sum_congr rfl fun q _ => by rw [ENNReal.tsum_mul_right, expCount]

/-- **Flow conservation at the expectation level.** At every rule the expected uses of its
productions total its expected visits. -/
theorem sum_expCount_eq_expVisits (G : Skeleton V) {s : V}
    (ν : G.Derivation s → ℝ≥0∞) {R : V} :
    ∑ p : G.Production R, expCount G ν p = expVisits G ν R := by
  simp only [expCount, expVisits]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun t => ?_
  rw [← Finset.mul_sum, sum_derivProductionCount_eq_derivVisits G t]

/-- **Anchoring at the expectation level.** Anchoring holds tree by tree, and a
superposition only enlarges the set of used productions, so it is inherited. -/
theorem usedReaches_of_expVisits_ne_zero (G : Skeleton V) {s : V}
    (ν : G.Derivation s → ℝ≥0∞) {R : V} (h : expVisits G ν R ≠ 0) :
    CountFlow.UsedReaches G (fun _T q => expCount G ν q ≠ 0) s R := by
  obtain ⟨t, ht⟩ : ∃ t : G.Derivation s, ν t * derivVisits G t R ≠ 0 := by
    by_contra hcon
    refine h ?_
    rw [expVisits, ENNReal.tsum_eq_zero]
    exact fun t => not_not.mp fun hne => hcon ⟨t, hne⟩
  have hν : ν t ≠ 0 := fun h0 => ht (by rw [h0, zero_mul])
  have hvis : derivVisits G t R ≠ 0 := fun h0 => ht (by rw [h0, mul_zero])
  refine (usedReaches_of_derivVisits_ne_zero G t hvis).mono ?_
  intro T q hq h0
  have hle : ν t * derivProductionCount G q t ≤ expCount G ν q :=
    ENNReal.le_tsum t
  rw [h0, le_zero_iff, mul_eq_zero] at hle
  exact hle.elim hν hq

/-! ### Finiteness bookkeeping -/

/-- A single production's expected count is dominated by its rule's expected
visits. -/
theorem expCount_le_expVisits (G : Skeleton V) {s : V}
    (ν : G.Derivation s → ℝ≥0∞) {T : V} (q : G.Production T) :
    expCount G ν q ≤ expVisits G ν T := by
  have hpt : ∀ t : G.Derivation s,
      derivProductionCount G q t ≤ derivVisits G t T := by
    intro t
    rw [← sum_derivProductionCount_eq_derivVisits G t]
    exact Finset.single_le_sum (f := fun p : G.Production T => derivProductionCount G p t)
      (fun _ _ => zero_le) (Finset.mem_univ q)
  rw [expCount, expVisits]
  exact ENNReal.tsum_le_tsum fun t => mul_le_mul' le_rfl (hpt t)

/-- The total mass is dominated by the expected visits to the start rule: every
derivation has a root. -/
theorem totalMass_le_expVisits_start (G : Skeleton V) {s : V}
    (ν : G.Derivation s → ℝ≥0∞) :
    totalMass G ν ≤ expVisits G ν s := by
  rw [expVisits_eq_single_add_expCount G ν s, if_pos rfl]
  exact le_self_add

/-! ### Subtrees of a derivation -/

/-- A child's production counts are dominated by its parent's. -/
theorem derivProductionCount_le_node (G : Skeleton V) {R : V} (p : G.Production R)
    (ch : ∀ U, Fin (G.mult R p U) → G.Derivation U)
    (c : Σ U : V, Fin (G.mult R p U)) {T : V} (q : G.Production T) :
    derivProductionCount G q (ch c.1 c.2)
      ≤ derivProductionCount G q (.node p ch) := by
  calc derivProductionCount G q (ch c.1 c.2)
      ≤ ∑ c' : Σ U : V, Fin (G.mult R p U),
          derivProductionCount G q (ch c'.1 c'.2) :=
        Finset.single_le_sum
          (f := fun c' : Σ U : V, Fin (G.mult R p U) =>
            derivProductionCount G q (ch c'.1 c'.2))
          (fun _ _ => zero_le) (Finset.mem_univ c)
    _ ≤ productionIndicator G q R p
          + ∑ c' : Σ U : V, Fin (G.mult R p U),
              derivProductionCount G q (ch c'.1 c'.2) := le_add_self
    _ = derivProductionCount G q (.node p ch) :=
        (derivProductionCount_node G q p ch).symm

/-- **Subtree extraction.** A rule a derivation visits is the root of a subtree
of that derivation, and the subtree uses only productions the whole derivation
uses. -/
theorem exists_subderivation_of_derivVisits_ne_zero (G : Skeleton V) {s : V}
    (t : G.Derivation s) {R : V} (h : derivVisits G t R ≠ 0) :
    ∃ u : G.Derivation R, ∀ (T : V) (q : G.Production T),
      derivProductionCount G q u ≠ 0 → derivProductionCount G q t ≠ 0 := by
  induction t with
  | @node s' p ch ih =>
      by_cases hR : R = s'
      · subst hR
        exact ⟨.node p ch, fun T q hq => hq⟩
      rw [derivVisits_node, if_neg hR, zero_add] at h
      obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨u, hu⟩ := ih c.1 c.2 hc
      refine ⟨u, fun T q hq => ?_⟩
      refine fun h0 => hu T q hq ?_
      exact le_antisymm (h0 ▸ derivProductionCount_le_node G p ch c q) zero_le

end ExpectedCounts

open PricedGrammars.DerivationLaw in
/-- **A derivation is supported by the productions it counts.** If a mask `A` contains every
production that the complete derivation `u` uses at least once, then `u` is supported by `A`. -/
theorem Skeleton.isSupported_of_derivProductionCount_ne_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} (A : (R : V) → Finset
        (G.Production R))
    {R : V} (u : G.Derivation R)
    (hu : ∀ (T : V) (q : G.Production T),
      PricedGrammars.DerivationLaw.derivProductionCount G q u ≠ (0 : ENNReal) →
      q ∈ A T) :
    G.IsSupported A u := by
  induction u with
  | @node R p ch ih =>
    have hp : derivProductionCount G p (Derivation.node p ch) ≠ 0 := by
      rw [CountFlow.derivProductionCount_node, productionIndicator_self]
      exact ne_of_gt (lt_of_lt_of_le one_pos le_self_add)
    refine IsSupported.node p (hu R p hp) ch fun S i => ih S i fun T q hq => hu T q ?_
    exact pos_iff_ne_zero.mp (lt_of_lt_of_le (pos_iff_ne_zero.mpr hq)
      (ExpectedCounts.derivProductionCount_le_node G p ch ⟨S, i⟩ q))

end PricedGrammars
