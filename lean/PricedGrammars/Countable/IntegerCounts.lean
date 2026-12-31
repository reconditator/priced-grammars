/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Finsupp.Weight
public import PricedGrammars.Countable.Corpus

/-!
# Integer count vectors on a countable skeleton

An integer count vector on a countable skeleton is a finitely supported function on the productions,
the number of uses of each. This module defines its visits, its counted references and its charge,
says when it conserves its roots, and takes off one use of a production: where the count vector
conserves its roots and `R` is one of them, taking off a use of a production `p` of `R` leaves a
vector that conserves the roots with `R` replaced by the references of `p`. Read in `[0, ∞]` it is a
count vector of the kind the count system takes. The uses of the productions of a finished
derivation are its integer count vector.

## Main definitions

* `CountableSkeleton.IntegerCounts` — integer count vectors of finite support.
* `CountableSkeleton.IntegerCounts.toCounts` — the count vector in `[0, ∞]`.
* `CountableSkeleton.IntegerCounts.visits`, `CountableSkeleton.IntegerCounts.inflow` — the visits of
  a rule and the counted references to it.
* `CountableSkeleton.IntegerCounts.ConservesRoots` — the visits are the roots plus the counted
  references.
* `CountableSkeleton.IntegerCounts.oneUse` — one use of a production.
* `CountableSkeleton.IntegerCounts.statisticSumAt` — the sum over the productions of a rule of the
  uses times a function.
* `CountableSkeleton.IntegerCounts.charge` — the charge of a count vector.
* `CountableSkeleton.Derivation.useVector` — the integer count vector of a derivation.

## Main results

* `CountableSkeleton.IntegerCounts.ConservesRoots.sub_single` — with one use of a production of a
  root taken off, the count vector conserves the roots with that root replaced by the references of
  the production.
* `CountableSkeleton.IntegerCounts.ConservesRoots.conservesFlow` — a count vector that conserves its
  roots conserves flow with the roots as its root mass.
* `CountableSkeleton.IntegerCounts.ruleMass_toCounts`,
  `CountableSkeleton.IntegerCounts.countInflow_toCounts`,
  `CountableSkeleton.IntegerCounts.tsum_countFreq_mul` — the rule mass, the inflow and the averages
  over the count frequencies of the count vector in `[0, ∞]`.
* `CountableSkeleton.Derivation.toCounts_useVector`,
  `CountableSkeleton.Derivation.charge_useVector` — the integer count vector of a derivation is its
  count vector, and its charge is the accumulated charge.

## Modeling decisions

* The roots are a finitely supported function `ρ : V →₀ ℕ`, the number of trees started at each
  rule, so that forests with several starts are covered.
* The sums over the productions of a rule are real numbers, because determinants of real matrices
  are formed from them; the charge is in `[0, ∞]`.

## Scope

* The counts are integers and finitely many; weighted corpora are not covered.
* Nothing here is said about random draws.

## Tags

count vector, integer counts, conservation of flow, derivation, charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*}

/-- **An integer count vector** of finite support: the number of uses of each production, zero but
for finitely many. -/
abbrev IntegerCounts (G : CountableSkeleton V) := (Σ R, G.Production R) →₀ ℕ

namespace IntegerCounts

variable {G : CountableSkeleton V}

/-- An integer count vector read as a count vector in `[0, ∞]`. -/
def toCounts (N : G.IntegerCounts) : ∀ R, G.Production R → ℝ≥0∞ := fun R p => (N ⟨R, p⟩ : ℝ≥0∞)

/-- **The visits** of a rule: the uses of its productions together. -/
def visits (N : G.IntegerCounts) (R : V) : ℕ := (N.split R).sum fun _ k => k

/-- **The counted references** to a rule. -/
def inflow (N : G.IntegerCounts) (S : V) : ℕ := N.sum fun q k => k * G.mult q.1 q.2 S

/-- A count vector **conserves its roots** `ρ` when the visits of every rule are its roots plus the
counted references to it. -/
def ConservesRoots (N : G.IntegerCounts) (ρ : V →₀ ℕ) : Prop :=
  ∀ S, N.visits S = ρ S + N.inflow S

/-- **One use** of a production, as a count vector. -/
abbrev oneUse {R : V} (p : G.Production R) : G.IntegerCounts := Finsupp.single ⟨R, p⟩ 1

/-- The sum over the productions of a rule of the uses times a function of the production. -/
def statisticSumAt (N : G.IntegerCounts) (R : V) (f : G.Production R → ℝ) : ℝ :=
  (N.split R).sum fun p k => (k : ℝ) * f p

/-! ### Additivity -/

theorem split_add (N M : G.IntegerCounts) (R : V) :
    (N + M).split R = N.split R + M.split R := by
  ext p
  simp [Finsupp.split_apply]

theorem split_zero (R : V) : (0 : G.IntegerCounts).split R = 0 := by
  ext p
  simp [Finsupp.split_apply]

theorem split_single_self (R : V) (p : G.Production R) :
    (oneUse p).split R = Finsupp.single p 1 := by
  classical
  ext q
  simp [Finsupp.split_apply, Finsupp.single_apply]

theorem split_single_of_ne {R T : V} (h : T ≠ R) (p : G.Production R) :
    (oneUse p).split T = 0 := by
  classical
  ext q
  rw [Finsupp.split_apply, Finsupp.single_apply, if_neg]
  · rfl
  · intro he
    exact h (Sigma.mk.inj_iff.1 he).1.symm

theorem visits_add (N M : G.IntegerCounts) (R : V) :
    (N + M).visits R = N.visits R + M.visits R := by
  rw [visits, split_add, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
  rfl

theorem inflow_add (N M : G.IntegerCounts) (S : V) :
    (N + M).inflow S = N.inflow S + M.inflow S := by
  rw [inflow, Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  rfl

theorem statisticSumAt_add (N M : G.IntegerCounts) (R : V) (f : G.Production R → ℝ) :
    (N + M).statisticSumAt R f = N.statisticSumAt R f + M.statisticSumAt R f := by
  rw [statisticSumAt, split_add, Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by
    push_cast; ring]
  rfl

theorem visits_single_self (R : V) (p : G.Production R) :
    visits (oneUse p) R = 1 := by
  rw [visits, split_single_self, Finsupp.sum_single_index rfl]

theorem visits_single_of_ne {R T : V} (h : T ≠ R) (p : G.Production R) :
    visits (oneUse p) T = 0 := by
  rw [visits, split_single_of_ne h, Finsupp.sum_zero_index]

theorem inflow_single (R S : V) (p : G.Production R) :
    inflow (oneUse p) S = G.mult R p S := by
  rw [inflow, Finsupp.sum_single_index (zero_mul _), one_mul]

theorem statisticSumAt_single_self (R : V) (p : G.Production R) (f : G.Production R → ℝ) :
    statisticSumAt (oneUse p) R f = f p := by
  rw [statisticSumAt, split_single_self, Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul]

theorem statisticSumAt_single_of_ne {R T : V} (h : T ≠ R) (p : G.Production R)
    (f : G.Production T → ℝ) :
    statisticSumAt (oneUse p) T f = 0 := by
  rw [statisticSumAt, split_single_of_ne h, Finsupp.sum_zero_index]

/-- The uses of the productions of a rule sum to its visits. -/
theorem sum_split_eq_visits (N : G.IntegerCounts) (R : V) :
    ∑ p ∈ (N.split R).support, (N ⟨R, p⟩ : ℝ) = N.visits R := by
  rw [visits, Finsupp.sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [Finsupp.split_apply]

theorem statisticSumAt_eq_sum (N : G.IntegerCounts) (R : V) (f : G.Production R → ℝ) :
    N.statisticSumAt R f = ∑ p ∈ (N.split R).support, (N ⟨R, p⟩ : ℝ) * f p :=
  Finset.sum_congr rfl fun p _ => by rw [Finsupp.split_apply]

theorem statisticSumAt_nonneg (N : G.IntegerCounts) {R : V} {f : G.Production R → ℝ}
    (hf : ∀ p, 0 ≤ f p) : 0 ≤ N.statisticSumAt R f :=
  Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (hf p)

/-- A rule without a visit has no uses. -/
theorem split_eq_zero_of_visits_eq_zero {N : G.IntegerCounts} {R : V} (h : N.visits R = 0) :
    N.split R = 0 := by
  ext p
  by_contra hp
  exact hp (Finset.sum_eq_zero_iff.1 h p (Finsupp.mem_support_iff.2 hp))

theorem mem_support_split {N : G.IntegerCounts} {R : V} {p : G.Production R} :
    p ∈ (N.split R).support ↔ N ⟨R, p⟩ ≠ 0 := by
  rw [Finsupp.mem_support_iff, Finsupp.split_apply]

/-- A used production can be taken off once and put back. -/
theorem sub_single_add_single {N : G.IntegerCounts} {R : V} {p : G.Production R}
    (hp : N ⟨R, p⟩ ≠ 0) : N - oneUse p + oneUse p = N :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hp))

/-- **Taking off the root production**: if a count vector conserves its roots and `R` is one of
them, then with one use of a production `p` of `R` taken off it conserves the roots in which `R` is
replaced by the references of `p`. -/
theorem ConservesRoots.sub_single {N : G.IntegerCounts} {R : V} {ρ : V →₀ ℕ}
    (h : N.ConservesRoots (Finsupp.single R 1 + ρ)) {p : G.Production R} (hp : N ⟨R, p⟩ ≠ 0) :
    (N - oneUse p).ConservesRoots (G.mult R p + ρ) := by
  classical
  intro S
  have hS := h S
  rw [← sub_single_add_single hp, visits_add, inflow_add, inflow_single, Finsupp.add_apply] at hS
  rw [Finsupp.add_apply]
  by_cases hSR : S = R
  · subst hSR
    rw [visits_single_self, Finsupp.single_eq_same] at hS
    omega
  · rw [visits_single_of_ne hSR, Finsupp.single_eq_of_ne hSR] at hS
    omega

/-- A rule with no counted references is referenced by no used production. -/
theorem statisticSumAt_mult_eq_zero {N : G.IntegerCounts} {S : V} (h : N.inflow S = 0) (T : V) :
    N.statisticSumAt T (fun p => (G.mult T p S : ℝ)) = 0 := by
  rw [statisticSumAt_eq_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h0 := Finset.sum_eq_zero_iff.1 h ⟨T, p⟩
    (Finsupp.mem_support_iff.2 (mem_support_split.1 hp))
  exact_mod_cast h0

/-- The inflow does not grow when a use is taken off. -/
theorem inflow_sub_single_le {N : G.IntegerCounts} {R : V} {p : G.Production R}
    (hp : N ⟨R, p⟩ ≠ 0) (S : V) : (N - oneUse p).inflow S ≤ N.inflow S := by
  conv_rhs => rw [← sub_single_add_single hp, inflow_add]
  exact Nat.le_add_right _ _

/-- Taking off a use makes the count vector smaller in total. -/
theorem degree_sub_single_lt {N : G.IntegerCounts} {R : V} {p : G.Production R}
    (hp : N ⟨R, p⟩ ≠ 0) : (N - oneUse p).degree < N.degree := by
  conv_rhs => rw [← sub_single_add_single hp, map_add, Finsupp.degree_single]
  exact Nat.lt_succ_self _

/-- The visited rules stay among the visited ones when a use is taken off. -/
theorem visits_sub_single_ne_zero {N : G.IntegerCounts} {R T : V} {p : G.Production R}
    (hp : N ⟨R, p⟩ ≠ 0) (h : (N - oneUse p).visits T ≠ 0) : N.visits T ≠ 0 := by
  have hv := visits_add (N - oneUse p) (oneUse p) T
  rw [sub_single_add_single hp] at hv
  omega

section Roots

variable {F : Finset V} {N : G.IntegerCounts} {ρ : V →₀ ℕ} {R : V}

/-- A root with one visit has no counted references, in a count vector that conserves its roots. -/
theorem ConservesRoots.inflow_eq_zero (h : N.ConservesRoots (Finsupp.single R 1 + ρ))
    (h1 : N.visits R = 1) : N.inflow R = 0 := by
  classical
  have := h R
  rw [h1, Finsupp.add_apply, Finsupp.single_eq_same] at this
  omega

/-- A root is visited, in a count vector that conserves its roots. -/
theorem ConservesRoots.visits_ne_zero (h : N.ConservesRoots (Finsupp.single R 1 + ρ)) :
    N.visits R ≠ 0 := by
  classical
  have := h R
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
  omega

/-- The sums at the rules of a finite set that holds the visited ones add up to the sum over all
uses. -/
theorem sum_statisticSumAt_eq_sum (hF : ∀ T, N.visits T ≠ 0 → T ∈ F)
    (f : (Σ T, G.Production T) → ℝ) :
    ∑ T ∈ F, N.statisticSumAt T (fun p => f ⟨T, p⟩) = N.sum fun q k => (k : ℝ) * f q := by
  rw [Finsupp.sigma_sum]
  symm
  refine Finset.sum_subset (fun T hT => hF T fun h0 => ?_) fun T _ hT => ?_
  · exact (Finsupp.mem_splitSupport_iff_nonzero N T).1 hT (split_eq_zero_of_visits_eq_zero h0)
  · have h0 : N.split T = 0 := by
      by_contra h
      exact hT ((Finsupp.mem_splitSupport_iff_nonzero N T).2 h)
    rw [h0, Finsupp.sum_zero_index]

theorem cast_inflow (N : G.IntegerCounts) (S : V) :
    (N.inflow S : ℝ) = N.sum fun q k => (k : ℝ) * (G.mult q.1 q.2 S : ℝ) := by
  rw [inflow, Finsupp.sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun q _ => Nat.cast_mul _ _

/-! ### The count vector in `[0, ∞]` -/

/-- A series over the productions of a rule against the count vector is a finite sum. -/
theorem tsum_toCounts_mul (N : G.IntegerCounts) (R : V) (f : G.Production R → ℝ≥0) :
    ∑' p, N.toCounts R p * (f p : ℝ≥0∞) =
      ENNReal.ofReal (N.statisticSumAt R fun p => (f p : ℝ)) := by
  rw [tsum_eq_sum (s := (N.split R).support) fun p hp => by
      rw [mem_support_split, not_not] at hp
      rw [toCounts, hp, Nat.cast_zero, zero_mul], statisticSumAt_eq_sum,
    ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal,
    toCounts]

/-- The rule mass of an integer count vector is the number of visits. -/
theorem ruleMass_toCounts (N : G.IntegerCounts) (R : V) :
    G.ruleMass N.toCounts R = N.visits R := by
  have h := N.tsum_toCounts_mul R fun _ => 1
  simp only [ENNReal.coe_one, mul_one, NNReal.coe_one] at h
  rw [ruleMass_apply, h, ← ENNReal.ofReal_natCast, ← sum_split_eq_visits, statisticSumAt_eq_sum]
  simp

/-- A series over all productions against the count vector is a finite sum. -/
theorem tsum_tsum_toCounts_mul (N : G.IntegerCounts) (f : ∀ R, G.Production R → ℝ≥0∞) :
    ∑' R, ∑' p, N.toCounts R p * f R p = N.sum fun q k => (k : ℝ≥0∞) * f q.1 q.2 := by
  rw [← ENNReal.tsum_sigma' fun q : Σ R, G.Production R => N.toCounts q.1 q.2 * f q.1 q.2]
  exact tsum_eq_sum fun q hq => by
    rw [Finsupp.notMem_support_iff] at hq
    change (N q : ℝ≥0∞) * _ = 0
    rw [hq, Nat.cast_zero, zero_mul]

/-- The counted inflow of an integer count vector is its number of counted references. -/
theorem countInflow_toCounts (N : G.IntegerCounts) (S : V) :
    G.countInflow N.toCounts S = N.inflow S := by
  rw [countInflow]
  simp only [meanMatrix_apply]
  rw [tsum_tsum_toCounts_mul N fun R p => (G.mult R p S : ℝ≥0∞), inflow, Finsupp.sum,
    Finsupp.sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun q _ => (Nat.cast_mul _ _).symm

/-- A count vector that conserves its roots conserves flow with the roots as its root mass. -/
theorem ConservesRoots.conservesFlow (h : N.ConservesRoots ρ) :
    G.ConservesFlow N.toCounts fun S => (ρ S : ℝ≥0∞) := fun S => by
  rw [ruleMass_toCounts, countInflow_toCounts, h S, Nat.cast_add]

/-- **An average over the count frequencies is a finite sum**: for a nonnegative function `f` of the
productions of a rule `R`, the series of `f` against the count frequencies of an integer count
vector at `R` is the sum of the uses times `f` divided by the visits of `R`, and `0` at a rule with
no visit. -/
theorem tsum_countFreq_mul (N : G.IntegerCounts) (R : V) (f : G.Production R → ℝ≥0) :
    ∑' p, G.countFreq N.toCounts R p * (f p : ℝ≥0∞) =
      ENNReal.ofReal ((N.visits R : ℝ)⁻¹ * N.statisticSumAt R fun p => (f p : ℝ)) := by
  by_cases h0 : N.visits R = 0
  · have hz : ∀ p, G.countFreq N.toCounts R p = 0 := fun p =>
      countFreq_eq_zero_of_ruleMass (Or.inl (by rw [ruleMass_toCounts, h0, Nat.cast_zero])) p
    simp [hz, h0]
  · have hpos : (0 : ℝ) < N.visits R := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.ofReal_natCast, ← tsum_toCounts_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [countFreq_apply, ruleMass_toCounts, div_eq_mul_inv]
    ring

end Roots

end IntegerCounts

/-! ### The count vector of a derivation, and the charge -/

variable {G : CountableSkeleton V}

open IntegerCounts

/-- **The integer count vector of a derivation**: the uses of every production. -/
def Derivation.useVector : ∀ {R : V}, G.Derivation R → G.IntegerCounts
  | _, .node p ch => oneUse p + ∑ S ∈ (G.mult _ p).support, ∑ i, useVector (ch S i)

theorem Derivation.useVector_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).useVector =
      oneUse p + ∑ S ∈ (G.mult R p).support, ∑ i, (ch S i).useVector := rfl

/-- The integer count vector of a derivation is its count vector. -/
theorem Derivation.toCounts_useVector {R : V} (τ : G.Derivation R) :
    τ.useVector.toCounts = τ.counts := by
  classical
  funext T q
  rw [Derivation.counts_apply, Derivation.useCount_eq_nodeSum]
  induction τ with
  | @node R p ch ih =>
    rw [Derivation.nodeSum_node', toCounts, Derivation.useVector_node, Finsupp.add_apply,
      Nat.cast_add]
    congr 1
    · rw [Finsupp.single_apply]
      split_ifs <;> simp_all
    · simp only [Finsupp.finsetSum_apply, Nat.cast_sum]
      exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i

/-- **The charge of an integer count vector**: the charges of its uses, summed. -/
def IntegerCounts.charge (γ : ∀ R, G.Production R → ℝ≥0) (N : G.IntegerCounts) : ℝ≥0∞ :=
  N.sum fun q k => (k : ℝ≥0∞) * γ q.1 q.2

theorem IntegerCounts.charge_add (γ : ∀ R, G.Production R → ℝ≥0) (N M : G.IntegerCounts) :
    (N + M).charge γ = N.charge γ + M.charge γ := by
  rw [IntegerCounts.charge, Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by
    push_cast; ring]
  rfl

theorem IntegerCounts.charge_ne_top (γ : ∀ R, G.Production R → ℝ≥0) (N : G.IntegerCounts) :
    N.charge γ ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top

open Finset in
/-- The accumulated charge of a derivation is the charge of its count vector. -/
theorem Derivation.charge_useVector (γ : ∀ R, G.Production R → ℝ≥0) {R : V} (τ : G.Derivation R) :
    τ.useVector.charge γ = τ.accumulatedCharge γ := by
  induction τ with
  | node p ch ih =>
    have hsum : ∀ (s : Finset V) (f : V → G.IntegerCounts),
        (∑ S ∈ s, f S).charge γ = ∑ S ∈ s, (f S).charge γ := fun s f =>
      map_sum (⟨⟨fun N => N.charge γ, by simp [IntegerCounts.charge]⟩,
        IntegerCounts.charge_add γ⟩ : G.IntegerCounts →+ ℝ≥0∞) f s
    have hsum' : ∀ (n : ℕ) (f : Fin n → G.IntegerCounts),
        (∑ i, f i).charge γ = ∑ i, (f i).charge γ := fun n f =>
      map_sum (⟨⟨fun N => N.charge γ, by simp [IntegerCounts.charge]⟩,
        IntegerCounts.charge_add γ⟩ : G.IntegerCounts →+ ℝ≥0∞) f univ
    rw [Derivation.useVector_node, IntegerCounts.charge_add, Derivation.accumulatedCharge_node,
      hsum]
    congr 1
    · simp [IntegerCounts.charge]
    · exact Finset.sum_congr rfl fun S _ => by
        rw [hsum']
        exact Finset.sum_congr rfl fun i _ => ih S i

end CountableSkeleton

end PricedGrammars
