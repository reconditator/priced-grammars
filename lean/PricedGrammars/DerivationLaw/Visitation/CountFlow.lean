/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.Classical.NonnegMatrix.AnchoredSubinvariance
public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
import PricedGrammars.ChargedOperator.AssignMatrixPattern

/-!
# Count flow along a derivation, and finite-sample subcriticality

The pathwise bookkeeping of a single complete derivation, and the theorem it
feeds: the relative-frequency assignment read off a finite corpus of complete
derivations — with arbitrary strictly positive per-tree weights — is
subcritical on the observed subgraph.

Three exact identities carry everything, and each is a structural induction on
the tree:

* **Count balance.** `derivVisits w S = 1[S = s] + Σ_{T,q} cnt(q)·c_q(S)` — every
  node is either the root or a child of exactly one production instance.
* **Flow conservation.** `Σ_{p ∈ out R} cnt(p) = derivVisits w R` at every
  rule `R` — every visit to a rule expands by exactly one of its
  productions.
* **Anchoring.** A rule the derivation visits is reached from the start along
  productions the derivation itself uses.

Positive combinations over a finite corpus preserve all three. Together with
nonnegative counts and a positive root mass they are the hypotheses of
`spectralRadius_lt_one_of_countFlow`, which applies the anchored-subinvariance
certificate `Matrix.spectralRadius_lt_one_of_anchored_balance` (module
`AnchoredSubinvariance`). The
consequence, `spectralRadius_lt_one_of_corpus`, is proved with **no**
Perron–Frobenius input: no positive right eigenvector, no claim that a positive
eigenvector belongs to the Perron root, and no irreducibility.

## Main definitions

* `UsedReaches` — reachability from the start along productions the derivation
  itself uses.
* `countFreq` — the weighted relative-frequency assignment of a corpus.

## Main results

* `derivVisits_eq_tsum_census`, `derivVisits_node`,
  `derivProductionCount_node` — the unfoldings.
* `derivVisits_eq_single_add_productionCount` — **the count balance**.
* `sum_derivProductionCount_eq_derivVisits` — **flow conservation**; and its consequence
  `JointEstimator.derivProductionCount_le_derivVisits`, the count of one production of `T` is at
  most the number of visits to `T` on every complete derivation.
* `UsedReaches`, `usedReaches_of_derivVisits_ne_zero` — **anchoring**, and
  `UsedReaches.reachesPos_meanMatrix`, its matrix reading.
* `derivVisits_ne_top`, `derivProductionCount_ne_top` — a single complete
  derivation is a finite tree, so its counts are finite.
* `countFreq`, `spectralRadius_lt_one_of_countFlow` — the certificate consumed
  at abstract real count data.
* `spectralRadius_lt_one_of_corpus` — **finite-sample subcriticality**: the
  weighted relative-frequency assignment of a nonempty finite corpus of
  complete derivations from a common start is subcritical.

## Modeling decisions

* **A derivation is a `Skeleton.Derivation`** from a common start `s`; its counts are
  `ℝ≥0∞`-valued and finite (`derivVisits_ne_top`).
* **The assignment is a relative frequency read off counts.** `countFreq` is `cnt(p)/v(R)`, and
  `0` at an unvisited rule; it is not produced by pricing, and no row is floored, mixed or
  smoothed. Per-tree weights are arbitrary positive reals.
* **No charge enters.** The statements concern the assignment's mean matrix only.

## Scope

Subcriticality is proved for the frequency assignment on the observed subgraph, with zero rows at
rules the corpus never visits; those rows are not distributions, and no default filling them is
claimed subcritical. The corpus is finite and nonempty; nothing is said about how it is drawn or
about convergence of the frequencies to any law.

## Implementation notes

* The conclusion is about the frequency assignment `countFreq`, which is `0` at
  a rule the corpus never visits. That convention is not a cosmetic choice: it
  is what the support hypothesis of the certificate asks for. A rule the corpus
  never visits carries no count information, so the statement is about the
  observed subgraph; no default row at an unvisited rule is treated here.

## Tags

skeleton, derivation tree, flow conservation, spectral radius,
subcriticality
-/

@[expose] public section

open scoped BigOperators Topology ENNReal

open Matrix Filter

namespace PricedGrammars

namespace CountFlow

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Unfolding the pathwise statistics -/

/-- The visit count is the total over generations of the generation census at
the queried rule. -/
theorem derivVisits_eq_tsum_census (G : Skeleton V) {R : V}
    (w : G.Derivation R) (S : V) :
    derivVisits G w S = ∑' k, ((derivCensus w k S : ℕ) : ℝ≥0∞) := by
  rw [derivVisits, derivTotalCensus]
  refine tsum_congr fun k => ?_
  rw [Finset.sum_eq_single S]
  · rw [Pi.single_eq_same, mul_one]
  · intro T _ hT
    rw [Pi.single_eq_of_ne hT, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ S) h

/-- A node's visits are its own plus its offspring's. -/
theorem derivVisits_node (G : Skeleton V) {R : V} (p : G.Production R)
    (ch : ∀ U, Fin (G.mult R p U) → G.Derivation U) (S : V) :
    derivVisits G (.node p ch) S
      = (if S = R then 1 else 0)
        + ∑ c : Σ U : V, Fin (G.mult R p U), derivVisits G (ch c.1 c.2) S := by
  rw [derivVisits_eq_tsum_census, tsum_eq_zero_add' ENNReal.summable, derivCensus_zero]
  congr 1
  · by_cases hS : S = R <;> simp [PricedGrammars.DerivationLaw.single, hS]
  · rw [tsum_congr fun k => derivCensus_node_succ_cast p ch k S,
      Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact Finset.sum_congr rfl fun c _ => (derivVisits_eq_tsum_census G (ch c.1 c.2) S).symm

/-- A node uses its own production once, plus whatever its offspring use. -/
theorem derivProductionCount_node (G : Skeleton V) {T : V} (q : G.Production T)
    {R : V} (p : G.Production R) (ch : ∀ U, Fin (G.mult R p U) → G.Derivation U) :
    derivProductionCount G q (.node p ch)
      = productionIndicator G q R p
        + ∑ c : Σ U : V, Fin (G.mult R p U),
            derivProductionCount G q (ch c.1 c.2) := by
  rw [derivProductionCount, derivTotalStat, tsum_eq_zero_add' ENNReal.summable]
  congr 1
  rw [tsum_congr fun k => nodeStat_node_succ (productionIndicator G q) p ch k,
    Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  rfl

/-! ### The count balance -/

/-- The single-production indicator, summed against the multiplicities over all
productions of the skeleton, reads off the number of references the named production makes to
each rule. -/
theorem sum_sigma_productionIndicator_mul_mult (G : Skeleton V) {R : V}
    (p : G.Production R) (S : V) :
    ∑ e : Σ T : V, G.Production T, productionIndicator G e.2 R p * (G.mult e.1 e.2 S : ℝ≥0∞)
      = (G.mult R p S : ℝ≥0∞) := by
  rw [Finset.sum_eq_single (⟨R, p⟩ : Σ T : V, G.Production T)]
  · rw [productionIndicator_self, one_mul]
  · intro e _ he
    rw [productionIndicator_eq_zero G e.2 p (fun hcon => he hcon.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (⟨R, p⟩ : Σ T : V, G.Production T)) h

/-- Counting a production's offspring by referenced rule recovers the multiplicity. -/
theorem sum_sigma_offspring_single (G : Skeleton V) {R : V} (p : G.Production R)
    (S : V) :
    ∑ c : Σ U : V, Fin (G.mult R p U), (if S = c.1 then (1 : ℝ≥0∞) else 0)
      = (G.mult R p S : ℝ≥0∞) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single S]
  · simp
  · intro U _ hU
    exact Finset.sum_eq_zero fun i _ => if_neg fun h => hU h.symm
  · intro h
    exact absurd (Finset.mem_univ S) h

/-- **The count balance, sigma-indexed form.** -/
theorem derivVisits_eq_single_add_sum_sigma (G : Skeleton V) {s : V}
    (w : G.Derivation s) (S : V) :
    derivVisits G w S
      = (if S = s then 1 else 0)
        + ∑ e : Σ T : V, G.Production T,
            derivProductionCount G e.2 w * (G.mult e.1 e.2 S : ℝ≥0∞) := by
  induction w with
  | @node R p ch ih =>
      rw [derivVisits_node]
      congr 1
      have hL : ∑ c : Σ U : V, Fin (G.mult R p U), derivVisits G (ch c.1 c.2) S
          = (G.mult R p S : ℝ≥0∞)
            + ∑ c : Σ U : V, Fin (G.mult R p U), ∑ e : Σ T : V, G.Production T,
                derivProductionCount G e.2 (ch c.1 c.2) * (G.mult e.1 e.2 S : ℝ≥0∞) := by
        rw [Finset.sum_congr rfl fun c _ => ih c.1 c.2, Finset.sum_add_distrib,
          sum_sigma_offspring_single]
      have hR : ∑ e : Σ T : V, G.Production T,
            derivProductionCount G e.2 (.node p ch) * (G.mult e.1 e.2 S : ℝ≥0∞)
          = (G.mult R p S : ℝ≥0∞)
            + ∑ c : Σ U : V, Fin (G.mult R p U), ∑ e : Σ T : V, G.Production T,
                derivProductionCount G e.2 (ch c.1 c.2) * (G.mult e.1 e.2 S : ℝ≥0∞) := by
        rw [Finset.sum_congr rfl fun e _ => by
              rw [derivProductionCount_node G e.2 p ch, add_mul, Finset.sum_mul],
          Finset.sum_add_distrib, sum_sigma_productionIndicator_mul_mult]
        congr 1
        exact Finset.sum_comm
      rw [hL, hR]

/-- **The count balance.** Every node of a complete derivation from `s` is
either the root or the child of exactly one production instance: the number of
`S`-nodes is `1[S = s]` plus, over all productions, the number of uses of that
production times its multiplicity of `S`. -/
theorem derivVisits_eq_single_add_productionCount (G : Skeleton V) {s : V}
    (w : G.Derivation s) (S : V) :
    derivVisits G w S
      = (if S = s then 1 else 0)
        + ∑ T : V, ∑ q : G.Production T,
            derivProductionCount G q w * (G.mult T q S : ℝ≥0∞) := by
  rw [derivVisits_eq_single_add_sum_sigma]
  congr 1
  rw [Fintype.sum_sigma]

/-! ### Flow conservation -/

/-- The productions of one rule, tested against a single production instance. -/
theorem sum_productionIndicator_eq (G : Skeleton V) {s : V} (p : G.Production s)
    (R : V) :
    ∑ q : G.Production R, productionIndicator G q s p = if R = s then 1 else 0 := by
  by_cases h : R = s
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single p]
    · exact productionIndicator_self G p
    · intro q _ hq
      refine productionIndicator_eq_zero G q p fun hcon => hq ?_
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hcon
      exact hcon.symm
    · intro hcon
      exact absurd (Finset.mem_univ p) hcon
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun q _ => ?_
    exact productionIndicator_eq_zero G q p fun hcon => h (congrArg Sigma.fst hcon).symm

/-- **Flow conservation.** At every rule, the derivation's uses of that rule's
productions total exactly its visits to the rule: every visit expands by
exactly one production. -/
theorem sum_derivProductionCount_eq_derivVisits (G : Skeleton V) {s : V}
    (w : G.Derivation s) {R : V} :
    ∑ p : G.Production R, derivProductionCount G p w = derivVisits G w R := by
  induction w with
  | @node s' p ch ih =>
      rw [derivVisits_node,
        Finset.sum_congr rfl fun q _ => derivProductionCount_node G q p ch,
        Finset.sum_add_distrib, sum_productionIndicator_eq]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => ih c.1 c.2

/-! ### Anchoring -/

/-- **Reachability along used productions.** `S` is reached from `s` by a chain
of productions each of which lies in the set `used`, with nonzero reference
multiplicities. -/
inductive UsedReaches (G : Skeleton V) (used : ∀ T : V, G.Production T → Prop)
    (s : V) : V → Prop
  | refl : UsedReaches G used s s
  | step {T S : V} (h : UsedReaches G used s T) (q : G.Production T) (hq : used T q)
      (hm : G.mult T q S ≠ 0) : UsedReaches G used s S

omit [DecidableEq V] in
/-- Enlarging the set of used productions preserves reachability. -/
theorem UsedReaches.mono {G : Skeleton V}
    {used used' : ∀ T : V, G.Production T → Prop}
    (hmono : ∀ (T : V) (q : G.Production T), used T q → used' T q) {s S : V}
    (h : UsedReaches G used s S) : UsedReaches G used' s S := by
  induction h with
  | refl => exact .refl
  | step _ q hq hm ih => exact ih.step q (hmono _ q hq) hm

omit [DecidableEq V] in
/-- Used-production reachability is transitive. -/
theorem UsedReaches.trans {G : Skeleton V}
    {used : ∀ T : V, G.Production T → Prop} {s T S : V}
    (h₁ : UsedReaches G used s T) (h₂ : UsedReaches G used T S) :
    UsedReaches G used s S := by
  induction h₂ with
  | refl => exact h₁
  | step _ q hq hm ih => exact ih.step q hq hm

/-- **Anchoring.** A rule the derivation visits is reached from the start along
productions the derivation itself uses. This is the anchoring condition,
pathwise. -/
theorem usedReaches_of_derivVisits_ne_zero (G : Skeleton V) {s : V}
    (w : G.Derivation s) {S : V} (h : derivVisits G w S ≠ 0) :
    UsedReaches G (fun _ q => derivProductionCount G q w ≠ 0) s S := by
  induction w with
  | @node s' p ch ih =>
      by_cases hS : S = s'
      · subst hS
        exact .refl
      rw [derivVisits_node, if_neg hS, zero_add] at h
      obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hmono : ∀ (T : V) (q : G.Production T),
          derivProductionCount G q (ch c.1 c.2) ≠ 0 →
          derivProductionCount G q (.node p ch) ≠ 0 := by
        intro T q hq h0
        refine hq (le_antisymm ?_ zero_le)
        rw [← h0, derivProductionCount_node]
        calc derivProductionCount G q (ch c.1 c.2)
            ≤ ∑ c' : Σ U : V, Fin (G.mult s' p U),
                derivProductionCount G q (ch c'.1 c'.2) :=
              Finset.single_le_sum
                (f := fun c' : Σ U : V, Fin (G.mult s' p U) =>
                  derivProductionCount G q (ch c'.1 c'.2))
                (fun _ _ => zero_le) (Finset.mem_univ c)
          _ ≤ productionIndicator G q s' p
                + ∑ c' : Σ U : V, Fin (G.mult s' p U),
                    derivProductionCount G q (ch c'.1 c'.2) := le_add_self
      have hroot : derivProductionCount G p (.node p ch) ≠ 0 := by
        rw [derivProductionCount_node, productionIndicator_self]
        intro h0
        have h1 : (1 : ℝ≥0∞) ≤ 0 := by
          calc (1 : ℝ≥0∞)
              ≤ 1 + ∑ c' : Σ U : V, Fin (G.mult s' p U),
                  derivProductionCount G p (ch c'.1 c'.2) := le_self_add
            _ = 0 := h0
        exact absurd h1 (by simp)
      have hm : G.mult s' p c.1 ≠ 0 :=
        (Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.isLt).ne'
      exact (UsedReaches.step .refl p hroot hm).trans ((ih c.1 c.2 hc).mono hmono)

omit [DecidableEq V] in
/-- The matrix reading of anchoring: used-production reachability becomes reachability through
strictly positive entries of the induced mean matrix. Here the assignment is nonnegative, and
positive on every used production. -/
theorem UsedReaches.reachesPos_meanMatrix (G : Skeleton V)
    {P : ∀ R, G.Production R → ℝ} (hP : ∀ R p, 0 ≤ P R p)
    {used : ∀ T : V, G.Production T → Prop}
    (hused : ∀ (T : V) (q : G.Production T), used T q → 0 < P T q) {s S : V}
    (h : UsedReaches G used s S) :
    Matrix.ReachesPos (G.meanMatrix P) s S := by
  induction h with
  | refl => exact Matrix.ReachesPos.refl
  | step _ q hq hm ih =>
      refine ih.step ?_
      exact meanMatrix_pos_of_pos_of_mult_ne_zero (hP _) (hused _ q hq) hm

/-! ### Finiteness of the pathwise statistics

A complete derivation is a finite tree, so every one of its counts is a finite
natural number. The bound is the tree's own height. -/

/-- Past the height there are no generations left. -/
theorem derivCensus_eq_zero_of_height_lt (G : Skeleton V) :
    ∀ {R : V} (w : G.Derivation R) (k : ℕ), height w < k → derivCensus w k = 0 := by
  intro R w
  induction w with
  | @node R' p ch ih =>
      intro k hk
      have hge : 1 ≤ k := by rw [height_node] at hk; omega
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [derivCensus_node_succ]
      refine Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun i _ => ?_
      refine ih U i j ?_
      have hsup : height (ch U i)
          ≤ Finset.univ.sup fun c : Σ S : V, Fin (G.mult R' p S) => height (ch c.1 c.2) :=
        Finset.le_sup
          (f := fun c : Σ S : V, Fin (G.mult R' p S) => height (ch c.1 c.2))
          (Finset.mem_univ (⟨U, i⟩ : Σ S : V, Fin (G.mult R' p S)))
      rw [height_node] at hk
      omega

omit [DecidableEq V] in
/-- Past the height no charge is collected. -/
theorem nodeStat_eq_zero_of_height_lt (G : Skeleton V)
    (r : ∀ T : V, G.Production T → ℝ≥0∞) :
    ∀ {R : V} (w : G.Derivation R) (k : ℕ), height w < k → nodeStat r w k = 0 := by
  intro R w
  induction w with
  | @node R' p ch ih =>
      intro k hk
      have hge : 1 ≤ k := by rw [height_node] at hk; omega
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [nodeStat_node_succ]
      refine Finset.sum_eq_zero fun c _ => ?_
      refine ih c.1 c.2 j ?_
      have hsup : height (ch c.1 c.2)
          ≤ Finset.univ.sup fun c' : Σ S : V, Fin (G.mult R' p S) => height (ch c'.1 c'.2) :=
        Finset.le_sup
          (f := fun c' : Σ S : V, Fin (G.mult R' p S) => height (ch c'.1 c'.2))
          (Finset.mem_univ c)
      rw [height_node] at hk
      omega

/-- The visit count of a single complete derivation is finite. -/
theorem derivVisits_ne_top (G : Skeleton V) {R : V} (w : G.Derivation R)
    (S : V) : derivVisits G w S ≠ ⊤ := by
  have hz : ∀ k ∉ Finset.range (height w + 1), ((derivCensus w k S : ℕ) : ℝ≥0∞) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [derivCensus_eq_zero_of_height_lt G w k (by omega)]
    simp
  rw [derivVisits_eq_tsum_census, tsum_eq_sum hz]
  exact (ENNReal.sum_lt_top.mpr fun k _ => ENNReal.natCast_lt_top _).ne

/-- Every value of the single-production indicator is finite. -/
theorem productionIndicator_ne_top (G : Skeleton V) {R : V} (p : G.Production R)
    (T : V) (q : G.Production T) : productionIndicator G p T q ≠ ⊤ := by
  classical
  rw [productionIndicator]
  split_ifs <;> simp

/-- The production count of a single complete derivation is finite. -/
theorem derivProductionCount_ne_top (G : Skeleton V) {T : V} (q : G.Production T)
    {s : V} (w : G.Derivation s) : derivProductionCount G q w ≠ ⊤ := by
  have hne : ∀ (R : V) (v : G.Derivation R) (k : ℕ),
      nodeStat (productionIndicator G q) v k ≠ ⊤ := by
    intro R v
    induction v with
    | @node R' p ch ih =>
        intro k
        cases k with
        | zero => exact productionIndicator_ne_top G q R' p
        | succ j =>
            rw [nodeStat_node_succ]
            exact (ENNReal.sum_lt_top.mpr fun c _ =>
              lt_top_iff_ne_top.mpr (ih c.1 c.2 j)).ne
  have hz : ∀ k ∉ Finset.range (height w + 1),
      nodeStat (productionIndicator G q) w k = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    exact nodeStat_eq_zero_of_height_lt G (productionIndicator G q) w k (by omega)
  rw [derivProductionCount, derivTotalStat, tsum_eq_sum hz]
  exact (ENNReal.sum_lt_top.mpr fun k _ => lt_top_iff_ne_top.mpr (hne s w k)).ne

/-! ### The certificate at count data -/

open scoped Classical in
/-- **The relative-frequency assignment** of count data: `cnt(p)/v(R)`, and `0`
at a rule the data never visits. -/
noncomputable def countFreq (G : Skeleton V)
    (count : ∀ T : V, G.Production T → ℝ) (visits : V → ℝ) : ∀ R : V, G.Production R → ℝ :=
  fun R p => if visits R = 0 then 0 else count R p / visits R

/-- **Finite-sample subcriticality, at abstract count data.** Nonnegative
production counts with a strictly positive root mass, satisfying flow
conservation and the count balance, induce a subcritical relative-frequency
assignment as soon as every visited rule is anchored to the start along
positively counted productions. No Perron–Frobenius input is used. -/
theorem spectralRadius_lt_one_of_countFlow [Nonempty V] (G : Skeleton V)
    {s : V} {count : ∀ T : V, G.Production T → ℝ} {visits : V → ℝ} {root : ℝ}
    (hcount : ∀ (T : V) (q : G.Production T), 0 ≤ count T q) (hroot : 0 < root)
    (hflow : ∀ R : V, ∑ p : G.Production R, count R p = visits R)
    (hbal : ∀ S : V, visits S = (if S = s then root else 0)
      + ∑ T : V, ∑ q : G.Production T, count T q * (G.mult T q S : ℝ))
    (hanchor : ∀ R : V, 0 < visits R →
      UsedReaches G (fun T q => 0 < count T q) s R) :
    spectralRadius ℂ
      ((G.meanMatrix (countFreq G count visits)).map Complex.ofReal) < 1 := by
  classical
  set P : ∀ R : V, G.Production R → ℝ := countFreq G count visits with hPdef
  set M : Matrix V V ℝ := G.meanMatrix P with hMdef
  -- visits are nonnegative
  have hvisnn : ∀ S : V, 0 ≤ visits S := by
    intro S
    rw [hbal S]
    have h1 : (0 : ℝ) ≤ if S = s then root else 0 := by
      split_ifs
      · exact hroot.le
      · exact le_rfl
    have h2 : (0 : ℝ) ≤ ∑ T : V, ∑ q : G.Production T, count T q * (G.mult T q S : ℝ) :=
      Finset.sum_nonneg fun T _ => Finset.sum_nonneg fun q _ =>
        mul_nonneg (hcount T q) (Nat.cast_nonneg _)
    linarith
  -- an unvisited rule carries no counts
  have hcount_zero : ∀ (T : V) (q : G.Production T), visits T = 0 → count T q = 0 := by
    intro T q hT
    have h := hflow T
    rw [hT] at h
    exact (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hcount T p).mp h q
      (Finset.mem_univ q)
  -- an unvisited rule receives no counted production either
  have hinto_zero : ∀ S : V, visits S = 0 →
      ∀ (T : V) (q : G.Production T), count T q * (G.mult T q S : ℝ) = 0 := by
    intro S hS T q
    have h := hbal S
    rw [hS] at h
    have h1 : (0 : ℝ) ≤ if S = s then root else 0 := by
      split_ifs
      · exact hroot.le
      · exact le_rfl
    have h2 : (0 : ℝ) ≤ ∑ T' : V, ∑ q' : G.Production T', count T' q' * (G.mult T' q' S : ℝ) :=
      Finset.sum_nonneg fun T' _ => Finset.sum_nonneg fun q' _ =>
        mul_nonneg (hcount T' q') (Nat.cast_nonneg _)
    have hsum : ∑ T' : V, ∑ q' : G.Production T', count T' q' * (G.mult T' q' S : ℝ) = 0 := by
      linarith
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg
      (fun T' _ => Finset.sum_nonneg fun q' _ =>
        mul_nonneg (hcount T' q') (Nat.cast_nonneg _))).mp hsum T (Finset.mem_univ T)
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun q' _ => mul_nonneg (hcount T q') (Nat.cast_nonneg _))).mp hinner q
      (Finset.mem_univ q)
  -- the frequency assignment is nonnegative
  have hPnn : ∀ (R : V) (p : G.Production R), 0 ≤ P R p := by
    intro R p
    rw [hPdef, countFreq]
    split_ifs with h
    · exact le_rfl
    · exact div_nonneg (hcount R p) (hvisnn R)
  -- the key scaling identity
  have hterm : ∀ R S : V, visits R * M R S
      = ∑ p : G.Production R, count R p * (G.mult R p S : ℝ) := by
    intro R S
    rw [hMdef, meanMatrix_apply, Finset.mul_sum]
    by_cases hR : visits R = 0
    · rw [hR]
      rw [Finset.sum_eq_zero fun p _ => by rw [zero_mul],
        Finset.sum_eq_zero fun p _ => by rw [hcount_zero R p hR, zero_mul]]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [hPdef, countFreq, if_neg hR]
      field_simp
  -- support: rows and columns off the observed set vanish
  set C : Finset V := Finset.univ.filter fun R => 0 < visits R with hCdef
  have hmemC : ∀ i : V, i ∈ C ↔ 0 < visits i := by
    intro i
    rw [hCdef, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
  have hnotC : ∀ i : V, i ∉ C → visits i = 0 := by
    intro i hi
    rcases lt_or_eq_of_le (hvisnn i) with h | h
    · exact absurd ((hmemC i).mpr h) hi
    · exact h.symm
  have hsupp : ∀ i j : V, i ∉ C ∨ j ∉ C → M i j = 0 := by
    intro i j h
    rcases h with hi | hj
    · rw [hMdef, meanMatrix_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [hPdef, countFreq, if_pos (hnotC i hi), zero_mul]
    · have hvj := hnotC j hj
      rw [hMdef, meanMatrix_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hi : visits i = 0
      · rw [hPdef, countFreq, if_pos hi, zero_mul]
      · rw [hPdef, countFreq, if_neg hi, div_mul_eq_mul_div,
          hinto_zero j hvj i p, zero_div]
  -- the balance in column form
  have hbalcol : visits = (fun S => if S = s then root else 0) + Mᵀ *ᵥ visits := by
    funext S
    rw [Pi.add_apply, Matrix.mulVec_apply_eq_sum, hbal S]
    congr 1
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Matrix.transpose_apply, ← hterm R S]
    ring
  -- anchoring, transported to the matrix
  have hanchor' : ∀ i ∈ C, Matrix.ReachesPos M s i := by
    intro i hi
    refine UsedReaches.reachesPos_meanMatrix G hPnn ?_ (hanchor i ((hmemC i).mp hi))
    intro T q hq
    have hvT : 0 < visits T := by
      rw [← hflow T]
      exact Finset.sum_pos' (fun p _ => hcount T p) ⟨q, Finset.mem_univ q, hq⟩
    rw [hPdef, countFreq, if_neg hvT.ne']
    exact div_pos hq hvT
  exact Matrix.spectralRadius_lt_one_of_anchored_balance
    (fun i j => by
      rw [hMdef, meanMatrix_apply]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (hPnn i p) (Nat.cast_nonneg _))
    hsupp (fun i hi => (hmemC i).mp hi)
    (fun i => by split_ifs; exacts [hroot.le, le_rfl])
    (by rw [if_pos rfl]; exact hroot) hbalcol hanchor'

/-! ### Finite-sample subcriticality of a corpus -/

/-- **Finite-sample subcriticality.** The relative-frequency assignment read off
a nonempty finite corpus of complete derivations from a common start, with
arbitrary strictly positive per-tree weights, is subcritical on the observed
subgraph.

It is proved from the three pathwise identities and the anchored-subinvariance certificate. It
uses no Perron–Frobenius theory: no positive right eigenvector is produced, and
no eigenvector is claimed to belong to the Perron root. -/
theorem spectralRadius_lt_one_of_corpus [Nonempty V] (G : Skeleton V)
    {s : V} {ι : Type*} [Fintype ι] [Nonempty ι] (wt : ι → ℝ)
    (hwt : ∀ i, 0 < wt i) (w : ι → G.Derivation s) :
    spectralRadius ℂ
      ((G.meanMatrix (countFreq G
        (fun _ q => ∑ i, wt i * (derivProductionCount G q (w i)).toReal)
        (fun S => ∑ i, wt i * (derivVisits G (w i) S).toReal))).map
        Complex.ofReal) < 1 := by
  classical
  set count : ∀ T : V, G.Production T → ℝ :=
    fun T q => ∑ i, wt i * (derivProductionCount G q (w i)).toReal with hcdef
  set visits : V → ℝ := fun S => ∑ i, wt i * (derivVisits G (w i) S).toReal with hvdef
  have hcount : ∀ (T : V) (q : G.Production T), 0 ≤ count T q := fun T q =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hwt i).le ENNReal.toReal_nonneg
  have hroot : (0 : ℝ) < ∑ i, wt i :=
    Finset.sum_pos (fun i _ => hwt i) Finset.univ_nonempty
  -- flow conservation, weighted
  have hflow : ∀ R : V, ∑ p : G.Production R, count R p = visits R := by
    intro R
    rw [hcdef, hvdef, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, ← ENNReal.toReal_sum fun p _ => derivProductionCount_ne_top G p (w i),
      sum_derivProductionCount_eq_derivVisits G (w i)]
  -- the count balance, weighted
  have hbal : ∀ S : V, visits S = (if S = s then ∑ i, wt i else 0)
      + ∑ T : V, ∑ q : G.Production T, count T q * (G.mult T q S : ℝ) := by
    intro S
    have hper : ∀ i : ι, (derivVisits G (w i) S).toReal
        = (if S = s then (1 : ℝ) else 0)
          + ∑ T : V, ∑ q : G.Production T,
              (derivProductionCount G q (w i)).toReal * (G.mult T q S : ℝ) := by
      intro i
      rw [derivVisits_eq_single_add_productionCount G (w i) S]
      have hfin : ∀ (T : V) (q : G.Production T),
          derivProductionCount G q (w i) * (G.mult T q S : ℝ≥0∞) ≠ ⊤ :=
        fun T q => ENNReal.mul_ne_top (derivProductionCount_ne_top G q (w i))
          (ENNReal.natCast_ne_top _)
      have hinner : ∀ T : V, (∑ q : G.Production T,
          derivProductionCount G q (w i) * (G.mult T q S : ℝ≥0∞)) ≠ ⊤ :=
        fun T => (ENNReal.sum_lt_top.mpr fun q _ => lt_top_iff_ne_top.mpr (hfin T q)).ne
      rw [ENNReal.toReal_add (by split_ifs <;> simp)
        ((ENNReal.sum_lt_top.mpr fun T _ => lt_top_iff_ne_top.mpr (hinner T)).ne),
        ENNReal.toReal_sum fun T _ => hinner T]
      congr 1
      · split_ifs <;> simp
      · exact Finset.sum_congr rfl fun T _ => by
          rw [ENNReal.toReal_sum fun q _ => hfin T q]
          exact Finset.sum_congr rfl fun q _ => by
            rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rw [hvdef]
    simp only [hper]
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => mul_add (wt i) _ _,
      Finset.sum_add_distrib]
    congr 1
    · by_cases hS : S = s <;> simp [hS]
    · simp only [hcdef]
      have h1 : ∀ x : ι, wt x * ∑ T : V, ∑ q : G.Production T,
            (derivProductionCount G q (w x)).toReal * (G.mult T q S : ℝ)
          = ∑ T : V, ∑ q : G.Production T,
              wt x * (derivProductionCount G q (w x)).toReal * (G.mult T q S : ℝ) :=
        fun x => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
      rw [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => h1 x, Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]
  -- anchoring, weighted
  have hanchor : ∀ R : V, 0 < visits R →
      UsedReaches G (fun T q => 0 < count T q) s R := by
    intro R hR
    simp only [hvdef] at hR
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR.ne'
    have hi' : derivVisits G (w i) R ≠ 0 := fun h0 => hi (by
      rw [h0, ENNReal.toReal_zero, mul_zero])
    refine (usedReaches_of_derivVisits_ne_zero G (w i) hi').mono ?_
    intro T q hq
    refine Finset.sum_pos' (fun i' _ => mul_nonneg (hwt i').le ENNReal.toReal_nonneg)
      ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_pos (hwt i)
      (ENNReal.toReal_pos hq (derivProductionCount_ne_top G q (w i)))
  exact spectralRadius_lt_one_of_countFlow G hcount hroot hflow hbal hanchor

end CountFlow

namespace JointEstimator

open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A production count is dominated by its rule's visit count.** -/
theorem derivProductionCount_le_derivVisits {T : V} (q : G.Production T) {R : V}
    (w : G.Derivation R) : derivProductionCount G q w ≤ derivVisits G w T := by
  classical
  rw [← CountFlow.sum_derivProductionCount_eq_derivVisits G w]
  exact Finset.single_le_sum (f := fun p : G.Production T => derivProductionCount G p w)
    (fun p _ => zero_le) (Finset.mem_univ q)

end JointEstimator

end PricedGrammars
