/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.DerivationLaw
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.DrawLaw
import PricedGrammars.Countable.Finishing

/-!
# The run of a law on stacks of pending rules

A law `Q` on a countable skeleton is run on a stack, a list of rules: one step takes the rule `R`
at the top, draws a production `p` from the row at `R`, and puts the references of `p`, listed in
any fixed order, in the place of `R`; the empty stack stays empty. The run carries the charge
accumulated by its draws. This module identifies the run with the derivations: from the stack `[R]`
the run is empty within `n` steps with accumulated charge in a given set exactly with the mass of
the derivations from `R` of size at most `n` whose accumulated charge is in that set. So the number
of steps until the stack is empty is the size of the derivation and the charge accumulated is its
charge, jointly in law; the stack empties with the product of the finishing probabilities of its
rules; and the expected number of steps is the expected size.

## Main definitions

* `CountableSkeleton.emptyWithin` — the weight of the runs that empty a stack within `n` steps, each
  counted with a function of its accumulated charge; any weight table.
* `CountableSkeleton.forestTotal` — the sum over the lists of derivations from the rules of a stack
  of the product of the masses times a function of the total size and the total charge.
* `CountableSkeleton.stackStep`, `CountableSkeleton.stackRun` — the Markov chain on stacks with the
  accumulated charge, for a proper law.

## Main results

* `CountableSkeleton.emptyWithin_eq_forestTotal` — the runs that empty a stack are the lists of
  derivations from its rules.
* `CountableSkeleton.tsum_stackRun_nil_mul` — the run from one rule and the derivations, jointly in
  the number of steps and the charge.
* `CountableSkeleton.iSup_tsum_stackRun_nil` — the probability that a stack empties.
* `CountableSkeleton.tsum_one_sub_tsum_stackRun_nil` — the expected number of steps.
* `CountableSkeleton.iSup_tsum_stackRun_nil_mul_charge` — the charge accumulated on emptying, in
  expectation; at a rule that finishes it is the expected charge.

## Modeling decisions

* The order of the references is a parameter `refs`, with the hypothesis that `refs R p` lists the
  reference multiset of `p`.
* `emptyWithin` and `forestTotal` are defined for a table of weights `ω`, with no hypothesis on the
  rows, so that they serve the weight table of a system of equations as well as a law.
* The accumulated charge is kept in `[0, ∞]`.

## Scope

* The run is the chain of the stack configurations at the times `0, 1, 2, …`, given by its laws at
  each time.

## Tags

countable skeleton, stack, depth first, pushdown, derivation, size, accumulated charge, finishing
probability, expected size
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Lists of derivations -/

/-- **The sum over the lists of derivations from the rules of a stack** of the product of their
masses under the table `ω` times `ψ` of their total size and total charge. -/
def forestTotal (ω : ∀ R, G.Production R → ℝ≥0∞) (γ : ∀ R, G.Production R → ℝ≥0) :
    List V → (ℕ → ℝ≥0∞ → ℝ≥0∞) → ℝ≥0∞
  | [], ψ => ψ 0 0
  | R :: s, ψ => ∑' τ : G.Derivation R, G.derivMass ω τ *
      forestTotal ω γ s fun n g => ψ (τ.nodeCount + n) (τ.accumulatedCharge γ + g)

variable {ω : ∀ R, G.Production R → ℝ≥0∞} {γ : ∀ R, G.Production R → ℝ≥0}

/-- The sum over the lists of derivations from the empty stack is the value at size zero and charge
zero. -/
theorem forestTotal_nil (ψ : ℕ → ℝ≥0∞ → ℝ≥0∞) : forestTotal ω γ [] ψ = ψ 0 0 := rfl

/-- The sum over the lists of derivations from a stack, split at its top. -/
theorem forestTotal_cons (R : V) (s : List V) (ψ : ℕ → ℝ≥0∞ → ℝ≥0∞) :
    forestTotal ω γ (R :: s) ψ = ∑' τ : G.Derivation R, G.derivMass ω τ *
      forestTotal ω γ s fun n g => ψ (τ.nodeCount + n) (τ.accumulatedCharge γ + g) := rfl

/-- The sum over the lists of derivations from a stack of one rule is a sum over derivations. -/
theorem forestTotal_singleton (R : V) (ψ : ℕ → ℝ≥0∞ → ℝ≥0∞) :
    forestTotal ω γ [R] ψ =
      ∑' τ : G.Derivation R, G.derivMass ω τ * ψ τ.nodeCount (τ.accumulatedCharge γ) := by
  rw [forestTotal_cons]
  exact tsum_congr fun τ => by rw [forestTotal_nil, add_zero, add_zero]

/-- The sum over the lists of derivations of the zero function is zero. -/
theorem forestTotal_zero (s : List V) : forestTotal ω γ s (fun _ _ => 0) = 0 := by
  induction s with
  | nil => rfl
  | cons R s ih =>
    rw [forestTotal_cons]
    simp only [ih, mul_zero, tsum_zero]

/-- The sum over the lists of derivations from `a ++ b` is the sum over the lists from `a` of the
sums over the lists from `b`. -/
theorem forestTotal_append (a b : List V) (ψ : ℕ → ℝ≥0∞ → ℝ≥0∞) :
    forestTotal ω γ (a ++ b) ψ =
      forestTotal ω γ a fun n g => forestTotal ω γ b fun k h => ψ (n + k) (g + h) := by
  induction a generalizing ψ with
  | nil => rw [List.nil_append, forestTotal_nil]; simp only [zero_add]
  | cons R a ih =>
    rw [List.cons_append, forestTotal_cons, forestTotal_cons]
    refine tsum_congr fun τ => ?_
    rw [ih]
    simp only [add_assoc]

/-- The sum over the lists of derivations of the constant one is the product of the tree totals of
the rules of the stack. -/
theorem forestTotal_one (s : List V) :
    forestTotal ω γ s (fun _ _ => 1) = (s.map (G.extinctionVector ω)).prod := by
  induction s with
  | nil => rfl
  | cons R s ih =>
    rw [forestTotal_cons, List.map_cons, List.prod_cons, ih, ENNReal.tsum_mul_right,
      tsum_derivMass]

/-- The sum over the lists of derivations is monotone in the function. -/
theorem forestTotal_mono (s : List V) {ψ φ : ℕ → ℝ≥0∞ → ℝ≥0∞} (h : ∀ n g, ψ n g ≤ φ n g) :
    forestTotal ω γ s ψ ≤ forestTotal ω γ s φ := by
  induction s generalizing ψ φ with
  | nil => exact h 0 0
  | cons R s ih =>
    exact ENNReal.tsum_le_tsum fun τ => mul_le_mul_right (ih fun n g => h _ _) _

/-- The sum over the lists of derivations of a supremum of a monotone sequence of functions is the
supremum of the sums. -/
theorem forestTotal_iSup (s : List V) {ψ : ℕ → ℕ → ℝ≥0∞ → ℝ≥0∞}
    (h : ∀ n g, Monotone fun i => ψ i n g) :
    forestTotal ω γ s (fun n g => ⨆ i, ψ i n g) = ⨆ i, forestTotal ω γ s (ψ i) := by
  induction s generalizing ψ with
  | nil => rfl
  | cons R s ih =>
    simp only [forestTotal_cons]
    rw [← ENNReal.tsum_iSup_of_monotone]
    · refine tsum_congr fun τ => ?_
      rw [← ENNReal.mul_iSup, ih fun n g => h _ _]
    · exact fun τ i j hij => mul_le_mul_right (forestTotal_mono s fun n g => h _ _ hij) _

/-- **The sum over the lists of derivations is the supremum of its cuts** at total size at most
`n`. -/
theorem iSup_forestTotal_ite (s : List V) (ψ : ℕ → ℝ≥0∞ → ℝ≥0∞) :
    ⨆ n : ℕ, forestTotal ω γ s (fun k g => if k ≤ n then ψ k g else 0) =
      forestTotal ω γ s ψ := by
  rw [← forestTotal_iSup s fun k g n m hnm => ?_]
  · congr 1
    funext k g
    refine le_antisymm (iSup_le fun n => ?_) (le_iSup_of_le k (if_pos le_rfl).ge)
    split_ifs
    · exact le_rfl
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hnm) h2
    · exact zero_le
    · exact le_rfl

/-- A product over a finite type is the factor at `i₀` times the product over the other indices. -/
@[to_additive /-- A sum over a finite type is the term at `i₀` plus the sum over the other
indices. -/]
theorem prod_eq_mul_prod_ne {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M] (i₀ : ι)
    (f : ι → M) : ∏ i, f i = f i₀ * ∏ j : {j // j ≠ i₀}, f j := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)]
  congr 1
  exact Finset.prod_subtype _ (by simp) f

/-- **Families of derivations over a finite type are lists of derivations**: for labels `ℓ : ι → V`
listed by `l`, the sum over the families `c i` of derivations from `ℓ i` of the product of the
masses times `F` of the total size and the total charge is the sum over the lists of derivations
from `l`. -/
theorem tsum_pi_derivation_eq_forestTotal {ι : Type*} [Fintype ι] (ℓ : ι → V) (l : List V)
    (hl : ∑ i, ({ℓ i} : Multiset V) = ↑l) (F : ℕ → ℝ≥0∞ → ℝ≥0∞) :
    ∑' c : ∀ i, G.Derivation (ℓ i), (∏ i, G.derivMass ω (c i)) *
        F (∑ i, (c i).nodeCount) (∑ i, (c i).accumulatedCharge γ) = forestTotal ω γ l F := by
  classical
  induction l generalizing ι F with
  | nil =>
    have hι : IsEmpty ι := ⟨fun i => by
      have h1 : ({ℓ i} : Multiset V) ≤ ∑ i, {ℓ i} :=
        Finset.single_le_sum (f := fun i => ({ℓ i} : Multiset V)) (fun _ _ => Multiset.zero_le _)
          (Finset.mem_univ i)
      rw [hl] at h1
      exact absurd (Multiset.mem_of_le h1 (Multiset.mem_singleton_self _))
        (Multiset.notMem_zero _)⟩
    rw [tsum_eq_single (fun i => hι.elim i) fun c hc => absurd (Subsingleton.elim _ _) hc,
      forestTotal_nil]
    simp
  | cons R l ih =>
    obtain ⟨i₀, hi₀⟩ : ∃ i, ℓ i = R := by
      have h1 : R ∈ ∑ i, ({ℓ i} : Multiset V) := by rw [hl]; exact List.mem_cons_self
      obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp h1
      exact ⟨i, (Multiset.mem_singleton.mp hi).symm⟩
    subst hi₀
    have hl' : ∑ j : {j // j ≠ i₀}, ({ℓ j} : Multiset V) = ↑l := by
      have h1 := hl
      rw [sum_eq_add_sum_ne i₀, ← Multiset.cons_coe, Multiset.singleton_add] at h1
      exact (Multiset.cons_inj_right _).mp h1
    rw [← (Equiv.piSplitAt i₀ fun i => G.Derivation (ℓ i)).symm.tsum_eq, ENNReal.tsum_prod',
      forestTotal_cons]
    refine tsum_congr fun τ => ?_
    rw [← ih (fun j : {j // j ≠ i₀} => ℓ j) hl', ← ENNReal.tsum_mul_left]
    refine tsum_congr fun c => ?_
    have h0 : (Equiv.piSplitAt i₀ fun i => G.Derivation (ℓ i)).symm (τ, c) i₀ = τ :=
      congrArg Prod.fst ((Equiv.piSplitAt i₀ fun i => G.Derivation (ℓ i)).apply_symm_apply (τ, c))
    have h1 : ∀ j : {j // j ≠ i₀},
        (Equiv.piSplitAt i₀ fun i => G.Derivation (ℓ i)).symm (τ, c) j = c j := fun j =>
      congrFun (congrArg Prod.snd
        ((Equiv.piSplitAt i₀ fun i => G.Derivation (ℓ i)).apply_symm_apply (τ, c))) j
    rw [prod_eq_mul_prod_ne i₀, sum_eq_add_sum_ne i₀, sum_eq_add_sum_ne i₀, h0]
    simp only [h1]
    rw [mul_assoc]

/-- **The sum over the lists of derivations at the top production**: a derivation from the top rule
is a production with derivations from its references, so the top rule is replaced by the references
of the production drawn. -/
theorem forestTotal_cons_eq_tsum_production {refs : ∀ R, G.Production R → List V}
    (hrefs : ∀ R p, Finsupp.toMultiset (G.mult R p) = ↑(refs R p)) (R : V) (s : List V)
    (ψ : ℕ → ℝ≥0∞ → ℝ≥0∞) :
    forestTotal ω γ (R :: s) ψ = ∑' p : G.Production R, ω R p *
      forestTotal ω γ (refs R p ++ s) fun n g => ψ (1 + n) (γ R p + g) := by
  rw [forestTotal_cons, tsum_derivation_eq]
  refine tsum_congr fun p => ?_
  have hl : ∑ x : (Σ S : (G.mult R p).support, Fin (G.mult R p S)), ({x.1.1} : Multiset V) =
      ↑(refs R p) := by
    rw [← hrefs, Fintype.sum_sigma, Finsupp.toMultiset_apply, Finsupp.sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact Finset.sum_coe_sort (G.mult R p).support fun S => G.mult R p S • ({S} : Multiset V)
  rw [forestTotal_append, ← tsum_pi_derivation_eq_forestTotal _ _ hl, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun c => ?_
  rw [derivMass_node_eq_prod_ref, Derivation.nodeCount_node_eq_sum_ref,
    Derivation.accumulatedCharge_node_eq_sum_ref, Equiv.apply_symm_apply]
  simp only [add_assoc, mul_assoc]

/-! ### The runs that empty a stack -/

/-- **The weight of the runs that empty a stack within `n` steps**, each counted with `φ` of the
charge it accumulates: a step replaces the rule at the top by the references of a production, at the
weight of the production. -/
def emptyWithin (ω : ∀ R, G.Production R → ℝ≥0∞) (γ : ∀ R, G.Production R → ℝ≥0)
    (refs : ∀ R, G.Production R → List V) : ℕ → List V → (ℝ≥0∞ → ℝ≥0∞) → ℝ≥0∞
  | _, [], φ => φ 0
  | 0, _ :: _, _ => 0
  | n + 1, R :: s, φ => ∑' p : G.Production R,
      ω R p * emptyWithin ω γ refs n (refs R p ++ s) fun g => φ (γ R p + g)

/-- The empty stack is empty within every number of steps, with no charge. -/
theorem emptyWithin_nil (refs : ∀ R, G.Production R → List V) (n : ℕ) (φ : ℝ≥0∞ → ℝ≥0∞) :
    emptyWithin ω γ refs n [] φ = φ 0 := by
  cases n <;> rfl

/-- **The runs that empty a stack within `n` steps are the lists of derivations of total size at
most `n`**: for any table of weights `ω`, any charge and any order of the references, the weight of
the runs that empty the stack `s` within `n` steps, each counted with `φ` of its accumulated charge,
is the sum over the lists of derivations from the rules of `s` of total size at most `n` of the
product of the masses times `φ` of the total charge. -/
theorem emptyWithin_eq_forestTotal {refs : ∀ R, G.Production R → List V}
    (hrefs : ∀ R p, Finsupp.toMultiset (G.mult R p) = ↑(refs R p)) (n : ℕ) (s : List V)
    (φ : ℝ≥0∞ → ℝ≥0∞) :
    emptyWithin ω γ refs n s φ = forestTotal ω γ s fun k g => if k ≤ n then φ g else 0 := by
  induction n generalizing s φ with
  | zero =>
    cases s with
    | nil => rw [emptyWithin_nil, forestTotal_nil, if_pos le_rfl]
    | cons R s =>
      rw [forestTotal_cons_eq_tsum_production hrefs]
      have h1 : ∀ k : ℕ, ¬ 1 + k ≤ 0 := fun k => by omega
      simp only [h1, if_false, forestTotal_zero, mul_zero, tsum_zero]
      rfl
  | succ n ih =>
    cases s with
    | nil => rw [emptyWithin_nil, forestTotal_nil, if_pos (Nat.zero_le _)]
    | cons R s =>
      rw [forestTotal_cons_eq_tsum_production hrefs]
      have h1 : ∀ k : ℕ, 1 + k ≤ n + 1 ↔ k ≤ n := fun k => by omega
      simp only [h1]
      exact tsum_congr fun p => congrArg _ (ih _ _)

/-- **From one rule**: for any order of the references, the runs that empty the stack `[R]` within
`n` steps are the derivations from `R` of size at most `n`, with their charges. -/
theorem emptyWithin_singleton {refs : ∀ R, G.Production R → List V}
    (hrefs : ∀ R p, Finsupp.toMultiset (G.mult R p) = ↑(refs R p)) (n : ℕ) (R : V)
    (φ : ℝ≥0∞ → ℝ≥0∞) :
    emptyWithin ω γ refs n [R] φ = ∑' τ : G.Derivation R, G.derivMass ω τ *
      if τ.nodeCount ≤ n then φ (τ.accumulatedCharge γ) else 0 := by
  rw [emptyWithin_eq_forestTotal hrefs, forestTotal_singleton]

/-- **All the runs that empty a stack**: for any order of the references, the supremum over `n` of
the weight of the runs that empty the stack `s` within `n` steps is the sum over the lists of
derivations from the rules of `s`. -/
theorem iSup_emptyWithin {refs : ∀ R, G.Production R → List V}
    (hrefs : ∀ R p, Finsupp.toMultiset (G.mult R p) = ↑(refs R p)) (s : List V)
    (φ : ℝ≥0∞ → ℝ≥0∞) :
    ⨆ n, emptyWithin ω γ refs n s φ = forestTotal ω γ s fun _ g => φ g := by
  simp only [emptyWithin_eq_forestTotal hrefs]
  exact iSup_forestTotal_ite s fun _ g => φ g

/-! ### The run of a law -/

/-- **One step of the run of a law on stacks**, with the accumulated charge: the empty stack stays;
at the stack `R :: s` a production `p` is drawn from the row at `R`, the references of `p` take the
place of `R`, and the charge of `p` is added. -/
def stackStep (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0)
    (refs : ∀ R, G.Production R → List V) : List V × ℝ≥0∞ → PMF (List V × ℝ≥0∞)
  | ([], g) => PMF.pure ([], g)
  | (R :: s, g) => (Q.productionLaw R).map fun p => (refs R p ++ s, g + γ R p)

/-- **The run of a law on stacks at time `n`**: the law of the stack and of the accumulated charge
after `n` steps. -/
def stackRun (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0)
    (refs : ∀ R, G.Production R → List V) : ℕ → List V × ℝ≥0∞ → PMF (List V × ℝ≥0∞)
  | 0, z => PMF.pure z
  | n + 1, z => (stackStep Q γ refs z).bind (stackRun Q γ refs n)

/-- The run of a law is empty after `n` steps with the weight of the runs that empty the stack
within `n` steps. -/
theorem tsum_stackRun_eq_emptyWithin (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0)
    (refs : ∀ R, G.Production R → List V) (n : ℕ) (s : List V) (g₀ : ℝ≥0∞) (φ : ℝ≥0∞ → ℝ≥0∞) :
    ∑' g, stackRun Q γ refs n (s, g₀) ([], g) * φ g =
      emptyWithin Q.rows γ refs n s fun g => φ (g₀ + g) := by
  classical
  have hnil : ∀ g₀ : ℝ≥0∞, ∑' g, PMF.pure (([] : List V), g₀) ([], g) * φ g = φ g₀ := fun g₀ => by
    rw [tsum_eq_single g₀ fun g hg => ?_]
    · rw [PMF.pure_apply, if_pos rfl, one_mul]
    · rw [PMF.pure_apply, if_neg fun h => hg (congrArg Prod.snd h), zero_mul]
  induction n generalizing s g₀ with
  | zero =>
    cases s with
    | nil => rw [emptyWithin_nil, add_zero]; exact hnil g₀
    | cons R s =>
      refine ENNReal.tsum_eq_zero.mpr fun g => ?_
      change PMF.pure (R :: s, g₀) ([], g) * φ g = 0
      rw [PMF.pure_apply, if_neg fun h => List.cons_ne_nil _ _ (congrArg Prod.fst h).symm,
        zero_mul]
  | succ n ih =>
    cases s with
    | nil =>
      have h1 : stackRun Q γ refs (n + 1) ([], g₀) = stackRun Q γ refs n ([], g₀) :=
        PMF.pure_bind _ _
      rw [h1, ih, emptyWithin_nil, emptyWithin_nil]
    | cons R s =>
      have h1 : stackRun Q γ refs (n + 1) (R :: s, g₀) =
          (Q.productionLaw R).bind fun p => stackRun Q γ refs n (refs R p ++ s, g₀ + γ R p) :=
        PMF.bind_map _ _ _
      rw [h1]
      simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun p => ?_
      simp only [mul_assoc]
      rw [ENNReal.tsum_mul_left, ih]
      simp only [add_assoc]
      rfl

variable (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0)
  {refs : ∀ R, G.Production R → List V}

/-- **The run on stacks is the derivation, jointly in its size and its charge**: for a law `Q`, a
charge `γ` and any order of the references, the probability that the run from the stack `[R]` is
empty after `n` steps, weighed with any function `φ` of the accumulated charge, is the sum over the
derivations from `R` of size at most `n` of their masses times `φ` of their charges. -/
theorem tsum_stackRun_nil_mul (hrefs : ∀ R p, Finsupp.toMultiset (G.mult R p) = ↑(refs R p))
    (n : ℕ) (R : V) (φ : ℝ≥0∞ → ℝ≥0∞) :
    ∑' g, stackRun Q γ refs n ([R], 0) ([], g) * φ g =
      ∑' τ : G.Derivation R, G.derivMass Q.rows τ *
        if τ.nodeCount ≤ n then φ (τ.accumulatedCharge γ) else 0 := by
  rw [tsum_stackRun_eq_emptyWithin, emptyWithin_singleton hrefs]
  simp only [zero_add]

/-- **The run on a stack empties with the product of the finishing probabilities of its rules**: for
any order of the references, the supremum over `n` of the probability that the run from the stack
`s` is empty after `n` steps is the product of `q(R)` over the entries `R` of `s`. -/
theorem iSup_tsum_stackRun_nil (hrefs : ∀ R p, Finsupp.toMultiset (G.mult R p) = ↑(refs R p))
    (s : List V) :
    ⨆ n, ∑' g, stackRun Q γ refs n (s, 0) ([], g) = (s.map (G.extinctionVector Q.rows)).prod := by
  rw [← forestTotal_one (γ := γ), ← iSup_emptyWithin hrefs]
  refine iSup_congr fun n => ?_
  rw [← tsum_stackRun_eq_emptyWithin Q γ refs n s 0 fun _ => 1]
  simp only [mul_one]

/-- **The expected number of steps until the stack is empty is the expected size**, at every law and
every rule: the sum over `n` of the probabilities that the run from `[R]` is not empty after `n`
steps is the expected size at `R`, both infinite where `q(R) < 1`
(`CountableSkeleton.extinctionVector_eq_one_of_expectedSize_ne_top`), for any order of the
references. -/
theorem tsum_one_sub_tsum_stackRun_nil
    (hrefs : ∀ R p, Finsupp.toMultiset (G.mult R p) = ↑(refs R p)) (R : V) :
    ∑' n, (1 - ∑' g, stackRun Q γ refs n ([R], 0) ([], g)) = G.expectedSize Q.rows R := by
  have hrun : ∀ n, ∑' g, stackRun Q γ refs n ([R], 0) ([], g) =
      ∑' τ : G.Derivation R, G.derivMass Q.rows τ * if τ.nodeCount ≤ n then 1 else 0 := fun n => by
    rw [← tsum_stackRun_nil_mul Q γ hrefs n R fun _ => 1]
    simp only [mul_one]
  have hle1 : G.extinctionVector Q.rows R ≤ 1 := extinctionVector_le_one Q R
  rcases hle1.eq_or_lt with hq | hq
  · rw [← tsum_derivMass_mul_nodeCount_eq Q hq]
    have hterm : ∀ n, 1 - ∑' g, stackRun Q γ refs n ([R], 0) ([], g) =
        ∑' τ : G.Derivation R, G.derivMass Q.rows τ * if n < τ.nodeCount then 1 else 0 := by
      intro n
      rw [hrun]
      have hfin : ∑' τ : G.Derivation R, G.derivMass Q.rows τ *
          (if τ.nodeCount ≤ n then 1 else 0) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (ENNReal.tsum_le_tsum fun τ => ?_)
          ((tsum_derivMass Q.rows R).le.trans hle1))
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]; exact zero_le
      refine ENNReal.sub_eq_of_eq_add hfin ?_
      refine ((tsum_derivMass Q.rows R).trans hq).symm.trans ?_
      rw [← ENNReal.tsum_add]
      refine tsum_congr fun τ => ?_
      rcases lt_or_ge n τ.nodeCount with h | h
      · rw [if_pos h, if_neg (not_le.mpr h), mul_one, mul_zero, add_zero]
      · rw [if_neg (not_lt.mpr h), if_pos h, mul_one, mul_zero, zero_add]
    rw [tsum_congr hterm, ENNReal.tsum_comm]
    refine tsum_congr fun τ => ?_
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [tsum_eq_sum (s := Finset.range τ.nodeCount) fun n hn =>
      if_neg fun h => hn (Finset.mem_range.mpr h)]
    rw [Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.mp hn)]
    simp
  · have htop : G.expectedSize Q.rows R = ⊤ := by
      by_contra h
      exact hq.ne (extinctionVector_eq_one_of_expectedSize_ne_top Q h)
    rw [htop]
    refine top_unique (le_trans (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
      (tsub_pos_of_lt hq).ne').ge (ENNReal.tsum_le_tsum fun n => tsub_le_tsub_left ?_ 1))
    rw [hrun, ← tsum_derivMass Q.rows R]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]; exact zero_le

/-- **The expected charge the run accumulates on emptying**: for any order of the references, the
supremum over `n` of the expectation of the accumulated charge on the event that the run from `[R]`
is empty after `n` steps is the sum over the derivations from `R` of mass times charge; where
`q(R) = 1` this is the expected charge at `R`. -/
theorem iSup_tsum_stackRun_nil_mul_charge
    (hrefs : ∀ R p, Finsupp.toMultiset (G.mult R p) = ↑(refs R p)) (R : V) :
    ⨆ n, ∑' g, stackRun Q γ refs n ([R], 0) ([], g) * g =
        ∑' τ : G.Derivation R, G.derivMass Q.rows τ * τ.accumulatedCharge γ ∧
      (G.extinctionVector Q.rows R = 1 →
        ⨆ n, ∑' g, stackRun Q γ refs n ([R], 0) ([], g) * g = G.expectedCharge γ Q.rows R) := by
  have h : ⨆ n, ∑' g, stackRun Q γ refs n ([R], 0) ([], g) * g =
      ∑' τ : G.Derivation R, G.derivMass Q.rows τ * τ.accumulatedCharge γ := by
    have h1 := iSup_emptyWithin (ω := Q.rows) (γ := γ) hrefs [R] fun g => g
    rw [forestTotal_singleton] at h1
    rw [← h1]
    refine iSup_congr fun n => ?_
    rw [tsum_stackRun_eq_emptyWithin Q γ refs n [R] 0 fun g => g]
    simp only [zero_add]
  exact ⟨h, fun hq => h.trans (tsum_derivMass_mul_accumulatedCharge_eq γ Q hq)⟩

end CountableSkeleton

end PricedGrammars

end

end
