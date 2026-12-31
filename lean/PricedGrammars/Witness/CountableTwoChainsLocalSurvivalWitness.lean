/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawClasses
import Mathlib.Analysis.PSeries
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.LocalSurvivalByClass

/-!
# The finite tables do not decide local survival from another start, with two productions at a rule

A start `R` passes to one of two chains, each with probability one half. A rule of the first chain
stops or passes on with a reference to a dead rule `o`; a rule of the second stops or passes on
alone. Along one chain the stop probabilities are `2^{−(n+2)}`, along the other `1/(n+2)`; the two
laws differ in which chain has which. Exchanging the chains keeps the probability that a derivation
finishes with the references to `o` cut, and the mean number of references to `o` met from `R` is
infinite either way. So at the core rule set `{o, R}` the two laws have one matrix of first-entrance
means and one row mass. When the first chain is the one that may go on for ever, `o` is met at
infinitely many depths with positive probability from `R`; when it is the one that stops almost
surely, it is not. Every rule has two productions, and a production at most two references.

## Main definitions

* `CountableSkeleton.TwoChainsWitness.Rule`, `CountableSkeleton.TwoChainsWitness.twoChains` — the
  rules `o`, `R` and the rules of the two chains, and the skeleton.
* `CountableSkeleton.TwoChainsWitness.fastLaw`, `CountableSkeleton.TwoChainsWitness.slowLaw` — the
  law with the stop probabilities `2^{−(n+2)}` along the first chain and `1/(n+2)` along the second,
  and the law with the two exchanged.

## Main results

* `CountableSkeleton.TwoChainsWitness.one_table_two_fates_of_two_productions` — two strictly
  positive laws on a productive skeleton with two productions at every rule: one `M^{V₀}`, one row
  mass at the rules of `V₀`, `q(R, {o}) < 1` under one and `q(R, {o}) = 1` under the other.

## Modeling decisions

* The dead rule has two terminal productions, so every rule has two productions and every row of a
  law is strictly positive.
* The stop probabilities are values in `[0, ∞]` at most one.

## Scope

Witnesses at single laws. The row masses are compared at the two rules of `V₀` only. The charge
plays no part.

## Tags

witness, countable skeleton, local survival, first-entrance means, core rule set, reducible
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoChainsWitness

/-- The rules: the dead rule `o`, the start, and two chains; the first chain, `true`, refers to `o`,
and the second, `false`, does not. -/
inductive Rule
  /-- The dead rule `o`. -/
  | hub
  /-- The start. -/
  | start
  /-- The rule at index `n` of the chain `b`. -/
  | chain (b : Bool) (n : ℕ)
  deriving DecidableEq

open Rule

/-- The rules of the two chains form a countable type. -/
instance : Countable Rule :=
  Function.Surjective.countable (f := fun x : Option (Option (Bool × ℕ)) => match x with
    | none => hub
    | some none => start
    | some (some (b, n)) => chain b n) fun
    | hub => ⟨none, rfl⟩
    | start => ⟨some none, rfl⟩
    | chain b n => ⟨some (some (b, n)), rfl⟩

/-- **The skeleton with two chains**: `o` ends; the start passes to the chain of its production; a
rule of a chain stops (`false`) or passes to the next one (`true`), on the chain `true` with a
reference to `o`. -/
abbrev twoChains : CountableSkeleton Rule where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult v p := match v, p with
    | hub, _ => 0
    | start, b => Finsupp.single (chain b 0) 1
    | chain _ _, false => 0
    | chain true n, true => Finsupp.single (chain true (n + 1)) 1 + Finsupp.single hub 1
    | chain false n, true => Finsupp.single (chain false (n + 1)) 1

/-- **The rows at stop probabilities `e` along the chains**: `1/2` at each production of `o` and of
the start; at rule `n` of the chain `b`, `e b n` to stop and `1 − e b n`, zero where `e b n ≥ 1`, to
pass on. -/
def row (e : Bool → ℕ → ℝ≥0∞) : Rule → Bool → ℝ≥0∞
  | hub, _ => 2⁻¹
  | start, _ => 2⁻¹
  | chain b n, false => e b n
  | chain b n, true => 1 - e b n

theorem tsum_row {e : Bool → ℕ → ℝ≥0∞} (he : ∀ b n, e b n < 1) (v : Rule) :
    ∑' p, row e v p = 1 := by
  rw [tsum_bool]
  rcases v with _ | _ | ⟨b, n⟩
  · exact ENNReal.inv_two_add_inv_two
  · exact ENNReal.inv_two_add_inv_two
  · exact add_tsub_cancel_of_le (he b n).le

/-- **The law at stop probabilities `e` along the chains**, each below one. -/
def chainLaw (e : Bool → ℕ → ℝ≥0∞) (he : ∀ b n, e b n < 1) : twoChains.ProperLaw where
  productionLaw v := ⟨row e v, by rw [← tsum_row he v]; exact ENNReal.summable.hasSum⟩

theorem chainLaw_rows (e : Bool → ℕ → ℝ≥0∞) (he : ∀ b n, e b n < 1) :
    (chainLaw e he).rows = row e := rfl

theorem isPositiveLaw_chainLaw {e : Bool → ℕ → ℝ≥0∞} (he : ∀ b n, e b n < 1)
    (h0 : ∀ b n, 0 < e b n) : IsPositiveLaw (chainLaw e he) := fun v p => by
  change 0 < row e v p
  rcases v with _ | _ | ⟨b, n⟩
  · simp [row]
  · simp [row]
  · cases p
    · exact h0 b n
    · exact tsub_pos_of_lt (he b n)

theorem productive_twoChains : twoChains.Productive := by
  have hc : ∀ b n, twoChains.IsProductive (chain b n) := fun b n =>
    .step (R := chain b n) false fun S hS => absurd rfl hS
  intro v
  rcases v with _ | _ | ⟨b, n⟩
  · exact .step (R := hub) false fun S hS => absurd rfl hS
  · refine .step (R := start) false fun S hS => ?_
    have : S = chain false 0 := by
      by_contra h
      exact hS (Finsupp.single_eq_of_ne h)
    exact this ▸ hc false 0
  · exact hc b n

/-! ### The tree system -/

section System

variable (e : Bool → ℕ → ℝ≥0∞) (s : Rule → ℝ≥0∞)

theorem generatingMap_hub : twoChains.generatingMap (row e) s hub = 1 := by
  rw [generatingMap_apply, tsum_bool]
  change 2⁻¹ * (0 : Rule →₀ ℕ).prod _ + 2⁻¹ * (0 : Rule →₀ ℕ).prod _ = _
  rw [Finsupp.prod_zero_index, mul_one, ENNReal.inv_two_add_inv_two]

theorem generatingMap_start : twoChains.generatingMap (row e) s start =
    2⁻¹ * s (chain false 0) + 2⁻¹ * s (chain true 0) := by
  rw [generatingMap_apply, tsum_bool]
  change 2⁻¹ * (Finsupp.single (chain false 0) 1).prod _ +
    2⁻¹ * (Finsupp.single (chain true 0) 1).prod _ = _
  rw [Finsupp.prod_single_index (h := fun S k => s S ^ k) (pow_zero _),
    Finsupp.prod_single_index (h := fun S k => s S ^ k) (pow_zero _), pow_one, pow_one]

theorem generatingMap_chain_true (n : ℕ) :
    twoChains.generatingMap (row e) s (chain true n) =
      e true n + (1 - e true n) * (s (chain true (n + 1)) * s hub) := by
  rw [generatingMap_apply, tsum_bool]
  change e true n * (0 : Rule →₀ ℕ).prod _ + (1 - e true n) *
    (Finsupp.single (chain true (n + 1)) 1 + Finsupp.single hub 1).prod _ = _
  rw [Finsupp.prod_zero_index, mul_one,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun S k => s S ^ k) (pow_zero _),
    Finsupp.prod_single_index (h := fun S k => s S ^ k) (pow_zero _), pow_one, pow_one]

theorem generatingMap_chain_false (n : ℕ) :
    twoChains.generatingMap (row e) s (chain false n) =
      e false n + (1 - e false n) * s (chain false (n + 1)) := by
  rw [generatingMap_apply, tsum_bool]
  change e false n * (0 : Rule →₀ ℕ).prod _ + (1 - e false n) *
    (Finsupp.single (chain false (n + 1)) 1).prod _ = _
  rw [Finsupp.prod_zero_index, mul_one,
    Finsupp.prod_single_index (h := fun S k => s S ^ k) (pow_zero _), pow_one]

end System

/-! ### One matrix of first-entrance means -/

/-- The core rule set `{o, R}`. -/
abbrev core : Set Rule := {hub, start}

theorem chain_notMem_core (b : Bool) (n : ℕ) : chain b n ∉ core := by simp

theorem meanMatrix_hub (e : Bool → ℕ → ℝ≥0∞) (S : Rule) :
    twoChains.meanMatrix (row e) hub S = 0 := by
  rw [meanMatrix_apply, tsum_bool]
  change 2⁻¹ * (((0 : Rule →₀ ℕ) S : ℕ) : ℝ≥0∞) + 2⁻¹ * (((0 : Rule →₀ ℕ) S : ℕ) : ℝ≥0∞) = 0
  simp

/-- The start is never referred to: the mean number of references to it is zero at every rule. Here,
on the skeleton with two chains, the rows are those at stop probabilities `e` along the chains. -/
theorem meanMatrix_apply_start (e : Bool → ℕ → ℝ≥0∞) (R : Rule) :
    twoChains.meanMatrix (row e) R start = 0 := by
  rw [meanMatrix_apply, tsum_bool]
  have h : ∀ p, twoChains.mult R p start = 0 := fun p => by
    rcases R with _ | _ | ⟨b, n⟩
    · rfl
    · exact Finsupp.single_eq_of_ne (by simp)
    · cases p
      · rfl
      · cases b
        · exact Finsupp.single_eq_of_ne (by simp)
        · change (Finsupp.single (chain true (n + 1)) 1 + Finsupp.single hub 1 :
            Rule →₀ ℕ) start = 0
          simp
  rw [h, h]
  simp

theorem meanMatrix_start_chain (e : Bool → ℕ → ℝ≥0∞) :
    twoChains.meanMatrix (row e) start (chain true 0) = 2⁻¹ := by
  rw [meanMatrix_apply, tsum_bool]
  change 2⁻¹ * ((Finsupp.single (chain false 0) 1 (chain true 0) : ℕ) : ℝ≥0∞) +
    2⁻¹ * ((Finsupp.single (chain true 0) 1 (chain true 0) : ℕ) : ℝ≥0∞) = _
  simp

theorem meanMatrix_chain_hub (e : Bool → ℕ → ℝ≥0∞) (n : ℕ) :
    twoChains.meanMatrix (row e) (chain true n) hub = 1 - e true n := by
  rw [meanMatrix_apply, tsum_bool]
  change e true n * (((0 : Rule →₀ ℕ) hub : ℕ) : ℝ≥0∞) + (1 - e true n) *
    (((Finsupp.single (chain true (n + 1)) 1 + Finsupp.single hub 1 : Rule →₀ ℕ) hub : ℕ) :
      ℝ≥0∞) = _
  simp

theorem meanMatrix_chain_chain (e : Bool → ℕ → ℝ≥0∞) (n : ℕ) :
    twoChains.meanMatrix (row e) (chain true n) (chain true (n + 1)) = 1 - e true n := by
  rw [meanMatrix_apply, tsum_bool]
  change e true n * (((0 : Rule →₀ ℕ) (chain true (n + 1)) : ℕ) : ℝ≥0∞) + (1 - e true n) *
    (((Finsupp.single (chain true (n + 1)) 1 + Finsupp.single hub 1 : Rule →₀ ℕ)
      (chain true (n + 1)) : ℕ) : ℝ≥0∞) = _
  simp

/-- The second chain refers to its next rule only: the mean number of references from its rule `n`
to any rule but its rule `n + 1` is zero. Here, on the skeleton with two chains, the rows are those
at stop probabilities `e` along the chains. -/
theorem meanMatrix_second_chain (e : Bool → ℕ → ℝ≥0∞) (n : ℕ) {S : Rule}
    (hS : S ≠ chain false (n + 1)) : twoChains.meanMatrix (row e) (chain false n) S = 0 := by
  rw [meanMatrix_apply, tsum_bool]
  change e false n * (((0 : Rule →₀ ℕ) S : ℕ) : ℝ≥0∞) + (1 - e false n) *
    ((Finsupp.single (chain false (n + 1)) 1 S : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.single_eq_of_ne hS]
  simp

/-- The harmonic series from `1/2` is infinite in `[0, ∞]`: `Σ_k (k+2)^{−1} = ∞`. -/
theorem tsum_inv_add_two : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ≥0∞)⁻¹ = ⊤ := by
  by_contra h
  have h1 := ENNReal.summable_toReal h
  refine Real.not_summable_natCast_inv ((summable_nat_add_iff 2).1 (h1.congr fun k => ?_))
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- `(n + 1)/(n + 2)` is at most the probability of passing on, at a stop probability at most
`1/(n + 2)`. -/
theorem div_le_one_sub {x : ℝ≥0∞} {n : ℕ} (h : x ≤ ((n + 2 : ℕ) : ℝ≥0∞)⁻¹) :
    ((n + 1 : ℕ) : ℝ≥0∞) / ((n + 2 : ℕ) : ℝ≥0∞) ≤ 1 - x := by
  refine le_trans ?_ (tsub_le_tsub_left h 1)
  refine ENNReal.le_sub_of_add_le_right (by simp) ?_
  rw [← one_div, ENNReal.div_add_div_same]
  exact ENNReal.div_le_of_le_mul (by push_cast; rw [one_mul, add_assoc, one_add_one_eq_two])

/-- **The first-entrance means at `{o, R}`**, whenever the first chain stops with probability at
most `1/(n + 2)` at its rule `n`: infinite from the start to `o`, zero elsewhere. Here, on the
skeleton with two chains, the rows are those at stop probabilities `e` along the chains, `o` is the
dead rule and `R` is the start. -/
theorem firstEntranceKernel_chainLaw {e : Bool → ℕ → ℝ≥0∞}
    (h : ∀ n, e true n ≤ ((n + 2 : ℕ) : ℝ≥0∞)⁻¹) (R S : core) :
    (twoChains.meanMatrix (row e)).firstEntranceKernel core R S =
      if (R : Rule) = start ∧ (S : Rule) = hub then ⊤ else 0 := by
  obtain ⟨R, hR⟩ := R
  obtain ⟨S, hS⟩ := S
  rcases hS with rfl | hS
  · rcases hR with rfl | hR
    · rw [NonnegKernel.firstEntranceKernel_eq_add_tsum]
      simp [meanMatrix_hub]
    obtain rfl : R = start := hR
    rw [if_pos ⟨rfl, rfl⟩, NonnegKernel.firstEntranceKernel, NonnegKernel.restrict_apply,
      NonnegKernel.green_mul_apply_eq_potential]
    have h1 := meanMatrix_chain_hub e
    have h2 := meanMatrix_chain_chain e
    have h3 := meanMatrix_start_chain e
    generalize twoChains.meanMatrix (row e) = M at h1 h2 h3 ⊢
    set φ := NonnegKernel.potential (M.taboo core) (fun k => M k hub) with hφ
    have hstep : ∀ (v : Rule) (b : Bool) (n : ℕ),
        M v hub + M v (chain b n) * φ (chain b n) ≤ φ v := fun v b n => by
      conv_rhs => rw [hφ, NonnegKernel.potential_eq]
      refine add_le_add le_rfl ?_
      rw [NonnegKernel.smul_apply]
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (chain b n))
      rw [NonnegKernel.taboo_apply_of_notMem M (chain_notMem_core b n)]
    have hlow : ∀ N n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) *
        ∑ k ∈ Finset.range N, ((n + k + 2 : ℕ) : ℝ≥0∞)⁻¹ ≤ φ (chain true n) := by
      intro N
      induction N with
      | zero => intro n; simp
      | succ N ih =>
        intro n
        refine le_trans ?_ (hstep (chain true n) true (n + 1))
        rw [h1, h2, Finset.sum_range_succ', mul_add,
          add_comm]
        refine add_le_add ?_ ?_
        · exact (div_le_one_sub (h n))
        · refine le_trans (le_of_eq ?_) (mul_le_mul' (div_le_one_sub (h n)) (ih (n + 1)))
          have h4 : ((n + 2 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
          rw [← mul_assoc, show n + 1 + 1 = n + 2 from rfl,
            ENNReal.div_mul_cancel h4 (ENNReal.natCast_ne_top _)]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show n + (k + 1) + 2 = n + 1 + k + 2 by omega]
    have htop : φ (chain true 0) = ⊤ := by
      refine top_le_iff.1 ?_
      rw [← tsum_inv_add_two, ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N => ?_
      simpa using hlow N 0
    refine top_le_iff.1 (le_trans ?_ (hstep start true 0))
    rw [htop, h3, ENNReal.mul_top (by simp), add_top]
  · obtain rfl : S = start := hS
    rw [NonnegKernel.firstEntranceKernel_eq_add_tsum]
    simp [meanMatrix_apply_start]

/-! ### One row mass -/

/-- The tree system of the killed region reads the rules of `V₀` as one. -/
theorem generatingMap_killedRegion {V : Type*} (G : CountableSkeleton V)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V) [DecidablePred (· ∈ V₀)] (s : V → ℝ≥0∞) (R : V) :
    (G.killedRegion V₀).generatingMap Q s R =
      G.generatingMap Q (fun S => if S ∈ V₀ then 1 else s S) R := by
  classical
  rw [generatingMap_apply, generatingMap_apply]
  refine tsum_congr fun p => ?_
  congr 1
  have hmult : (G.killedRegion V₀).mult R p = (G.mult R p).filter (· ∉ V₀) := by
    ext S
    rw [killedRegion_mult_apply, Finsupp.filter_apply]
    by_cases hS : S ∈ V₀ <;> simp only [hS, if_true, if_false, not_true, not_false_iff]
  rw [hmult, Finsupp.prod_filter_index, Finsupp.prod, Finsupp.support_filter, Finset.prod_filter]
  refine Finset.prod_congr rfl fun S _ => ?_
  by_cases hS : S ∈ V₀ <;> simp [hS]

/-- Exchange the two chains. -/
def exchange : Rule → Rule
  | hub => hub
  | start => start
  | chain b n => chain (!b) n

/-- With the references to `o` cut, the two chains have one tree system: exchanging the stop
probabilities exchanges the chains. -/
theorem generatingMap_killedRegion_exchange (e : Bool → ℕ → ℝ≥0∞) (s : Rule → ℝ≥0∞) (R : Rule) :
    (twoChains.killedRegion core).generatingMap (row fun b => e !b) (fun S => s (exchange S)) R =
      (twoChains.killedRegion core).generatingMap (row e) s (exchange R) := by
  classical
  rw [generatingMap_killedRegion, generatingMap_killedRegion]
  rcases R with _ | _ | ⟨b, n⟩
  · rw [exchange, generatingMap_hub, generatingMap_hub]
  · rw [exchange, generatingMap_start, generatingMap_start, add_comm]
    simp [exchange]
  · cases b
    · change _ = twoChains.generatingMap _ _ (chain true n)
      rw [generatingMap_chain_false, generatingMap_chain_true]
      simp [exchange]
    · change _ = twoChains.generatingMap _ _ (chain false n)
      rw [generatingMap_chain_false, generatingMap_chain_true]
      simp [exchange]

theorem rowMass_exchange_le (e : Bool → ℕ → ℝ≥0∞) (R : Rule) :
    twoChains.rowMass (row fun b => e !b) core R ≤ twoChains.rowMass (row e) core (exchange R) := by
  rw [rowMass_eq_extinctionVector, rowMass_eq_extinctionVector]
  refine extinctionVector_le_of_generatingMap_le
    (s := fun S => (twoChains.killedRegion core).extinctionVector (row e) (exchange S))
    (fun S => ?_) R
  rw [generatingMap_killedRegion_exchange, generatingMap_extinctionVector]

/-- **Exchanging the stop probabilities of the chains keeps the row mass** at the dead rule `o` and
at the start. Here, on the skeleton with two chains, the rows are those at stop probabilities `e`
along the chains, and the row mass is read at the core rule set of `o` and the start. -/
theorem rowMass_exchange (e : Bool → ℕ → ℝ≥0∞) (R : core) :
    twoChains.rowMass (row fun b => e !b) core R = twoChains.rowMass (row e) core R := by
  have hR : exchange R = R := by
    obtain ⟨R, rfl | hR⟩ := R
    · rfl
    · obtain rfl : R = start := hR
      rfl
  refine le_antisymm (by simpa only [hR] using rowMass_exchange_le e R) ?_
  simpa only [hR, Bool.not_not] using rowMass_exchange_le (fun b => e !b) R

/-! ### Two fates -/

/-- The stop probability `2^{−(n+2)}`. -/
def fastStop (n : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (n + 2)

/-- The stop probabilities: `2^{−(n+2)}` along the first chain and `1/(n+2)` along the second. -/
def stop : Bool → ℕ → ℝ≥0∞
  | true => fastStop
  | false => fun n => ((n + 2 : ℕ) : ℝ≥0∞)⁻¹

theorem fastStop_le_stop_false (n : ℕ) : fastStop n ≤ stop false n := by
  change (2 : ℝ≥0∞)⁻¹ ^ (n + 2) ≤ ((n + 2 : ℕ) : ℝ≥0∞)⁻¹
  rw [← ENNReal.inv_pow]
  refine ENNReal.inv_le_inv.2 ?_
  exact_mod_cast (Nat.lt_two_pow_self (n := n + 2)).le

theorem stop_false_le_half (n : ℕ) : stop false n ≤ 2⁻¹ := by
  refine ENNReal.inv_le_inv.2 ?_
  exact_mod_cast Nat.le_add_left 2 n

theorem stop_false_lt_one (n : ℕ) : stop false n < 1 :=
  (stop_false_le_half n).trans_lt (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)

theorem stop_le_stop_false : ∀ b n, stop b n ≤ stop false n
  | true, n => fastStop_le_stop_false n
  | false, _ => le_rfl

theorem stop_lt_one (b : Bool) (n : ℕ) : stop b n < 1 :=
  (stop_le_stop_false b n).trans_lt (stop_false_lt_one n)

theorem stop_pos : ∀ b n, 0 < stop b n
  | true, _ => ENNReal.pow_pos (by simp) _
  | false, _ => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)

/-- **The law under which the first chain may go on for ever**: stop probabilities `2^{−(n+2)}`
along it and `1/(n+2)` along the second. -/
def fastLaw : twoChains.ProperLaw := chainLaw stop stop_lt_one

/-- **The law under which the first chain stops almost surely**: stop probabilities `1/(n+2)` along
it and `2^{−(n+2)}` along the second. -/
def slowLaw : twoChains.ProperLaw := chainLaw (fun b => stop !b) fun b => stop_lt_one !b

/-- A bound on the probability of finitely many visits to `o` under `fastLaw`. -/
def fastBound : Rule → ℝ≥0∞
  | hub => 1
  | start => 2⁻¹ + 2⁻¹ * (2⁻¹ + 2⁻¹ * 2⁻¹)
  | chain true n => 2⁻¹ + 2⁻¹ ^ (n + 2)
  | chain false _ => 1

/-- **With the first chain free to go on for ever**, the dead rule `o` is met at infinitely many
depths with positive probability from the start. Here, on the skeleton with two chains, the law is
`fastLaw`. -/
theorem localExtinctionProb_fastLaw_lt_one :
    twoChains.localExtinctionProb fastLaw.rows {hub} start < 1 := by
  have hstep : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2) + (1 - 2⁻¹ ^ (n + 2)) *
      (2⁻¹ + 2⁻¹ ^ (n + 1 + 2)) ≤ 2⁻¹ + 2⁻¹ ^ (n + 2) := fun n => by
    have he : (2⁻¹ : ℝ≥0∞) ^ (n + 2) ≤ 1 := (stop_lt_one true n).le
    rw [show n + 1 + 2 = n + 2 + 1 by omega, pow_succ _ (n + 2)]
    generalize (2⁻¹ : ℝ≥0∞) ^ (n + 2) = x at he
    rw [add_comm]
    refine add_le_add ?_ le_rfl
    calc (1 - x) * (2⁻¹ + x * 2⁻¹) = ((1 - x) + (1 - x) * x) * 2⁻¹ := by ring
      _ ≤ ((1 - x) + 1 * x) * 2⁻¹ :=
          mul_le_mul' (add_le_add le_rfl (mul_le_mul' tsub_le_self le_rfl)) le_rfl
      _ = 2⁻¹ := by rw [one_mul, tsub_add_cancel_of_le he, one_mul]
  have hT : twoChains.generatingMap fastLaw.rows fastBound ≤ fastBound := fun v => by
    rw [fastLaw, chainLaw_rows]
    rcases v with _ | _ | ⟨_ | _, n⟩
    · rw [generatingMap_hub, fastBound]
    · rw [generatingMap_start]
      simp [fastBound, pow_two]
    · rw [generatingMap_chain_false, fastBound, fastBound, mul_one,
        add_tsub_cancel_of_le (stop_lt_one false n).le]
    · rw [generatingMap_chain_true, fastBound, fastBound, fastBound, mul_one]
      exact hstep n
  have ha : twoChains.avoidanceVector fastLaw.rows {hub} ≤ fastBound := fun v => by
    have h0 : twoChains.avoidanceVector fastLaw.rows {hub} hub = 0 :=
      avoidanceVector_of_mem _ (Set.mem_singleton hub)
    have hc : ∀ n, twoChains.avoidanceVector fastLaw.rows {hub} (chain true n) ≤
        2⁻¹ ^ (n + 2) := fun n => by
      rw [← avoidanceMap_avoidanceVector fastLaw {hub}, avoidanceMap_apply, if_neg (by simp)]
      conv_lhs => rw [fastLaw, chainLaw_rows]
      rw [generatingMap_chain_true, ← chainLaw_rows stop stop_lt_one, ← fastLaw, h0, mul_zero,
        mul_zero, add_zero]
      exact le_rfl
    rcases v with _ | _ | ⟨_ | _, n⟩
    · rw [h0]; exact zero_le
    · rw [← avoidanceMap_avoidanceVector fastLaw {hub}, avoidanceMap_apply, if_neg (by simp)]
      conv_lhs => rw [fastLaw, chainLaw_rows]
      rw [generatingMap_start, ← chainLaw_rows stop stop_lt_one, ← fastLaw]
      refine add_le_add ((mul_le_mul' le_rfl (avoidanceVector_le_one _ _ _)).trans
        (mul_one _).le) (mul_le_mul' le_rfl ((hc 0).trans ?_))
      rw [zero_add, pow_two]
      exact le_add_self
    · exact avoidanceVector_le_one _ _ _
    · exact (hc n).trans le_add_self
  refine (localExtinctionProb_le_of_generatingMap_le _ _ hT ha start).trans_lt ?_
  have h1 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ < 2⁻¹ := by
    calc (2⁻¹ : ℝ≥0∞) * 2⁻¹ < 2⁻¹ * 1 :=
          ENNReal.mul_lt_mul_right (by simp) (by simp) (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
      _ = 2⁻¹ := mul_one _
  have h2 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ * 2⁻¹ < 1 := by
    rw [← ENNReal.inv_two_add_inv_two]
    exact ENNReal.add_lt_add_left (by simp) h1
  calc fastBound start = 2⁻¹ + 2⁻¹ * (2⁻¹ + 2⁻¹ * 2⁻¹) := rfl
    _ < 2⁻¹ + 2⁻¹ * 1 := ENNReal.add_lt_add_left (by simp)
        (ENNReal.mul_lt_mul_right (by simp) (by simp) h2)
    _ = 1 := by rw [mul_one, ENNReal.inv_two_add_inv_two]

/-- A sequence with values at most one and `s n = 1/(n+2) + (1 − 1/(n+2)) s(n+1)` is one: the chain
that stops with probability `1/(n+2)` stops almost surely. -/
theorem eq_one_of_stop_false {s : ℕ → ℝ≥0∞} (h1 : ∀ n, s n ≤ 1)
    (hs : ∀ n, s n = stop false n + (1 - stop false n) * s (n + 1)) (n : ℕ) : s n = 1 := by
  have hd : ∀ n, 1 - s n = (1 - stop false n) * (1 - s (n + 1)) := fun n => by
    have hne : stop false n ≠ ⊤ := ((stop_false_lt_one n).trans ENNReal.one_lt_top).ne
    conv_lhs => rw [hs n, ← add_tsub_cancel_of_le (stop_false_lt_one n).le]
    rw [ENNReal.add_sub_add_eq_sub_left hne, ENNReal.mul_sub fun _ _ =>
      ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self, mul_one,
      add_tsub_cancel_of_le (stop_false_lt_one n).le]
  have hq : ∀ n, 1 - stop false n = ((n + 1 : ℕ) : ℝ≥0∞) / ((n + 2 : ℕ) : ℝ≥0∞) := fun n => by
    refine le_antisymm ?_ (div_le_one_sub le_rfl)
    refine tsub_le_iff_right.2 ?_
    rw [show stop false n = ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ from rfl, ← one_div, ENNReal.div_add_div_same]
    refine (ENNReal.div_self (by simp) (ENNReal.natCast_ne_top (n + 2))).ge.trans
      (ENNReal.div_le_div_right ?_ _)
    push_cast
    rw [add_assoc, one_add_one_eq_two]
  have hN : ∀ N n : ℕ, 1 - s n ≤ ((n + 1 : ℕ) : ℝ≥0∞) / ((n + N + 1 : ℕ) : ℝ≥0∞) := by
    intro N
    induction N with
    | zero =>
      intro n
      rw [add_zero, ENNReal.div_self (by simp) (ENNReal.natCast_ne_top _)]
      exact tsub_le_self
    | succ N ih =>
      intro n
      rw [hd, hq]
      refine (mul_le_mul' le_rfl (ih (n + 1))).trans (le_of_eq ?_)
      rw [show n + 1 + 1 = n + 2 from rfl, show n + 1 + N + 1 = n + (N + 1) + 1 by omega,
        ← mul_div_assoc, ENNReal.div_mul_cancel (by simp) (ENNReal.natCast_ne_top _)]
  have hlim : Tendsto (fun N : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) / ((n + N + 1 : ℕ) : ℝ≥0∞)) atTop
      (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => ((n + N + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_nat_nhds_top.comp
        (tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ n + N + 1) tendsto_id)
    have h' := ENNReal.Tendsto.const_div (a := ((n + 1 : ℕ) : ℝ≥0∞)) h
      (Or.inr (ENNReal.natCast_ne_top _))
    rwa [ENNReal.div_top] at h'
  exact le_antisymm (h1 n) (tsub_eq_zero_iff_le.1
    (nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim fun N => hN N n)))

/-- **With the first chain stopping almost surely**, the dead rule `o` is met at finitely many
depths almost surely from the start. Here, on the skeleton with two chains, the law is `slowLaw`. -/
theorem localExtinctionProb_slowLaw_eq_one :
    twoChains.localExtinctionProb slowLaw.rows {hub} start = 1 := by
  set x := twoChains.extinctionVector slowLaw.rows with hx
  have hfix : ∀ v, twoChains.generatingMap (row fun b => stop !b) x v = x v := fun v =>
    congrFun (generatingMap_extinctionVector slowLaw.rows) v
  have hhub : x hub = 1 := by rw [← hfix, generatingMap_hub]
  have htrue : x (chain true 0) = 1 := by
    refine eq_one_of_stop_false (s := fun n => x (chain true n))
      (fun n => extinctionVector_le_one slowLaw _) (fun n => ?_) 0
    conv_lhs => rw [← hfix, generatingMap_chain_true, hhub, mul_one]
    rfl
  have h1 : twoChains.localExtinctionProb slowLaw.rows {hub} (chain true 0) = 1 :=
    le_antisymm (localExtinctionProb_le_one _ _ _)
      (htrue.symm.le.trans (extinctionVector_le_localExtinctionProb _ _ _))
  have h2 : twoChains.localExtinctionProb slowLaw.rows {hub} (chain false 0) = 1 := by
    refine localExtinctionProb_singleton_eq_one_of_not_reflTransGen slowLaw fun h => ?_
    have key : ∀ v, Relation.ReflTransGen
        (fun a b => twoChains.meanMatrix slowLaw.rows a b ≠ 0) (chain false 0) v →
        ∃ n, v = chain false n := fun v hv => by
      induction hv with
      | refl => exact ⟨0, rfl⟩
      | tail _ hab ih =>
        obtain ⟨n, rfl⟩ := ih
        exact ⟨n + 1, by
          by_contra hne
          exact hab (meanMatrix_second_chain _ n hne)⟩
    obtain ⟨n, hn⟩ := key hub h
    exact absurd hn (by simp)
  rw [← generatingMap_localExtinctionProb slowLaw {hub}]
  refine (generatingMap_start (fun b => stop !b) _).trans ?_
  rw [h1, h2, mul_one, ENNReal.inv_two_add_inv_two]

/-- **One table, two fates, with two productions at every rule**: the skeleton with two chains is
productive and its rules have two productions each, and the two strictly positive laws `fastLaw` and
`slowLaw` have one matrix `M^{V₀}` of first-entrance means at `V₀ = {o, R}`, `o` the dead rule and
`R` the start, infinite from `R` to `o` and zero elsewhere, and one row mass at `o` and at `R`; from
`R`, the rule `o` is met at infinitely many depths with positive probability under `fastLaw` and at
finitely many depths almost surely under `slowLaw`. -/
theorem one_table_two_fates_of_two_productions :
    twoChains.Productive ∧ (∀ v, Nat.card (twoChains.Production v) = 2) ∧
      IsPositiveLaw fastLaw ∧ IsPositiveLaw slowLaw ∧
      (∀ R S : core, (twoChains.meanMatrix fastLaw.rows).firstEntranceKernel core R S =
        if (R : Rule) = start ∧ (S : Rule) = hub then ⊤ else 0) ∧
      (twoChains.meanMatrix slowLaw.rows).firstEntranceKernel core =
        (twoChains.meanMatrix fastLaw.rows).firstEntranceKernel core ∧
      (∀ R : core, twoChains.rowMass slowLaw.rows core R =
        twoChains.rowMass fastLaw.rows core R) ∧
      twoChains.localExtinctionProb fastLaw.rows {hub} start < 1 ∧
      twoChains.localExtinctionProb slowLaw.rows {hub} start = 1 :=
  ⟨productive_twoChains, fun _ => by simp, isPositiveLaw_chainLaw _ stop_pos,
    isPositiveLaw_chainLaw _ fun b => stop_pos !b,
    firstEntranceKernel_chainLaw (stop_le_stop_false true),
    by
      funext R S
      exact (firstEntranceKernel_chainLaw (e := fun b => stop !b) (stop_le_stop_false false) R
        S).trans
        (firstEntranceKernel_chainLaw (stop_le_stop_false true) R S).symm,
    rowMass_exchange stop, localExtinctionProb_fastLaw_lt_one,
    localExtinctionProb_slowLaw_eq_one⟩

end TwoChainsWitness

end CountableSkeleton

end PricedGrammars

end
