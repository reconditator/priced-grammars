/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Witness.CountableHubFloorChainWitness
import PricedGrammars.Classical.NonnegKernel.FirstEntranceClass
import PricedGrammars.Classical.NonnegKernel.FirstReturnRadius
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.LocalSurvivalByClass

/-!
# What the finite tables do not decide about local survival at a reducible law: witnesses

Three skeletons beside the criteria of `PricedGrammars.Countable.LocalSurvivalByClass`. On the chain
with a dead hub (`R_n → ⟨R_{n+1}⟩⟨o⟩ | a`, `o → a`) the hub `o` is visited at infinitely many depths
from the chain though no rule has positive local rate. On a rule that stays or stops, the law that
always stays visits its rule at every depth at local rate one. On a chain that hands out references
to a dead rule, two strictly positive laws have one matrix of first-entrance means and one row mass
at the core rule set `{0, 1}`, and differ on whether the dead rule is visited at infinitely many
depths.

## Main definitions

* `CountableSkeleton.LocalSurvivalByClassWitness.stayStop`,
  `CountableSkeleton.LocalSurvivalByClassWitness.stayLaw` — the rule `o → ⟨o⟩ | a` and the law that
  always stays.
* `CountableSkeleton.LocalSurvivalByClassWitness.giftChain` — the rules `0 → a` and
  `n → a | ⟨n + 1⟩⟨0⟩^m` for `n ≥ 1`, with `m` in `0, 1, 2, 4, …`.
* `CountableSkeleton.LocalSurvivalByClassWitness.evenLaw`,
  `CountableSkeleton.LocalSurvivalByClassWitness.fadeLaw` — the two laws on it.

## Main results

* `CountableSkeleton.LocalSurvivalByClassWitness.hasLocalSurvival_not_iff_class` — the chain with a
  dead hub: local survival at `o` from some start, local rate zero at every rule, local rate at
  most one at every rule of every `M^{V₀}`.
* `CountableSkeleton.LocalSurvivalByClassWitness.hubFloorChain_univ` — the same chain at the
  infinite set of all rules: row mass one everywhere, local rates at most one, and local survival
  from a start.
* `CountableSkeleton.LocalSurvivalByClassWitness.stayLaw_not_iff` — a law that is not strictly
  positive on a productive skeleton: `q(o, {o}) = 0` at local rate one.
* `CountableSkeleton.LocalSurvivalByClassWitness.one_table_two_fates` — two strictly positive laws,
  one `M^{V₀}`, one row mass, `q(1, {0}) < 1` under one and `q(1, {0}) = 1` under the other.

## Modeling decisions

* The rows of the two laws are geometric in the size of the gift; the ratio is one half at every
  rule for the even gifts and `2^{−n}` at the rule `n ≥ 1` for the fading ones, so the means from
  the rule `1` to the rule `0` are infinite under both.
* The rule `0` of the chain with gifts has countably many productions, all with no reference.

## Scope

Witnesses at single laws. The charge plays no part.

## Tags

witness, countable skeleton, local survival, first-entrance means, core rule set, reducible
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LocalSurvivalByClassWitness

/-! ### Local survival from another start, no class above rate one -/

open HubFloorChainWitness

/-- A reference of the chain with a dead hub leads to the hub or up. -/
theorem hubFloorChain_refs {R S : ℕ} (h : hubFloorChain.Refs R S) :
    R ≠ 0 ∧ (S = 0 ∨ S = R + 1) := by
  obtain ⟨p, hp⟩ := h
  rcases R with _ | n
  · exact absurd rfl hp
  · refine ⟨n.succ_ne_zero, ?_⟩
    by_contra hS
    rw [not_or] at hS
    refine hp ?_
    change (![Finsupp.single (n + 2) 1 + Finsupp.single 0 1, 0] : Fin 2 → ℕ →₀ ℕ) p S = 0
    fin_cases p
    · simp [Ne.symm hS.1, Ne.symm hS.2]
    · rfl

/-- On the chain with a dead hub, a path of references leads from a rule `R ≠ 0` to the hub or to a
larger rule. -/
theorem hubFloorChain_transGen {R S : ℕ} (h : Relation.TransGen hubFloorChain.Refs R S) :
    R ≠ 0 ∧ (S = 0 ∨ R < S) := by
  induction h with
  | single h => exact ⟨(hubFloorChain_refs h).1, (hubFloorChain_refs h).2.imp id (by omega)⟩
  | tail _ h ih =>
    have := hubFloorChain_refs h
    exact ⟨ih.1, this.2.imp id (by omega)⟩

/-- **The chain with a dead hub has, at the law `hubFloorLaw`, local rate zero at every rule.** -/
theorem localRate_hubFloorChain (R : ℕ) :
    hubFloorChain.localRate hubFloorLaw.rows R = 0 :=
  localRate_eq_zero_of_not_transGen _ fun h => by
    have := hubFloorChain_transGen h
    omega

/-- From `R_0` the hub is visited at infinitely many depths with positive probability. Here the law
is `hubFloorLaw`, on the chain with a dead hub. -/
theorem localExtinctionProb_hubFloorChain_one_lt_one :
    hubFloorChain.localExtinctionProb hubFloorLaw.rows {0} 1 < 1 := by
  rw [localExtinctionProb_succ 0]
  exact extinctionVector_one_lt_one

/-- **Local survival at `o` from some start is not read off the class of `o`**: on the productive
chain with a dead hub, at the strictly positive law `hubFloorLaw`, the rule `o = 0` is visited at
infinitely many depths with positive probability from the rule `1`
(`localExtinctionProb_hubFloorChain_one_lt_one`), while every rule has local rate zero and, at every
set `V₀` of rules, `M^{V₀}` has local rate at most one at every rule of `V₀`. -/
theorem hasLocalSurvival_not_iff_class :
    hubFloorChain.Productive ∧ IsPositiveLaw hubFloorLaw ∧
      hubFloorChain.HasLocalSurvival hubFloorLaw.rows 0 ∧
      (∀ R, hubFloorChain.localRate hubFloorLaw.rows R = 0) ∧
      ∀ (V₀ : Set ℕ) (R : V₀), ((hubFloorChain.meanMatrix hubFloorLaw.rows).firstEntranceKernel
        V₀).convergenceNorm R ≤ 1 :=
  ⟨productive, isPositiveLaw_hubFloorLaw, ⟨1, localExtinctionProb_hubFloorChain_one_lt_one⟩,
    localRate_hubFloorChain, fun V₀ R => by
      rw [NonnegKernel.convergenceNorm_firstEntranceKernel_le_one_iff]
      exact (localRate_hubFloorChain R).le.trans zero_le_one⟩

/-- With every rule in `V₀` a piece is one node: the row mass is one at every rule of every law. -/
theorem rowMass_univ {V : Type*} {G : CountableSkeleton V} (Q : G.ProperLaw) (R : V) :
    G.rowMass Q.rows Set.univ R = 1 := by
  rw [rowMass_eq_extinctionVector, ← generatingMap_extinctionVector, generatingMap_apply]
  refine Eq.trans (tsum_congr fun p => ?_) (Q.tsum_rows R)
  have h0 : (G.killedRegion Set.univ).mult R p = 0 := by
    ext S
    rw [killedRegion_mult_apply, if_pos (Set.mem_univ S)]
    rfl
  rw [h0, Finsupp.prod_zero_index, mul_one]

/-- **The finiteness of `V₀` is needed**: at `V₀` the set of all rules, on the chain with a dead hub
at the law `hubFloorLaw` (productive and strictly positive, `hasLocalSurvival_not_iff_class`), every
row mass is one and `M^{V₀}` has local rate at most one at every rule, while from the rule `1` the
rule `0` is visited at infinitely many depths with positive probability. -/
theorem hubFloorChain_univ :
    (∀ R, hubFloorChain.rowMass hubFloorLaw.rows Set.univ R = 1) ∧
      (∀ R, ((hubFloorChain.meanMatrix hubFloorLaw.rows).firstEntranceKernel
        Set.univ).convergenceNorm R ≤ 1) ∧
      hubFloorChain.localExtinctionProb hubFloorLaw.rows {0} 1 < 1 :=
  ⟨rowMass_univ _, hasLocalSurvival_not_iff_class.2.2.2.2 Set.univ,
    localExtinctionProb_hubFloorChain_one_lt_one⟩

/-! ### A law that gives no mass to the way out -/

/-- **The stay-or-stop rule**, one rule with one stay and one exit: the rule `o` with the
productions `⟨o⟩` (`true`, the stay) and `a` (`false`, the exit). -/
abbrev stayStop : CountableSkeleton Unit where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ p := if p then Finsupp.single () 1 else 0

/-- **The law that always stays**: `⟨o⟩` with probability one. -/
def stayLaw : stayStop.ProperLaw where
  productionLaw _ := PMF.pure true

theorem stayLaw_rows_true : stayLaw.rows () true = 1 := by
  change (PMF.pure true : PMF Bool) true = 1
  simp

theorem stayLaw_rows_false : stayLaw.rows () false = 0 := by
  change (PMF.pure true : PMF Bool) false = 0
  simp

/-- **A law that is not strictly positive is not decided by its local rate**: on the productive
stay-or-stop rule (one stay, one exit), the law that always stays has `M^{{o}}(o, o)` of local rate
one, not above one, and visits `o` at every depth: `q(o, {o}) = 0`. -/
theorem stayLaw_not_iff :
    stayStop.Productive ∧ ¬ IsPositiveLaw stayLaw ∧
      stayStop.localExtinctionProb stayLaw.rows {()} () = 0 ∧
      stayStop.localRate stayLaw.rows () = 1 ∧
      ¬ (stayStop.localExtinctionProb stayLaw.rows {()} () < 1 ↔
        1 < ((stayStop.meanMatrix stayLaw.rows).firstEntranceKernel {()}).convergenceNorm
          ⟨(), rfl⟩) := by
  have hrate : stayStop.localRate stayLaw.rows () = 1 := by
    rw [localRate_eq, NonnegKernel.convergenceNorm_eq_apply_of_subsingleton, meanMatrix_apply,
      tsum_fintype, Fintype.sum_bool, stayLaw_rows_true, stayLaw_rows_false]
    simp
  have hq : stayStop.localExtinctionProb stayLaw.rows {()} () = 0 := by
    refine le_antisymm (localExtinctionProb_le_of_generatingMap_le (z := 0) _ _ (fun R => ?_)
      (fun R => (avoidanceVector_of_mem (R := R) _
        (show R ∈ ({()} : Set Unit) from Subsingleton.elim _ _)).le) ()) zero_le
    rw [generatingMap_apply, tsum_fintype, Fintype.sum_bool, stayLaw_rows_true,
      stayLaw_rows_false]
    simp
  refine ⟨fun R => .step (R := R) false fun S hS => by simp at hS, fun h => ?_, hq, hrate,
    fun h => ?_⟩
  · exact (h () false).ne' stayLaw_rows_false
  · refine not_le.2 (h.1 (by rw [hq]; exact one_pos)) ?_
    rw [NonnegKernel.convergenceNorm_firstEntranceKernel_le_one_iff]
    exact hrate.le

/-! ### One table, two fates -/

/-- The number of references to `0` given at size `k`: none at `0`, `2^k` at `k + 1`. -/
def giftCount : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ k

/-- **The chain with gifts**: the rule `0` ends; the rule `n + 1` ends (production `0`) or passes to
the rule `n + 2` with `giftCount k` references to `0` (production `k + 1`). -/
abbrev giftChain : CountableSkeleton ℕ where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n p := match n, p with
    | 0, _ => 0
    | _ + 1, 0 => 0
    | n + 1, k + 1 => Finsupp.single (n + 2) 1 + Finsupp.single 0 (giftCount k)

theorem inv_two_lt_one : (2⁻¹ : ℝ≥0∞) < 1 := ENNReal.inv_lt_one.2 ENNReal.one_lt_two

/-- The stop probability at the rule `n`. -/
def stopProb (n : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (n + 1)

theorem stopProb_pos (n : ℕ) : 0 < stopProb n := ENNReal.pow_pos (by simp) _

theorem stopProb_lt_one (n : ℕ) : stopProb n < 1 :=
  pow_lt_one₀ zero_le inv_two_lt_one n.succ_ne_zero

/-- The row at the rule `n` with ratio `r`: production `0` has probability `stopProb n` and
production `k + 1` has `(1 − stopProb n)(1 − r)r^k`. For `r ≥ 1` the productions `k + 1` have
probability `0`. -/
def giftRow (r : ℝ≥0∞) (n : ℕ) : ℕ → ℝ≥0∞
  | 0 => stopProb n
  | k + 1 => (1 - stopProb n) * ((1 - r) * r ^ k)

theorem tsum_geometric_mul {r : ℝ≥0∞} (hr : r < 1) : ∑' k, (1 - r) * r ^ k = 1 := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_inv_cancel (tsub_pos_of_lt hr).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)

theorem tsum_giftRow_mul (r : ℝ≥0∞) (n : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑' p, giftRow r n p * f p =
      stopProb n * f 0 + (1 - stopProb n) * ∑' k, (1 - r) * r ^ k * f (k + 1) := by
  rw [tsum_eq_zero_add' ENNReal.summable, ← ENNReal.tsum_mul_left]
  simp only [giftRow, mul_assoc]

theorem tsum_giftRow {r : ℝ≥0∞} (hr : r < 1) (n : ℕ) : ∑' p, giftRow r n p = 1 := by
  have h := tsum_giftRow_mul r n 1
  simp only [Pi.one_apply, mul_one, tsum_geometric_mul hr] at h
  rw [h, add_tsub_cancel_of_le (stopProb_lt_one n).le]

/-- **The law of the chain with gifts** at a ratio below one at each rule. -/
def giftLaw (r : ℕ → ℝ≥0∞) (hr : ∀ n, r n < 1) : giftChain.ProperLaw where
  productionLaw n := ⟨giftRow (r n) n, by
    rw [← tsum_giftRow (hr n) n]; exact ENNReal.summable.hasSum⟩

theorem giftLaw_rows (r : ℕ → ℝ≥0∞) (hr : ∀ n, r n < 1) (n p : ℕ) :
    (giftLaw r hr).rows n p = giftRow (r n) n p := rfl

theorem isPositiveLaw_giftLaw {r : ℕ → ℝ≥0∞} (hr : ∀ n, r n < 1) (h0 : ∀ n, 0 < r n) :
    IsPositiveLaw (giftLaw r hr) := fun n p => by
  change 0 < giftRow (r n) n p
  rcases p with _ | k
  · exact stopProb_pos n
  · exact pos_iff_ne_zero.2 (mul_ne_zero (tsub_pos_of_lt (stopProb_lt_one n)).ne'
      (mul_ne_zero (tsub_pos_of_lt (hr n)).ne' (pow_ne_zero _ (h0 n).ne')))

theorem productive_giftChain : giftChain.Productive := fun n =>
  .step (R := n) (0 : ℕ) fun S hS => by rcases n with _ | n <;> exact absurd rfl hS

theorem generatingMap_giftLaw_zero (r : ℕ → ℝ≥0∞) (hr : ∀ n, r n < 1) (s : ℕ → ℝ≥0∞) :
    giftChain.generatingMap (giftLaw r hr).rows s 0 = 1 := by
  rw [generatingMap_apply]
  refine Eq.trans (tsum_congr fun p => ?_) ((giftLaw r hr).tsum_rows 0)
  change _ * (0 : ℕ →₀ ℕ).prod _ = _
  rw [Finsupp.prod_zero_index, mul_one]

theorem generatingMap_giftLaw_succ (r : ℕ → ℝ≥0∞) (hr : ∀ n, r n < 1) (s : ℕ → ℝ≥0∞) (n : ℕ) :
    giftChain.generatingMap (giftLaw r hr).rows s (n + 1) =
      stopProb (n + 1) + (1 - stopProb (n + 1)) *
        ∑' k, (1 - r (n + 1)) * r (n + 1) ^ k * (s (n + 2) * s 0 ^ giftCount k) := by
  rw [generatingMap_apply]
  refine (tsum_giftRow_mul (r (n + 1)) (n + 1)
    fun p => (giftChain.mult (n + 1) p).prod fun S k => s S ^ k).trans ?_
  congr 1
  · change _ * (0 : ℕ →₀ ℕ).prod _ = _
    rw [Finsupp.prod_zero_index, mul_one]
  · congr 1
    refine tsum_congr fun k => ?_
    congr 1
    change (Finsupp.single (n + 2) 1 + Finsupp.single 0 (giftCount k)).prod _ = _
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun S k => s S ^ k) (pow_zero _),
      Finsupp.prod_single_index (h := fun S k => s S ^ k) (pow_zero _), pow_one]

theorem meanMatrix_giftLaw_zero (r : ℕ → ℝ≥0∞) (hr : ∀ n, r n < 1) (S : ℕ) :
    giftChain.meanMatrix (giftLaw r hr).rows 0 S = 0 := by
  rw [meanMatrix_apply]
  refine ENNReal.tsum_eq_zero.2 fun p => ?_
  change _ * (((0 : ℕ →₀ ℕ) S : ℕ) : ℝ≥0∞) = 0
  simp

theorem meanMatrix_giftLaw_succ (r : ℕ → ℝ≥0∞) (hr : ∀ n, r n < 1) (n S : ℕ) :
    giftChain.meanMatrix (giftLaw r hr).rows (n + 1) S =
      (1 - stopProb (n + 1)) * ∑' k, (1 - r (n + 1)) * r (n + 1) ^ k *
        ((Finsupp.single (n + 2) 1 + Finsupp.single 0 (giftCount k) : ℕ →₀ ℕ) S : ℝ≥0∞) := by
  rw [meanMatrix_apply]
  refine (tsum_giftRow_mul (r (n + 1)) (n + 1)
    fun p => ((giftChain.mult (n + 1) p S : ℕ) : ℝ≥0∞)).trans ?_
  have h0 : ((giftChain.mult (n + 1) 0 S : ℕ) : ℝ≥0∞) = 0 := by
    change (((0 : ℕ →₀ ℕ) S : ℕ) : ℝ≥0∞) = 0
    simp
  rw [h0, mul_zero, zero_add]

/-- The mean number of references on the chain with gifts from a rule `R` to a rule other than `0`
and `R + 1` is zero. Here every ratio is below one. -/
theorem meanMatrix_giftLaw_eq_zero (r : ℕ → ℝ≥0∞) (hr : ∀ n, r n < 1) {R S : ℕ}
    (h0 : S ≠ 0) (h : S ≠ R + 1) : giftChain.meanMatrix (giftLaw r hr).rows R S = 0 := by
  rcases R with _ | n
  · exact meanMatrix_giftLaw_zero r hr S
  · rw [meanMatrix_giftLaw_succ]
    have : ∀ k, (Finsupp.single (n + 2) 1 + Finsupp.single 0 (giftCount k) : ℕ →₀ ℕ) S = 0 :=
      fun k => by simp [Ne.symm h0, Ne.symm h]
    simp [this]

theorem tsum_heavy : ∑' k, (1 - 2⁻¹ : ℝ≥0∞) * 2⁻¹ ^ k * (giftCount k : ℝ≥0∞) = ⊤ := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  have h : ∀ k : ℕ, (1 - 2⁻¹ : ℝ≥0∞) * 2⁻¹ ^ (k + 1) * (giftCount (k + 1) : ℝ≥0∞) = 4⁻¹ := by
    intro k
    have h2 : (2 : ℝ≥0∞) ≠ 0 := by simp
    have h2' : (2 : ℝ≥0∞) ≠ ⊤ := by simp
    simp only [giftCount, Nat.cast_pow, Nat.cast_ofNat]
    rw [ENNReal.one_sub_inv_two, pow_succ', mul_assoc, mul_assoc, ← mul_pow,
      ENNReal.inv_mul_cancel h2 h2', one_pow, mul_one, ← ENNReal.mul_inv (Or.inl h2) (Or.inl h2')]
    norm_num
  simp_rw [h]
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (by simp), add_top]

/-- With ratio one half at the rule `1`, the mean number of references from `1` to `0` is infinite.
Here the law is that of the chain with gifts, with every ratio below one. -/
theorem meanMatrix_giftLaw_one_zero {r : ℕ → ℝ≥0∞} (hr : ∀ n, r n < 1) (h1 : r 1 = 2⁻¹) :
    giftChain.meanMatrix (giftLaw r hr).rows 1 0 = ⊤ := by
  rw [meanMatrix_giftLaw_succ, zero_add, h1]
  have : ∀ k, ((Finsupp.single (0 + 2) 1 + Finsupp.single 0 (giftCount k) : ℕ →₀ ℕ) 0 : ℝ≥0∞) =
      giftCount k := fun k => by simp
  simp_rw [this]
  rw [tsum_heavy, ENNReal.mul_top (tsub_pos_of_lt (stopProb_lt_one 1)).ne']

/-- **The first-entrance means at `{0, 1}`**: infinite from `1` to `0`, zero elsewhere. Here the law
is that of the chain with gifts, with every ratio below one and that at the rule `1` one half. -/
theorem firstEntranceKernel_giftLaw {r : ℕ → ℝ≥0∞} (hr : ∀ n, r n < 1) (h1 : r 1 = 2⁻¹)
    (R S : ({0, 1} : Set ℕ)) :
    (giftChain.meanMatrix (giftLaw r hr).rows).firstEntranceKernel {0, 1} R S =
      if (R : ℕ) = 1 ∧ (S : ℕ) = 0 then ⊤ else 0 := by
  obtain ⟨R, hR⟩ := R
  obtain ⟨S, hS⟩ := S
  rw [NonnegKernel.firstEntranceKernel_eq_add_tsum]
  rcases hR with rfl | hR
  · simp [meanMatrix_giftLaw_zero]
  obtain rfl : R = 1 := hR
  rcases hS with rfl | hS
  · simp [meanMatrix_giftLaw_one_zero hr h1]
  obtain rfl : S = 1 := hS
  have h : ∀ U : ({0, 1}ᶜ : Set ℕ), giftChain.meanMatrix (giftLaw r hr).rows U 1 = 0 := fun U =>
    meanMatrix_giftLaw_eq_zero r hr one_ne_zero fun h => U.2 (Or.inl (by simpa using h.symm))
  simp [h, meanMatrix_giftLaw_eq_zero r hr (R := 1) (S := 1) one_ne_zero (by omega)]

/-- **The row mass at `{0, 1}` does not see the ratios.** Here two laws of the chain with gifts are
compared, each with every ratio below one. -/
theorem rowMass_giftLaw_eq {r r' : ℕ → ℝ≥0∞} (hr : ∀ n, r n < 1) (hr' : ∀ n, r' n < 1) :
    giftChain.rowMass (giftLaw r hr).rows {0, 1} =
      giftChain.rowMass (giftLaw r' hr').rows {0, 1} := by
  have key : ∀ (r : ℕ → ℝ≥0∞) (hr : ∀ n, r n < 1) (s : ℕ → ℝ≥0∞) (n : ℕ),
      (giftChain.killedRegion {0, 1}).generatingMap (giftLaw r hr).rows s n =
        if n = 0 then 1 else stopProb n + (1 - stopProb n) * s (n + 1) := by
    intro r hr s n
    have hmap : (giftChain.killedRegion {0, 1}).generatingMap (giftLaw r hr).rows s n =
        giftChain.generatingMap (giftLaw r hr).rows
          (fun S => if S ∈ ({0, 1} : Set ℕ) then 1 else s S) n := by
      classical
      rw [generatingMap_apply, generatingMap_apply]
      refine tsum_congr fun p => ?_
      congr 1
      have hmult : (giftChain.killedRegion {0, 1}).mult n p =
          (giftChain.mult n p).filter (· ∉ ({0, 1} : Set ℕ)) := by
        ext S
        rw [killedRegion_mult_apply, Finsupp.filter_apply]
        by_cases hS : S ∈ ({0, 1} : Set ℕ) <;> simp only [hS, if_true, if_false, not_true,
          not_false_iff]
      rw [hmult, Finsupp.prod_filter_index, Finsupp.prod, Finsupp.support_filter,
        Finset.prod_filter]
      refine Finset.prod_congr rfl fun S _ => ?_
      by_cases hS : S ∈ ({0, 1} : Set ℕ) <;> simp [hS]
    rw [hmap]
    rcases n with _ | n
    · exact generatingMap_giftLaw_zero r hr _
    · rw [generatingMap_giftLaw_succ, if_neg n.succ_ne_zero]
      simp [ENNReal.tsum_mul_right, tsum_geometric_mul (hr (n + 1))]
  have hgen : (giftChain.killedRegion {0, 1}).generatingMap (giftLaw r hr).rows =
      (giftChain.killedRegion {0, 1}).generatingMap (giftLaw r' hr').rows := by
    ext s n
    rw [key, key]
  rw [rowMass_eq_extinctionVector, rowMass_eq_extinctionVector, extinctionVector, extinctionVector,
    hgen]

/-- **Even gifts**: ratio one half at every rule. -/
def evenLaw : giftChain.ProperLaw := giftLaw (fun _ => 2⁻¹) fun _ => inv_two_lt_one

/-- The fading ratios: one half at the rules `0` and `1`, `2^{−n}` at the rule `n ≥ 1`. -/
def fadeRatio : ℕ → ℝ≥0∞
  | 0 => 2⁻¹
  | n + 1 => 2⁻¹ ^ (n + 1)

theorem fadeRatio_lt_one : ∀ n, fadeRatio n < 1
  | 0 => inv_two_lt_one
  | n + 1 => pow_lt_one₀ zero_le inv_two_lt_one n.succ_ne_zero

theorem fadeRatio_pos : ∀ n, 0 < fadeRatio n
  | 0 => by simp [fadeRatio]
  | n + 1 => ENNReal.pow_pos (by simp) _

/-- **Fading gifts**: the ratios `fadeRatio`. -/
def fadeLaw : giftChain.ProperLaw := giftLaw fadeRatio fadeRatio_lt_one

/-- The supersolution of the chain with even gifts. -/
def evenBound : ℕ → ℝ≥0∞
  | 0 => 1
  | n + 1 => 2⁻¹ + stopProb (n + 1)

theorem add_one_sub_mul_le {e : ℝ≥0∞} (he : e ≤ 1) :
    e + (1 - e) * (2⁻¹ + e * 2⁻¹) ≤ 2⁻¹ + e := by
  rw [add_comm]
  refine add_le_add ?_ le_rfl
  calc (1 - e) * (2⁻¹ + e * 2⁻¹) = ((1 - e) + (1 - e) * e) * 2⁻¹ := by ring
    _ ≤ ((1 - e) + 1 * e) * 2⁻¹ :=
        mul_le_mul' (add_le_add le_rfl (mul_le_mul' tsub_le_self le_rfl)) le_rfl
    _ = 2⁻¹ := by rw [one_mul, tsub_add_cancel_of_le he, one_mul]

/-- **Even gifts reach `0` at infinitely many depths** with positive probability from the rule `1`
of the chain with gifts. -/
theorem localExtinctionProb_evenLaw_lt_one :
    giftChain.localExtinctionProb evenLaw.rows {0} 1 < 1 := by
  have hT : giftChain.generatingMap evenLaw.rows evenBound ≤ evenBound := fun n => by
    rcases n with _ | n
    · exact (generatingMap_giftLaw_zero _ _ _).le
    · rw [evenLaw, generatingMap_giftLaw_succ]
      simp only [evenBound, one_pow, mul_one, ENNReal.tsum_mul_right,
        tsum_geometric_mul inv_two_lt_one, one_mul]
      have h : stopProb (n + 1 + 1) = stopProb (n + 1) * 2⁻¹ := pow_succ _ _
      rw [h]
      exact add_one_sub_mul_le (stopProb_lt_one _).le
  have ha : giftChain.avoidanceVector evenLaw.rows {0} ≤ evenBound := fun n => by
    have h0 : giftChain.avoidanceVector evenLaw.rows {0} 0 = 0 :=
      avoidanceVector_of_mem _ (Set.mem_singleton 0)
    rcases n with _ | n
    · rw [h0]; exact zero_le
    · rw [← avoidanceMap_avoidanceVector evenLaw {0}, avoidanceMap_apply, if_neg (by simp),
        evenLaw, generatingMap_giftLaw_succ, ← evenLaw, h0, add_comm (stopProb (n + 1))]
      change _ ≤ 2⁻¹ + stopProb (n + 1)
      refine add_le_add ?_ le_rfl
      rw [tsum_eq_single 0 fun k hk => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [giftCount, zero_pow (pow_ne_zero k two_ne_zero), mul_zero, mul_zero]]
      calc (1 - stopProb (n + 1)) * ((1 - 2⁻¹) * 2⁻¹ ^ 0 *
            (giftChain.avoidanceVector evenLaw.rows {0} (n + 2) * 0 ^ giftCount 0))
          ≤ 1 * ((1 - 2⁻¹) * 1 * (1 * 1)) := by
            have h1 := avoidanceVector_le_one evenLaw.rows {0} (n + 2)
            have h2 : (0 : ℝ≥0∞) ^ giftCount 0 ≤ 1 := by rw [giftCount, pow_zero]
            rw [pow_zero]
            exact mul_le_mul' tsub_le_self (mul_le_mul' le_rfl (mul_le_mul' h1 h2))
        _ = 2⁻¹ := by rw [one_mul, mul_one, mul_one, mul_one, ENNReal.one_sub_inv_two]
  refine (localExtinctionProb_le_of_generatingMap_le _ _ hT ha 1).trans_lt ?_
  calc evenBound 1 = 2⁻¹ + stopProb 1 := rfl
    _ < 2⁻¹ + 2⁻¹ := by
        refine ENNReal.add_lt_add_left (by simp) ?_
        have h : stopProb 1 = 2⁻¹ * 2⁻¹ := pow_two _
        rw [h]
        calc (2⁻¹ : ℝ≥0∞) * 2⁻¹ < 2⁻¹ * 1 :=
              ENNReal.mul_lt_mul_right (by simp) (by simp) inv_two_lt_one
          _ = 2⁻¹ := mul_one _
    _ = 1 := ENNReal.inv_two_add_inv_two

/-- A bound of the mean number of references to `0` below the rule `n ≠ 1` under fading gifts. At
the rule `1` it is `∞`. -/
def fadeBound : ℕ → ℝ≥0∞
  | 0 => 0
  | 1 => ⊤
  | n + 2 => 2⁻¹ ^ n

theorem meanMatrix_fadeLaw_zero_le (n : ℕ) :
    giftChain.meanMatrix fadeLaw.rows (n + 2) 0 ≤ 2⁻¹ ^ (n + 1) := by
  rw [fadeLaw, meanMatrix_giftLaw_succ]
  have hc : ∀ k, ((Finsupp.single (n + 1 + 2) 1 + Finsupp.single 0 (giftCount k) : ℕ →₀ ℕ) 0 :
      ℝ≥0∞) = giftCount k := fun k => by simp
  simp_rw [hc]
  set r := fadeRatio (n + 1 + 1) with hr
  have h2r : r * 2 ≤ 2⁻¹ := by
    have : r = 2⁻¹ ^ n * 2⁻¹ * 2⁻¹ := by rw [hr, fadeRatio, pow_succ, pow_succ]
    rw [this, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
    exact mul_le_of_le_one_left' (pow_le_one₀ zero_le inv_two_lt_one.le)
  calc (1 - stopProb (n + 1 + 1)) * ∑' k, (1 - r) * r ^ k * (giftCount k : ℝ≥0∞)
      ≤ 1 * ∑' k, r ^ k * (giftCount k : ℝ≥0∞) :=
        mul_le_mul' tsub_le_self (ENNReal.tsum_le_tsum fun k =>
          mul_le_mul' (mul_le_of_le_one_left' tsub_le_self) le_rfl)
    _ = ∑' k, r * (r * 2) ^ k := by
        rw [one_mul, tsum_eq_zero_add' ENNReal.summable]
        simp only [giftCount, Nat.cast_zero, mul_zero, zero_add, Nat.cast_pow, Nat.cast_ofNat]
        exact tsum_congr fun k => by rw [mul_pow]; ring
    _ ≤ ∑' k, r * 2⁻¹ ^ k :=
        ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl (pow_le_pow_left' h2r k)
    _ = r * 2 := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    _ = 2⁻¹ ^ (n + 1) := by
        rw [hr, fadeRatio, pow_succ, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp),
          mul_one]

theorem meanMatrix_fadeLaw_succ_le (n : ℕ) :
    giftChain.meanMatrix fadeLaw.rows (n + 1) (n + 2) ≤ 1 := by
  rw [fadeLaw, meanMatrix_giftLaw_succ]
  have hc : ∀ k, ((Finsupp.single (n + 2) 1 + Finsupp.single 0 (giftCount k) : ℕ →₀ ℕ) (n + 2) :
      ℝ≥0∞) = 1 := fun k => by simp
  simp_rw [hc, mul_one]
  rw [tsum_geometric_mul (fadeRatio_lt_one _), mul_one]
  exact tsub_le_self

/-- Under fading gifts on the chain with gifts the pieces at the rules other than `1`, cut at `0`,
have finitely many leaves almost surely. -/
theorem infiniteLeafUnfinishedMass_fadeLaw {n : ℕ} (hn : n ≠ 1) :
    giftChain.infiniteLeafUnfinishedMass fadeLaw.rows {0} n = 0 := by
  refine infiniteLeafUnfinishedMass_eq_zero fadeLaw {0} (ne_top_of_le_ne_top ?_
    (NonnegKernel.potential_le_of_le _ (y := fadeBound) (fun S => ?_) n))
  · rcases n with _ | _ | n
    · exact ENNReal.zero_ne_top
    · exact absurd rfl hn
    · exact ENNReal.pow_ne_top (by simp)
  · set M := giftChain.meanMatrix fadeLaw.rows with hM
    have hd : (M • ({0} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞)) S = M S 0 := by
      rw [NonnegKernel.smul_apply, tsum_eq_single 0 fun U hU => by simp [hU]]
      simp
    rw [Pi.add_apply, hd]
    rcases S with _ | _ | S
    · have h0 : ∀ U, M 0 U = 0 := meanMatrix_giftLaw_zero _ _
      have hL : (M.taboo {0} • fadeBound) 0 = 0 := by
        rw [NonnegKernel.smul_apply]
        refine ENNReal.tsum_eq_zero.2 fun U => ?_
        rw [le_antisymm ((NonnegKernel.taboo_le M {0} 0 U).trans (h0 U).le) zero_le, zero_mul]
      rw [h0, hL, add_zero]
      exact zero_le
    · exact le_top
    · have hL : (M.taboo {0} • fadeBound) (S + 2) ≤ 2⁻¹ ^ (S + 1) := by
        rw [NonnegKernel.smul_apply, tsum_eq_single (S + 3) fun U hU => ?_]
        · calc M.taboo {0} (S + 2) (S + 3) * fadeBound (S + 3) ≤ 1 * 2⁻¹ ^ (S + 1) :=
                mul_le_mul' ((NonnegKernel.taboo_le M {0} _ _).trans
                  (meanMatrix_fadeLaw_succ_le (S + 1))) le_rfl
            _ = 2⁻¹ ^ (S + 1) := one_mul _
        · by_cases hU0 : U = 0
          · rw [hU0, NonnegKernel.taboo_apply_of_mem M (Set.mem_singleton 0), zero_mul]
          · rw [NonnegKernel.taboo_apply_of_notMem M (by simpa using hU0), hM, fadeLaw,
              meanMatrix_giftLaw_eq_zero _ _ hU0 hU, zero_mul]
      calc M (S + 2) 0 + (M.taboo {0} • fadeBound) (S + 2) ≤ 2⁻¹ ^ (S + 1) + 2⁻¹ ^ (S + 1) :=
            add_le_add (meanMatrix_fadeLaw_zero_le S) hL
        _ = 2⁻¹ ^ S := by rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- The rule `0` of the chain with gifts references no rule. -/
theorem not_refs_giftChain_zero (S : ℕ) : ¬ giftChain.Refs 0 S := fun ⟨_, h⟩ => h rfl

/-- **Fading gifts reach `0` at finitely many depths almost surely** from the rule `1` of the chain
with gifts. -/
theorem localExtinctionProb_fadeLaw_eq_one :
    giftChain.localExtinctionProb fadeLaw.rows {0} 1 = 1 := by
  have hfix := generatingMap_localExtinctionProb fadeLaw {0}
  have h0 : giftChain.localExtinctionProb fadeLaw.rows {0} 0 = 1 := by
    rw [← hfix]; exact generatingMap_giftLaw_zero _ _ _
  have hq : ∀ R, 0 < giftChain.extinctionVector fadeLaw.rows R := fun R =>
    extinctionVector_pos (fun R p => (isPositiveLaw_giftLaw fadeRatio_lt_one fadeRatio_pos
      R p).ne') (productive_giftChain R)
  have h2 : giftChain.localExtinctionProb fadeLaw.rows {0} 2 = 1 := by
    refine (localExtinctionProb_singleton_eq_one_iff_core hq (Set.finite_singleton 0)
      (Set.mem_singleton 0) (fun S hS => ?_) 2).2
      ⟨infiniteLeafUnfinishedMass_fadeLaw (by omega), ?_⟩
    · rw [Set.mem_singleton_iff.1 hS]
    · rintro ⟨S, rfl⟩ _
      refine ⟨infiniteLeafUnfinishedMass_fadeLaw (n := 0) zero_ne_one, ?_⟩
      rw [NonnegKernel.convergenceNorm_firstEntranceKernel_le_one_iff, ← localRate_eq,
        localRate_eq_zero_of_not_transGen]
      · exact zero_le_one
      · intro h
        obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.1 h
        exact not_refs_giftChain_zero b hb
  rw [← hfix, fadeLaw, generatingMap_giftLaw_succ, ← fadeLaw, h0, h2]
  simp only [one_pow, mul_one, tsum_geometric_mul (fadeRatio_lt_one _)]
  exact add_tsub_cancel_of_le (stopProb_lt_one _).le

/-- **One table, two fates**: on the productive chain with gifts, two strictly positive laws, the
even gifts and the fading gifts, have one matrix `M^{V₀}` at `V₀ = {0, 1}`, infinite from `1` to `0`
and zero elsewhere, and one row mass at every rule; from the rule `1`, the rule `0` is visited at
infinitely many depths with positive probability under the even gifts and at finitely many depths
almost surely under the fading gifts. So where an infinite entry of `M^{V₀}` leaves its class,
`M^{V₀}` and the row mass do not decide local survival from a start. -/
theorem one_table_two_fates :
    giftChain.Productive ∧ IsPositiveLaw evenLaw ∧ IsPositiveLaw fadeLaw ∧
      (∀ R S : ({0, 1} : Set ℕ),
        (giftChain.meanMatrix evenLaw.rows).firstEntranceKernel {0, 1} R S =
          if (R : ℕ) = 1 ∧ (S : ℕ) = 0 then ⊤ else 0) ∧
      (giftChain.meanMatrix fadeLaw.rows).firstEntranceKernel {0, 1} =
        (giftChain.meanMatrix evenLaw.rows).firstEntranceKernel {0, 1} ∧
      giftChain.rowMass fadeLaw.rows {0, 1} = giftChain.rowMass evenLaw.rows {0, 1} ∧
      giftChain.localExtinctionProb evenLaw.rows {0} 1 < 1 ∧
      giftChain.localExtinctionProb fadeLaw.rows {0} 1 = 1 :=
  ⟨productive_giftChain, isPositiveLaw_giftLaw _ fun _ => by simp,
    isPositiveLaw_giftLaw _ fadeRatio_pos, firstEntranceKernel_giftLaw _ rfl,
    by
      funext R S
      rw [fadeLaw, evenLaw, firstEntranceKernel_giftLaw _ (by simp [fadeRatio]),
        firstEntranceKernel_giftLaw _ rfl],
    rowMass_giftLaw_eq _ _, localExtinctionProb_evenLaw_lt_one,
    localExtinctionProb_fadeLaw_eq_one⟩

end LocalSurvivalByClassWitness

end CountableSkeleton

end PricedGrammars

end
