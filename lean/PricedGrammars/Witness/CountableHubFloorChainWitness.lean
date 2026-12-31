/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawClasses
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.LocalSurvival

/-!
# A hub floor whose hub does not reach back

Rules `o = 0` and `R_n = n + 1` with the productions `o → a` and `R_n → ⟨R_{n+1}⟩⟨o⟩ | a`, and the
law `(1 − e_n, e_n)` at `R_n`, `e_n = 2^{−(n+2)}`. Every production has positive probability and
every rule has a terminal production. From `R_n` the first production already writes an `o`-node, so
a derivation from any rule contains an `o`-node with probability at least `3/4`: a hub floor at `o`
with `c = 3/4`. Yet `o` references no rule: its first-return series is zero and it finishes with
probability one, while from `R_0` the chain survives with probability `Π_{n≥0}(1 − e_n)`, between
`1/2` and `21/32`. Almost surely on survival `o` is visited at infinitely many depths: the local
extinction probability at `{o}` equals the finishing probabilities along the chain.

## Main definitions

* `CountableSkeleton.HubFloorChainWitness.hubFloorChain` — the skeleton on `ℕ`.
* `CountableSkeleton.HubFloorChainWitness.stopMass`,
  `CountableSkeleton.HubFloorChainWitness.chainRow`,
  `CountableSkeleton.HubFloorChainWitness.hubFloorLaw` — `e_n`, the real rows, the law.
* `CountableSkeleton.HubFloorChainWitness.passProduct` — the partial products
  `Π_{j<k}(1 − e_{n+j})`.

## Main results

* `CountableSkeleton.HubFloorChainWitness.isPositiveLaw_hubFloorLaw`,
  `CountableSkeleton.HubFloorChainWitness.productive` — strictly positive on a productive skeleton.
* `CountableSkeleton.HubFloorChainWitness.hasHubFloor` — a hub floor at `o` with `c = 3/4`.
* `CountableSkeleton.HubFloorChainWitness.not_refs_zero`,
  `CountableSkeleton.HubFloorChainWitness.firstReturnSeries_zero`,
  `CountableSkeleton.HubFloorChainWitness.extinctionVector_zero` — `o` references nothing,
  `frm_o = 0`, `q(o) = 1`.
* `CountableSkeleton.HubFloorChainWitness.extinctionVector_succ` —
  `q(R_n) = 1 − ⨅_k Π_{j<k}(1 − e_{n+j})`;
  `CountableSkeleton.HubFloorChainWitness.extinctionVector_one_mem` — `11/32 ≤ q(R_0) ≤ 1/2`.
* `CountableSkeleton.HubFloorChainWitness.localExtinctionProb_succ` — `q(R_n, {o}) = q(R_n)`.
* `CountableSkeleton.HubFloorChainWitness.hubFloor_not_reach_back` — the conjunction.

## Modeling decisions

* The hub floor, the avoidance vector and the local extinction probability are those of
  `CountableSkeleton.HasHubFloor`, `CountableSkeleton.avoidanceVector` and
  `CountableSkeleton.localExtinctionProb`; the infinite product is the infimum of its partial
  products.

## Scope

A witness at one law. The charge plays no part.

## Tags

witness, countable skeleton, hub floor, local survival, finishing
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HubFloorChainWitness

/-- **The chain with a dead hub**: rule `0` is the hub `o` with the single production `o → a`;
rule `n + 1` is `R_n` with the productions `⟨R_{n+1}⟩⟨o⟩` and `a`. -/
abbrev hubFloorChain : CountableSkeleton ℕ where
  Production n := match n with
    | 0 => Fin 1
    | _ + 1 => Fin 2
  countable n := match n with
    | 0 => inferInstance
    | _ + 1 => inferInstance
  nonempty n := match n with
    | 0 => inferInstance
    | _ + 1 => inferInstance
  mult n := match n with
    | 0 => fun _ => 0
    | n + 1 => ![Finsupp.single (n + 2) 1 + Finsupp.single 0 1, 0]

/-- The stop probability `e_n = 2^{−(n+2)}` of `R_n`. -/
def stopMass (n : ℕ) : ℝ := (1 / 2) ^ (n + 2)

theorem stopMass_pos (n : ℕ) : 0 < stopMass n := by unfold stopMass; positivity

theorem stopMass_le (n : ℕ) : stopMass n ≤ 1 / 4 := by
  unfold stopMass
  calc (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 4 := by norm_num

/-- The real row `(1 − e_n, e_n)` of `R_n`. -/
def chainRow (n : ℕ) : Fin 2 → ℝ := ![1 - stopMass n, stopMass n]

theorem chainRow_pos (n : ℕ) (p : Fin 2) : 0 < chainRow n p := by
  have h1 := stopMass_pos n
  have h2 := stopMass_le n
  fin_cases p
  · change (0 : ℝ) < 1 - stopMass n; linarith
  · exact h1

/-- **The law** of the chain with a dead hub: the row `(1 − e_n, e_n)`, `e_n = 2^{−(n+2)}`, on `R_n
→ ⟨R_{n+1}⟩⟨o⟩ | a`, and `o → a` with probability one. -/
def hubFloorLaw : hubFloorChain.ProperLaw where
  productionLaw n := match n with
    | 0 => PMF.pure 0
    | n + 1 => PMF.ofFintype (fun p => ENNReal.ofReal (chainRow n p)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (chainRow_pos n p).le, Fin.sum_univ_two]
        simp [chainRow])

theorem hubFloorLaw_rows_succ (n : ℕ) (p : Fin 2) :
    hubFloorLaw.rows (n + 1) p = ENNReal.ofReal (chainRow n p) := rfl

/-- **Every production of the chain with a dead hub has positive probability under its law.** -/
theorem isPositiveLaw_hubFloorLaw : IsPositiveLaw hubFloorLaw := by
  intro n p
  cases n with
  | zero =>
    change 0 < (PMF.pure (0 : Fin 1)) p
    rw [PMF.pure_apply, if_pos (Subsingleton.elim _ _)]
    exact one_pos
  | succ n => exact ENNReal.ofReal_pos.2 (chainRow_pos n p)

/-- **The chain with a dead hub is productive**: every rule has a terminal production. -/
theorem productive : hubFloorChain.Productive := fun n => by
  cases n with
  | zero => exact IsProductive.step (0 : Fin 1) fun _ h => (h rfl).elim
  | succ n => exact IsProductive.step (1 : Fin 2) fun _ h => (h rfl).elim

/-- **The hub references no rule.** Here the grammar is the chain with a dead hub. -/
theorem not_refs_zero (S : ℕ) : ¬ hubFloorChain.Refs 0 S := fun ⟨_, h⟩ => h rfl

/-! ### The tree system -/

theorem generatingMap_zero (s : ℕ → ℝ≥0∞) :
    hubFloorChain.generatingMap hubFloorLaw.rows s 0 = 1 := by
  rw [generatingMap_apply, tsum_fintype]
  change ∑ p : Fin 1, (PMF.pure (0 : Fin 1)) p * (0 : ℕ →₀ ℕ).prod (fun S k => s S ^ k) = 1
  simp

theorem generatingMap_succ (s : ℕ → ℝ≥0∞) (n : ℕ) :
    hubFloorChain.generatingMap hubFloorLaw.rows s (n + 1) =
      ENNReal.ofReal (1 - stopMass n) * (s (n + 2) * s 0) + ENNReal.ofReal (stopMass n) := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_two, hubFloorLaw_rows_succ,
    hubFloorLaw_rows_succ]
  change ENNReal.ofReal (1 - stopMass n) *
      (Finsupp.single (n + 2) 1 + Finsupp.single 0 1).prod (fun S k => s S ^ k) +
    ENNReal.ofReal (stopMass n) * (0 : ℕ →₀ ℕ).prod (fun S k => s S ^ k) = _
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
    Finsupp.prod_zero_index, pow_one, pow_one, mul_one]

/-- The survival product `Π_{j<k} (1 − e_{n+j})`: the probability that the chain from `R_n`
passes `k` steps. -/
def passProduct (n k : ℕ) : ℝ := ∏ j ∈ Finset.range k, (1 - stopMass (n + j))

theorem passProduct_succ' (n k : ℕ) :
    passProduct n (k + 1) = (1 - stopMass n) * passProduct (n + 1) k := by
  unfold passProduct
  rw [Finset.prod_range_succ', add_zero, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show n + (j + 1) = n + 1 + j by omega]

theorem passProduct_nonneg (n k : ℕ) : 0 ≤ passProduct n k :=
  Finset.prod_nonneg fun j _ => by linarith [stopMass_le (n + j)]

theorem passProduct_le_one (n k : ℕ) : passProduct n k ≤ 1 :=
  Finset.prod_le_one (fun j _ => by linarith [stopMass_le (n + j)])
    fun j _ => by linarith [stopMass_pos (n + j)]

theorem passProduct_antitone (n : ℕ) : Antitone (passProduct n) := by
  refine antitone_nat_of_succ_le fun k => ?_
  unfold passProduct
  rw [Finset.prod_range_succ]
  exact mul_le_of_le_one_right (passProduct_nonneg n k) (by linarith [stopMass_pos (n + k)])

/-- The iterates of the tree system from `0`: `1` at `o`, and `1 − Π_{j≤k} (1 − e_{n+j})` at `R_n`
after `k + 1` steps, `e_n` the stop probability of `R_n`. Here the law is that of the chain with a
dead hub. -/
theorem iterate_succ_zero (k : ℕ) :
    (hubFloorChain.generatingMap hubFloorLaw.rows)^[k + 1] 0 0 = 1 ∧
      ∀ n, (hubFloorChain.generatingMap hubFloorLaw.rows)^[k + 1] 0 (n + 1) =
        ENNReal.ofReal (1 - passProduct n (k + 1)) := by
  induction k with
  | zero =>
    refine ⟨generatingMap_zero _, fun n => ?_⟩
    rw [Function.iterate_one, generatingMap_succ]
    simp [passProduct]
  | succ k ih =>
    refine ⟨by rw [Function.iterate_succ_apply', generatingMap_zero], fun n => ?_⟩
    rw [Function.iterate_succ_apply', generatingMap_succ, ih.1, ih.2 (n + 1), mul_one,
      passProduct_succ' n (k + 1), ← ENNReal.ofReal_mul (by linarith [stopMass_le n]),
      ← ENNReal.ofReal_add (mul_nonneg (by linarith [stopMass_le n])
        (by linarith [passProduct_le_one (n + 1) (k + 1)])) (stopMass_pos n).le]
    congr 1
    ring

/-- **The finishing probability at the hub is one**: `o → a` surely. Here the law is that of the
chain with a dead hub. -/
theorem extinctionVector_zero : hubFloorChain.extinctionVector hubFloorLaw.rows 0 = 1 := by
  refine le_antisymm (extinctionVector_le_one hubFloorLaw 0) ?_
  rw [extinctionVector_apply_eq_iSup]
  exact le_iSup_of_le 1 (iterate_succ_zero 0).1.ge

/-- **The finishing probabilities along the chain**: `q(R_n) = 1 − Π_{j≥0} (1 − e_{n+j})`, the
product read as the infimum of its partial products, `q` the finishing probability and `e_n` the
stop probability of `R_n`. Here the law is that of the chain with a dead hub. -/
theorem extinctionVector_succ (n : ℕ) :
    hubFloorChain.extinctionVector hubFloorLaw.rows (n + 1) =
      ENNReal.ofReal (1 - ⨅ k, passProduct n k) := by
  have hbdd : BddBelow (Set.range (passProduct n)) := ⟨0, by
    rintro _ ⟨k, rfl⟩; exact passProduct_nonneg n k⟩
  have hlim : Tendsto (fun k => passProduct n (k + 1)) atTop (𝓝 (⨅ k, passProduct n k)) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_atTop_ciInf (passProduct_antitone n) hbdd)
  have hmono : Monotone fun k => ENNReal.ofReal (1 - passProduct n (k + 1)) := fun a b hab =>
    ENNReal.ofReal_le_ofReal (by linarith [passProduct_antitone n (by omega : a + 1 ≤ b + 1)])
  have hsup : (⨆ k, ENNReal.ofReal (1 - passProduct n (k + 1))) =
      ENNReal.ofReal (1 - ⨅ k, passProduct n k) :=
    iSup_eq_of_tendsto hmono
      ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hlim))
  rw [extinctionVector_apply_eq_iSup, ← hsup]
  refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun k => ?_)
  · rcases k with _ | k
    · exact zero_le.trans (le_iSup_of_le 0 le_rfl)
    · exact le_iSup_of_le k ((iterate_succ_zero k).2 n).le
  · exact le_iSup_of_le (k + 1) ((iterate_succ_zero k).2 n).ge

theorem half_add_le_passProduct_zero (k : ℕ) : 1 / 2 + (1 / 2) ^ (k + 1) ≤ passProduct 0 k := by
  induction k with
  | zero => simp [passProduct]; norm_num
  | succ k ih =>
    unfold passProduct at ih ⊢
    rw [Finset.prod_range_succ]
    have h1 : stopMass (0 + k) = (1 / 2) ^ (k + 2) := by unfold stopMass; rw [zero_add]
    rw [h1]
    have hp : (0 : ℝ) ≤ (1 / 2) ^ (k + 2) := by positivity
    have hs : ((1 : ℝ) / 2) ^ (k + 1) = 2 * (1 / 2) ^ (k + 2) := by rw [pow_succ _ (k + 1)]; ring
    have hq : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
      have := stopMass_le k; unfold stopMass at this; exact this
    rw [hs] at ih
    rw [show k + 1 + 1 = k + 2 by omega]
    nlinarith

/-- **The chain survives from `R_0`**: `11/32 ≤ q(R_0) ≤ 1/2`, `q(R_0)` the finishing probability
from there. Here the law is that of the chain with a dead hub. -/
theorem extinctionVector_one_mem :
    ENNReal.ofReal (11 / 32) ≤ hubFloorChain.extinctionVector hubFloorLaw.rows 1 ∧
      hubFloorChain.extinctionVector hubFloorLaw.rows 1 ≤ ENNReal.ofReal (1 / 2) := by
  rw [extinctionVector_succ]
  have hbdd : BddBelow (Set.range (passProduct 0)) := ⟨0, by
    rintro _ ⟨k, rfl⟩; exact passProduct_nonneg 0 k⟩
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · have h := ciInf_le hbdd 2
    have h2 : passProduct 0 2 = 21 / 32 := by
      simp [passProduct, Finset.prod_range_succ, stopMass]; norm_num
    linarith
  · have h := le_ciInf fun k => (le_add_of_nonneg_right (by positivity)).trans
      (half_add_le_passProduct_zero k)
    linarith

/-- **The law does not finish**: `q(R_0) < 1`, `q(R_0)` the finishing probability from `R_0`. Here
the law is that of the chain with a dead hub. -/
theorem extinctionVector_one_lt_one : hubFloorChain.extinctionVector hubFloorLaw.rows 1 < 1 :=
  extinctionVector_one_mem.2.trans_lt (by rw [ENNReal.ofReal_lt_one]; norm_num)

/-! ### The hub floor -/

theorem avoidanceVector_succ_le (n : ℕ) :
    hubFloorChain.avoidanceVector hubFloorLaw.rows {0} (n + 1) ≤ ENNReal.ofReal (stopMass n) := by
  unfold avoidanceVector
  rw [iInf_apply]
  refine (iInf_le _ 2).trans_eq ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, avoidanceMap_apply,
    if_neg (by simp), generatingMap_succ]
  simp [avoidanceMap_apply]

/-- **A hub floor `c = 3/4` at `o`**: from every rule an `o`-node appears with probability at least
`3/4`. Here the law is that of the chain with a dead hub. -/
theorem hasHubFloor : hubFloorChain.HasHubFloor hubFloorLaw.rows := by
  refine ⟨0, ENNReal.ofReal (3 / 4), by simp, fun R => ?_⟩
  cases R with
  | zero =>
    rw [avoidanceVector_of_mem _ (Set.mem_singleton 0), add_zero]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  | succ n =>
    calc ENNReal.ofReal (3 / 4) + hubFloorChain.avoidanceVector hubFloorLaw.rows {0} (n + 1)
        ≤ ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) :=
          add_le_add le_rfl ((avoidanceVector_succ_le n).trans
            (ENNReal.ofReal_le_ofReal (stopMass_le n)))
      _ = 1 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- **The hub is visited at infinitely many depths on survival from every `R_n`**: the local
extinction probability at `{o}` equals the finishing probability (the visits themselves:
`ae_infinite_hubGenerations`). Here the law is that of the chain with a dead hub. -/
theorem localExtinctionProb_succ (n : ℕ) :
    hubFloorChain.localExtinctionProb hubFloorLaw.rows {0} (n + 1) =
      hubFloorChain.extinctionVector hubFloorLaw.rows (n + 1) := by
  refine le_antisymm ?_ (extinctionVector_le_localExtinctionProb _ _ _)
  have hav : hubFloorChain.avoidanceVector hubFloorLaw.rows {0} ≤
      hubFloorChain.generatingMap hubFloorLaw.rows 0 := fun R => by
    cases R with
    | zero => rw [avoidanceVector_of_mem _ (Set.mem_singleton 0)]; exact zero_le
    | succ m =>
      refine (avoidanceVector_succ_le m).trans_eq ?_
      rw [generatingMap_succ]
      simp
  rw [localExtinctionProb_eq_iSup, iSup_apply]
  refine iSup_le fun k => ?_
  have h := (hubFloorChain.generatingMap hubFloorLaw.rows).monotone.iterate k hav
  rw [← Function.iterate_succ_apply] at h
  refine (h (n + 1)).trans ?_
  rw [extinctionVector_apply_eq_iSup]
  exact le_iSup (fun k => (hubFloorChain.generatingMap hubFloorLaw.rows)^[k] 0 (n + 1)) (k + 1)

/-! ### The hub dies -/

theorem meanMatrix_zero (S : ℕ) : hubFloorChain.meanMatrix hubFloorLaw.rows 0 S = 0 := by
  rw [meanMatrix_apply, tsum_fintype]
  change ∑ p : Fin 1, hubFloorLaw.rows 0 p * (((0 : ℕ →₀ ℕ) S : ℕ) : ℝ≥0∞) = 0
  simp

/-- **No return to the hub**: the first-return series at `o` is zero. Here the law is that of the
chain with a dead hub. -/
theorem firstReturnSeries_zero :
    (hubFloorChain.meanMatrix hubFloorLaw.rows).firstReturnSeries 0 = 0 := by
  ext n
  rcases n with _ | n
  · exact NonnegKernel.coeff_zero_firstPassageSeries _ _ _
  · rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_succ_firstPassageSeries, map_zero]
    rcases n with _ | n
    · rw [pow_zero, one_mul, meanMatrix_zero]
    · rw [pow_succ', mul_assoc, NonnegKernel.mul_apply]
      refine ENNReal.tsum_eq_zero.2 fun j => ?_
      by_cases hj : j ∈ ({0} : Set ℕ)
      · rw [NonnegKernel.taboo_apply_of_mem _ hj, zero_mul]
      · rw [NonnegKernel.taboo_apply_of_notMem _ hj, meanMatrix_zero, zero_mul]

/-- **The hub floor without reach back to the hub**: a hub floor `c = 3/4` at `o`, the hub
references no rule and has first-return series zero and finishing probability one, yet from `R_0`
the law of the chain with a dead hub survives with positive probability and, almost surely on
survival, visits `o` at infinitely many depths. -/
theorem hubFloor_not_reach_back :
    hubFloorChain.HasHubFloor hubFloorLaw.rows ∧ (∀ S, ¬ hubFloorChain.Refs 0 S) ∧
      (hubFloorChain.meanMatrix hubFloorLaw.rows).firstReturnSeries 0 = 0 ∧
      hubFloorChain.extinctionVector hubFloorLaw.rows 0 = 1 ∧
      hubFloorChain.extinctionVector hubFloorLaw.rows 1 < 1 ∧
      hubFloorChain.localExtinctionProb hubFloorLaw.rows {0} 1 =
        hubFloorChain.extinctionVector hubFloorLaw.rows 1 :=
  ⟨hasHubFloor, not_refs_zero, firstReturnSeries_zero, extinctionVector_zero,
    extinctionVector_one_lt_one, localExtinctionProb_succ 0⟩

end HubFloorChainWitness

end CountableSkeleton

end PricedGrammars
