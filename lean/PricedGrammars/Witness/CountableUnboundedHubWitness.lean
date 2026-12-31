/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Countable.ComponentLocalExtinction

/-!
# A hub in mean without a hub floor

Rules `o = 0` and `R_k = k − 1` (`k ≥ 2`) with the productions `o → ⟨o⟩ | a` and
`R_k → ⟨o⟩^k | a`, and the law `(1/2, 1/2)` at `o`, `(1/k, 1 − 1/k)` at `R_k`. Every production
has positive probability. In mean `o` is a hub at one step: `M(R_k, o) = k·(1/k) = 1` and
`M(o, o) = 1/2`, so the Doeblin condition holds at the point mass at `o` with `n = 1`,
`c = 1/2`. Yet a derivation from `R_k` contains an `o`-node only when its root draws `⟨o⟩^k`,
with probability `1/k`: the probability of no `o`-node is `1 − 1/k`, which tends to one, and no
other rule is reachable from `o`. So the law has no hub floor at any rule: the number of
references per production is unbounded.

## Main definitions

* `CountableSkeleton.UnboundedHubWitness.unboundedHub` — the skeleton on `ℕ`, productions `Fin 2`.
* `CountableSkeleton.UnboundedHubWitness.unboundedHubRow`,
  `CountableSkeleton.UnboundedHubWitness.unboundedHubLaw` — the real rows and the law.

## Main results

* `CountableSkeleton.UnboundedHubWitness.isPositiveLaw_unboundedHubLaw` — strictly positive.
* `CountableSkeleton.UnboundedHubWitness.isHub` — `o` is a hub of the mean matrix with `n = 1`,
  `c = 1/2` (the Doeblin condition at the point mass at `o`).
* `CountableSkeleton.UnboundedHubWitness.avoidanceVector_succ` — the probability of no `o`-node
  from `R_k` is `1 − 1/k`.
* `CountableSkeleton.UnboundedHubWitness.not_hasHubFloor` — no hub floor at any rule.
* `CountableSkeleton.UnboundedHubWitness.not_hasBoundedRefs` — the number of references per
  production is unbounded.

## Modeling decisions

* Rule `j + 1` is `R_{j+2}`; the hub floor is `CountableSkeleton.HasHubFloor`, through the
  avoidance vector.

## Scope

A witness at one law; irreducibility and a bounded Perron vector are not claimed.

## Tags

witness, countable skeleton, hub, Doeblin, hub floor, unboundedly many references per production
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace UnboundedHubWitness

/-- **The hub with unboundedly many references per production**: rule `0` is `o` with `⟨o⟩ | a`;
rule `j + 1` is `R_{j+2}` with `⟨o⟩^{j+2} | a`. -/
abbrev unboundedHub : CountableSkeleton ℕ where
  Production _ := Fin 2
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n := match n with
    | 0 => ![Finsupp.single 0 1, 0]
    | j + 1 => ![Finsupp.single 0 (j + 2), 0]

/-- The real rows: `(1/2, 1/2)` at `o`, `(1/k, 1 − 1/k)` at `R_k`, `k = j + 2`. -/
def unboundedHubRow : ℕ → Fin 2 → ℝ
  | 0 => ![1 / 2, 1 / 2]
  | j + 1 => ![1 / (j + 2), 1 - 1 / (j + 2)]

theorem unboundedHubRow_pos (n : ℕ) (p : Fin 2) : 0 < unboundedHubRow n p := by
  cases n with
  | zero => fin_cases p <;> norm_num [unboundedHubRow]
  | succ j =>
    have h : (1 : ℝ) / (j + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    fin_cases p
    · change (0 : ℝ) < 1 / (j + 2); positivity
    · change (0 : ℝ) < 1 - 1 / (j + 2); linarith

theorem sum_unboundedHubRow (n : ℕ) : ∑ p, unboundedHubRow n p = 1 := by
  cases n with
  | zero => norm_num [unboundedHubRow, Fin.sum_univ_two]
  | succ j => simp [unboundedHubRow, Fin.sum_univ_two]

/-- **The law** on the unbounded hub with the rows `unboundedHubRow`. -/
def unboundedHubLaw : unboundedHub.ProperLaw where
  productionLaw n := PMF.ofFintype (fun p => ENNReal.ofReal (unboundedHubRow n p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (unboundedHubRow_pos n p).le,
      sum_unboundedHubRow n, ENNReal.ofReal_one])

theorem unboundedHubLaw_rows (n : ℕ) (p : Fin 2) :
    unboundedHubLaw.rows n p = ENNReal.ofReal (unboundedHubRow n p) := rfl

/-- **Every production has positive probability** under the law of the unbounded hub. -/
theorem isPositiveLaw_unboundedHubLaw : IsPositiveLaw unboundedHubLaw := fun n p =>
  ENNReal.ofReal_pos.2 (unboundedHubRow_pos n p)

/-! ### The hub in mean -/

theorem meanMatrix_zero_zero : unboundedHub.meanMatrix unboundedHubLaw.rows 0 0 = 2⁻¹ := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_two, unboundedHubLaw_rows,
    unboundedHubLaw_rows]
  change ENNReal.ofReal (1 / 2) * ((Finsupp.single 0 1 0 : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (1 / 2) * (((0 : ℕ →₀ ℕ) 0 : ℕ) : ℝ≥0∞) = _
  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  simp

theorem meanMatrix_succ_zero (j : ℕ) :
    unboundedHub.meanMatrix unboundedHubLaw.rows (j + 1) 0 = 1 := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_two, unboundedHubLaw_rows,
    unboundedHubLaw_rows]
  change ENNReal.ofReal (1 / (j + 2)) * ((Finsupp.single 0 (j + 2) 0 : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (1 - 1 / (j + 2)) * (((0 : ℕ →₀ ℕ) 0 : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  push_cast
  field_simp

/-- **`o` is a hub in mean** at one step with `c = 1/2`: `M(R, o) ≥ 1/2` at every rule, under the
law of the unbounded hub. -/
theorem isHub : unboundedHub.IsHub unboundedHubLaw.rows 1 0 2⁻¹ := by
  rw [IsHub, NonnegKernel.isDoeblin_pure_iff]
  refine ⟨le_rfl, by simp, fun i => ?_⟩
  rw [pow_one]
  cases i with
  | zero => rw [meanMatrix_zero_zero]
  | succ j => rw [meanMatrix_succ_zero]; exact ENNReal.inv_le_one.2 one_le_two

/-! ### No hub floor -/

theorem generatingMap_succ (s : ℕ → ℝ≥0∞) (j : ℕ) :
    unboundedHub.generatingMap unboundedHubLaw.rows s (j + 1) =
      ENNReal.ofReal (1 / (j + 2)) * s 0 ^ (j + 2) + ENNReal.ofReal (1 - 1 / (j + 2)) := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_two, unboundedHubLaw_rows,
    unboundedHubLaw_rows]
  change ENNReal.ofReal (1 / (j + 2)) * (Finsupp.single 0 (j + 2)).prod (fun S k => s S ^ k) +
    ENNReal.ofReal (1 - 1 / (j + 2)) * (0 : ℕ →₀ ℕ).prod (fun S k => s S ^ k) = _
  rw [Finsupp.prod_single_index (by simp), Finsupp.prod_zero_index, mul_one]

/-- **The avoidance vector at `R_k` is at least `1 − 1/k`**: under the law of the unbounded hub, a
lower bound on the probability of no `o`-node from `R_k`. -/
theorem le_avoidanceVector (j : ℕ) :
    ENNReal.ofReal (1 - 1 / (j + 2)) ≤
      unboundedHub.avoidanceVector unboundedHubLaw.rows {0} (j + 1) := by
  set v : ℕ → ℝ≥0∞ := fun n => match n with
    | 0 => 0
    | j + 1 => ENNReal.ofReal (1 - 1 / (j + 2)) with hv
  have hfix : unboundedHub.avoidanceMap unboundedHubLaw.rows {0} v = v := by
    funext n
    rw [avoidanceMap_apply]
    cases n with
    | zero => simp [hv]
    | succ j =>
      rw [if_neg (by simp), generatingMap_succ]
      simp [hv]
  have hle : ∀ k, v ≤ (unboundedHub.avoidanceMap unboundedHubLaw.rows {0})^[k] 1 := by
    intro k
    induction k with
    | zero =>
      intro n
      cases n with
      | zero => exact zero_le
      | succ j =>
        have : (0 : ℝ) ≤ 1 / (j + 2) := by positivity
        exact ENNReal.ofReal_le_one.2 (by linarith)
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hfix]
      exact (unboundedHub.avoidanceMap unboundedHubLaw.rows {0}).monotone ih
  unfold avoidanceVector
  rw [iInf_apply]
  exact le_iInf fun k => hle k (j + 1)

/-- **No `o`-node from `R_k` with probability `1 − 1/k`** under the law of the unbounded hub. -/
theorem avoidanceVector_succ (j : ℕ) :
    unboundedHub.avoidanceVector unboundedHubLaw.rows {0} (j + 1) =
      ENNReal.ofReal (1 - 1 / (j + 2)) := by
  refine le_antisymm ?_ (le_avoidanceVector j)
  unfold avoidanceVector
  rw [iInf_apply]
  refine (iInf_le _ 2).trans_eq ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, avoidanceMap_apply, if_neg (by simp),
    generatingMap_succ]
  simp [avoidanceMap_apply]

theorem reach_zero {S : ℕ} (h : unboundedHub.Reach 0 S) : S = 0 := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    subst ih
    obtain ⟨p, hp⟩ := hbc
    fin_cases p
    · by_contra hne
      exact hp (Finsupp.single_eq_of_ne hne)
    · exact (hp rfl).elim

/-- **No hub floor at any rule** under the law of the unbounded hub: at `o` the probability of an
`o`-node from `R_k` is `1/k → 0`; at a rule `R_k` the hub `o` never reaches it. -/
theorem not_hasHubFloor : ¬ unboundedHub.HasHubFloor unboundedHubLaw.rows := by
  rintro ⟨o, c, hc, h⟩
  cases o with
  | zero =>
    have hc' : c ≤ 1 := by
      have := h 0
      rw [avoidanceVector_of_mem _ (Set.mem_singleton 0), add_zero] at this
      exact this
    have hcr : 0 < c.toReal :=
      ENNReal.toReal_pos hc.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hc')
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / c.toReal)
    have h1 := h (j + 1)
    rw [avoidanceVector_succ, ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hc'),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by
        have : (1 : ℝ) / (j + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith), ENNReal.ofReal_le_one] at h1
    have hlt : 1 / ((j : ℝ) + 2) < c.toReal := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hcr] at hj
      nlinarith
    linarith
  | succ m =>
    have h0 := h 0
    rw [avoidanceVector_eq_one_of_not_reach unboundedHubLaw fun hr => by
      have := reach_zero hr; omega] at h0
    exact (ENNReal.lt_add_right ENNReal.one_ne_top hc.ne').not_ge (by rwa [add_comm] at h0)

/-- **The number of references per production is unbounded**: in the unbounded hub `R_k` draws `k`
references to `o`. -/
theorem not_hasBoundedRefs : ¬ unboundedHub.HasBoundedRefs := by
  rintro ⟨bd, h⟩
  have := h (bd + 1) 0
  change ((Finsupp.single 0 (bd + 2) : ℕ →₀ ℕ)).degree ≤ bd at this
  simp at this

end UnboundedHubWitness

end CountableSkeleton

end PricedGrammars
