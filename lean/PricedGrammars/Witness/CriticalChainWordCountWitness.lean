/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.DerivationLaw.BranchingProcess.HelperCount
public import PricedGrammars.Estimation.ProductionBodies
public import PricedGrammars.Witness.LargestDerivationWitness
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import PricedGrammars.Classical.PolynomialSystem.HarrisBackbone
import PricedGrammars.Classical.Probability.DistinctCountPowerBounds
import PricedGrammars.Classical.Probability.PowerTailOccupancy
import PricedGrammars.StructureChange.CriticalYieldCount

/-!
# A witness: more words over one token when a critical class reaches another

At a proper finishing law of spectral radius one in which no critical class reaches another, the
number of distinct words among `N` draws over a one-token alphabet is at most of order `N^{2/3}`
(`PricedGrammars.Skeleton.BodyAssignment.exists_distinctCount_yield_le_rpow_of_unit`). This module
shows that the hypothesis on the critical classes cannot be dropped. Take `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a`,
`C → ⟨C⟩⟨C⟩ | a` over the one token `a`, at `(1/2, 1/4, 1/4)` and `(1/2, 1/2)`, where the critical
class `{A}` reaches the critical class `{C}`. From `A` the number of distinct words among `N` draws
is of order `N^{4/5}`.

A word is its length, the number of terminal productions of the derivation. The probability
that the length exceeds `n` is of order `n^{-1/4}`, as for the size. The probability that it equals
`n` is at most a multiple of `n^{-5/4}`; this is read off the two quadratic equations of the
generating functions of the length. So half of the draws longer than a multiple of `N^{4/5}` have a
word that no other draw has.

## Main definitions

* `PricedGrammars.CriticalChainWordCountWitness.leafMark` — the number of tokens of each production.
* `PricedGrammars.CriticalChainWordCountWitness.leafBodies` — the bodies `⟨A⟩⟨A⟩`, `⟨C⟩`, `a` and
  `⟨C⟩⟨C⟩`, `a`.
* `PricedGrammars.CriticalChainWordCountWitness.HasLeafWords` — a body assignment whose bodies read
  so.

## Main results

* `PricedGrammars.CriticalChainWordCountWitness.length_yield_eq_emittedCount` — the length of the
  word is the number of terminal productions.
* `PricedGrammars.CriticalChainWordCountWitness.coeff_le_sum_of_quadratic` — the coefficient
  inequality `(n + 1)(n + 2) a_{n+2} ≤ (5/4) Σ_{k ≤ n} (k + 1) a_{k+1}` for the pair of quadratic
  equations.
* `PricedGrammars.CriticalChainWordCountWitness.exists_measureReal_emittedCount_eq_mul_rpow_le` —
  the probability that the length is `n` is at most `C n^{-5/4}`.
* `PricedGrammars.CriticalChainWordCountWitness.exists_distinctCount_yield_between_rpow` — the
  number of distinct words lies between `a N^{4/5}` and `b N^{4/5}`, in mean and almost surely.
* `PricedGrammars.CriticalChainWordCountWitness.eventually_mul_rpow_lt_distinctCount_yield` — it
  exceeds every multiple of `N^{2/3}`, in mean and almost surely.

## Modeling decisions

* The grammar, its law, its two critical classes and the reach from `A` to `C` are those of
  `PricedGrammars.CriticalChainWitness`, with `A = 0` and `C = 1`. That every derivation finishes
  and the size tail are `PricedGrammars.LargestDerivationWitness`'s.
* The one-token alphabet is the token type `Unit`. The statements hold for every body assignment
  whose bodies read as above.

## Scope

Two hand-built rules. Nothing is said about a general chain of critical classes, and no limit of the
number of distinct words over `N^{4/5}` is claimed.

## Tags

witness, critical class, one-token alphabet, distinct count, generating function
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Occupancy Filter Topology PowerSeries
open scoped ENNReal

namespace PricedGrammars.CriticalChainWordCountWitness

open Skeleton CriticalChainWitness DerivationLaw LargestDerivationWitness

/-! ### The words -/

/-- The number of tokens of each production of `criticalChain`: one at `A → a` and at `C → a`, none
elsewhere. -/
def leafMark (R : Fin 2) (p : criticalChain.Production R) : ℕ :=
  if p.val = (if R = 0 then 2 else 1) then 1 else 0

/-- **The bodies over one token** on `criticalChain`: `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a` and `C → ⟨C⟩⟨C⟩ | a`.
-/
def leafBodies : criticalChain.BodyAssignment Unit where
  body {R} p := match R, p with
    | 0, ⟨0, h⟩ => ⟨[.ref ⟨0, (⟨0, by decide +revert⟩ : Fin (criticalChain.mult 0 ⟨0, h⟩ 0))⟩,
        .ref ⟨0, (⟨1, by decide +revert⟩ : Fin (criticalChain.mult 0 ⟨0, h⟩ 0))⟩],
        by decide +revert, by decide +revert⟩
    | 0, ⟨1, h⟩ => ⟨[.ref ⟨1, (⟨0, by decide +revert⟩ : Fin (criticalChain.mult 0 ⟨1, h⟩ 1))⟩],
        by decide +revert, by decide +revert⟩
    | 0, ⟨2, h⟩ => ⟨[.token ()], by decide +revert, by decide +revert⟩
    | 1, ⟨0, h⟩ => ⟨[.ref ⟨1, (⟨0, by decide +revert⟩ : Fin (criticalChain.mult 1 ⟨0, h⟩ 1))⟩,
        .ref ⟨1, (⟨1, by decide +revert⟩ : Fin (criticalChain.mult 1 ⟨0, h⟩ 1))⟩],
        by decide +revert, by decide +revert⟩
    | 1, ⟨1, h⟩ => ⟨[.token ()], by decide +revert, by decide +revert⟩

/-- **The body assignment on `criticalChain` reads `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a`, `C → ⟨C⟩⟨C⟩ | a`** over
the one token. -/
def HasLeafWords (β : criticalChain.BodyAssignment Unit) : Prop :=
  (β.body (R := 0) ⟨0, by decide⟩).word = [.ref 0, .ref 0] ∧
  (β.body (R := 0) ⟨1, by decide⟩).word = [.ref 1] ∧
  (β.body (R := 0) ⟨2, by decide⟩).word = [.token ()] ∧
  (β.body (R := 1) ⟨0, by decide⟩).word = [.ref 1, .ref 1] ∧
  (β.body (R := 1) ⟨1, by decide⟩).word = [.token ()]

/-- The bodies `leafBodies` read `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a`, `C → ⟨C⟩⟨C⟩ | a` over the one token. -/
theorem hasLeafWords_leafBodies : HasLeafWords leafBodies := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A body has one position for each token and one for each reference. Here the words of the body
assignment on `criticalChain` are `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a`, `C → ⟨C⟩⟨C⟩ | a` over one token. -/
theorem HasLeafWords.length_items {β : criticalChain.BodyAssignment Unit} (h : HasLeafWords β)
    (R : Fin 2) (p : criticalChain.Production R) : (β.body p).items.length
      = leafMark R p + Fintype.card (Σ S : Fin 2, Fin (criticalChain.mult R p S)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have hlen : ∀ {R : Fin 2} (p : criticalChain.Production R),
      (β.body p).items.length = (β.body p).word.length := fun p => by
    rw [Body.word_eq, List.length_map]
  rw [hlen]
  match R, p with
  | 0, ⟨0, _⟩ => rw [h0]; decide +revert
  | 0, ⟨1, _⟩ => rw [h1]; decide +revert
  | 0, ⟨2, _⟩ => rw [h2]; decide +revert
  | 1, ⟨0, _⟩ => rw [h3]; decide +revert
  | 1, ⟨1, _⟩ => rw [h4]; decide +revert

/-- **The length of the word is the number of terminal productions** of the derivation. Here the
words of the body assignment on `criticalChain` are `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a`, `C → ⟨C⟩⟨C⟩ | a` over
one token. -/
theorem length_yield_eq_emittedCount {β : criticalChain.BodyAssignment Unit}
    (h : HasLeafWords β) {R : Fin 2} (τ : criticalChain.Derivation R) :
    (β.yield τ).length = emittedCount leafMark τ := by
  induction τ with
  | node p ch ih =>
    have h1 := (β.body p).length_fill_add_card fun S i => β.yield (ch S i)
    rw [β.yield_node, emittedCount]
    rw [h.length_items _ p, Finset.sum_congr rfl fun c _ => ih c.1 c.2] at h1
    omega

/-- The number of terminal productions is at most the size. Here the grammar is `criticalChain`. -/
theorem emittedCount_le_nodeCount {R : Fin 2} (τ : criticalChain.Derivation R) :
    emittedCount leafMark τ ≤ nodeCount τ := by
  induction τ with
  | node p ch ih =>
    rw [emittedCount, nodeCount_node]
    refine Nat.add_le_add ?_ (Finset.sum_le_sum fun c _ => ih c.1 c.2)
    have h1 : ∀ (R : Fin 2) (p : criticalChain.Production R), leafMark R p ≤ 1 := by decide
    exact h1 _ p

/-- The size is less than three times the number of terminal productions. Here the grammar is
`criticalChain`. -/
theorem nodeCount_add_le_mul_emittedCount {R : Fin 2} (τ : criticalChain.Derivation R) :
    nodeCount τ + (R.val + 1) ≤ 3 * emittedCount leafMark τ := by
  induction τ with
  | @node R p ch ih =>
    rw [emittedCount, nodeCount_node, mul_add, Finset.mul_sum]
    have h1 := Finset.sum_le_sum
      fun (c : Σ S : Fin 2, Fin (criticalChain.mult R p S)) (_ : c ∈ Finset.univ) => ih c.1 c.2
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∀ (R : Fin 2) (p : criticalChain.Production R), 1 + (R.val + 1) ≤ 3 * leafMark R p
        + ∑ c : Σ S : Fin 2, Fin (criticalChain.mult R p S), (c.1.val + 1) := by decide
    have := h2 R p
    omega

/-! ### The generating functions of the length -/

/-- **The two quadratic equations** of the generating functions `a` of the length from `A` and `c`
of the length from `C`: `2c = c² + X` and `4a = 2a² + c + X`. Here the grammar is `criticalChain`,
the law `criticalChainLaw`, which is proper, and `X` the variable of the generating functions. -/
theorem quadratic_markedLeastSolution (e : criticalChain.IsProperLaw criticalChainLaw) :
    let F := criticalChain.offspringSystem criticalChainLaw e.1
    2 * F.markedLeastSolution leafMark 1 = F.markedLeastSolution leafMark 1 ^ 2 + X ∧
    4 * F.markedLeastSolution leafMark 0 = 2 * F.markedLeastSolution leafMark 0 ^ 2
      + F.markedLeastSolution leafMark 1 + X := by
  intro F
  have hne := F.leastSolution_ne_top (isProbabilistic_offspringSystem e)
  have hfix := F.markedEval_markedLeastSolution_of_ne_top (m := leafMark) hne
  set a := F.markedLeastSolution leafMark 0
  set c := F.markedLeastSolution leafMark 1
  have h0 := (MonotonePolySystem.markedEval_eq_sum_C (F := F) (m := leafMark) X _ 0).symm.trans
    (congrFun hfix 0)
  have h1 := (MonotonePolySystem.markedEval_eq_sum_C (F := F) (m := leafMark) X _ 1).symm.trans
    (congrFun hfix 1)
  have e1 : C (1 / 2 : ℝ) * c ^ 2 + C (1 / 2 : ℝ) * X = c := by
    refine Eq.trans ?_ h1
    refine Eq.trans ?_ (Fin.sum_univ_two _).symm
    simp [F, offspringSystem, criticalChain, criticalChainLaw, leafMark, c]
  have e0 : C (1 / 2 : ℝ) * a ^ 2 + C (1 / 4 : ℝ) * c + C (1 / 4 : ℝ) * X = a := by
    refine Eq.trans ?_ h0
    refine Eq.trans ?_ (Fin.sum_univ_three _).symm
    simp [F, offspringSystem, criticalChain, criticalChainLaw, leafMark, c, a]
  have k2 : (2 : ℝ⟦X⟧) * C (1 / 2 : ℝ) = 1 := by
    rw [← map_ofNat (C (R := ℝ)) 2, ← map_mul]; norm_num
  have k4 : (4 : ℝ⟦X⟧) * C (1 / 4 : ℝ) = 1 := by
    rw [← map_ofNat (C (R := ℝ)) 4, ← map_mul]; norm_num
  constructor
  · linear_combination (-2 : ℝ⟦X⟧) * e1 + (c ^ 2 + X) * k2
  · linear_combination (-4 : ℝ⟦X⟧) * e0 + 2 * a ^ 2 * k2 + (c + X) * k4

/-- **The coefficient inequality of the two quadratic equations.** Let `a`, `c` be power series with
nonnegative coefficients and no constant term, with `2c = c² + X` and `4a = 2a² + c + X`. Then
`(n + 1)(n + 2) a_{n+2} ≤ (5/4) Σ_{k ≤ n} (k + 1) a_{k+1}`: coefficient by coefficient the second
derivative of `a` is at most `5/4` times its first derivative over `1 − X`. -/
theorem coeff_le_sum_of_quadratic {a c : ℝ⟦X⟧} (ha : ∀ n, 0 ≤ coeff n a) (hc : ∀ n, 0 ≤ coeff n c)
    (ha0 : coeff 0 a = 0) (hc0 : coeff 0 c = 0) (heqc : 2 * c = c ^ 2 + X)
    (heqa : 4 * a = 2 * a ^ 2 + c + X) (n : ℕ) :
    ((n : ℝ) + 1) * (n + 2) * coeff (n + 2) a
      ≤ 5 / 4 * ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * coeff (k + 1) a := by
  -- `W = 1 / (1 - c)` and `H = 1 / (1 - a)` have nonnegative coefficients
  have hinv : ∀ {f : ℝ⟦X⟧}, (∀ n, 0 ≤ coeff n f) → coeff 0 f = 0 →
      ∃ u : ℝ⟦X⟧, u * (1 - f) = 1 ∧ ∀ n, 0 ≤ coeff n u := by
    intro f hf hf0
    have hu : (1 - f)⁻¹ * (1 - f) = 1 := PowerSeries.inv_mul_cancel _ (by
      rw [map_sub, ← coeff_zero_eq_constantCoeff_apply f, hf0]; simp)
    refine ⟨(1 - f)⁻¹, hu, fun n => ?_⟩
    have hrec : (1 - f)⁻¹ = 1 + f * (1 - f)⁻¹ := by linear_combination hu
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [hrec, map_add, coeff_mul]
      refine add_nonneg (by rw [coeff_one]; split_ifs <;> simp) (Finset.sum_nonneg fun kl hkl => ?_)
      have hkl' := Finset.HasAntidiagonal.mem_antidiagonal.1 hkl
      rcases Nat.eq_zero_or_pos kl.1 with h | h
      · rw [h, hf0, zero_mul]
      · exact mul_nonneg (hf _) (ih _ (by omega))
  obtain ⟨W, hW, hWn⟩ := hinv hc hc0
  obtain ⟨H, hH, hHn⟩ := hinv ha ha0
  set A := d⁄dX ℝ a with hA
  have hdc : 2 * d⁄dX ℝ c = W := by
    have h := congrArg (d⁄dX ℝ) heqc
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      PowerSeries.derivative_X] at h
    have h2 : d⁄dX ℝ (2 : ℝ⟦X⟧) = 0 := by
      simpa using (d⁄dX ℝ).map_natCast 2
    rw [h2] at h
    simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one] at h
    linear_combination (-2 * d⁄dX ℝ c) * hW + W * h
  have hda : 8 * A = H * (2 + W) := by
    have h := congrArg (d⁄dX ℝ) heqa
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      PowerSeries.derivative_X] at h
    have h2 : d⁄dX ℝ (2 : ℝ⟦X⟧) = 0 := by
      simpa using (d⁄dX ℝ).map_natCast 2
    have h4 : d⁄dX ℝ (4 : ℝ⟦X⟧) = 0 := by
      simpa using (d⁄dX ℝ).map_natCast 4
    rw [h2, h4] at h
    simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one] at h
    linear_combination (-8 * A) * hH + 2 * H * h + H * hdc
  have hdinv : ∀ {f u : ℝ⟦X⟧}, u * (1 - f) = 1 → d⁄dX ℝ u = u ^ 2 * d⁄dX ℝ f := by
    intro f u hu
    have h := congrArg (d⁄dX ℝ) hu
    simp only [Derivation.leibniz, smul_eq_mul, map_sub, Derivation.map_one_eq_zero, zero_sub] at h
    linear_combination (-(d⁄dX ℝ u)) * hu + u * h
  have hda2 : 16 * d⁄dX ℝ A = 2 * H ^ 2 * A * (2 + W) + H * W ^ 3 := by
    have h := congrArg (d⁄dX ℝ) hda
    simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
    have h2 : d⁄dX ℝ (2 : ℝ⟦X⟧) = 0 := by
      simpa using (d⁄dX ℝ).map_natCast 2
    have h8 : d⁄dX ℝ (8 : ℝ⟦X⟧) = 0 := by
      simpa using (d⁄dX ℝ).map_natCast 8
    rw [h2, h8, hdinv hH, hdinv hW] at h
    linear_combination 2 * h + H * W ^ 2 * hdc
  -- `W ^ 2 = 1 / (1 - X)`
  have hWX : W ^ 2 * (1 - X) = 1 := by
    linear_combination (W * (1 - c) + 1) * hW + W ^ 2 * heqc
  have hE : W ^ 2 = PowerSeries.mk 1 := by
    have h1 : (PowerSeries.mk 1 : ℝ⟦X⟧) * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℝ
    linear_combination (PowerSeries.mk 1 : ℝ⟦X⟧) * hWX - W ^ 2 * h1
  -- `H ^ 2` is coefficientwise at most `2 W`
  have hK : ∀ n, 0 ≤ coeff n (2 * W - H ^ 2) := by
    have h1 : H ^ 2 * (1 - c) * (2 - c) = 2 := by
      linear_combination 2 * (H * (1 - a) + 1) * hH + H ^ 2 * heqa - H ^ 2 * heqc
    have h2 : (2 * W - H ^ 2) * X = 2 * c := by
      have h3 : H ^ 2 * (2 - c) = 2 * W := by
        linear_combination (-(H ^ 2 * (2 - c))) * hW + W * h1
      linear_combination (H ^ 2 - 2 * W) * heqc - c * h3 + (2 * c) * hW
    intro n
    rw [← coeff_succ_mul_X, h2, show (2 : ℝ⟦X⟧) * c = c + c by ring, map_add]
    exact add_nonneg (hc _) (hc _)
  have hAn : ∀ n, 0 ≤ coeff n A := fun n => by
    rw [hA, coeff_derivative]
    exact mul_nonneg (ha _) (by positivity)
  have hadd : ∀ {p q : ℝ⟦X⟧}, (∀ n, 0 ≤ coeff n p) → (∀ n, 0 ≤ coeff n q) →
      ∀ n, 0 ≤ coeff n (p + q) := fun hp hq n => by rw [map_add]; exact add_nonneg (hp n) (hq n)
  have h1n : ∀ n, 0 ≤ coeff n (1 : ℝ⟦X⟧) := fun n => by rw [coeff_one]; split_ifs <;> simp
  have h2n : ∀ n, 0 ≤ coeff n (2 : ℝ⟦X⟧) := by
    rw [← one_add_one_eq_two]; exact hadd h1n h1n
  have key : 20 * (W ^ 2 * A) - 16 * d⁄dX ℝ A
      = 2 * (A * ((2 * W - H ^ 2) * (2 + W) + 2 * (2 * (W * (c * W)))) + W ^ 2 * H) := by
    linear_combination (-1 : ℝ⟦X⟧) * hda2 + W ^ 2 * hda + (8 * A * W) * hW
  have hpos : ∀ n, 0 ≤ coeff n (20 * (W ^ 2 * A) - 16 * d⁄dX ℝ A) := by
    rw [key]
    exact coeff_mul_nonneg h2n (hadd (coeff_mul_nonneg hAn (hadd
      (coeff_mul_nonneg hK (hadd h2n hWn)) (coeff_mul_nonneg h2n (coeff_mul_nonneg h2n
        (coeff_mul_nonneg hWn (coeff_mul_nonneg hc hWn))))))
      (coeff_mul_nonneg (coeff_pow_nonneg hWn 2) hHn))
  have h := hpos n
  have hc20 : (20 : ℝ⟦X⟧) = C (20 : ℝ) := (map_ofNat C 20).symm
  have hc16 : (16 : ℝ⟦X⟧) = C (16 : ℝ) := (map_ofNat C 16).symm
  rw [map_sub, hc20, hc16, coeff_C_mul, coeff_C_mul, hE, coeff_derivative, hA,
    coeff_derivative] at h
  have hsum : coeff n ((PowerSeries.mk 1 : ℝ⟦X⟧) * d⁄dX ℝ a)
      = ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * coeff (k + 1) a := by
    rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun k _ => by
      rw [coeff_derivative, coeff_mk]; simp [mul_comm]
  rw [hsum] at h
  push_cast at h
  linarith

/-! ### The probability of one length -/

/-- `Σ_{m ≤ n} (m + 1)^{-1/4} ≤ (4/3) (n + 1)^{3/4}`. -/
theorem sum_rpow_neg_quarter_le (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), ((m : ℝ) + 1) ^ (-(1 / 4) : ℝ)
      ≤ 4 / 3 * ((n : ℝ) + 1) ^ (3 / 4 : ℝ) := by
  induction n with
  | zero => simp; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    set x : ℝ := (n : ℝ) + 1 + 1 with hx
    have hx0 : 0 < x := by positivity
    have h1 : ((n : ℝ) + 1) ^ (3 / 4 : ℝ) ≤ x ^ (3 / 4 : ℝ) - 3 / 4 * x ^ (-(1 / 4) : ℝ) := by
      have h2 := rpow_one_add_le_one_add_mul_self (s := -(1 / x)) (p := 3 / 4)
        (by rw [neg_le_neg_iff, div_le_one hx0, hx]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        (by norm_num) (by norm_num)
      have h3 : (n : ℝ) + 1 = x * (1 + -(1 / x)) := by field_simp; rw [hx]; ring
      have h4 : (0 : ℝ) ≤ 1 + -(1 / x) := by
        have : 1 / x ≤ 1 := by
          rw [div_le_one hx0, hx]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        linarith
      have h5 : x ^ (-(1 / 4) : ℝ) = x ^ (3 / 4 : ℝ) * (1 / x) := by
        rw [show 1 / x = x ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div], ← Real.rpow_add hx0]
        norm_num
      calc ((n : ℝ) + 1) ^ (3 / 4 : ℝ) = x ^ (3 / 4 : ℝ) * (1 + -(1 / x)) ^ (3 / 4 : ℝ) := by
            rw [← Real.mul_rpow hx0.le h4, ← h3]
        _ ≤ x ^ (3 / 4 : ℝ) * (1 + 3 / 4 * -(1 / x)) := by gcongr
        _ = _ := by rw [h5]; ring
    linarith

/-- **The probability of one length.** From `A` the probability that a derivation has exactly `n`
terminal productions is at most a constant times `n^{-5/4}`, the constant the same for every
`n ≥ 1`. Here the grammar is `criticalChain` and the law `criticalChainLaw`. -/
theorem exists_measureReal_emittedCount_eq_mul_rpow_le :
    ∃ C : ℝ, ∀ n : ℕ, (CriticalSize.derivPMFOfConsistent
        (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw)
        mass_criticalChainLaw 0).toMeasure.real {τ | emittedCount leafMark τ = n}
          * (n : ℝ) ^ (5 / 4 : ℝ) ≤ C := by
  set P := (CriticalSize.derivPMFOfConsistent
    (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw)
    mass_criticalChainLaw 0).toMeasure with hP
  set F := criticalChain.offspringSystem criticalChainLaw isProperLaw_criticalChainLaw.1
  set a := F.markedLeastSolution leafMark 0
  set c := F.markedLeastSolution leafMark 1
  have hcoeff : ∀ (R : Fin 2) (n : ℕ), coeff n (F.markedLeastSolution leafMark R)
      = (emittedCountLaw (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw)
        leafMark R n).toReal := fun R n => by
    rw [← mk_toReal_emittedCountLaw_rowsLaw isProperLaw_criticalChainLaw, coeff_mk]
  -- the coefficients of `a` are the probabilities of the lengths
  have hprob : ∀ n, P.real {τ | emittedCount leafMark τ = n} = coeff n a := by
    intro n
    rw [hcoeff, measureReal_def, hP, PMF.toMeasure_apply _ (MeasurableSet.of_discrete),
      emittedCountLaw]
    congr 1
    refine tsum_congr fun τ => ?_
    by_cases h : emittedCount leafMark τ = n <;> simp [h]
  have hzero : ∀ R : Fin 2, coeff 0 (F.markedLeastSolution leafMark R) = 0 := by
    intro R
    rw [hcoeff, emittedCountLaw, ENNReal.tsum_eq_zero.2 fun τ => if_neg fun h => ?_]
    · simp
    · have := nodeCount_add_le_mul_emittedCount τ
      omega
  obtain ⟨hqc, hqa⟩ := quadratic_markedLeastSolution isProperLaw_criticalChainLaw
  have hrec := coeff_le_sum_of_quadratic (a := a) (c := c)
    (fun n => MonotonePolySystem.coeff_markedLeastSolution_nonneg _ _)
    (fun n => MonotonePolySystem.coeff_markedLeastSolution_nonneg _ _) (hzero 0) (hzero 1) hqc hqa
  -- the tail of the length is at most a multiple of `(m + 1)^{-1/4}`
  obtain ⟨B, hB⟩ := tendsto_rpow_mul_measureReal_lt_nodeCount.bddAbove_range
  have hB' : ∀ m : ℕ, (m : ℝ) ^ (1 / 4 : ℝ) * P.real {τ | m < nodeCount τ} ≤ B := fun m =>
    hB ⟨m, rfl⟩
  set D : ℝ := 2 * max B 1 with hD
  have hD0 : 0 < D := by positivity
  have htail : ∀ m : ℕ, P.real {τ | m < emittedCount leafMark τ}
      ≤ D * ((m : ℝ) + 1) ^ (-(1 / 4) : ℝ) := by
    intro m
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have := measureReal_le_one (μ := P) (s := {τ | 0 < emittedCount leafMark τ})
      have h1 : (1 : ℝ) ≤ D := by rw [hD]; linarith [le_max_right B 1]
      simpa using this.trans h1
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h1 : ((m : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 4 : ℝ) := by
        calc ((m : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (2 * m) ^ (1 / 4 : ℝ) := by gcongr; linarith
          _ = 2 ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 2 ^ (1 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := by gcongr <;> norm_num
          _ = _ := by rw [Real.rpow_one]
      have h2 : P.real {τ | m < emittedCount leafMark τ} ≤ P.real {τ | m < nodeCount τ} :=
        measureReal_mono fun τ hτ => lt_of_lt_of_le hτ (emittedCount_le_nodeCount τ)
      calc _ ≤ P.real {τ | m < nodeCount τ} * (2 * (m : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
        _ = 2 * ((m : ℝ) ^ (1 / 4 : ℝ) * P.real {τ | m < nodeCount τ}) := by ring
        _ ≤ 2 * max B 1 := by gcongr; exact (hB' m).trans (le_max_left _ _)
  -- the truncated mean length is at most the sum of the tails
  have hmean : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * coeff (k + 1) a
      ≤ ∑ m ∈ Finset.range (n + 1), P.real {τ | m < emittedCount leafMark τ} := by
    intro n
    have h1 : ∀ k : ℕ, ((k : ℝ) + 1) * coeff (k + 1) a
        = ∑ _m ∈ Finset.range (k + 1), coeff (k + 1) a := fun k => by simp
    simp only [h1]
    rw [Finset.sum_comm' (t' := Finset.range (n + 1)) (s' := fun m => Finset.Ico m (n + 1))
      fun k m => by simp only [Finset.mem_range, Finset.mem_Ico]; omega]
    refine Finset.sum_le_sum fun m _ => ?_
    simp only [← hprob]
    rw [← measureReal_biUnion_finset (fun k _ l _ hkl => Set.disjoint_left.2 fun τ h2 h3 =>
      hkl (Nat.succ_injective (h2.symm.trans h3))) fun _ _ => MeasurableSet.of_discrete]
    refine measureReal_mono fun τ hτ => ?_
    simp only [Set.mem_iUnion, Finset.mem_Ico] at hτ
    obtain ⟨k, ⟨hk, -⟩, h2⟩ := hτ
    exact lt_of_lt_of_eq (Nat.lt_succ_of_le hk) h2.symm
  refine ⟨4 * D, fun n => ?_⟩
  have h1D : 2 ≤ D := by rw [hD]; linarith [le_max_right B 1]
  match n with
  | 0 => simp; linarith
  | 1 =>
    have := measureReal_le_one (μ := P) (s := {τ | emittedCount leafMark τ = 1})
    simp; linarith
  | k + 2 =>
    rw [hprob]
    set x := coeff (k + 2) a
    have hx : 0 ≤ x := MonotonePolySystem.coeff_markedLeastSolution_nonneg _ _
    set y : ℝ := (k : ℝ) + 1 with hy
    have hy1 : 1 ≤ y := by rw [hy]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hy0 : 0 < y := by linarith
    have h2 : y * (y + 1) * x ≤ 5 / 3 * D * y ^ (3 / 4 : ℝ) := by
      calc y * (y + 1) * x = ((k : ℝ) + 1) * (k + 2) * x := by rw [hy]; ring
        _ ≤ 5 / 4 * ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 1) * coeff (j + 1) a := hrec k
        _ ≤ 5 / 4 * ∑ m ∈ Finset.range (k + 1), D * ((m : ℝ) + 1) ^ (-(1 / 4) : ℝ) := by
            exact mul_le_mul_of_nonneg_left
              ((hmean k).trans (Finset.sum_le_sum fun m _ => htail m)) (by norm_num)
        _ ≤ 5 / 4 * (D * (4 / 3 * y ^ (3 / 4 : ℝ))) := by
            rw [← Finset.mul_sum]
            gcongr
            exact sum_rpow_neg_quarter_le k
        _ = _ := by ring
    have h3 : y ^ (3 / 4 : ℝ) * y ^ (1 / 4 : ℝ) = y := by
      rw [← Real.rpow_add hy0]; norm_num
    have h4 : (y + 1) * y ^ (1 / 4 : ℝ) * x ≤ 5 / 3 * D := by
      have hq : 0 < y ^ (3 / 4 : ℝ) := by positivity
      refine le_of_mul_le_mul_left ?_ hq
      calc y ^ (3 / 4 : ℝ) * ((y + 1) * y ^ (1 / 4 : ℝ) * x)
          = y ^ (3 / 4 : ℝ) * y ^ (1 / 4 : ℝ) * (y + 1) * x := by ring
        _ = y * (y + 1) * x := by rw [h3]
        _ ≤ y ^ (3 / 4 : ℝ) * (5 / 3 * D) := h2.trans_eq (mul_comm _ _)
    have h5 : ((k + 2 : ℕ) : ℝ) = y + 1 := by push_cast; rw [hy]; ring
    have h6 : (y + 1) ^ (1 / 4 : ℝ) ≤ 2 * y ^ (1 / 4 : ℝ) := by
      calc (y + 1) ^ (1 / 4 : ℝ) ≤ (2 * y) ^ (1 / 4 : ℝ) := by gcongr; linarith
        _ = 2 ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hy0.le
        _ ≤ 2 ^ (1 : ℝ) * y ^ (1 / 4 : ℝ) := by gcongr <;> norm_num
        _ = _ := by rw [Real.rpow_one]
    rw [h5]
    calc x * (y + 1) ^ (5 / 4 : ℝ) = x * ((y + 1) * (y + 1) ^ (1 / 4 : ℝ)) := by
          rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
      _ ≤ x * ((y + 1) * (2 * y ^ (1 / 4 : ℝ))) := by gcongr
      _ = 2 * ((y + 1) * y ^ (1 / 4 : ℝ) * x) := by ring
      _ ≤ 2 * (5 / 3 * D) := by gcongr
      _ ≤ 4 * D := by linarith

/-! ### The number of distinct words -/

/-- **The order of the number of distinct words when a critical class reaches another.** Over one
token `a`, among `N` independent derivations from `A` in `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a`, `C → ⟨C⟩⟨C⟩ | a`
(`criticalChain`) at the law `criticalChainLaw`, `(1/2, 1/4, 1/4)` and `(1/2, 1/2)`, the number of
distinct words lies, from some `N` on, between `a N^{4/5}` and `b N^{4/5}` for some `a, b > 0`: in
mean, and almost surely. -/
theorem exists_distinctCount_yield_between_rpow {β : criticalChain.BodyAssignment Unit}
    (h : HasLeafWords β) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ᶠ N : ℕ in atTop,
        a * (N : ℝ) ^ (4 / 5 : ℝ) ≤ ∫ ω, ((distinctCount (β.yield ∘ ω) : ℕ) : ℝ)
          ∂(Measure.pi fun _ : Fin N => (CriticalSize.derivPMFOfConsistent
            (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw)
            mass_criticalChainLaw 0).toMeasure) ∧
        ∫ ω, ((distinctCount (β.yield ∘ ω) : ℕ) : ℝ)
          ∂(Measure.pi fun _ : Fin N => (CriticalSize.derivPMFOfConsistent
            (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw)
            mass_criticalChainLaw 0).toMeasure) ≤ b * (N : ℝ) ^ (4 / 5 : ℝ)) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (CriticalSize.derivPMFOfConsistent
          (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw)
          mass_criticalChainLaw 0).toMeasure),
        ∀ᶠ N : ℕ in atTop, a * (N : ℝ) ^ (4 / 5 : ℝ) ≤ distinctCountUpto N (β.yield ∘ ω) ∧
          distinctCountUpto N (β.yield ∘ ω) ≤ b * (N : ℝ) ^ (4 / 5 : ℝ) := by
  have ht := tendsto_rpow_mul_measureReal_lt_nodeCount
  obtain ⟨C, hC⟩ := exists_measureReal_emittedCount_eq_mul_rpow_le
  set P := (CriticalSize.derivPMFOfConsistent
    (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw)
    mass_criticalChainLaw 0).toMeasure
  have hfib : ∀ τ : criticalChain.Derivation 0, P.real (β.yield ⁻¹' {β.yield τ})
      * (nodeCount τ : ℝ) ^ (1 + 1 / 4 : ℝ) ≤ 3 ^ (5 / 4 : ℝ) * C := by
    intro τ
    have h1 : (nodeCount τ : ℝ) ≤ 3 * emittedCount leafMark τ := by
      have := nodeCount_add_le_mul_emittedCount τ
      exact_mod_cast (Nat.le_add_right _ _).trans this
    have h2 : P.real (β.yield ⁻¹' {β.yield τ})
        ≤ P.real {σ | emittedCount leafMark σ = emittedCount leafMark τ} :=
      measureReal_mono fun σ hσ => by
        have h3 : β.yield σ = β.yield τ := hσ
        change emittedCount leafMark σ = _
        rw [← length_yield_eq_emittedCount h, ← length_yield_eq_emittedCount h, h3]
    calc _ ≤ P.real {σ | emittedCount leafMark σ = emittedCount leafMark τ}
          * (3 * (emittedCount leafMark τ : ℝ)) ^ (1 + 1 / 4 : ℝ) := by gcongr
      _ = 3 ^ (5 / 4 : ℝ) * (P.real {σ | emittedCount leafMark σ = emittedCount leafMark τ}
          * (emittedCount leafMark τ : ℝ) ^ (5 / 4 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]; norm_num; ring
      _ ≤ _ := by gcongr; exact hC _
  obtain ⟨a, ha, h1, h2⟩ := eventually_rpow_le_distinctCount_comp (by norm_num) (by norm_num)
    tailConstant_pos ht (β.yield (R := 0)) hfib
  obtain ⟨b, hb, h3, h4⟩ := eventually_distinctCount_comp_le_rpow (by norm_num) (by norm_num) ht
    (β.yield (R := 0)) (β.encard_image_yield_le_of_unit 0)
  rw [show (1 : ℝ) / (1 + 1 / 4) = 4 / 5 by norm_num] at h1 h2 h3 h4
  refine ⟨a, b, ha, hb, h1.and h3, ?_⟩
  filter_upwards [h2, h4] with ω h5 h6
  exact h5.and h6

/-- **More than any multiple of `N^{2/3}` words.** Over one token `a`, among `N` independent
derivations from `A` in `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a`, `C → ⟨C⟩⟨C⟩ | a` (`criticalChain`) at the law
`criticalChainLaw`, `(1/2, 1/4, 1/4)` and `(1/2, 1/2)`, the number of distinct words is, for every
`t`, above `t N^{2/3}` from some `N` on: in mean, and almost surely. -/
theorem eventually_mul_rpow_lt_distinctCount_yield {β : criticalChain.BodyAssignment Unit}
    (h : HasLeafWords β) (t : ℝ) :
    (∀ᶠ N : ℕ in atTop, t * (N : ℝ) ^ (2 / 3 : ℝ) < ∫ ω, ((distinctCount (β.yield ∘ ω) : ℕ) : ℝ)
      ∂(Measure.pi fun _ : Fin N => (CriticalSize.derivPMFOfConsistent
        (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw)
        mass_criticalChainLaw 0).toMeasure)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (CriticalSize.derivPMFOfConsistent
        (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw)
        mass_criticalChainLaw 0).toMeasure),
      ∀ᶠ N : ℕ in atTop, t * (N : ℝ) ^ (2 / 3 : ℝ) < distinctCountUpto N (β.yield ∘ ω) := by
  obtain ⟨a, b, ha, -, h1, h2⟩ := exists_distinctCount_yield_between_rpow h
  have hlt : ∀ᶠ N : ℕ in atTop, t * (N : ℝ) ^ (2 / 3 : ℝ) < a * (N : ℝ) ^ (4 / 5 : ℝ) := by
    have hgrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5 - 2 / 3)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop (t / a)
    filter_upwards [hgrow, eventually_gt_atTop 0] with N hN hN0
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    simp only [Function.comp_apply] at hN
    rw [div_lt_iff₀ ha] at hN
    calc t * (N : ℝ) ^ (2 / 3 : ℝ)
        < (N : ℝ) ^ (4 / 5 - 2 / 3 : ℝ) * a * (N : ℝ) ^ (2 / 3 : ℝ) := by gcongr
      _ = a * ((N : ℝ) ^ (4 / 5 - 2 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)) := by ring
      _ = a * (N : ℝ) ^ (4 / 5 : ℝ) := by rw [← Real.rpow_add hN', sub_add_cancel]
  refine ⟨?_, ?_⟩
  · filter_upwards [hlt, h1] with N h3 h4
    exact h3.trans_le h4.1
  · filter_upwards [h2] with ω hω
    filter_upwards [hlt, hω] with N h3 h4
    exact h3.trans_le h4.1

end PricedGrammars.CriticalChainWordCountWitness
