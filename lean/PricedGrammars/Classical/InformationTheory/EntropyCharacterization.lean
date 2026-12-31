/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.RelativeEntropy

/-!
# A continuous calibrated index that splits uniform laws into blocks is the entropy

An *index* of finite probability vectors is a family `ψ n : (Fin n → ℝ) → ℝ`. This module
characterizes the entropy among indices by three requirements: continuity of `ψ m`, the
calibration `ψ n (uniform) = log n` at every `n > 0`, and a block-splitting clause at every
arity, `hgroup` below: splitting a uniform law on `N` outcomes into `l` nonempty blocks of
sizes `a i` costs the index of the block law plus the blocks' own indices, each scaled by its
proportion. Together with the calibration the clause evaluates any such index on every vector of
ratios `a i / N` with positive numerators (`eq_entropy_div_natCast_of_uniformGrouping`); those
vectors are dense in the simplex (`exists_seq_tendsto_of_sum_eq_one`), so continuity carries the
value to every probability vector: `eq_entropy_of_uniformGrouping`.

## Main results

* `entropy_div_natCast_eq_log_sub_sum` — the entropy of a vector of ratios `a i / N` with positive
  numerators in closed form.
* `eq_entropy_div_natCast_of_uniformGrouping` — an index with the block-splitting clause and
  the calibration is the entropy at every vector of ratios with positive numerators.
* `exists_seq_tendsto_of_sum_eq_one` — **every probability vector on `Fin m` is
  a limit of vectors of ratios with strictly positive numerators**.
* `eq_entropy_of_uniformGrouping` — **the characterization**: continuity of `ψ m`, the
  calibration at every `n > 0` and the block-splitting clause at every arity force `ψ m p` to
  be the entropy of `p`, at every probability vector.

## Modeling decisions

* The entropy is `InformationTheory.entropy Finset.univ p = ∑ i, Real.negMulLog (p i)`;
  an index is any real-valued family on `Fin n → ℝ`, and "probability vector" is the explicit
  pair of hypotheses `0 ≤ p i` and `∑ i, p i = 1`.
* The block-splitting clause is carried as the named hypothesis `hgroup` on each statement
  that needs it. Only the uniform-law instance of the general grouping is assumed, with every
  block nonempty: `ψ N (uniform) = ψ l (a i / N) + ∑ (a i / N) · ψ (a i) (uniform)`, which
  becomes `log N = ψ l (a i / N) + ∑ (a i / N) log (a i)` once the calibration is substituted.
* The characterization statements mention only `InformationTheory.entropy` and
  `Real.negMulLog` besides the index.

## Scope

* The characterization needs the block-splitting clause at every arity and the calibration at
  every `n > 0`; a weaker set of requirements (for instance a grouping identity at three
  outcomes only) is not treated here, and no statement is made about which weaker sets fail to
  characterize the entropy.
* That the entropy itself satisfies the block-splitting clause is not stated in this module;
  the result is the uniqueness direction only.

## Implementation notes

With the calibration, `hgroup` at a vector of ratios is an equation whose only unknown is
`ψ m (a i / N)`, so the value is forced there with no functional equation to solve. Vectors
of ratios with positive numerators are dense in the simplex — `⌊k * p i⌋₊ + 1` over its own
total is one witnessing sequence — and both `ψ m` and the entropy are continuous, so the two
agree everywhere. The approximation rounds *up* so that every numerator is positive and no
block of the uniform law is empty.

## References

* C. E. Shannon, *A mathematical theory of communication*, Bell System Tech. J. 27 (1948), 379–423
  and 623–656.
* A. I. Khinchin, *Mathematical Foundations of Information Theory*, Dover, 1957.

## Tags

entropy, grouping axiom, characterization, uniqueness, negMulLog
-/

@[expose] public section

open scoped BigOperators Topology

open Filter


namespace Faddeev

/-! ### The entropy of a vector of ratios -/

/-- **The entropy of a vector of ratios, in closed form.** At a table of
positive whole numbers `a i` with total `N`, the entropy of the proportions
`a i / N` is `log N` less the proportion-scaled total of the `log (a i)`. -/
theorem entropy_div_natCast_eq_log_sub_sum {m N : ℕ} (a : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) (hN : ∑ i, a i = N) (hpos : 0 < N) :
    InformationTheory.entropy Finset.univ (fun i => (a i : ℝ) / (N : ℝ))
      = Real.log N - ∑ i, ((a i : ℝ) / (N : ℝ)) * Real.log (a i) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hpos
  have hsum1 : ∑ i, ((a i : ℝ) / (N : ℝ)) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, hN, div_self hNR.ne']
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Real.negMulLog ((a i : ℝ) / (N : ℝ))
        = ((a i : ℝ) / (N : ℝ)) * Real.log N - ((a i : ℝ) / (N : ℝ)) * Real.log (a i) := by
    intro i _
    have hai : ((a i : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (ha i).ne'
    rw [Real.negMulLog, Real.log_div hai hNR.ne']
    ring
  rw [InformationTheory.entropy, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hsum1, one_mul]

/-! ### An index with the block-splitting clause, at a vector of ratios -/

/-- **The block-splitting clause and the calibration evaluate an index at every vector of ratios
with positive numerators.** The clause reads the uniform law on `N` outcomes two ways, and the
calibration prices every uniform reading in it, leaving the value at `a i / N` as the only unknown.
-/
theorem eq_entropy_div_natCast_of_uniformGrouping {ψ : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hcalib : ∀ n : ℕ, 0 < n → ψ n (fun _ => ((n : ℝ))⁻¹) = Real.log n)
    (hgroup : ∀ (l N : ℕ) (a : Fin l → ℕ), (∀ i, 0 < a i) → ∑ i, a i = N →
      ψ N (fun _ => ((N : ℝ))⁻¹)
        = ψ l (fun i => (a i : ℝ) / (N : ℝ))
          + ∑ i, ((a i : ℝ) / (N : ℝ)) * ψ (a i) (fun _ => ((a i : ℝ))⁻¹))
    {m N : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (hN : ∑ i, a i = N) (hpos : 0 < N) :
    ψ m (fun i => (a i : ℝ) / (N : ℝ))
      = InformationTheory.entropy Finset.univ (fun i => (a i : ℝ) / (N : ℝ)) := by
  have hg := hgroup m N a ha hN
  have hs : ∑ i, ((a i : ℝ) / (N : ℝ)) * ψ (a i) (fun _ => ((a i : ℝ))⁻¹)
      = ∑ i, ((a i : ℝ) / (N : ℝ)) * Real.log (a i) :=
    Finset.sum_congr rfl fun i _ => by rw [hcalib (a i) (ha i)]
  rw [hcalib N hpos, hs] at hg
  rw [entropy_div_natCast_eq_log_sub_sum a ha hN hpos, hg]
  ring

/-! ### Vectors of ratios are dense in the simplex -/

/-- **Every probability vector is a limit of vectors of ratios with positive
numerators.** Rounding `k * p i` up to the next whole number keeps every
numerator positive, and the numerators' own total is the denominator; the
rounding error is at most one per coordinate, so the proportions converge. -/
theorem exists_seq_tendsto_of_sum_eq_one {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∃ (a : ℕ → Fin m → ℕ) (N : ℕ → ℕ), (∀ k i, 0 < a k i) ∧ (∀ k, ∑ i, a k i = N k) ∧
      (∀ k, 0 < N k) ∧
      Tendsto (fun k => fun i => ((a k i : ℝ)) / ((N k : ℝ))) atTop (𝓝 p) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      exact absurd hsum.symm one_ne_zero
    · exact h
  have key : ∀ j : Fin m,
      Tendsto (fun k : ℕ => ((⌊(k : ℝ) * p j⌋₊ + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 (p j)) := by
    intro j
    have hzero : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hup : Tendsto (fun k : ℕ => p j + 1 / (k : ℝ)) atTop (𝓝 (p j)) := by
      simpa using (tendsto_const_nhds (α := ℕ) (f := atTop) (x := p j)).add hzero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      rw [le_div_iff₀ hk0]
      have hlt := Nat.lt_floor_add_one ((k : ℝ) * p j)
      push_cast
      nlinarith [hlt]
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      rw [div_le_iff₀ hk0]
      have hfl := Nat.floor_le (mul_nonneg (le_of_lt hk0) (hp j))
      push_cast
      field_simp
      nlinarith [hfl]
  have hden : Tendsto
      (fun k : ℕ => ((∑ i, (⌊(k : ℝ) * p i⌋₊ + 1) : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
    have hrw : ∀ k : ℕ, ((∑ i, (⌊(k : ℝ) * p i⌋₊ + 1) : ℕ) : ℝ) / (k : ℝ)
        = ∑ i, ((⌊(k : ℝ) * p i⌋₊ + 1 : ℕ) : ℝ) / (k : ℝ) := by
      intro k
      rw [Nat.cast_sum, Finset.sum_div]
    have hsumt := tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun i _ => key i
    rw [hsum] at hsumt
    exact (tendsto_congr hrw).mpr hsumt
  refine ⟨fun k i => ⌊(k : ℝ) * p i⌋₊ + 1, fun k => ∑ i, (⌊(k : ℝ) * p i⌋₊ + 1),
    fun _ _ => Nat.succ_pos _, fun _ => rfl,
    fun _ => Finset.sum_pos (fun i _ => Nat.succ_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩, ?_⟩
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hdiv := (key i).div hden one_ne_zero
  rw [div_one] at hdiv
  refine Tendsto.congr' ?_ hdiv
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : ((k : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  simp only [Pi.div_apply]
  rw [div_div_div_comm, div_self hk0, div_one]

/-! ### The characterization -/

/-- **An index that is continuous, calibrated on uniform laws and splits them
into blocks is the entropy.** The clause and the calibration force the value at
every vector of ratios, those are dense in the simplex, and both sides are
continuous. -/
theorem eq_entropy_of_uniformGrouping {ψ : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {m : ℕ}
    (hcont : Continuous (ψ m))
    (hcalib : ∀ n : ℕ, 0 < n → ψ n (fun _ => ((n : ℝ))⁻¹) = Real.log n)
    (hgroup : ∀ (l N : ℕ) (a : Fin l → ℕ), (∀ i, 0 < a i) → ∑ i, a i = N →
      ψ N (fun _ => ((N : ℝ))⁻¹)
        = ψ l (fun i => (a i : ℝ) / (N : ℝ))
          + ∑ i, ((a i : ℝ) / (N : ℝ)) * ψ (a i) (fun _ => ((a i : ℝ))⁻¹))
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ψ m p = InformationTheory.entropy Finset.univ p := by
  obtain ⟨a, N, hapos, hNsum, hNpos, htend⟩ := exists_seq_tendsto_of_sum_eq_one p hp hsum
  have hpsi : Tendsto (fun k => ψ m (fun i => (a k i : ℝ) / (N k : ℝ))) atTop (𝓝 (ψ m p)) :=
    (hcont.tendsto p).comp htend
  have hent : Tendsto
      (fun k => InformationTheory.entropy Finset.univ (fun i => (a k i : ℝ) / (N k : ℝ)))
      atTop (𝓝 (InformationTheory.entropy Finset.univ p)) :=
    ((InformationTheory.continuous_entropy_univ m).tendsto p).comp htend
  have heq : ∀ k, ψ m (fun i => (a k i : ℝ) / (N k : ℝ))
      = InformationTheory.entropy Finset.univ (fun i => (a k i : ℝ) / (N k : ℝ)) := fun k =>
    eq_entropy_div_natCast_of_uniformGrouping hcalib hgroup (a k) (hapos k) (hNsum k) (hNpos k)
  exact tendsto_nhds_unique hpsi ((tendsto_congr heq).mpr hent)

end Faddeev

namespace InformationTheory

open Matrix in
open scoped ENNReal NNReal in
/-- **The constant mass `1/|s|` over a nonempty finite index set `s` has entropy `ln |s|`.** -/
theorem entropy_const_inv {ι : Type*} (s : Finset ι) (hs : s.Nonempty) :
    (InformationTheory.entropy s fun _ ↦ (↑s.card : ℝ)⁻¹) =
      Real.log (↑s.card : ℝ) := by
  have hne : ((s.card : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem hs.choose_spec)
  rw [InformationTheory.entropy, Finset.sum_const, nsmul_eq_mul, Real.negMulLog,
    Real.log_inv, mul_neg, neg_mul, neg_neg, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

end InformationTheory
