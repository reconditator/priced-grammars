/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableProgramFloorFamilyWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real

/-!
# The one-outlet program: every fixed point is the pass/stop chain's, and the no-return product

At **every** fixed point of the program's pricing, not only the least, the outlet's value is `1/2`,
the values at `R_n` form a fixed point of the pass/stop chain, and the output rows are the chain's.
The probability that the run from `R_m` under the priced law never reaches the outlet is the
infinite product `Π_j (1 - X_{m+j}/2)`, with `X_n` the least fixed point of the chain at `R_n`.

## Main results

* `FloorlessProgram.fixedPoint_transcription` — at every fixed point `y` of the program's
  pricing: `y x = 1/2`, `y ∘ some` is a fixed point of the chain's pricing operator, and the output
  rows at `y` are `y_n/2`, `y_n/(2(c^{-n} + y_{n+1}))` at `R_n` and `1` at the outlet.
* `FloorlessProgram.isFixedPoint_iff` — the converse: the fixed points of the program are exactly
  the outlet value `1/2` with a fixed point of the chain.
* `FloorlessProgram.nonReturn_tendsto_prod` — at every `c ≠ 0` the partial products
  `Π_{j<N} (1 - X_{m+j}/2)` tend to the probability of no return from `R_m`.
* `FloorlessProgram.nonReturn_eq_ofReal_of_tendsto` — the no-return probability as `ofReal` of the
  limit of the products.

## Modeling decisions

* The product is stated as the limit of its partial products (the infinite product), with
  `X_n = qc c n`, the real value of the least fixed point of the pass/stop chain.
* "No return" is `pair (some m) none` of the chain read from the law priced at the least fixed
  point, as in `program_needs_floor`.

## Scope

The fixed-point statement holds at every `c : ℝ≥0` and every fixed point on `ℕ ∪ {x} → ℝ≥0∞`. The
product formula holds at every `c ≠ 0` and every start `R_m`. No numerical value of the product is
stated here.

## Tags

witness, countable skeleton, pass/stop chain, outlet, non-return
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

namespace FloorlessProgram

open SolvedChargeContinuumWitness

/-! ### At every fixed point -/

theorem rows_at_outlet_value (c : ℝ≥0) {y : Option ℕ → ℝ≥0∞} (hn : y none = 2⁻¹) (n : ℕ) :
    G.pricingOutput (charge c) shares y (some n) (stopP n) = 2⁻¹ * y (some n) ∧
    G.pricingOutput (charge c) shares y (some n) (passP n) =
      2⁻¹ * y (some n) / ((c⁻¹ ^ n : ℝ≥0) + y (some (n + 1))) ∧
    G.pricingOutput (charge c) shares y none outP = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pricingOutput_apply, prodCharge_stop, hn, ENNReal.inv_two_add_inv_two, div_one]
    rfl
  · rw [pricingOutput_apply, prodCharge_pass]
    rfl
  · rw [pricingOutput_apply, prodCharge_out, hn]
    have h1 : shares none outP = 1 := rfl
    rw [h1, one_mul]
    exact ENNReal.div_self (by simp) (by simp)

/-- **At every fixed point `y` of the program's pricing** at the base `c` the outlet's value is
`1/2`, the values at `R_n` are a fixed point of the pass/stop chain, and the output rows are the
chain's: `y_n/2` and `y_n/(2(c^{-n} + y_{n+1}))` at `R_n`, and `1` at the outlet. -/
theorem fixedPoint_transcription (c : ℝ≥0) {y : Option ℕ → ℝ≥0∞}
    (hy : G.chargedPhiAtShares (charge c) shares y = y) :
    y none = 2⁻¹ ∧
    (passChain 1).chargedPhiAtShares (passCharge c) halfShares (fun k => y (some k)) =
      (fun k => y (some k)) ∧
    (∀ n, G.pricingOutput (charge c) shares y (some n) (stopP n) =
      (passChain 1).pricingOutput (passCharge c) halfShares (fun k => y (some k)) n false) ∧
    (∀ n, G.pricingOutput (charge c) shares y (some n) (passP n) =
      (passChain 1).pricingOutput (passCharge c) halfShares (fun k => y (some k)) n true) ∧
    (∀ n, G.pricingOutput (charge c) shares y (some n) (stopP n) = 2⁻¹ * y (some n)) ∧
    (∀ n, G.pricingOutput (charge c) shares y (some n) (passP n) =
      2⁻¹ * y (some n) / ((c⁻¹ ^ n : ℝ≥0) + y (some (n + 1)))) ∧
    G.pricingOutput (charge c) shares y none outP = 1 := by
  have hn : y none = 2⁻¹ := by
    rw [← congrFun hy none]; exact phi_none c y
  have hrows := rows_at_outlet_value c hn
  refine ⟨hn, funext fun n => ?_, fun n => ?_, fun n => ?_, fun n => (hrows n).1,
    fun n => (hrows n).2.1, (hrows 0).2.2⟩
  · rw [← phi_some_eq_pass c y hn n]; exact congrFun hy (some n)
  · rw [(hrows n).1, chain_pricingOutput_apply]
    simp [passCharge, halfShares]
  · rw [(hrows n).2.1, chain_pricingOutput_apply]
    simp [passCharge, halfShares]

/-- **The fixed points of the program are the outlet value `1/2` with a fixed point of the
pass/stop chain.** -/
theorem isFixedPoint_iff (c : ℝ≥0) (y : Option ℕ → ℝ≥0∞) :
    G.chargedPhiAtShares (charge c) shares y = y ↔
      y none = 2⁻¹ ∧
      (passChain 1).chargedPhiAtShares (passCharge c) halfShares (fun k => y (some k)) =
        (fun k => y (some k)) := by
  refine ⟨fun hy => ⟨(fixedPoint_transcription c hy).1, (fixedPoint_transcription c hy).2.1⟩,
    fun ⟨hn, hf⟩ => funext fun v => ?_⟩
  cases v with
  | none => rw [phi_none, hn]
  | some n => rw [phi_some_eq_pass c y hn n]; exact congrFun hf n

/-! ### The product formula -/

theorem outcome_toReal {c : ℝ≥0} (hc : c ≠ 0) (m : ℕ) :
    ((prog.ofVertexLaw (Qc hc)).outcomeProb ((prog.ofVertexLaw (Qc hc)).pair (some m) none)).toReal
      = 1 - (G.extinctionVector (Qc hc).rows (some m)).toReal := by
  have hsum := outcome_add_ext hc m
  have hle : G.extinctionVector (Qc hc).rows (some m) ≤ 1 :=
    extinctionVector_le_one (Qc hc) (some m)
  have hfin : G.extinctionVector (Qc hc).rows (some m) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have h := ENNReal.eq_sub_of_add_eq hfin hsum
  rw [h, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top]
  simp

/-- The extinction probability at `R_n` of the law priced at the program's least fixed point at the
base `c`, as a real. -/
def extR (c : ℝ≥0) (hc : c ≠ 0) (n : ℕ) : ℝ := (G.extinctionVector (Qc hc).rows (some n)).toReal

theorem extR_mem {c : ℝ≥0} (hc : c ≠ 0) (n : ℕ) : 0 ≤ extR c hc n ∧ extR c hc n ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (extinctionVector_le_one (Qc hc) (some n))
    simpa [extR] using this⟩

theorem extR_rec {c : ℝ≥0} (hc : c ≠ 0) (n : ℕ) :
    1 - extR c hc n = (1 - qc c n / 2) * (1 - extR c hc (n + 1)) := by
  have hfin : ∀ n, G.extinctionVector (Qc hc).rows (some n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (extinctionVector_le_one (Qc hc) (some n))
  have h := congrArg ENNReal.toReal (ext_rec hc n)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith [qc_nonneg c n]),
    ENNReal.toReal_ofReal (by linarith [qc_le_two hc n])] at h
  have h' : extR c hc n = qc c n / 2 + (1 - qc c n / 2) * extR c hc (n + 1) := h
  rw [h']; ring

theorem nonReturn_prod_eq {c : ℝ≥0} (hc : c ≠ 0) (N m : ℕ) :
    1 - extR c hc m = (∏ j ∈ Finset.range N, (1 - qc c (m + j) / 2)) * (1 - extR c hc (m + N)) := by
  induction N generalizing m with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ', extR_rec hc m, ih (m + 1)]
    have : m + 1 + N = m + (N + 1) := by omega
    rw [this]
    have e : ∀ j, m + 1 + j = m + (j + 1) := fun j => by omega
    simp only [e]
    simp only [add_zero]
    ring

theorem factor_nonneg {c : ℝ≥0} (hc : c ≠ 0) (n : ℕ) : 0 ≤ 1 - qc c n / 2 := by
  linarith [qc_le_two hc n]

theorem prod_one_sub_qc_nonneg {c : ℝ≥0} (hc : c ≠ 0) (N m : ℕ) :
    0 ≤ ∏ j ∈ Finset.range N, (1 - qc c (m + j) / 2) :=
  Finset.prod_nonneg fun _ _ => factor_nonneg hc _

theorem prod_one_sub_qc_le_one {c : ℝ≥0} (hc : c ≠ 0) (N m : ℕ) :
    ∏ j ∈ Finset.range N, (1 - qc c (m + j) / 2) ≤ 1 :=
  Finset.prod_le_one (fun _ _ => factor_nonneg hc _) fun j _ => by linarith [qc_nonneg c (m + j)]

/-- For `c > 2` the extinction probabilities of the law priced at the program's least fixed point
tend to zero. -/
theorem extR_tendsto {c : ℝ≥0} (hc2 : 2 < c) (m : ℕ) :
    Tendsto (fun N => extR c (ne_zero_of_lt hc2) (m + N)) atTop (𝓝 0) := by
  have hc : c ≠ 0 := ne_zero_of_lt hc2
  obtain ⟨N0, hl, hs⟩ := lseq_good hc2
  set A : ℝ := (c : ℝ) ^ 2 / (((c : ℝ) - 2) * ((c : ℝ) - 1)) with hA
  have hcr : (2 : ℝ) < c := by exact_mod_cast hc2
  have hr : (c : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hbound : ∀ n, N0 ≤ n → extR c hc n ≤ A * ((c : ℝ)⁻¹) ^ n := fun n hn => by
    have h := ext_le_of_step hc (lseq c N0) (fun n => ⟨(hl n).1.le, (hl n).2⟩) hs n
    have h2 : lseq c N0 n = 1 - A * ((c : ℝ)⁻¹) ^ n := by simp [lseq, hn, hA]
    rw [h2, sub_sub_cancel] at h
    have hA0 : 0 ≤ A * ((c : ℝ)⁻¹) ^ n := by
      have := (hl n).2
      rw [h2] at this
      have h0 := (hl n).1
      rw [h2] at h0
      have : 0 ≤ ((c : ℝ)⁻¹) ^ n := by positivity
      have hApos : 0 < A := by
        rw [hA]; apply div_pos (by positivity); apply mul_pos <;> linarith
      positivity
    exact ENNReal.toReal_le_of_le_ofReal hA0 h
  have hg : Tendsto (fun N : ℕ => A * ((c : ℝ)⁻¹) ^ (m + N)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul A
    simp only [mul_zero] at this
    have h2 : Tendsto (fun N : ℕ => m + N) atTop atTop := tendsto_atTop_atTop.2
      fun b => ⟨b, fun a ha => by omega⟩
    exact this.comp h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun N => (extR_mem hc _).1) ?_
  filter_upwards [eventually_ge_atTop N0] with N hN
  exact hbound _ (by omega)

/-- **The product formula.** At every `c ≠ 0` and every start `R_m`, the partial products
`Π_{j<N}(1 - X_{m+j}/2)`, with `X_n` the least fixed point at `R_n`, converge, and their limit is
the probability that the chain read from the priced law never reaches the outlet. -/
theorem nonReturn_tendsto_prod {c : ℝ≥0} (hc : c ≠ 0) (m : ℕ) :
    Tendsto (fun N => ∏ j ∈ Finset.range N, (1 - qc c (m + j) / 2)) atTop
      (𝓝 ((prog.ofVertexLaw (Qc hc)).outcomeProb
        ((prog.ofVertexLaw (Qc hc)).pair (some m) none)).toReal) := by
  rw [outcome_toReal hc m]
  change Tendsto _ _ (𝓝 (1 - extR c hc m))
  by_cases hc2 : 2 < c
  · have hlim := extR_tendsto hc2 m
    have hz : ∀ N, 1 - extR c hc m ≤ ∏ j ∈ Finset.range N, (1 - qc c (m + j) / 2) := fun N => by
      rw [nonReturn_prod_eq hc N m]
      have := prod_one_sub_qc_nonneg hc N m
      have := (extR_mem hc (m + N)).1
      nlinarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim.const_add (1 - extR c hc m)) hz fun N => ?_
    have h1 := nonReturn_prod_eq hc N m
    have h2 := prod_one_sub_qc_le_one hc N m
    have h3 := (extR_mem hc (m + N)).2
    have h4 := prod_one_sub_qc_nonneg hc N m
    have h5 := (extR_mem hc (m + N)).1
    nlinarith [mul_nonneg (sub_nonneg.2 h2) h5]
  · have hc2' : c ≤ 2 := not_lt.1 hc2
    have hone : extR c hc m = 1 := by
      have := ext_eq_one hc hc2' m
      simp [extR, this]
    rw [hone, sub_self]
    have hle : ∀ N, ∏ j ∈ Finset.range N, (1 - qc c (m + j) / 2) ≤ (1 / 2 : ℝ) ^ N := fun N => by
      calc ∏ j ∈ Finset.range N, (1 - qc c (m + j) / 2) ≤ ∏ j ∈ Finset.range N, (1 / 2 : ℝ) :=
            Finset.prod_le_prod (fun j _ => factor_nonneg hc _) fun j _ => by
              linarith [qc_ge_one hc hc2' (m + j)]
        _ = _ := by simp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun N => prod_one_sub_qc_nonneg hc N m) hle

/-- At a nonzero base `c`, if the partial products `Π_{j<N}(1 - X_{m+j}/2)`, with `X_n` the least
fixed point at `R_n`, tend to `p`, then the probability of no return from `R_m` under the priced law
is `ofReal p`. -/
theorem nonReturn_eq_ofReal_of_tendsto {c : ℝ≥0} (hc : c ≠ 0) (m : ℕ) {p : ℝ}
    (hp : Tendsto (fun N => ∏ j ∈ Finset.range N, (1 - qc c (m + j) / 2)) atTop (𝓝 p)) :
    (prog.ofVertexLaw (Qc hc)).outcomeProb ((prog.ofVertexLaw (Qc hc)).pair (some m) none) =
      ENNReal.ofReal p := by
  have h := tendsto_nhds_unique hp (nonReturn_tendsto_prod hc m)
  have hfin : (prog.ofVertexLaw (Qc hc)).outcomeProb
      ((prog.ofVertexLaw (Qc hc)).pair (some m) none) ≠ ⊤ := by
    have hsum := outcome_add_ext hc m
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_self_add)
  rw [h, ENNReal.ofReal_toReal hfin]

end FloorlessProgram

end RecursiveMarkovChain

end PricedGrammars

end
