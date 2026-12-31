/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.ChordBounds
public import PricedGrammars.DerivationLaw.BranchingProcess.BranchingPerronPair
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.CriticalStepRecursion
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion

/-!
# Lower bounds on a critical class for sequences above their complement-map step

For a sequence `x` in the unit cube with `(1 - r n) Φ(x n) ≤ x (n + 1)` on a critical class with a
branching production, `Φ(y) = 1 - 𝔉(1 - y)`, this module proves lower bounds at the scales `s²` and
`s`. Positivity at the scale `s²` spreads along references over the whole class. A segment of
sub-solutions, built from two test vectors and the convexity of `𝔉` along ordered segments, is then
climbed step by step, which gives `x n ≥ l v s n` when `l² B` is below the inflow `⟨u, M τ⟩`.

## Main results

* `PricedGrammars.DepthTail.IsBranchingPerronPair.eventually_sq_le` — positivity at the scale `s²`
  at one referenced rule gives it at every rule of the class.
* `PricedGrammars.DepthTail.IsBranchingPerronPair.exists_subSolution_segment` — a segment of
  sub-solutions of a critical class.
* `PricedGrammars.DepthTail.IsBranchingPerronPair.eventually_le_superOrbit` — with `r n = o(s n)`,
  `s` positive, nonincreasing and tending to zero with divergent sum, and lower bounds `τ s n²` at
  the rules referenced outside the class and `c s n²` on it, eventually `x n ≥ l v s n` on the
  class, for `l > 0` with `l² B < ⟨u, M τ⟩`.

## Modeling decisions

* `B = ½ ⟨u, 𝔉″(𝟙)[v, v]⟩` is the class constant and `τ` records, at the scale `s²`, what the
  rules outside the class supply.
* The sequence is asked only for the lower inequality, with a factor `1 - r n`.

## Scope

* Finite probabilistic systems.
* Lower bounds only; no period hypothesis is made on the class.
-/

@[expose] public section

open Matrix Filter MonotonePolySystem
open scoped Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V}

/-- Positivity at the scale `s²` passes along one reference: if `x` lies in the unit cube,
`(1 - r n) Φ(x n)_R ≤ x (n + 1) R` with `r → 0`, `s` is positive and nonincreasing, `R` references
`T` and `c s_n² ≤ x n T` eventually, then `c' s_n² ≤ x n R` eventually for some `c' > 0`. Here
`c > 0`, the system `𝔉` is probabilistic and `Φ(y) = 1 - 𝔉(1 - y)`. -/
theorem eventually_sq_le_of_edge (hF : F.IsProbabilistic) {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n)
    (hsa : Antitone s)
    {x : ℕ → V → ℝ} (hx0 : ∀ n S, 0 ≤ x n S) (hx1 : ∀ n S, x n S ≤ 1) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) {R T : V}
    (hxs : ∀ n, (1 - r n) * (1 - F.evalReal (fun S => 1 - x n S) R) ≤ x (n + 1) R)
    (hM : F.meanMatrix R T ≠ 0) {c : ℝ} (hc : 0 < c)
    (hT : ∀ᶠ n in atTop, c * s n ^ 2 ≤ x n T) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, c' * s n ^ 2 ≤ x n R := by
  obtain ⟨ce, hce, hedge⟩ := exists_mul_le_one_sub_evalReal hF hM
  refine ⟨ce * c / 2, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hT.and (hr.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))
  refine eventually_atTop.2 ⟨N + 1, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨h1, h2⟩ := hN n (by omega)
  have h3 := hedge (x n) (hx0 n) (hx1 n)
  have h4 := hxs n
  have h5 : s (n + 1) ^ 2 ≤ s n ^ 2 := pow_le_pow_left₀ (hs0 _).le (hsa (Nat.le_succ n)) 2
  have h6 : 0 ≤ 1 - F.evalReal (fun S => 1 - x n S) R :=
    le_trans (mul_nonneg hce.le (hx0 n T)) h3
  have h7 : (1 / 2 : ℝ) * (1 - F.evalReal (fun S => 1 - x n S) R) ≤ x (n + 1) R :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) h6) h4
  have h8 : ce * (c * s n ^ 2) ≤ ce * x n T := mul_le_mul_of_nonneg_left h1 hce.le
  have h9 : ce * c / 2 * s (n + 1) ^ 2 ≤ ce * c / 2 * s n ^ 2 :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  linarith

open scoped Classical in
/-- **Positivity at the scale `s²` spreads over a critical class.** Let `x n` lie in the unit cube
with `(1 - r n) Φ(x n) ≤ x (n + 1)` on the class, `r → 0`, and `s` positive and nonincreasing. If
one rule of the class references a rule where `x n` is at least of the order `s n ^ 2`, then `x n`
is at least of that order at every rule of the class. No period hypothesis. Here the class is a
critical class with a branching production and a Perron pair, the system `𝔉` is probabilistic and
`Φ(y) = 1 - 𝔉(1 - y)`. -/
theorem IsBranchingPerronPair.eventually_sq_le {D : Set V} {u v : V → ℝ}
    (hC : IsBranchingPerronPair F D u v) (hF : F.IsProbabilistic)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hsa : Antitone s) {x : ℕ → V → ℝ}
    (hx0 : ∀ n S, 0 ≤ x n S) (hx1 : ∀ n S, x n S ≤ 1) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (hxs : ∀ n, ∀ R ∈ D, (1 - r n) * (1 - F.evalReal (fun S => 1 - x n S) R) ≤ x (n + 1) R)
    {R' S' : V} (hR' : R' ∈ D) (hM : F.meanMatrix R' S' ≠ 0) {c' : ℝ} (hc' : 0 < c')
    (hS' : ∀ᶠ n in atTop, c' * s n ^ 2 ≤ x n S') :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ R ∈ D, c * s n ^ 2 ≤ x n R := by
  classical
  have hMnn := F.meanMatrix_nonneg
  obtain ⟨A, hA⟩ : ∃ A : Matrix D D ℝ,
      A = F.meanMatrix.submatrix (Subtype.val : D → V) Subtype.val := ⟨_, rfl⟩
  have hAnn : ∀ i j, 0 ≤ A i j := fun i j => by rw [hA]; exact hMnn _ _
  have hirr : A.IsIrreducible := by rw [hA]; exact hC.isIrreducible
  have hP0 : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * s n ^ 2 ≤ x n R' :=
    eventually_sq_le_of_edge hF hs0 hsa hx0 hx1 hr (fun n => hxs n R' hR') hM hc' hS'
  have hspread : ∀ (k : ℕ) (R : D), 0 < (A ^ k) R ⟨R', hR'⟩ →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * s n ^ 2 ≤ x n R := by
    intro k
    induction k with
    | zero =>
      intro R h
      rw [pow_zero, Matrix.one_apply] at h
      by_cases hRR : R = ⟨R', hR'⟩
      · rw [hRR]; exact hP0
      · rw [if_neg hRR] at h; exact absurd h (lt_irrefl _)
    | succ k ih =>
      intro R h
      rw [pow_succ', Matrix.mul_apply] at h
      obtain ⟨T, hT⟩ : ∃ T, 0 < A R T * (A ^ k) T ⟨R', hR'⟩ := by
        by_contra hcon
        exact absurd h (not_lt.2 (Finset.sum_nonpos fun T _ =>
          not_lt.1 fun hpos => hcon ⟨T, hpos⟩))
      have hk0 : 0 ≤ (A ^ k) T ⟨R', hR'⟩ := Matrix.pow_apply_nonneg hAnn k T _
      have h1 : 0 < A R T := by
        rcases (hAnn R T).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul] at hT; exact absurd hT (lt_irrefl _)
        · exact h0
      have h2 : 0 < (A ^ k) T ⟨R', hR'⟩ := by
        rcases hk0.eq_or_lt with h0 | h0
        · rw [← h0, mul_zero] at hT; exact absurd hT (lt_irrefl _)
        · exact h0
      obtain ⟨c, hc, hcT⟩ := ih T h2
      rw [hA] at h1
      exact eventually_sq_le_of_edge hF hs0 hsa hx0 hx1 hr (fun n => hxs n R R.2) h1.ne' hc hcT
  have hall : ∀ R : V, ∃ c : ℝ, 0 < c ∧ (R ∈ D → ∀ᶠ n in atTop, c * s n ^ 2 ≤ x n R) :=
    fun R => by
      by_cases hR : R ∈ D
      · obtain ⟨k, hk⟩ := hirr.exists_pow_pos ⟨R, hR⟩ ⟨R', hR'⟩
        obtain ⟨c, hc, h⟩ := hspread k ⟨R, hR⟩ hk
        exact ⟨c, hc, fun _ => h⟩
      · exact ⟨1, one_pos, fun h => absurd h hR⟩
  choose c hc0 hc using hall
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ c ⟨R', Finset.mem_univ _⟩
  refine ⟨c i₀, hc0 i₀, eventually_all.2 fun R => ?_⟩
  by_cases hR : R ∈ D
  · filter_upwards [hc R hR] with n hn _
    exact le_trans (mul_le_mul_of_nonneg_right (hi₀ R (Finset.mem_univ R)) (sq_nonneg _)) hn
  · exact Eventually.of_forall fun n h => absurd h hR

open scoped Classical in
/-- Two test vectors of a critical class: for `τ ≥ 0` zero on the class, `l > 0` and `ε > 0` there
are `w₁, w₀ ≥ 0` supported on the class such that for all small `σ > 0` the vectors
`σ l v + σ² (w₁ + τ)` and `σ² (w₀ + τ)` are at most one, the second is below the first, and one step
of `Φ` on the class gains at least `(⟨u, M τ⟩ - l² B - ε) σ² v` on the first and
`(⟨u, M τ⟩ - ε) σ² v` on the second. Here the class has a branching production, the system `𝔉` is
probabilistic, `Φ(y) = 1 - 𝔉(1 - y)`, `M` is its mean matrix, `u`, `v` are the Perron pair of the
class and `B = ½ ⟨u, 𝔉″(𝟙)[v, v]⟩`. -/
theorem IsBranchingPerronPair.exists_two_testVectors {D : Set V} {u v : V → ℝ}
    (hC : IsBranchingPerronPair F D u v)
    (hF : F.IsProbabilistic) {τ : V → ℝ} (hτ0 : ∀ S, 0 ≤ τ S) (hτD : ∀ S ∈ D, τ S = 0)
    {l : ℝ} (hl : 0 < l) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₁ w₀ : V → ℝ, (∀ S, 0 ≤ w₁ S) ∧ (∀ S, S ∉ D → w₁ S = 0) ∧ (∀ S, 0 ≤ w₀ S) ∧
      (∀ S, S ∉ D → w₀ S = 0) ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀,
        σ ≤ 1 ∧ (∀ S, testVector l v w₁ τ σ S ≤ 1) ∧ (∀ S, testVector 0 v w₀ τ σ S ≤ 1) ∧
        (∀ S, testVector 0 v w₀ τ σ S ≤ testVector l v w₁ τ σ S) ∧
        (∀ R ∈ D, testVector l v w₁ τ σ R +
          (u ⬝ᵥ (F.meanMatrix *ᵥ τ) - l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) - ε) * σ ^ 2 * v R ≤
            1 - F.evalReal (fun S => 1 - testVector l v w₁ τ σ S) R) ∧
        (∀ R ∈ D, testVector 0 v w₀ τ σ R + (u ⬝ᵥ (F.meanMatrix *ᵥ τ) - ε) * σ ^ 2 * v R ≤
            1 - F.evalReal (fun S => 1 - testVector 0 v w₀ τ σ S) R) := by
  obtain ⟨w₁, hw₁0, hw₁D, hw₁⟩ := hC.exists_testVector hF hτ0 hl.le
  obtain ⟨w₀, hw₀0, hw₀D, hw₀⟩ := hC.exists_testVector hF hτ0 (le_refl (0 : ℝ))
  refine ⟨w₁, w₀, hw₁0, hw₁D, hw₀0, hw₀D, ?_⟩
  have hle1 : ∀ᶠ σ : ℝ in 𝓝[>] 0,
      (∀ S, testVector l v w₁ τ σ S ≤ 1) ∧ ∀ S, testVector 0 v w₀ τ σ S ≤ 1 := by
    filter_upwards [eventually_add_mul_sq_le_one (l • v) (w₁ + τ),
      eventually_add_mul_sq_le_one ((0 : ℝ) • v) (w₀ + τ)]
      with σ h1 h0
    exact ⟨fun S => h1 S, fun S => h0 S⟩
  have hgood₁ : ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ R ∈ D, testVector l v w₁ τ σ R +
      (u ⬝ᵥ (F.meanMatrix *ᵥ τ) - l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) - ε) * σ ^ 2 * v R ≤
        1 - F.evalReal (fun S => 1 - testVector l v w₁ τ σ S) R := by
    refine eventually_all.2 fun R => ?_
    by_cases hR : R ∈ D
    · have hlim := hw₁ R hR
      have hlt' : (u ⬝ᵥ (F.meanMatrix *ᵥ τ) - l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) - ε) * v R <
          (u ⬝ᵥ (F.meanMatrix *ᵥ τ) - l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2)) * v R :=
        mul_lt_mul_of_pos_right (sub_lt_self _ hε) (hC.right_pos R hR)
      filter_upwards [hlim.eventually (lt_mem_nhds hlt'), self_mem_nhdsWithin] with σ hσ hσ0 _
      have hσp : (0 : ℝ) < σ := hσ0
      rw [lt_div_iff₀ (pow_pos hσp 2)] at hσ
      have e : testVector l v w₁ τ σ R = σ * (l * v R) + σ ^ 2 * w₁ R := by
        rw [testVector, hτD R hR, add_zero]
      rw [one_sub_testVector_eq, e]
      linarith
    · exact Eventually.of_forall fun σ h => absurd h hR
  have hgood₀ : ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ R ∈ D,
      testVector 0 v w₀ τ σ R + (u ⬝ᵥ (F.meanMatrix *ᵥ τ) - ε) * σ ^ 2 * v R ≤
        1 - F.evalReal (fun S => 1 - testVector 0 v w₀ τ σ S) R := by
    refine eventually_all.2 fun R => ?_
    by_cases hR : R ∈ D
    · have hlim := hw₀ R hR
      have hlt' : (u ⬝ᵥ (F.meanMatrix *ᵥ τ) - ε) * v R <
          (u ⬝ᵥ (F.meanMatrix *ᵥ τ) - 0 ^ 2 * (u ⬝ᵥ F.hessianOne v / 2)) * v R := by
        refine mul_lt_mul_of_pos_right ?_ (hC.right_pos R hR)
        rw [zero_pow two_ne_zero, zero_mul, sub_zero]
        exact sub_lt_self _ hε
      filter_upwards [hlim.eventually (lt_mem_nhds hlt'), self_mem_nhdsWithin] with σ hσ hσ0 _
      have hσp : (0 : ℝ) < σ := hσ0
      rw [lt_div_iff₀ (pow_pos hσp 2)] at hσ
      have e : testVector 0 v w₀ τ σ R = σ * (0 * v R) + σ ^ 2 * w₀ R := by
        rw [testVector, hτD R hR, add_zero]
      rw [one_sub_testVector_eq, e]
      linarith
    · exact Eventually.of_forall fun σ h => absurd h hR
  have hord : ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ S, testVector 0 v w₀ τ σ S ≤ testVector l v w₁ τ σ S := by
    refine eventually_all.2 fun S => ?_
    by_cases hS : S ∈ D
    · have hc0 : Continuous fun σ : ℝ => σ * w₀ S := by fun_prop
      have ht : Tendsto (fun σ : ℝ => σ * w₀ S) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hc0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hl (hC.right_pos S hS))),
        self_mem_nhdsWithin] with σ hσ hσ0
      have hσp : (0 : ℝ) < σ := hσ0
      have h1 := mul_le_mul_of_nonneg_left hσ.le hσp.le
      have h2 := mul_nonneg (sq_nonneg σ) (hw₁0 S)
      rw [testVector, testVector, hτD S hS]
      linarith
    · refine Eventually.of_forall fun σ => le_of_eq ?_
      rw [testVector, testVector, hC.right_eq_zero S hS, hw₁D S hS, hw₀D S hS]
      ring
  have hσle : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ ≤ 1 :=
    (ge_mem_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds
  obtain ⟨σ₀, hσ₀, hσ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hσle.and (hle1.and (hord.and (hgood₁.and hgood₀))))
  exact ⟨σ₀, hσ₀, fun σ hσm => by
    obtain ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩ := hσ hσm
    exact ⟨h1, h2, h3, h4, h5, h6⟩⟩

open scoped Classical in
/-- **A segment of sub-solutions of a critical class.** For `l > 0` with `l² B < ⟨u, M τ⟩` and any
`c > 0` there is a family `Sf θ σ`, `θ ∈ [0, 1]`, with `Φ(Sf θ σ) ≥ Sf θ σ + γ σ²` on the class and
`Φ(Sf θ σ) ≤ G σ` for small `σ > 0`; it is nondecreasing in `σ`, its increase from `θ` to a larger
`θ'` is at most a constant times `(θ' - θ) σ`; the family is at most `τ σ²` off the class, at most
`c σ²` on the class at `θ = 0` and at least `σ l v` there at `θ = 1`. Here the class has a branching
production, the system `𝔉` is probabilistic, `τ ≥ 0` vanishes on the class, `γ > 0` and `G ≥ 0` are
constants, `Φ(y) = 1 - 𝔉(1 - y)`, `M` is its mean matrix, `u`, `v` are the Perron pair of the class
and `B = ½ ⟨u, 𝔉″(𝟙)[v, v]⟩`. -/
theorem IsBranchingPerronPair.exists_subSolution_segment {D : Set V} {u v : V → ℝ}
    (hC : IsBranchingPerronPair F D u v)
    (hF : F.IsProbabilistic) {τ : V → ℝ} (hτ0 : ∀ S, 0 ≤ τ S) (hτD : ∀ S ∈ D, τ S = 0)
    {l : ℝ} (hl : 0 < l) (hlt : l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) < u ⬝ᵥ (F.meanMatrix *ᵥ τ))
    {c : ℝ} (hc : 0 < c) :
    ∃ (Sf : ℝ → ℝ → V → ℝ) (σ₀ γ Λ G : ℝ), 0 < σ₀ ∧ 0 < γ ∧ 0 ≤ Λ ∧ 0 ≤ G ∧
      (∀ σ ∈ Set.Ioo (0 : ℝ) σ₀, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ R ∈ D,
        Sf θ σ R + γ * σ ^ 2 ≤ 1 - F.evalReal (fun S => 1 - Sf θ σ S) R) ∧
      (∀ σ ∈ Set.Ioo (0 : ℝ) σ₀, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ R,
        1 - F.evalReal (fun S => 1 - Sf θ σ S) R ≤ G * σ) ∧
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ S, Sf θ a S ≤ Sf θ b S) ∧
      (∀ σ ∈ Set.Ioo (0 : ℝ) σ₀, ∀ θ θ' : ℝ, θ ≤ θ' → ∀ R,
        Sf θ' σ R ≤ Sf θ σ R + (θ' - θ) * σ * Λ) ∧
      (∀ σ θ : ℝ, θ ≤ 1 → ∀ S, S ∉ D → Sf θ σ S ≤ τ S * σ ^ 2) ∧
      (∀ σ : ℝ, ∀ R ∈ D, Sf 0 σ R ≤ c * σ ^ 2) ∧
      (∀ σ : ℝ, ∀ R ∈ D, l * v R * σ ≤ Sf 1 σ R) := by
  classical
  have hB : 0 < u ⬝ᵥ F.hessianOne v / 2 := hC.restrictSystem.2.2.2.2
  obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = u ⬝ᵥ (F.meanMatrix *ᵥ τ) := ⟨_, rfl⟩
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = P - l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) := ⟨_, rfl⟩
  rw [← hPd] at hlt
  have hδ : 0 < δ := by rw [hδd]; linarith
  have hδP : δ ≤ P := by rw [hδd]; linarith [mul_nonneg (sq_nonneg l) hB.le]
  have hv0 : ∀ S, 0 ≤ v S := fun S => by
    by_cases h : S ∈ D
    · exact (hC.right_pos S h).le
    · rw [hC.right_eq_zero S h]
  obtain ⟨w₁, w₀, hw₁0, hw₁D, hw₀0, hw₀D, σ₀, hσ₀, hσ⟩ :=
    exists_two_testVectors hC hF hτ0 hτD hl (half_pos hδ)
  rw [← hPd, ← hδd] at hσ
  obtain ⟨η, hη0, hη1, hηc⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ S, η * w₀ S ≤ c := by
    have hW : 0 ≤ ∑ S, w₀ S := Finset.sum_nonneg fun S _ => hw₀0 S
    have hW1 : 0 < 1 + ∑ S, w₀ S := by linarith
    refine ⟨min 1 (c / (1 + ∑ S, w₀ S)), lt_min one_pos (div_pos hc hW1), min_le_left _ _,
      fun S => ?_⟩
    have h1 : w₀ S ≤ ∑ S, w₀ S :=
      Finset.single_le_sum (fun S _ => hw₀0 S) (Finset.mem_univ S)
    calc min 1 (c / (1 + ∑ S, w₀ S)) * w₀ S ≤ c / (1 + ∑ S, w₀ S) * w₀ S :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (hw₀0 S)
      _ ≤ c / (1 + ∑ S, w₀ S) * (1 + ∑ S, w₀ S) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_pos hc hW1).le
      _ = c := div_mul_cancel₀ c hW1.ne'
  obtain ⟨R₀, -, -⟩ := hC.exists_two_le
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ S ∈ D, m ≤ v S := by
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ
      (fun S => if S ∈ D then v S else 1) ⟨R₀, Finset.mem_univ R₀⟩
    refine ⟨if i₀ ∈ D then v i₀ else 1, ?_, fun S hS => ?_⟩
    · split_ifs with h
      · exact hC.right_pos i₀ h
      · exact one_pos
    · have := hi₀ S (Finset.mem_univ S)
      simp only [if_pos hS] at this
      exact this
  obtain ⟨g, hg⟩ : ∃ g : V → ℝ, ∀ S, g S = l * v S + (w₁ S + τ S) := ⟨_, fun _ => rfl⟩
  have hg0 : ∀ S, 0 ≤ g S := fun S => by
    rw [hg]; exact add_nonneg (mul_nonneg hl.le (hv0 S)) (add_nonneg (hw₁0 S) (hτ0 S))
  have hMg0 : ∀ R', 0 ≤ (F.meanMatrix *ᵥ g) R' := fun R' =>
    Finset.sum_nonneg fun S _ => mul_nonneg (F.meanMatrix_nonneg R' S) (hg0 S)
  have hTg : ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ S, testVector l v w₁ τ σ S ≤ σ * g S := fun σ h0 h1 S => by
    have h5 : σ ^ 2 ≤ σ := by rw [sq]; exact mul_le_of_le_one_left h0 h1
    have h6 := mul_le_mul_of_nonneg_right h5 (add_nonneg (hw₁0 S) (hτ0 S))
    rw [testVector, hg]
    linarith
  have hT₀nn : ∀ σ S, 0 ≤ testVector 0 v w₀ τ σ S := fun σ S => by
    rw [testVector, zero_mul, mul_zero, zero_add]
    exact mul_nonneg (sq_nonneg σ) (add_nonneg (hw₀0 S) (hτ0 S))
  have hT₁nn : ∀ σ : ℝ, 0 ≤ σ → ∀ S, 0 ≤ testVector l v w₁ τ σ S := fun σ h0 S => by
    rw [testVector]
    exact add_nonneg (mul_nonneg h0 (mul_nonneg hl.le (hv0 S)))
      (mul_nonneg (sq_nonneg σ) (add_nonneg (hw₁0 S) (hτ0 S)))
  have hηT : ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀, ∀ S,
      η * testVector 0 v w₀ τ σ S ≤ testVector l v w₁ τ σ S := fun σ hσm S =>
    le_trans (mul_le_of_le_one_left (hT₀nn σ S) hη1) ((hσ σ hσm).2.2.2.1 S)
  have hsegle : ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ S,
      testSegment η l v w₁ w₀ τ θ σ S ≤ testVector l v w₁ τ σ S := fun σ hσm θ hθ0 hθ1 S => by
    have h2 := mul_le_mul_of_nonneg_left (hηT σ hσm S) (sub_nonneg.2 hθ1)
    rw [testSegment]
    linarith
  have hsegnn : ∀ σ : ℝ, 0 ≤ σ → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ S,
      0 ≤ testSegment η l v w₁ w₀ τ θ σ S := fun σ h0 θ hθ0 hθ1 S => by
    rw [testSegment]
    exact add_nonneg (mul_nonneg hθ0 (hT₁nn σ h0 S))
      (mul_nonneg (sub_nonneg.2 hθ1) (mul_nonneg hη0.le (hT₀nn σ S)))
  refine ⟨testSegment η l v w₁ w₀ τ, σ₀, η * (δ / 2) * m, ∑ S, g S, ∑ R', (F.meanMatrix *ᵥ g) R',
    hσ₀, by positivity, Finset.sum_nonneg fun S _ => hg0 S,
    Finset.sum_nonneg fun R' _ => hMg0 R', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσm θ hθ0 hθ1 R hR
    obtain ⟨-, hT1le, hT0le, -, hg1, hg0'⟩ := hσ σ hσm
    have hconv :=
      evalReal_le_convexCombo (F := F) hθ0 hθ1 (x := fun S => 1 - testSegment η l v w₁ w₀ τ θ σ S)
      (a := fun S => 1 - testVector l v w₁ τ σ S) (b := fun S => 1 - η * testVector 0 v w₀ τ σ S)
      (fun S => sub_nonneg.2 ((hsegle σ hσm θ hθ0 hθ1 S).trans (hT1le S)))
      (fun S => sub_nonneg.2 (hT1le S)) (fun S => by linarith [hηT σ hσm S])
      (fun S => le_of_eq (by rw [testSegment]; ring)) R
    have hch := mul_one_sub_evalReal_le hF hη0.le hη1 (y := testVector 0 v w₀ τ σ) (hT₀nn σ) hT0le R
    have e1 := mul_le_mul_of_nonneg_left (hg1 R hR) hθ0
    have e2 := mul_le_mul_of_nonneg_left hch (sub_nonneg.2 hθ1)
    have e3 := mul_le_mul_of_nonneg_left (hg0' R hR)
      (mul_nonneg (sub_nonneg.2 hθ1) hη0.le)
    have hq : 0 ≤ σ ^ 2 * v R := mul_nonneg (sq_nonneg σ) (hv0 R)
    have e4 : 0 ≤ θ * (1 - η) * (δ / 2 * (σ ^ 2 * v R)) :=
      mul_nonneg (mul_nonneg hθ0 (sub_nonneg.2 hη1)) (mul_nonneg (half_pos hδ).le hq)
    have e5 : 0 ≤ (1 - θ) * η * ((P - δ) * (σ ^ 2 * v R)) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 hθ1) hη0.le) (mul_nonneg (sub_nonneg.2 hδP) hq)
    have e6 : η * (δ / 2) * σ ^ 2 * m ≤ η * (δ / 2) * σ ^ 2 * v R :=
      mul_le_mul_of_nonneg_left (hm R hR)
        (mul_nonneg (mul_nonneg hη0.le (half_pos hδ).le) (sq_nonneg σ))
    rw [testSegment]
    linarith only [hconv, e1, e2, e3, e4, e5, e6]
  · intro σ hσm θ hθ0 hθ1 R
    obtain ⟨hσ1, hT1le, -, -, -, -⟩ := hσ σ hσm
    have h1 := F.one_sub_evalReal_le hF (y := fun S => 1 - testSegment η l v w₁ w₀ τ θ σ S)
      (fun S => sub_nonneg.2 ((hsegle σ hσm θ hθ0 hθ1 S).trans (hT1le S)))
      (fun S => sub_le_self _ (hsegnn σ hσm.1.le θ hθ0 hθ1 S)) R
    refine h1.trans ?_
    have h2 : (F.meanMatrix *ᵥ (1 - fun S => 1 - testSegment η l v w₁ w₀ τ θ σ S)) R ≤
        σ * (F.meanMatrix *ᵥ g) R := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      have h3 : (1 - fun S => 1 - testSegment η l v w₁ w₀ τ θ σ S) S =
        testSegment η l v w₁ w₀ τ θ σ S := by
        simp only [Pi.sub_apply, Pi.one_apply, sub_sub_cancel]
      rw [h3]
      calc F.meanMatrix R S * testSegment η l v w₁ w₀ τ θ σ S ≤ F.meanMatrix R S * (σ * g S) :=
            mul_le_mul_of_nonneg_left ((hsegle σ hσm θ hθ0 hθ1 S).trans
              (hTg σ hσm.1.le hσ1 S)) (F.meanMatrix_nonneg R S)
        _ = σ * (F.meanMatrix R S * g S) := by ring
    refine h2.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun R' _ => hMg0 R') (Finset.mem_univ R)) hσm.1.le
  · intro θ hθ0 hθ1 a b ha hab S
    have h1 : testVector l v w₁ τ a S ≤ testVector l v w₁ τ b S := by
      rw [testVector, testVector]
      exact add_le_add (mul_le_mul_of_nonneg_right hab (mul_nonneg hl.le (hv0 S)))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2)
          (add_nonneg (hw₁0 S) (hτ0 S)))
    have h0 : testVector 0 v w₀ τ a S ≤ testVector 0 v w₀ τ b S := by
      rw [testVector, testVector, zero_mul, mul_zero, mul_zero, zero_add, zero_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2)
        (add_nonneg (hw₀0 S) (hτ0 S))
    rw [testSegment, testSegment]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hθ0)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 hη0.le) (sub_nonneg.2 hθ1))
  · intro σ hσm θ θ' hθθ' R
    obtain ⟨hσ1, -, -, -, -, -⟩ := hσ σ hσm
    have h1 : testSegment η l v w₁ w₀ τ θ' σ R - testSegment η l v w₁ w₀ τ θ σ R =
        (θ' - θ) * (testVector l v w₁ τ σ R - η * testVector 0 v w₀ τ σ R) := by
      rw [testSegment, testSegment]; ring
    have h2 : testVector l v w₁ τ σ R - η * testVector 0 v w₀ τ σ R ≤ σ * ∑ S, g S := by
      have h3 := hTg σ hσm.1.le hσ1 R
      have h4 := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun S _ => hg0 S) (Finset.mem_univ R)) hσm.1.le
      linarith [mul_nonneg hη0.le (hT₀nn σ R)]
    have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hθθ')
    linarith
  · intro σ θ hθ1 S hS
    have h2 : 0 ≤ σ ^ 2 * τ S := mul_nonneg (sq_nonneg _) (hτ0 S)
    have h3 : 0 ≤ (1 - θ) * (1 - η) * (σ ^ 2 * τ S) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 hθ1) (sub_nonneg.2 hη1)) h2
    rw [testSegment, testVector, testVector, hC.right_eq_zero S hS, hw₁D S hS, hw₀D S hS]
    linarith
  · intro σ R hR
    have h1 := mul_le_mul_of_nonneg_right (hηc R) (sq_nonneg σ)
    rw [testSegment, testVector, testVector, hτD R hR]
    linarith
  · intro σ R hR
    have h1 := mul_nonneg (sq_nonneg σ) (hw₁0 R)
    rw [testSegment, testVector, testVector, hτD R hR]
    linarith

open scoped Classical in
/-- **Lower comparison on a critical class.** Suppose `(1 - r n) Φ(x n) ≤ x (n + 1)` on the class
with `r n = o(s n)`, `s` is positive, nonincreasing, tends to zero and `∑ s n` diverges,
`x n ≥ τ s_n²` eventually at the rules the class references outside it, and `x n ≥ c s_n²`
eventually on the class. If `l > 0` and `l² B < ⟨u, M τ⟩` then eventually `x n ≥ l v s n` on the
class. Here the class has a branching production, the system `𝔉` is probabilistic, `x n ≤ 1`,
`0 ≤ r n ≤ 1`, `c > 0`, `τ ≥ 0` vanishes on the class, `Φ(y) = 1 - 𝔉(1 - y)`, `M` is its mean
matrix, `u`, `v` are the Perron pair of the class and `B = ½ ⟨u, 𝔉″(𝟙)[v, v]⟩`. -/
theorem IsBranchingPerronPair.eventually_le_superOrbit {D : Set V} {u v : V → ℝ}
    (hC : IsBranchingPerronPair F D u v) (hF : F.IsProbabilistic)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hsa : Antitone s) (hsl : Tendsto s atTop (𝓝 0))
    (hdiv : Tendsto (fun n => ∑ i ∈ Finset.range n, s i) atTop atTop)
    {x : ℕ → V → ℝ} (hx1 : ∀ n S, x n S ≤ 1)
    {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n ≤ 1)
    (hrs : Tendsto (fun n => r n / s n) atTop (𝓝 0))
    (hxs : ∀ n, ∀ R ∈ D, (1 - r n) * (1 - F.evalReal (fun S => 1 - x n S) R) ≤ x (n + 1) R)
    {τ : V → ℝ} (hτ0 : ∀ S, 0 ≤ τ S) (hτD : ∀ S ∈ D, τ S = 0)
    (hout : ∀ᶠ n in atTop, ∀ R ∈ D, ∀ S, S ∉ D → F.meanMatrix R S ≠ 0 → τ S * s n ^ 2 ≤ x n S)
    {c : ℝ} (hc : 0 < c) (hpos : ∀ᶠ n in atTop, ∀ R ∈ D, c * s n ^ 2 ≤ x n R)
    {l : ℝ} (hl : 0 < l)
    (hlt : l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) < u ⬝ᵥ (F.meanMatrix *ᵥ τ)) :
    ∀ᶠ n in atTop, ∀ R ∈ D, l * v R * s n ≤ x n R := by
  obtain ⟨Sf, σ₀, γ, Λ, G, hσ₀, hγ, hΛ, hG, hgain, hΦ, hmono, hlip, hout', hstart, hend⟩ :=
    exists_subSolution_segment hC hF hτ0 hτD hl hlt hc
  have h := eventually_testSegment_end_le hs0 hsa hsl hdiv hx1 hr0 hr1 hrs hxs hσ₀ hγ hΛ hG hgain
    (fun σ hσ θ h0 h1 R _ => hΦ σ hσ θ h0 h1 R) hmono
    (fun σ hσ θ θ' _ h _ R _ => hlip σ hσ θ θ' h R)
    (hout.mono fun n hn θ _ hθ1 R hR S hS hM =>
      (hout' (s n) θ hθ1 S hS).trans (hn R hR S hS hM))
    (hpos.mono fun n hn R hR => (hstart (s n) R hR).trans (hn R hR))
  filter_upwards [h] with n hn R hR
  exact (hend (s n) R hR).trans (hn R hR)

end PricedGrammars.DepthTail
