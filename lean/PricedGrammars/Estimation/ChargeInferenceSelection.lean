/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.DerivationLaw.BranchingProcess.Acyclic
public import PricedGrammars.Estimation.ChargeInference
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.NeumannSolvePruning
import PricedGrammars.Classical.NonnegMatrix.SubharmonicVanishing
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.Classical.NonnegMatrix.SupersolutionDefect
import PricedGrammars.Estimation.ChargeInferenceCone
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# When the inference region is empty: the selection problem

Let `Q` be a proper, strictly positive, subcritical law on a skeleton. A selection
`σ` picks one production at every rule; its matrix is `A_σ(R,S) = n_R·Q(σ(R)|R)·c_{σ(R)}(S)`, and
`T(E)(R) = max_p n_R·Q(p|R)·Σ_S c_p(S)·E(S)` is the Bellman operator of the selection problem.
This file proves that the inference region `{E > 0 : γ_E > 0}` is nonempty exactly when every
selection matrix has spectral radius below one. Then the Bellman equation `E = 𝟙 + T(E)` has
exactly one positive solution: it is the largest value `v_σ = Σ_k A_σ^k 𝟙` over the selections,
attained by a selection that is greedy for it, it is reached by every run of policy improvement,
it lies in the inference region, and its candidate charge is at least `1/(n_R·Q(p|R))`, with
equality at every maximising production. On an acyclic skeleton every selection matrix is
nilpotent, so the region is never empty. When it is empty, a selection of radius at least one is a
certificate that no positive charge prices `Q` at equal shares, and the cross shares at every
positive charge are then never all equal.

## Main results

* `Skeleton.realRadius_selectionMatrix_lt_one_of_mem_inferenceRegion` — a vector of the
  region is strictly subinvariant for every selection matrix, whose radius is then below one.
* `Skeleton.le_neumannSolve_of_le_affine` — a subsolution of `x = d + M·x` lies below the
  Neumann solve of a nonnegative `M` of spectral radius below one.
* `Skeleton.neumannSolve_selectionMatrix_le_of_bellman`,
  `Skeleton.exists_neumannSolve_selectionMatrix_eq_of_bellman`,
  `Skeleton.eq_of_bellman`, `Skeleton.exists_bellman_pos` — the Bellman equation.
* `Skeleton.policyIteration_eventually_eq` — policy improvement reaches the solution.
* `Skeleton.one_div_le_candidateCharge_of_bellman`,
  `Skeleton.candidateCharge_eq_of_bellman_of_eq`,
  `Skeleton.mem_inferenceRegion_of_bellman`
  — the candidate charge of the solution.
* `Skeleton.isNilpotent_selectionMatrix` — nilpotency on an acyclic skeleton.
* `Skeleton.inferenceRegion_nonempty_iff`,
  `Skeleton.inferenceRegion_nonempty_of_realRadius_lt_one`,
  `Skeleton.existsUnique_bellman_pos`, `Skeleton.hasSum_selectionMatrix_pow_mulVec_one`,
  `Skeleton.inferenceRegion_nonempty_of_isAcyclic` — the selection criterion, the unique
  positive solution of the Bellman equation, the value of a selection as a convergent series, and
  the nonempty region on an acyclic skeleton.
* `Skeleton.exists_one_le_realRadius_of_inferenceRegion_eq_empty`,
  `Skeleton.chart_equalShares_ne_of_one_le_realRadius`,
  `Skeleton.chartInv_ne_equalShares_of_one_le_realRadius` — the certificate of emptiness.

## Modeling decisions

* **Selections.** A selection is `σ : (R : V) → G.Production R`, the convention of the
  selection matrix: one production at every rule.
* **Values.** The value of a selection is the `Matrix.neumannSolve (A_σ) 𝟙`, paired with
  the `HasSum` of its series, so it is never a junk value where it is used.
* **Policy improvement** is stated on every sequence of selections each greedy for the value of the
  previous one; no particular tie-breaking rule is fixed.
* **Radius.** Spectral radii are read by `Matrix.realRadius`, the complex spectral radius as a real.

## Scope

The emptiness criterion, the Bellman equation and its solution, and the certificate of emptiness,
at a proper, strictly positive, subcritical law on a skeleton. The shape of the region
is elsewhere.

## Tags

charge inference, selection, policy iteration, Bellman equation, spectral radius, Collatz–Wielandt,
nilpotent, acyclic
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The candidate charge of a Bellman solution is bounded below** by `1/(n_R·Q(p|R))`: on a
skeleton, at a strictly positive `Q`, if `E = 𝟙 + T(E)` then
`γ_E(p) ≥ 1/(n_R·Q(p|R))` at every production. -/
theorem one_div_le_candidateCharge_of_bellman {Q : G.ProdFun}
    (hQpos : G.IsPositiveLaw Q) {E : V → ℝ} (hE : ∀ R, E R = 1 + G.selectionBellman Q E R)
    (R : V) (p : G.Production R) :
    1 / ((G.n R : ℝ) * Q R p) ≤ G.candidateCharge Q E R p := by
  have hnQ : 0 < (G.n R : ℝ) * Q R p :=
    mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))) (hQpos R p)
  have hle := le_selectionBellman Q E p
  rw [candidateCharge_apply, le_sub_iff_add_le, div_add' _ _ _ hnQ.ne',
    div_le_div_iff_of_pos_right hnQ, hE R]
  linarith

/-- **Equality at a maximising production**: if `E = 𝟙 + T(E)`, `T` the Bellman operator, and `p`
attains the maximum `T(E)(R)`, then the candidate charge is `γ_E(p) = 1/(n_R·Q(p|R))` (strictly
positive `Q`). -/
theorem candidateCharge_eq_of_bellman_of_eq {Q : G.ProdFun}
    (hQpos : G.IsPositiveLaw Q) {E : V → ℝ} (hE : ∀ R, E R = 1 + G.selectionBellman Q E R)
    {R : V} {p : G.Production R}
    (hp : (G.n R : ℝ) * Q R p * ∑ S, (G.mult R p S : ℝ) * E S = G.selectionBellman Q E R) :
    G.candidateCharge Q E R p = 1 / ((G.n R : ℝ) * Q R p) := by
  have hnQ : 0 < (G.n R : ℝ) * Q R p :=
    mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))) (hQpos R p)
  rw [candidateCharge_apply, hE R, ← hp, eq_div_iff hnQ.ne', sub_mul, div_mul_cancel₀ _ hnQ.ne']
  ring

/-- **A positive Bellman solution lies in the inference region** (strictly positive
`Q`). -/
theorem mem_inferenceRegion_of_bellman {Q : G.ProdFun}
    (hQpos : G.IsPositiveLaw Q) {E : V → ℝ} (hpos : ∀ R, 0 < E R)
    (hE : ∀ R, E R = 1 + G.selectionBellman Q E R) : E ∈ G.inferenceRegion Q :=
  ⟨hpos, fun R p => lt_of_lt_of_le
    (one_div_pos.2 (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))) (hQpos R p)))
    (one_div_le_candidateCharge_of_bellman hQpos hE R p)⟩

section Radius

variable [DecidableEq V]

/-- **Collatz–Wielandt at the inference region**: if the region contains a vector, every
selection matrix has spectral radius below one (proper, strictly positive `Q`). -/
theorem realRadius_selectionMatrix_lt_one_of_mem_inferenceRegion
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) {E : V → ℝ}
    (hE : E ∈ G.inferenceRegion Q) (σ : (R : V) → G.Production R) :
    realRadius (G.selectionMatrix Q σ) < 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [realRadius_eq_zero_of_isEmpty]
    exact zero_lt_one
  · rw [realRadius_lt_one_iff]
    refine Matrix.spectralRadius_lt_one_of_pow_mulVec_lt (selectionMatrix_nonneg hQp.1 σ)
      hE.1 one_pos fun i => ?_
    rw [pow_one]
    exact mulVec_selectionMatrix_lt_of_mem_inferenceRegion hQpos hE σ i

/-- **A subsolution lies below the Neumann solve.** For a nonnegative `M` of spectral radius below
one, `x ≤ d + M·x` coordinatewise gives `x ≤ Σ_k M^k d`. -/
theorem le_neumannSolve_of_le_affine {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hρ : spectralRadius ℂ (M.map Complex.ofReal) < 1) {d x : V → ℝ}
    (hx : ∀ i, x i ≤ (d + M *ᵥ x) i) (i : V) : x i ≤ M.neumannSolve d i := by
  have hv : M.neumannSolve d = d + M *ᵥ M.neumannSolve d :=
    Matrix.neumannSolve_affine hρ d
  set v := M.neumannSolve d with hvdef
  set y : V → ℝ := fun j => max (x j - v j) 0 with hydef
  have hy0 : ∀ j, 0 ≤ y j := fun j => le_max_right _ _
  have hyle : ∀ j, y j ≤ (M *ᵥ y) j := by
    intro j
    have hMy : 0 ≤ (M *ᵥ y) j := Finset.sum_nonneg fun k _ => mul_nonneg (hM j k) (hy0 k)
    refine max_le ?_ hMy
    have h1 : x j - v j ≤ (M *ᵥ (x - v)) j := by
      have hxj := hx j
      have hvj := congrFun hv j
      simp only [Pi.add_apply] at hxj hvj
      rw [mulVec_sub, Pi.sub_apply]
      linarith
    have h2 : (M *ᵥ (x - v)) j ≤ (M *ᵥ y) j :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hM j k)
    linarith
  have hyi := Matrix.eq_zero_of_le_mulVec hM hρ hy0 hyle i
  have hle : x i - v i ≤ y i := le_max_left _ _
  linarith

variable {Q : G.ProdFun}

/-- **A selection's value lies below a Bellman solution**: if the matrix `A_σ` of a selection has
radius below one, `Q ≥ 0` and `E = 𝟙 + T(E)`, then `Σ_k A_σ^k 𝟙 ≤ E`. -/
theorem neumannSolve_selectionMatrix_le_of_bellman (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p)
    {σ : (R : V) → G.Production R} (hρ : realRadius (G.selectionMatrix Q σ)
        < 1)
    {E : V → ℝ} (hE : ∀ R, E R = 1 + G.selectionBellman Q E R) :
    (G.selectionMatrix Q σ).neumannSolve 1 ≤ E := fun i =>
  neumannSolve_le_of_residual_nonneg (summable_pow_apply_of_realRadius_lt_one hρ)
    (selectionMatrix_nonneg hQ σ)
    (fun R => by
      rw [Pi.add_apply, Pi.one_apply, hE R]
      linarith [mulVec_selectionMatrix_le_selectionBellman G Q σ E R]) i

/-- **A Bellman solution is the value of a selection**: if `E = 𝟙 + T(E)` and every selection matrix
has radius below one, some selection has `Σ_k A_σ^k 𝟙 = E`. -/
theorem exists_neumannSolve_selectionMatrix_eq_of_bellman
    (hρ : ∀ σ : (R : V) → G.Production R,
      realRadius (G.selectionMatrix Q σ) < 1)
    {E : V → ℝ} (hE : ∀ R, E R = 1 + G.selectionBellman Q E R) :
    ∃ σ : (R : V) → G.Production R,
      (G.selectionMatrix Q σ).neumannSolve 1 = E := by
  obtain ⟨σ, hσ⟩ := G.exists_mulVec_selectionMatrix_eq_selectionBellman Q E
  refine ⟨σ, neumannSolve_eq_of_residual_eq_zero (summable_pow_apply_of_realRadius_lt_one (hρ σ))
    (funext fun R => ?_)⟩
  rw [Pi.add_apply, Pi.one_apply, hσ]
  exact hE R

/-- **The Bellman equation has at most one solution** when every selection matrix has radius below
one and `Q ≥ 0`: each solution is the value of a selection and dominates every value. -/
theorem eq_of_bellman (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hρ : ∀ σ : (R : V) → G.Production R,
      realRadius (G.selectionMatrix Q σ) < 1)
    {E F : V → ℝ} (hE : ∀ R, E R = 1 + G.selectionBellman Q E R)
    (hF : ∀ R, F R = 1 + G.selectionBellman Q F R) : E = F := by
  obtain ⟨σ, hσ⟩ := exists_neumannSolve_selectionMatrix_eq_of_bellman hρ hE
  obtain ⟨τ, hτ⟩ := exists_neumannSolve_selectionMatrix_eq_of_bellman hρ hF
  refine le_antisymm ?_ ?_
  · rw [← hσ]
    exact neumannSolve_selectionMatrix_le_of_bellman hQ (hρ σ) hF
  · rw [← hτ]
    exact neumannSolve_selectionMatrix_le_of_bellman hQ (hρ τ) hE

/-- **A value below the next greedy value**: if `σ'` is greedy for the value `v_σ` of `σ`
(`A_{σ'}·v_σ = T(v_σ)`), then `v_σ ≤ v_{σ'}` (the matrices `A_σ` and `A_{σ'}` of radius below one,
`Q ≥ 0`). -/
theorem neumannSolve_le_neumannSolve_of_greedy (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p)
    {σ σ' : (R : V) → G.Production R}
    (hσ : realRadius (G.selectionMatrix Q σ) < 1) (hσ' : realRadius (G.selectionMatrix Q σ') < 1)
    (hgreedy : G.selectionMatrix Q σ' *ᵥ (G.selectionMatrix Q σ).neumannSolve 1 =
      G.selectionBellman Q ((G.selectionMatrix Q σ).neumannSolve 1)) :
    (G.selectionMatrix Q σ).neumannSolve 1 ≤ (G.selectionMatrix Q σ').neumannSolve 1 := by
  have hv := Matrix.neumannSolve_affine ((realRadius_lt_one_iff _).1 hσ) 1
  refine le_neumannSolve_of_le_affine (selectionMatrix_nonneg hQ σ')
    ((realRadius_lt_one_iff _).1 hσ') fun R => ?_
  have hR := congrFun hv R
  rw [Pi.add_apply] at hR ⊢
  rw [hgreedy]
  rw [hR]
  linarith [mulVec_selectionMatrix_le_selectionBellman G Q σ
    ((G.selectionMatrix Q σ).neumannSolve 1) R]

/-- **The Bellman equation has a positive solution** when every selection matrix has radius below
one and `Q ≥ 0`: the value of a selection of largest total value is greedy for itself. -/
theorem exists_bellman_pos (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hρ : ∀ σ : (R : V) → G.Production R,
      realRadius (G.selectionMatrix Q σ) < 1) :
    ∃ E : V → ℝ, (∀ R, 0 < E R) ∧ ∀ R, E R = 1 + G.selectionBellman Q E R := by
  have hne : Nonempty ((R : V) → G.Production R) :=
    ⟨fun R => (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero Fintype.card_ne_zero)).some⟩
  obtain ⟨σ, hσmax⟩ := Finite.exists_max fun σ : (R : V) → G.Production R =>
    ∑ R, (G.selectionMatrix Q σ).neumannSolve 1 R
  set v := (G.selectionMatrix Q σ).neumannSolve 1 with hvdef
  obtain ⟨σ', hσ'⟩ := G.exists_mulVec_selectionMatrix_eq_selectionBellman Q v
  have hle : v ≤ (G.selectionMatrix Q σ').neumannSolve 1 :=
    neumannSolve_le_neumannSolve_of_greedy hQ (hρ σ) (hρ σ') hσ'
  have heq : (G.selectionMatrix Q σ').neumannSolve 1 = v := by
    refine le_antisymm (fun R => not_lt.1 fun hlt => ?_) hle
    exact absurd (hσmax σ') (not_le.2
      (Finset.sum_lt_sum (fun R _ => hle R) ⟨R, Finset.mem_univ _, hlt⟩))
  have hv' := Matrix.neumannSolve_affine ((realRadius_lt_one_iff _).1 (hρ σ')) 1
  rw [heq, hσ'] at hv'
  refine ⟨v, fun R => lt_of_lt_of_le one_pos (Matrix.one_le_neumannSolve_one
    (selectionMatrix_nonneg hQ σ) ((realRadius_lt_one_iff _).1 (hρ σ)) R), fun R => ?_⟩
  exact congrFun hv' R

/-- **Policy improvement reaches the Bellman solution.** If every selection matrix has radius
below one, `Q ≥ 0`, `E = 𝟙 + T(E)`, and each selection of a sequence is greedy for the value of
the previous one, then the value is `E` from some step on: the values increase, they range over
finitely many selections, and a value repeated by the greedy step solves the Bellman equation. -/
theorem policyIteration_eventually_eq (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hρ : ∀ σ : (R : V) → G.Production R,
      realRadius (G.selectionMatrix Q σ) < 1)
    {E : V → ℝ} (hE : ∀ R, E R = 1 + G.selectionBellman Q E R)
    (σs : ℕ → (R : V) → G.Production R)
    (hgreedy : ∀ k : ℕ, G.selectionMatrix Q (σs (k + 1)) *ᵥ
        (G.selectionMatrix Q (σs k)).neumannSolve 1 =
      G.selectionBellman Q ((G.selectionMatrix Q (σs k)).neumannSolve 1)) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (G.selectionMatrix Q (σs k)).neumannSolve 1 = E := by
  set v : ℕ → V → ℝ := fun k => (G.selectionMatrix Q (σs k)).neumannSolve 1 with hvdef
  have hmono : ∀ k, v k ≤ v (k + 1) := fun k =>
    neumannSolve_le_neumannSolve_of_greedy hQ (hρ _) (hρ _) (hgreedy k)
  have hfix : ∀ k, v (k + 1) = v k → v k = E := fun k hk => by
    have h : v (k + 1) = 1 + G.selectionMatrix Q (σs (k + 1)) *ᵥ v (k + 1) :=
      Matrix.neumannSolve_affine ((realRadius_lt_one_iff _).1 (hρ (σs (k + 1)))) 1
    have hg : G.selectionMatrix Q (σs (k + 1)) *ᵥ v k = G.selectionBellman Q (v k) := hgreedy k
    rw [hk, hg] at h
    exact eq_of_bellman hQ hρ (fun R => congrFun h R) hE
  have hstep : ∀ k, v k = E → v (k + 1) = E := fun k hk => by
    refine neumannSolve_eq_of_residual_eq_zero
      (summable_pow_apply_of_realRadius_lt_one (hρ (σs (k + 1)))) (funext fun R => ?_)
    have hg := hgreedy k
    change _ *ᵥ v k = G.selectionBellman Q (v k) at hg
    rw [hk] at hg
    rw [Pi.add_apply, Pi.one_apply, hg]
    exact hE R
  have hK : ∃ K, v K = E := by
    by_contra hno
    push Not at hno
    have hlt : ∀ k, v k < v (k + 1) := fun k =>
      lt_of_le_of_ne (hmono k) fun h => hno k (hfix k h.symm)
    have hinj : Function.Injective σs := fun a b hab =>
      (strictMono_nat_of_lt_succ hlt).injective (by simp only [hvdef, hab])
    exact not_injective_infinite_finite σs hinj
  obtain ⟨K, hKE⟩ := hK
  refine ⟨K, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact hKE
  | succ k _ ih => exact hstep k ih

/-- **On an acyclic skeleton the entries of the powers of a selection matrix vanish below the
rank**: `(A_σ^k)(R,S) ≠ 0` forces `rank S + k ≤ rank R`. Here `rank` strictly decreases along every
reference of every production. -/
theorem rank_add_le_of_selectionMatrix_pow_ne_zero {rank : V → ℕ}
    (hrank : G.RankDecreasing rank) (σ : (R : V) → G.Production R) :
    ∀ (k : ℕ) {R S : V}, (G.selectionMatrix Q σ ^ k) R S ≠ 0 → rank S + k ≤ rank R := by
  intro k
  induction k with
  | zero =>
    intro R S h
    rw [pow_zero] at h
    by_cases hRS : R = S
    · rw [hRS]
      exact le_rfl
    · exact absurd (Matrix.one_apply_ne hRS) h
  | succ k ih =>
    intro R S h
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hRT : G.selectionMatrix Q σ R T ≠ 0 := left_ne_zero_of_mul hT
    have hTS := ih (right_ne_zero_of_mul hT)
    rw [selectionMatrix_apply G Q σ] at hRT
    have hmult : G.mult R (σ R) T ≠ 0 := fun h0 => hRT (by rw [h0]; simp)
    have hlt : rank T < rank R := hrank (σ R) hmult
    omega

/-- **On an acyclic skeleton every selection matrix is nilpotent.** -/
theorem isNilpotent_selectionMatrix (hacyc : G.IsAcyclic)
    (σ : (R : V) → G.Production R) : IsNilpotent (G.selectionMatrix Q σ)
        := by
  obtain ⟨rank, hrank⟩ := hacyc
  refine ⟨Finset.univ.sup rank + 1, ?_⟩
  ext R S
  by_contra h
  have h1 := rank_add_le_of_selectionMatrix_pow_ne_zero hrank σ _ h
  have h2 : rank R ≤ Finset.univ.sup rank := Finset.le_sup (Finset.mem_univ R)
  rw [Matrix.zero_apply] at h
  omega

end Radius

section Theory

variable [DecidableEq V]

/-- **Selections of radius below one make the inference region nonempty**: at a proper,
strictly positive `Q`, if every selection matrix has spectral radius below one,
the positive solution of the Bellman equation lies in the inference region. -/
theorem inferenceRegion_nonempty_of_realRadius_lt_one {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hρ : ∀ σ : (R : V) → G.Production R,
      realRadius (G.selectionMatrix Q σ) < 1) :
    (G.inferenceRegion Q).Nonempty := by
  obtain ⟨E, hpos, hE⟩ := exists_bellman_pos hQp.1 hρ
  exact ⟨E, mem_inferenceRegion_of_bellman hQpos hpos hE⟩

/-- **The selection criterion.** On a skeleton, at a proper, strictly positive `Q`,
the inference region is nonempty exactly when every selection matrix has spectral radius below
one. -/
theorem inferenceRegion_nonempty_iff {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) :
    (G.inferenceRegion Q).Nonempty ↔
      ∀ σ : (R : V) → G.Production R,
        realRadius (G.selectionMatrix Q σ) < 1 :=
  ⟨fun ⟨_, hE⟩ σ => realRadius_selectionMatrix_lt_one_of_mem_inferenceRegion hQp hQpos hE σ,
    inferenceRegion_nonempty_of_realRadius_lt_one hQp hQpos⟩

/-- **The Bellman equation has exactly one positive solution** when every selection matrix of the
nonnegative rows `Q` has spectral radius below one. -/
theorem existsUnique_bellman_pos {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hρ : ∀ σ : (R : V) → G.Production R,
      realRadius (G.selectionMatrix Q σ) < 1) :
    ∃! E : V → ℝ, (∀ R, 0 < E R) ∧ ∀ R, E R = 1 + G.selectionBellman Q E R := by
  obtain ⟨E, hpos, hE⟩ := exists_bellman_pos hQ hρ
  exact ⟨E, ⟨hpos, hE⟩, fun F ⟨_, hF⟩ => eq_of_bellman hQ hρ hF hE⟩

/-- **The value of a selection of radius below one is a convergent series**:
`Σ_k A_σ^k 𝟙` sums to the Neumann solve of `A_σ` at `𝟙`. -/
theorem hasSum_selectionMatrix_pow_mulVec_one {Q : G.ProdFun}
    {σ : (R : V) → G.Production R}
    (hρ : realRadius (G.selectionMatrix Q σ) < 1) :
    HasSum (fun k : ℕ => (G.selectionMatrix Q σ ^ k) *ᵥ (1 : V → ℝ))
      ((G.selectionMatrix Q σ).neumannSolve 1) :=
  Pi.hasSum.2 fun i => Matrix.hasSum_neumannSolve ((realRadius_lt_one_iff _).1 hρ) 1 i

omit [DecidableEq V] in
/-- **On an acyclic skeleton the inference region is never empty** (a proper, strictly
positive `Q`): every selection matrix is nilpotent, so of spectral radius below one. -/
theorem inferenceRegion_nonempty_of_isAcyclic {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (hacyc : G.IsAcyclic) :
    (G.inferenceRegion Q).Nonempty := by
  classical
  exact inferenceRegion_nonempty_of_realRadius_lt_one hQp hQpos fun σ =>
    realRadius_lt_one_of_isNilpotent (selectionMatrix_nonneg hQp.1 σ)
      (isNilpotent_selectionMatrix hacyc σ)

/-- **An empty inference region has a selection of radius at least one**: at a proper,
strictly positive `Q`. -/
theorem exists_one_le_realRadius_of_inferenceRegion_eq_empty {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (hempty : G.inferenceRegion Q = ∅) :
    ∃ σ : (R : V) → G.Production R,
      1 ≤ realRadius (G.selectionMatrix Q σ) := by
  by_contra hno
  push Not at hno
  have hmem := inferenceRegion_nonempty_of_realRadius_lt_one hQp hQpos hno
  rw [hempty] at hmem
  exact Set.not_nonempty_empty hmem

/-- **A selection of radius at least one certifies that no positive charge prices `Q` at equal
shares**: on a skeleton, at a proper, strictly positive, subcritical `Q`. -/
theorem chart_equalShares_ne_of_one_le_realRadius {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q)
    {σ : (R : V) → G.Production R}
    (h1 : 1 ≤ realRadius (G.selectionMatrix Q σ)) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    G.chart γ G.equalShares ≠ Q := fun hchart => by
  obtain ⟨E, hE, -⟩ := (chart_equalShares_eq_iff hQp hQpos hQsub hγ).1 hchart
  exact absurd (realRadius_selectionMatrix_lt_one_of_mem_inferenceRegion hQp hQpos hE σ)
    (not_lt.2 h1)

/-- **A selection of radius at least one certifies that the shares the chart reads off `Q` at any
positive charge are never the equal shares**: on a skeleton, at a proper, strictly positive,
subcritical `Q`. -/
theorem chartInv_ne_equalShares_of_one_le_realRadius {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q)
    {σ : (R : V) → G.Production R}
    (h1 : 1 ≤ realRadius (G.selectionMatrix Q σ)) {B : G.ProdFun} (hB : G.IsPositiveCharge B) :
    G.chartInv B Q ≠ G.equalShares := fun hinv =>
  chart_equalShares_ne_of_one_le_realRadius hQp hQpos hQsub h1 hB
    ((ImportedLaw.chartInv_eq_equalShares_iff hB hQp hQpos hQsub).1 hinv)

end Theory

end Skeleton

end PricedGrammars
