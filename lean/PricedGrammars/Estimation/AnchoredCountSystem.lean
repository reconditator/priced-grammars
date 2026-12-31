/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.AnchoredSubinvariance
public import PricedGrammars.Estimation.CorpusCounts
public import PricedGrammars.Pricing.CountSystem
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.Estimation.ShareAtCountsClosed

/-!
# Anchored flow: the count system is solvable

A function `N ≥ 0` on productions that conserves flow with a root mass `a` (at every rule,
`N(R) = a(R) + Σ_q N(q)·c_q(R)`) and is anchored at `a` (every rule with `N(R) > 0` is reached,
along productions with `N > 0`, from SOME rule with `a > 0`) has a count matrix of spectral radius
below one. Hence the count system at a positive charge is solved by its Neumann series, every
solution agrees with it on the rules with `N > 0`, and there the solve is positive and at least
every lower bound of the charge. Nothing about the skeleton is assumed: no
reachability, no productivity.

## Main results

* `AnchoredCountSystem.spectralRadius_lt_one_of_multiRoot_balance` — the anchored-subinvariance
  certificate with several roots: an entrywise-nonnegative `M` supported on `C × C`, a vector `x`
  positive on `C`, a nonnegative source `a`, the balance `x = a + Mᵀ·x`, and every `i ∈ C` reached
  through positive entries of `M` from some `t` with `a t > 0` give `ρ(M) < 1`. No nonemptiness of
  the index type is assumed.
* `Skeleton.spectralRadius_countMatrix_lt_one_of_anchored` — for every skeleton, a count vector
  conserving flow with root mass `a` and anchored at `a` has a count matrix of spectral radius
  below one.
* `Skeleton.countSystem_of_anchored` — under the same hypotheses and a strictly positive
  charge: the radius bound, the Neumann solve solves the count system, every solution agrees with
  it on the rules with `N > 0`, and there it is positive and at least every lower bound of the
  charge.
* `Skeleton.eq_of_isAnchored_of_countRows_eq` — two vectors conserving flow with the same
  root mass, the first anchored, with the same count rows `N(p)/N(R)` at every production
  (`0/0 = 0`), are equal.

## Modeling decisions

* The count matrix `countMatrix N` has the zero row at a rule with `N(R) = 0`; under flow
  conservation its column at such a rule also vanishes (a production with `N(p) > 0` forces
  positive mass at every rule it references), so its radius is that of its block on the rules
  with `N > 0`. The certificate is applied with `C` the rules of positive mass and `x` the rule
  masses.
* The statements are for an arbitrary skeleton `H`; at a grammar they are read on the priced
  skeleton of either arm by taking `H := G.cutIf cut`.
* "Every lower bound of the charge" is any real `c` with `c ≤ γ(p)` at every production; it may be
  negative, in which case the bound is weaker than positivity.

## Scope

* The positivity and lower-bound clauses of `countSystem_of_anchored` need the charge strictly
  positive at every production; the radius bound and the solution clauses do not use the charge.
* Uniqueness is on the rules with `N(R) > 0` only: the count system does not constrain the other
  rules, and the Neumann solve takes its junk value `0` there.
* No bound on the radius other than `< 1` is given.
-/

@[expose] public section

open scoped BigOperators Matrix

open Matrix

namespace PricedGrammars

namespace AnchoredCountSystem

open PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Anchored subinvariance with several roots.** Let `M` be entrywise nonnegative and supported
on `C × C`, `x` strictly positive on `C`, `a` nonnegative, with the balance `x = a + Mᵀ·x`, and let
every `i ∈ C` be reached through strictly positive entries of `M` from some `t` with `a t > 0`.
Then `ρ(M) < 1`. -/
theorem spectralRadius_lt_one_of_multiRoot_balance {M : Matrix V V ℝ}
    {x a : V → ℝ} {C : Finset V} (hM : ∀ i j, 0 ≤ M i j)
    (hsupp : ∀ i j, i ∉ C ∨ j ∉ C → M i j = 0) (hx : ∀ i ∈ C, 0 < x i)
    (ha : ∀ i, 0 ≤ a i) (hbal : x = a + Mᵀ *ᵥ x)
    (hanchor : ∀ i ∈ C, ∃ t, 0 < a t ∧ ReachesPos M t i) :
    spectralRadius ℂ (M.map Complex.ofReal) < 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [spectrum.SpectralRadius.of_subsingleton]
    exact zero_lt_one
  have hN : ∀ i j, 0 ≤ (Mᵀ : Matrix V V ℝ) i j := fun i j => by
    rw [Matrix.transpose_apply]; exact hM j i
  have hNsupp : ∀ i j, i ∉ C ∨ j ∉ C → (Mᵀ : Matrix V V ℝ) i j = 0 := by
    intro i j h
    rw [Matrix.transpose_apply]
    exact hsupp j i h.symm
  have hreach : ∀ i ∈ C, ∃ k, 0 < ((Mᵀ ^ k) *ᵥ a) i := by
    intro i hi
    obtain ⟨t, hat, ht⟩ := hanchor i hi
    obtain ⟨k, hk⟩ := exists_pow_pos_of_reachesPos hM ht
    exact ⟨k, pos_transpose_pow_mulVec_of_pow_pos hM ha hat hk⟩
  set κ : V → ℕ := fun i =>
    if h : ∃ k, 0 < ((Mᵀ ^ k) *ᵥ a) i then h.choose else 0 with hκdef
  set K : ℕ := (Finset.univ.sup κ) + 1 with hKdef
  have hKpos : 0 < K := Nat.succ_pos _
  have hκlt : ∀ i : V, κ i < K := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := κ) (Finset.mem_univ i))
  have hκspec : ∀ i ∈ C, 0 < ((Mᵀ ^ κ i) *ᵥ a) i := by
    intro i hi
    have h := hreach i hi
    rw [hκdef]
    simp only [dif_pos h]
    exact h.choose_spec
  have hdef : ∀ i ∈ C, 0 < ∑ k ∈ Finset.range K, ((Mᵀ ^ k) *ᵥ a) i := by
    intro i hi
    refine Finset.sum_pos'
      (fun k _ => Matrix.mulVec_nonneg (Matrix.pow_apply_nonneg hN k) ha i)
      ⟨κ i, Finset.mem_range.mpr (hκlt i), hκspec i hi⟩
  have hcontr : ∀ i ∈ C, ((Mᵀ ^ K) *ᵥ x) i < x i := by
    intro i hi
    have h := Matrix.eq_sum_range_add_pow_mulVec hbal K i
    have := hdef i hi
    linarith
  set d : V → ℝ := fun i => if i ∈ C then x i else 1 with hddef
  have hd : ∀ i, 0 < d i := by
    intro i
    rw [hddef]
    by_cases hi : i ∈ C
    · simpa [hi] using hx i hi
    · simp [hi]
  have hall : ∀ i, ((Mᵀ ^ K) *ᵥ d) i < d i := by
    intro i
    obtain ⟨n, hn⟩ : ∃ n, K = n + 1 := Nat.exists_eq_succ_of_ne_zero hKpos.ne'
    by_cases hi : i ∈ C
    · have heq : ((Mᵀ ^ K) *ᵥ d) i = ((Mᵀ ^ K) *ᵥ x) i := by
        simp only [Matrix.mulVec_apply_eq_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ C
        · rw [hddef]; simp [hj]
        · rw [hn, pow_apply_eq_zero_of_support hNsupp n i j (Or.inr hj),
            zero_mul, zero_mul]
      rw [heq, hddef]
      simpa [hi] using hcontr i hi
    · have hzero : ((Mᵀ ^ K) *ᵥ d) i = 0 := by
        simp only [Matrix.mulVec_apply_eq_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hn, pow_apply_eq_zero_of_support hNsupp n i j (Or.inl hi), zero_mul]
      rw [hzero, hddef]
      simp [hi]
  have hT := Matrix.spectralRadius_lt_one_of_pow_mulVec_lt hN hd hKpos hall
  rwa [Matrix.transpose_map, Matrix.spectralRadius_transpose] at hT

end AnchoredCountSystem

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **An anchored flow has a subcritical count matrix.** On every skeleton, if `N` conserves flow
with root mass `a` and is anchored at `a`, the count matrix of `N` has spectral radius below
one. -/
theorem spectralRadius_countMatrix_lt_one_of_anchored (H : Skeleton V) {N : H.ProdFun}
    {a : V → ℝ} (hflow : H.ConservesFlow N a) (hanch : H.IsAnchored N a) :
    spectralRadius ℂ ((H.countMatrix N).map Complex.ofReal) < 1 := by
  classical
  set C : Finset V := Finset.univ.filter fun R => 0 < H.ruleMass N R with hCdef
  have hmemC : ∀ R, R ∈ C ↔ 0 < H.ruleMass N R := fun R => by
    rw [hCdef, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hnn : ∀ i j, 0 ≤ H.countMatrix N i j := countMatrix_nonneg H hflow.count_nonneg
  have hzero : ∀ {R : V}, ¬ 0 < H.ruleMass N R → ∀ p : H.Production R, N R p = 0 := by
    intro R hR p
    have hsum : H.ruleMass N R = 0 :=
      le_antisymm (not_lt.mp hR) (Finset.sum_nonneg fun q _ => hflow.count_nonneg R q)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hflow.count_nonneg R q).mp hsum p
      (Finset.mem_univ p)
  have hsupp : ∀ i j, i ∉ C ∨ j ∉ C → H.countMatrix N i j = 0 := by
    intro i j h
    rw [countMatrix_apply]
    rcases h with hi | hj
    · rw [(hmemC i).not] at hi
      have h0 : H.ruleMass N i = 0 :=
        le_antisymm (not_lt.mp hi) (Finset.sum_nonneg fun q _ => hflow.count_nonneg i q)
      rw [h0, div_zero]
    · rw [(hmemC j).not] at hj
      rw [Finset.sum_eq_zero, zero_div]
      intro p _
      rcases (hflow.count_nonneg i p).lt_or_eq with hp | hp
      · have hm : H.mult i p j = 0 := by
          by_contra hne
          exact hj (ruleMass_pos_of_conservesFlow hflow hp hne)
        rw [hm, Nat.cast_zero, mul_zero]
      · rw [← hp, zero_mul]
  have hbal : H.ruleMass N = a + (H.countMatrix N)ᵀ *ᵥ H.ruleMass N := by
    funext j
    rw [hflow.balance j, Pi.add_apply, countInflow_apply, Matrix.mulVec_apply_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_apply, countMatrix_apply]
    by_cases hi : 0 < H.ruleMass N i
    · rw [div_mul_cancel₀ _ hi.ne']
    · rw [Finset.sum_eq_zero fun p _ => by
        rw [hzero hi p, zero_mul]]
      rw [zero_div, zero_mul]
  have hreach : ∀ {t R : V}, CountFlow.UsedReaches H (fun T q => 0 < N T q) t R →
      Matrix.ReachesPos (H.countMatrix N) t R := by
    intro t R h
    induction h with
    | refl => exact Matrix.ReachesPos.refl
    | @step T S _ q hq hm ih =>
      refine ih.step ?_
      have hT : 0 < H.ruleMass N T :=
        Finset.sum_pos' (fun p _ => hflow.count_nonneg T p) ⟨q, Finset.mem_univ q, hq⟩
      rw [countMatrix_apply]
      refine div_pos (Finset.sum_pos'
        (fun p _ => mul_nonneg (hflow.count_nonneg T p) (Nat.cast_nonneg _))
        ⟨q, Finset.mem_univ q, mul_pos hq (by exact_mod_cast Nat.pos_of_ne_zero hm)⟩) hT
  refine AnchoredCountSystem.spectralRadius_lt_one_of_multiRoot_balance hnn hsupp
    (fun i hi => (hmemC i).mp hi) hflow.root_nonneg hbal ?_
  intro i hi
  obtain ⟨t, hat, ht⟩ := hanch i ((hmemC i).mp hi)
  exact ⟨t, hat, hreach ht⟩

/-- **Anchoring: the count system is solvable.** On every skeleton, let `N` conserve flow with root
mass `a` and be anchored at `a`, and let the charge `γ` be strictly positive. Then the count
matrix has spectral radius below one; its Neumann solve `E_N` solves the count system at `γ`;
every solution agrees with `E_N` at every rule with `N(R) > 0`; and at those rules `E_N > 0` and
`E_N ≥ c` for every lower bound `c` of the charge. -/
theorem countSystem_of_anchored (H : Skeleton V) (γ : H.ProdFun)
    (hγ : ∀ R (p : H.Production R), 0 < γ R p) (N : H.ProdFun) (a : V → ℝ)
    (hflow : H.ConservesFlow N a) (hanch : H.IsAnchored N a) :
    spectralRadius ℂ ((H.countMatrix N).map Complex.ofReal) < 1 ∧
    H.IsCountSystemSolution γ N (H.countSystemSolution γ N) ∧
    (∀ x : V → ℝ, H.IsCountSystemSolution γ N x →
      ∀ R, 0 < H.ruleMass N R → x R = H.countSystemSolution γ N R) ∧
    (∀ R, 0 < H.ruleMass N R → 0 < H.countSystemSolution γ N R) ∧
    (∀ cmin : ℝ, (∀ R (p : H.Production R), cmin ≤ γ R p) →
      ∀ R, 0 < H.ruleMass N R → cmin ≤ H.countSystemSolution γ N R) := by
  have hrad := spectralRadius_countMatrix_lt_one_of_anchored H hflow hanch
  have hsum := Matrix.summable_pow_apply_of_spectralRadius_lt_one hrad
  -- `E_N = d_N + M_N·E_N` with `M_N·E_N ≥ 0`, so `E_N ≥ d_N`
  have hge : ∀ R, H.countCharge γ N R ≤ H.countSystemSolution γ N R := by
    intro R
    have hE := congrFun (Matrix.neumannSolve_eq hsum (H.countCharge γ N)) R
    have hnn : 0 ≤ ((H.countMatrix N) *ᵥ H.countSystemSolution γ N) R :=
      Matrix.mulVec_nonneg (countMatrix_nonneg H hflow.count_nonneg)
        (countSystemSolution_nonneg H hflow.count_nonneg fun R p => (hγ R p).le) R
    change (H.countMatrix N).neumannSolve (H.countCharge γ N) R = _ at hE
    rw [Pi.add_apply] at hE
    change H.countCharge γ N R ≤ (H.countMatrix N).neumannSolve (H.countCharge γ N) R
    rw [hE]
    exact le_add_of_nonneg_right hnn
  refine ⟨hrad, isCountSystemSolution_countSystemSolution H hsum,
    fun x hx R hR => eq_countSystemSolution_of_isCountSystemSolution H hsum
      (fun _ _ _ hp hm => ruleMass_pos_of_conservesFlow hflow hp hm) hflow.count_nonneg hx R hR,
    fun R hR => ?_, fun cmin hcmin R hR => ?_⟩
  · refine lt_of_lt_of_le ?_ (hge R)
    rw [countCharge_apply]
    obtain ⟨p, -, hp⟩ := Finset.exists_lt_of_sum_lt (by simpa using hR :
      ∑ _p : H.Production R, (0 : ℝ) < ∑ p, N R p)
    exact div_pos (Finset.sum_pos'
      (fun q _ => mul_nonneg (hflow.count_nonneg R q) (hγ R q).le)
      ⟨p, Finset.mem_univ p, mul_pos hp (hγ R p)⟩) hR
  · refine le_trans ?_ (hge R)
    rw [countCharge_apply, le_div_iff₀ hR, ruleMass_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hcmin R p) (hflow.count_nonneg R p)

open MeasureTheory in
open scoped ENNReal in
/-- **Count rows determine an anchored flow.** Two vectors conserving flow with the same root
mass, the first anchored, with the same count rows `N(p)/N(R)` at every production (zeros
allowed, `0/0 = 0`), are equal. -/
theorem eq_of_isAnchored_of_countRows_eq {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {N M : G.ProdFun} {a : V → ℝ}
    (hN : G.ConservesFlow N a) (hM : G.ConservesFlow M a) (hanch : G.IsAnchored N a)
    (hrow : ∀ (R : V) (p : G.Production R), N R p / G.ruleMass N R = M R p / G.ruleMass M R) : N = M
        := by
  classical
  set A := G.countMatrix N with hA
  have hρ : spectralRadius ℂ (A.transpose.map Complex.ofReal) < 1 := by
    rw [Matrix.transpose_map, Matrix.spectralRadius_transpose]
    exact spectralRadius_countMatrix_lt_one_of_anchored G hN hanch
  have hMA : G.countMatrix M = A := by
    ext R S
    rw [hA, countMatrix_apply, countMatrix_apply, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_div_right_comm, mul_div_right_comm (N R p), hrow R p]
  have hinflow : ∀ {K : G.ProdFun}, (∀ R (p : G.Production R), 0 ≤ K R p) → ∀ R,
      G.countInflow K R = ((G.countMatrix K).transpose.mulVec (G.ruleMass K)) R := by
    intro K hK R
    rw [countInflow_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Matrix.transpose_apply, countMatrix_apply]
    by_cases h0 : G.ruleMass K T = 0
    · rw [h0, mul_zero]
      rw [ruleMass_apply] at h0
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun q _ => hK T q).1 h0 q (Finset.mem_univ q),
        zero_mul]
    · rw [div_mul_cancel₀ _ h0]
  have hbal : ∀ {K : G.ProdFun}, G.ConservesFlow K a →
      G.ruleMass K = a + (G.countMatrix K).transpose.mulVec (G.ruleMass K) :=
    fun {K} hK => funext fun R => by
      rw [hK.balance R, Pi.add_apply, hinflow hK.count_nonneg R]
  have hn := Matrix.eq_neumannSolve_of_spectralRadius_lt_one hρ (hbal hN)
  have hm := Matrix.eq_neumannSolve_of_spectralRadius_lt_one hρ
    (by rw [← hMA]; exact hbal hM)
  have hmass : G.ruleMass N = G.ruleMass M := hn.trans hm.symm
  funext R p
  rcases (Finset.sum_nonneg fun q _ => hN.count_nonneg R q :
      (0 : ℝ) ≤ ∑ q : G.Production R, N R q).lt_or_eq with hpos | hzero
  · rw [← ruleMass_apply] at hpos
    have h := hrow R p
    rw [← hmass, div_left_inj' hpos.ne'] at h
    exact h
  · have hzM : G.ruleMass M R = 0 := by rw [← hmass, ruleMass_apply, ← hzero]
    rw [ruleMass_apply] at hzM
    rw [(Finset.sum_eq_zero_iff_of_nonneg fun q _ => hN.count_nonneg R q).1 hzero.symm p
        (Finset.mem_univ p),
      (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hM.count_nonneg R q).1 hzM p
        (Finset.mem_univ p)]

end Skeleton

end PricedGrammars
