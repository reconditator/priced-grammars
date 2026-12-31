/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.Basic
import PricedGrammars.Classical.Analysis.ProductOfSmallSteps

/-!
# The least solution of a monotone polynomial system

For a monotone polynomial system `𝔉` on a finite set `V` (`MonotonePolySystem`), with no
hypothesis beyond the one a statement names, this file proves that the least fixed point `Z` of
`𝔉` in `[0, ∞]^V` is reached by the iteration from zero, lies below every supersolution, is
finite below a real supersolution and is then the least nonnegative real solution; and the
*divergence bridge*: a point below `Z`, positive on a set `C`, at which the Jacobian restricted to
`C` has spectral radius above one forces `Z = ∞` somewhere on `C`.

## Main results

* `MonotonePolySystem.eval_leastSolution` — closure: `𝔉(Z) = Z`.
* `MonotonePolySystem.iSup_iterate` — `Z = sup_n 𝔉^n(0)`, the iteration being nondecreasing
  (`MonotonePolySystem.monotone_iterate`); `MonotonePolySystem.isLeast_leastSolution` — `Z` is
  the least solution in `[0, ∞]^V`.
* `MonotonePolySystem.leastSolution_le_of_eval_le` — the supersolution bound: `𝔉(Y) ≤ Y` in
  `[0, ∞]^V` gives `Z ≤ Y`; `MonotonePolySystem.eq_top_of_iSup_iterate_eq_top` — a coordinate on
  which the iteration is unbounded is infinite in every supersolution.
* `MonotonePolySystem.iterate_eq_ofReal` — the iteration from zero is the real iteration.
* `MonotonePolySystem.leastSolution_le_ofReal` — a real supersolution `b ≥ 0` bounds `Z ≤ b`.
* `MonotonePolySystem.evalReal_toReal_leastSolution`,
  `MonotonePolySystem.isLeast_toReal_leastSolution`,
  `MonotonePolySystem.tendsto_iterate_evalReal` — when `Z` is finite at every variable, its real
  values solve the real system, are its least nonnegative real supersolution, and are the limit
  of the real iteration from zero (the last at each variable where `Z` is finite).
* `MonotonePolySystem.leastSolution_le_one` — for a probabilistic system, `Z ≤ 𝟙`.
* `MonotonePolySystem.exists_leastSolution_eq_top_of_one_lt_spectralRadius` — **the divergence
  bridge**: for `y ∈ [0, ∞)^V` with `y ≤ Z` and `y > 0` on `C`, `ρ(𝔉′(y)|_C) > 1` gives a
  variable of `C` with `Z = ∞`; `MonotonePolySystem.spectralRadius_jacobian_blockOn_le_one` —
  the same read on a least solution finite on `C`: `ρ(𝔉′(y)|_C) ≤ 1`.
* `MonotonePolySystem.eval_add_jacobian_le` — the descent behind the bridge: lowering a point by
  `e`, to a point still above `θ y` with `θ ∈ [0, 1]`, lowers `𝔉` by at least `θ^N·𝔉′(y)·e`, `N` a
  bound on the degrees.
* Inequalities in `[0, ∞]`: `ENNReal.iSup_mul_iSup_of_monotone`,
  `ENNReal.prod_iSup_of_monotone` (finite products commute with suprema of monotone families),
  `ENNReal.pow_add_mul_pow_le_add_pow` (`Y^n + n·e·Y^{n−1} ≤ (Y + e)^n`) and
  `ENNReal.prod_pow_add_mul_sum_le` (the descent of one product of powers).

## Modeling decisions

* Everything is read in `[0, ∞]^V` with `0 · ∞ = 0`, the convention of `ℝ≥0∞`; real statements go
  through `ENNReal.ofReal` and `ENNReal.toReal`, and each says where finiteness is assumed.
* The spectral radius of a real matrix is that of its complexification,
  `spectralRadius ℂ (A.map Complex.ofReal)`, valued in `ℝ≥0∞`; the restriction to a set `C` is the
  zero-padded principal block `Matrix.blockOn`. With `C = Set.univ` it is the whole matrix.
* "The point lies below the least solution" is `ENNReal.ofReal (y S) ≤ Z S` at every variable,
  which allows `Z` to be infinite outside `C`.
* The bridge is proved by a supersolution: were `Z` finite on `C`, a nonnegative vector `v` with
  `𝔉′(y)|_C v ≥ r v`, `r > 1`, gives `Z − ε v` (truncated subtraction in `[0, ∞]`) with
  `𝔉(Z − ε v) ≤ Z − ε v` for small `ε > 0`, and the supersolution bound puts `Z` strictly below
  itself. All of the descent is carried out in `[0, ∞]` without subtraction, so infinite values of
  `Z` off `C` need no separate treatment.

## Scope

* The bridge is one-directional: a radius above one forces an infinite value on `C` (at a variable
  not identified); nothing here derives finiteness from a radius bound, and nothing is claimed at
  radius exactly one.
* The bridge assumes the point positive on `C`; whether that can be weakened is not addressed.
* That `MonotonePolySystem.jacobian` is the Fréchet derivative of the real system is not proved;
  what is used about it is the descent inequality.
* No uniqueness of solutions, and no rate of convergence of the iteration, is proved here.

## Tags

monotone polynomial system, least fixed point, Kleene iteration, supersolution, divergence,
spectral radius, Jacobian
-/

@[expose] public section

open scoped ENNReal Topology Matrix

open Filter

namespace ENNReal

/-- **The supremum of a product of two monotone families is the product of the suprema** in
`[0, ∞]`, along a directed index. -/
theorem iSup_mul_iSup_of_monotone {ι : Type*} [Preorder ι] [IsDirectedOrder ι] {f g : ι → ℝ≥0∞}
    (hf : Monotone f) (hg : Monotone g) : (⨆ i, f i) * ⨆ i, g i = ⨆ i, f i * g i := by
  refine le_antisymm ?_ (iSup_le fun i => mul_le_mul' (le_iSup f i) (le_iSup g i))
  rw [ENNReal.iSup_mul]
  refine iSup_le fun i => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun j => ?_
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  exact (mul_le_mul' (hf hik) (hg hjk)).trans (le_iSup (fun k => f k * g k) k)

/-- **Finite products commute with suprema of monotone families** in `[0, ∞]`, along a directed
index. -/
theorem prod_iSup_of_monotone {α ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (s : Finset α) {f : α → ι → ℝ≥0∞} (hf : ∀ a, Monotone (f a)) :
    ∏ a ∈ s, ⨆ i, f a i = ⨆ i, ∏ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    simp_rw [Finset.prod_insert hb]
    rw [ih, iSup_mul_iSup_of_monotone (hf b)
      fun i j hij => Finset.prod_le_prod' fun a _ => hf a hij]

/-- **The first two terms of the binomial expansion** in `[0, ∞]`:
`Y^n + n·e·Y^{n−1} ≤ (Y + e)^n`. -/
theorem pow_add_mul_pow_le_add_pow (Y e : ℝ≥0∞) : ∀ n : ℕ, Y ^ n + n * e * Y ^ (n - 1) ≤ (Y + e) ^ n
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := pow_add_mul_pow_le_add_pow Y e (m + 1)
    calc Y ^ (m + 2) + ((m + 2 : ℕ) : ℝ≥0∞) * e * Y ^ (m + 2 - 1)
        = (Y ^ (m + 1) + ((m + 1 : ℕ) : ℝ≥0∞) * e * Y ^ (m + 1 - 1)) * Y + Y ^ (m + 1) * e := by
          simp only [Nat.add_sub_cancel]
          push_cast
          ring
      _ ≤ (Y ^ (m + 1) + ((m + 1 : ℕ) : ℝ≥0∞) * e * Y ^ (m + 1 - 1)) * (Y + e) := by
          rw [mul_add]
          exact add_le_add_right (mul_le_mul_left le_self_add _) _
      _ ≤ (Y + e) ^ (m + 1) * (Y + e) := mul_le_mul_left ih _
      _ = (Y + e) ^ (m + 2) := by ring

/-- **The descent of a product of powers along a nonnegative direction**, in `[0, ∞]`: if
`Y_i + e_i ≤ Z_i` and `θ·P_i ≤ Y_i` on `s` with `θ ≤ 1`, then
`Π Y_i^{a_i} + θ^{Σ a}·Σ_i a_i·e_i·∂_i(Π P^a) ≤ Π Z_i^{a_i}`, where
`∂_i(Π P^a) = P_i^{a_i − 1}·Π_{k ≠ i} P_k^{a_k}` (without the factor `a_i`, written in front). -/
theorem prod_pow_add_mul_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℕ)
    {Y Z e P : ι → ℝ≥0∞} {θ : ℝ≥0∞} (hθ : θ ≤ 1) (hYZ : ∀ i ∈ s, Y i + e i ≤ Z i)
    (hPY : ∀ i ∈ s, θ * P i ≤ Y i) :
    ∏ i ∈ s, Y i ^ a i + θ ^ (∑ i ∈ s, a i) *
        ∑ i ∈ s, a i * e i * (P i ^ (a i - 1) * ∏ k ∈ s.erase i, P k ^ a k)
      ≤ ∏ i ∈ s, Z i ^ a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ih' := ih (fun i hi => hYZ i (Finset.mem_insert_of_mem hi))
      (fun i hi => hPY i (Finset.mem_insert_of_mem hi))
    have hYZj := hYZ j (Finset.mem_insert_self j s)
    have hPYj := hPY j (Finset.mem_insert_self j s)
    set PY := ∏ i ∈ s, Y i ^ a i
    set PZ := ∏ i ∈ s, Z i ^ a i
    set PP := ∏ i ∈ s, P i ^ a i
    set D := ∑ i ∈ s, (a i : ℝ≥0∞) * e i * (P i ^ (a i - 1) * ∏ k ∈ s.erase i, P k ^ a k)
    set d := ∑ i ∈ s, a i
    have hsplit : ∑ i ∈ s, (a i : ℝ≥0∞) * e i *
        (P i ^ (a i - 1) * ∏ k ∈ (insert j s).erase i, P k ^ a k) = P j ^ a j * D := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      rw [Finset.erase_insert_of_ne hji,
        Finset.prod_insert fun h => hj (Finset.mem_of_mem_erase h)]
      ring
    have hPP : θ ^ d * PP ≤ PY := by
      have h := Finset.prod_le_prod' (s := s) (f := fun i => (θ * P i) ^ a i)
        (g := fun i => Y i ^ a i) fun i hi =>
          pow_le_pow_left' (hPY i (Finset.mem_insert_of_mem hi)) _
      simpa only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] using h
    have hYj : θ ^ a j * P j ^ a j ≤ Y j ^ a j := by
      rw [← mul_pow]; exact pow_le_pow_left' hPYj _
    have hsing : Y j ^ a j + θ ^ a j * ((a j : ℝ≥0∞) * e j * P j ^ (a j - 1)) ≤ Z j ^ a j := by
      refine le_trans ?_ ((pow_add_mul_pow_le_add_pow (Y j) (e j) (a j)).trans
        (pow_le_pow_left' hYZj _))
      refine add_le_add_right ?_ _
      have h1 : θ ^ a j ≤ θ ^ (a j - 1) := pow_le_pow_of_le_one bot_le hθ (Nat.sub_le _ _)
      have h2 : (θ * P j) ^ (a j - 1) ≤ Y j ^ (a j - 1) := pow_le_pow_left' hPYj _
      calc θ ^ a j * ((a j : ℝ≥0∞) * e j * P j ^ (a j - 1))
          ≤ θ ^ (a j - 1) * ((a j : ℝ≥0∞) * e j * P j ^ (a j - 1)) := mul_le_mul_left h1 _
        _ = (a j : ℝ≥0∞) * e j * (θ * P j) ^ (a j - 1) := by rw [mul_pow]; ring
        _ ≤ (a j : ℝ≥0∞) * e j * Y j ^ (a j - 1) := mul_le_mul_right h2 _
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj,
      Finset.erase_insert hj, hsplit]
    set X := θ ^ a j * ((a j : ℝ≥0∞) * e j * P j ^ (a j - 1))
    calc Y j ^ a j * PY + θ ^ (a j + d) *
          ((a j : ℝ≥0∞) * e j * (P j ^ (a j - 1) * PP) + P j ^ a j * D)
        = Y j ^ a j * PY + X * (θ ^ d * PP) + (θ ^ a j * P j ^ a j) * (θ ^ d * D) := by
          simp only [X]; ring
      _ ≤ Y j ^ a j * PY + X * PY + Y j ^ a j * (θ ^ d * D) :=
          add_le_add (add_le_add_right (mul_le_mul_right hPP _) _) (mul_le_mul_left hYj _)
      _ ≤ Y j ^ a j * PY + X * PY + Y j ^ a j * (θ ^ d * D) + X * (θ ^ d * D) := le_self_add
      _ = (Y j ^ a j + X) * (PY + θ ^ d * D) := by ring
      _ ≤ Z j ^ a j * PZ := mul_le_mul' hsing ih'

end ENNReal

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] (F : MonotonePolySystem V)

/-! ### Closure, iteration, least solution -/

/-- **Closure**: the least solution solves the system. -/
theorem eval_leastSolution : F.eval F.leastSolution = F.leastSolution :=
  F.evalHom.map_lfp

/-- **The supersolution bound**: every `Y ∈ [0, ∞]^V` with `𝔉(Y) ≤ Y` lies above the least
solution. -/
theorem leastSolution_le_of_eval_le {Y : V → ℝ≥0∞} (hY : F.eval Y ≤ Y) : F.leastSolution ≤ Y :=
  OrderHom.lfp_le _ hY

/-- The least solution is the least element of the solutions in `[0, ∞]^V`. -/
theorem isLeast_leastSolution : IsLeast {Y | F.eval Y = Y} F.leastSolution :=
  ⟨F.eval_leastSolution, fun _ hY => F.leastSolution_le_of_eval_le (le_of_eq hY)⟩

theorem iterate_zero : F.iterate 0 = 0 := rfl

theorem iterate_succ (n : ℕ) : F.iterate (n + 1) = F.eval (F.iterate n) :=
  Function.iterate_succ_apply' _ _ _

/-- The iteration from zero is nondecreasing. -/
theorem monotone_iterate : Monotone F.iterate := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact fun _ => bot_le
  | succ n ih =>
    rw [F.iterate_succ (n + 1)]
    nth_rw 1 [F.iterate_succ n]
    exact F.eval_mono ih

/-- Every iterate below a supersolution: `𝔉^n(0) ≤ Y` whenever `𝔉(Y) ≤ Y`. -/
theorem iterate_le_of_eval_le {Y : V → ℝ≥0∞} (hY : F.eval Y ≤ Y) (n : ℕ) : F.iterate n ≤ Y := by
  induction n with
  | zero => exact fun _ => bot_le
  | succ n ih => rw [F.iterate_succ]; exact (F.eval_mono ih).trans hY

theorem iterate_le_leastSolution (n : ℕ) : F.iterate n ≤ F.leastSolution :=
  F.iterate_le_of_eval_le (le_of_eq F.eval_leastSolution) n

/-- `𝔉` commutes with suprema of nondecreasing sequences in `[0, ∞]^V`. -/
theorem eval_iSup {Y : ℕ → V → ℝ≥0∞} (hY : Monotone Y) : F.eval (⨆ n, Y n) = ⨆ n, F.eval (Y n) := by
  funext R
  simp only [eval, iSup_apply]
  have hpow : ∀ k S, (⨆ n, Y n S) ^ F.exponent R k S = ⨆ n, Y n S ^ F.exponent R k S :=
    fun k S => ENNReal.iSup_pow (fun n => Y n S) _
  have hterm : ∀ k, ENNReal.ofReal (F.coeff R k) * ∏ S, (⨆ n, Y n S) ^ F.exponent R k S
      = ⨆ n, ENNReal.ofReal (F.coeff R k) * ∏ S, Y n S ^ F.exponent R k S := fun k => by
    simp_rw [hpow]
    rw [ENNReal.prod_iSup_of_monotone (f := fun S n => Y n S ^ F.exponent R k S) Finset.univ
      fun S _ _ h => pow_le_pow_left' (hY h S) _, ENNReal.mul_iSup]
  simp_rw [hterm]
  exact ENNReal.finsetSum_iSup_of_monotone fun k _ _ h => mul_le_mul_right
    (Finset.prod_le_prod' fun S _ => pow_le_pow_left' (hY h S) _) _

/-- **The least solution is the supremum of the iteration from zero**: `Z = sup_n 𝔉^n(0)`. -/
theorem iSup_iterate : ⨆ n, F.iterate n = F.leastSolution := by
  refine le_antisymm (iSup_le F.iterate_le_leastSolution) (F.leastSolution_le_of_eval_le ?_)
  rw [F.eval_iSup F.monotone_iterate]
  exact iSup_le fun n => (F.iterate_succ n).symm ▸ le_iSup F.iterate (n + 1)

/-- **A coordinate on which the iteration is unbounded is infinite in every supersolution**: if
`sup_n 𝔉^n(0)_R = ∞`, then `Y_R = ∞` for every `Y ∈ [0, ∞]^V` with `𝔉(Y) ≤ Y`. -/
theorem eq_top_of_iSup_iterate_eq_top {R : V} (hR : ⨆ n, F.iterate n R = ⊤) {Y : V → ℝ≥0∞}
    (hY : F.eval Y ≤ Y) : Y R = ⊤ :=
  top_le_iff.1 (hR ▸ iSup_le fun n => F.iterate_le_of_eval_le hY n R)

/-- The real iteration from zero stays nonnegative. -/
theorem iterate_evalReal_nonneg (n : ℕ) (R : V) : 0 ≤ (F.evalReal)^[n] 0 R := by
  induction n generalizing R with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact F.evalReal_nonneg ih R

/-- **The iteration from zero is real**: `𝔉^n(0)` in `[0, ∞]^V` is the real iteration
`(𝔉_ℝ)^n(0)`, read through `ENNReal.ofReal`. -/
theorem iterate_eq_ofReal (n : ℕ) :
    F.iterate n = fun R => ENNReal.ofReal ((F.evalReal)^[n] 0 R) := by
  induction n with
  | zero => funext R; simp [iterate]
  | succ n ih =>
    rw [F.iterate_succ, ih, F.eval_ofReal (F.iterate_evalReal_nonneg n)]
    simp only [Function.iterate_succ_apply']

/-- **Finiteness from a real supersolution**: if `b ∈ [0, ∞)^V` has `𝔉(b) ≤ b` in real arithmetic,
then the least solution `Z` is at most `b`; in particular it is finite. -/
theorem leastSolution_le_ofReal {b : V → ℝ} (hb0 : ∀ S, 0 ≤ b S)
    (hb : ∀ R, F.evalReal b R ≤ b R) (R : V) : F.leastSolution R ≤ ENNReal.ofReal (b R) := by
  refine F.leastSolution_le_of_eval_le (Y := fun S => ENNReal.ofReal (b S)) (fun S => ?_) R
  rw [F.eval_ofReal hb0]
  exact ENNReal.ofReal_le_ofReal (hb S)

/-- **The real reading of a finite least solution solves the real system.** -/
theorem evalReal_toReal_leastSolution (hfin : ∀ R, F.leastSolution R ≠ ⊤) :
    F.evalReal (fun R => (F.leastSolution R).toReal) = fun R => (F.leastSolution R).toReal := by
  have h := F.eval_ofReal (y := fun R => (F.leastSolution R).toReal) fun _ => ENNReal.toReal_nonneg
  simp only [ENNReal.ofReal_toReal (hfin _)] at h
  rw [F.eval_leastSolution] at h
  funext R
  have hR := congrFun h R
  rw [← ENNReal.toReal_ofReal (F.evalReal_nonneg (fun _ => ENNReal.toReal_nonneg) R), ← hR]

/-- **The real reading**: when the least solution is finite, its real values are the least
nonnegative real supersolution of the system (hence also the least nonnegative real solution,
by `evalReal_toReal_leastSolution`). -/
theorem isLeast_toReal_leastSolution (hfin : ∀ R, F.leastSolution R ≠ ⊤) :
    IsLeast {b : V → ℝ | (∀ S, 0 ≤ b S) ∧ ∀ R, F.evalReal b R ≤ b R}
      (fun R => (F.leastSolution R).toReal) := by
  refine ⟨⟨fun _ => ENNReal.toReal_nonneg, fun R => ?_⟩, fun b ⟨hb0, hb⟩ R => ?_⟩
  · rw [F.evalReal_toReal_leastSolution hfin]
  · exact ENNReal.toReal_le_of_le_ofReal (hb0 R) (F.leastSolution_le_ofReal hb0 hb R)

/-- **The real iteration converges to a finite least solution**: when the least solution `Z` is
finite at `R`, `(𝔉_ℝ)^n(0)_R → Z_R`. -/
theorem tendsto_iterate_evalReal {R : V} (hR : F.leastSolution R ≠ ⊤) :
    Tendsto (fun n => (F.evalReal)^[n] 0 R) atTop (𝓝 (F.leastSolution R).toReal) := by
  have hmono : Monotone fun n => F.iterate n R := fun m n h => F.monotone_iterate h R
  have h := (ENNReal.tendsto_toReal hR).comp
    ((tendsto_atTop_iSup hmono).trans_eq
      (congrArg 𝓝 ((iSup_apply).symm.trans (congrFun F.iSup_iterate R))))
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, F.iterate_eq_ofReal]
  exact ENNReal.toReal_ofReal (F.iterate_evalReal_nonneg n R)

/-- For a probabilistic system the least solution lies in `[0, 1]^V`. -/
theorem leastSolution_le_one (hF : F.IsProbabilistic) (R : V) : F.leastSolution R ≤ 1 := by
  have h := F.leastSolution_le_ofReal (b := 1) (fun _ => zero_le_one)
    (fun S => le_of_eq (congrFun hF S)) R
  simpa using h

/-! ### The divergence bridge -/

section Bridge

variable [DecidableEq V]

/-- The Jacobian entry at a nonnegative point, read in `[0, ∞]`. -/
theorem ofReal_jacobian {y : V → ℝ} (hy : ∀ S, 0 ≤ y S) (R S : V) :
    ENNReal.ofReal (F.jacobian y R S) = ∑ k, ENNReal.ofReal (F.coeff R k) *
      ((F.exponent R k S : ℝ≥0∞) * (ENNReal.ofReal (y S) ^ (F.exponent R k S - 1) *
        ∏ T ∈ Finset.univ.erase S, ENNReal.ofReal (y T) ^ F.exponent R k T)) := by
  rw [jacobian_apply, ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (F.coeff_nonneg R k)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (hy S) _)
      (Finset.prod_nonneg fun T _ => pow_nonneg (hy T) _)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.ofReal_mul (F.coeff_nonneg R k), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_mul (pow_nonneg (hy S) _), ENNReal.ofReal_pow (hy S),
    ENNReal.ofReal_prod_of_nonneg fun T _ => pow_nonneg (hy T) _]
  simp_rw [ENNReal.ofReal_pow (hy _)]

/-- **The descent of the system along a nonnegative direction**, in `[0, ∞]`: if
`Y + e ≤ Z` and `θ·y ≤ Y` for a real point `y ≥ 0` and `0 ≤ θ ≤ 1`, and every monomial has total
degree at most `N`, then `𝔉(Y)_R + θ^N·Σ_S e_S·𝔉′(y)(R, S) ≤ 𝔉(Z)_R`. -/
theorem eval_add_jacobian_le {Y Z e : V → ℝ≥0∞} {y : V → ℝ} {θ : ℝ} {N : ℕ}
    (hy : ∀ S, 0 ≤ y S) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hN : ∀ R k, ∑ S, F.exponent R k S ≤ N)
    (hYZ : ∀ S, Y S + e S ≤ Z S) (hyY : ∀ S, ENNReal.ofReal (θ * y S) ≤ Y S) (R : V) :
    F.eval Y R + ENNReal.ofReal (θ ^ N) * ∑ S, e S * ENNReal.ofReal (F.jacobian y R S)
      ≤ F.eval Z R := by
  set P : V → ℝ≥0∞ := fun S => ENNReal.ofReal (y S)
  set D : F.Monomial R → ℝ≥0∞ := fun k => ∑ S, (F.exponent R k S : ℝ≥0∞) * e S *
    (P S ^ (F.exponent R k S - 1) * ∏ T ∈ Finset.univ.erase S, P T ^ F.exponent R k T)
  have hsum : ∑ S, e S * ENNReal.ofReal (F.jacobian y R S)
      = ∑ k, ENNReal.ofReal (F.coeff R k) * D k := by
    simp_rw [F.ofReal_jacobian hy, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [D, P, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  have hθ' : ENNReal.ofReal θ ≤ 1 := ENNReal.ofReal_le_one.2 hθ1
  have hPY : ∀ S ∈ (Finset.univ : Finset V), ENNReal.ofReal θ * P S ≤ Y S := fun S _ => by
    rw [← ENNReal.ofReal_mul hθ0]; exact hyY S
  rw [hsum, Finset.mul_sum, eval, eval, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := ENNReal.prod_pow_add_mul_sum_le Finset.univ (F.exponent R k) hθ'
    (fun S _ => hYZ S) hPY
  have hpow : ENNReal.ofReal (θ ^ N) ≤ ENNReal.ofReal θ ^ ∑ S, F.exponent R k S := by
    rw [← ENNReal.ofReal_pow hθ0]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hθ0 hθ1 (hN R k))
  calc ENNReal.ofReal (F.coeff R k) * ∏ S, Y S ^ F.exponent R k S
        + ENNReal.ofReal (θ ^ N) * (ENNReal.ofReal (F.coeff R k) * D k)
      = ENNReal.ofReal (F.coeff R k) *
          (∏ S, Y S ^ F.exponent R k S + ENNReal.ofReal (θ ^ N) * D k) := by ring
    _ ≤ ENNReal.ofReal (F.coeff R k) * (∏ S, Y S ^ F.exponent R k S
          + ENNReal.ofReal θ ^ (∑ S, F.exponent R k S) * D k) :=
        mul_le_mul_right (add_le_add_right (mul_le_mul_left hpow _) _) _
    _ ≤ ENNReal.ofReal (F.coeff R k) * ∏ S, Z S ^ F.exponent R k S := mul_le_mul_right hk _

/-- **The divergence bridge.** Let `y ∈ [0, ∞)^V` lie below the least solution and be positive on a
set `C` of variables. If the Jacobian at `y` restricted to `C` has spectral radius above one, then
the least solution `Z` is infinite at some variable of `C`.

Were it finite on `C`, a nonnegative vector `v` with `𝔉′(y)|_C v ≥ r v`, `r > 1`, would make
`Z − ε v` a supersolution for small `ε > 0`, putting `Z` strictly below itself. -/
theorem exists_leastSolution_eq_top_of_one_lt_spectralRadius {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hyle : ∀ S, ENNReal.ofReal (y S) ≤ F.leastSolution S) {C : Set V}
    (hyC : ∀ S ∈ C, 0 < y S)
    (hρ : 1 < spectralRadius ℂ (((F.jacobian y).blockOn C).map Complex.ofReal)) :
    ∃ R ∈ C, F.leastSolution R = ⊤ := by
  by_contra hcon
  push Not at hcon
  set Z := F.leastSolution with hZdef
  set J := F.jacobian y with hJdef
  have hJnn : ∀ i j, 0 ≤ J i j := F.jacobian_nonneg hy0
  obtain ⟨v, r, hr1, hv0, ⟨i₀, hi₀⟩, hvoff, hJv⟩ :=
    Matrix.exists_subharmonic_of_one_lt_blockOn hJnn hρ
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hvC : ∀ i, 0 < v i → i ∈ C := fun i hi => by_contra fun h => hi.ne' (hvoff i h)
  -- the constants
  set N : ℕ := ∑ T : V, ∑ k : F.Monomial T, ∑ S : V, F.exponent T k S with hNdef
  have hN : ∀ T (k : F.Monomial T), ∑ S : V, F.exponent T k S ≤ N := fun T k =>
    (Finset.single_le_sum (f := fun q : F.Monomial T => ∑ S : V, F.exponent T q S)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun U : V => ∑ q : F.Monomial U, ∑ S : V, F.exponent U q S)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ T))
  set u : ℝ := 1 - r⁻¹ with hudef
  have hu0 : 0 < u := by have := inv_lt_one_of_one_lt₀ hr1; rw [hudef]; linarith
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set θ : ℝ := 1 - u / ((N : ℝ) + 1) with hθdef
  have hδ0 : 0 < u / ((N : ℝ) + 1) := div_pos hu0 hN1
  have hδ1 : u / ((N : ℝ) + 1) ≤ 1 :=
    (div_le_one hN1).2 (by have := inv_pos.2 hr0; linarith [Nat.cast_nonneg (α := ℝ) N])
  have hθ0 : 0 ≤ θ := by rw [hθdef]; linarith
  have hθ1 : θ < 1 := by rw [hθdef]; linarith
  have hθN : 1 ≤ θ ^ N * r := by
    refine Real.one_le_one_sub_pow_mul hr0 ?_
    rw [mul_div_assoc', div_le_iff₀ hN1]
    linarith [hu0]
  -- the step
  set T : Finset V := (Finset.univ.filter fun S => 0 < v S) with hTdef
  have hT : T.Nonempty := ⟨i₀, by simp [hTdef, hi₀]⟩
  set ε : ℝ := T.inf' hT fun S => (1 - θ) * y S / v S with hεdef
  have hε : 0 < ε := by
    rw [hεdef, Finset.lt_inf'_iff]
    intro S hS
    have hvS : 0 < v S := (Finset.mem_filter.1 hS).2
    exact div_pos (mul_pos (by linarith) (hyC S (hvC S hvS))) hvS
  have hεv : ∀ S, ε * v S ≤ (1 - θ) * y S := by
    intro S
    rcases (hv0 S).lt_or_eq with hvS | hvS
    · have h := Finset.inf'_le (fun S => (1 - θ) * y S / v S)
        (Finset.mem_filter.2 ⟨Finset.mem_univ S, hvS⟩ : S ∈ T)
      rw [← hεdef, le_div_iff₀ hvS] at h
      exact h
    · rw [← hvS, mul_zero]; exact mul_nonneg (by linarith) (hy0 S)
  -- the lowered point
  set e : V → ℝ≥0∞ := fun S => ENNReal.ofReal (ε * v S) with hedef
  set Y : V → ℝ≥0∞ := fun S => Z S - e S with hYdef
  have hlow : ∀ S, ENNReal.ofReal (θ * y S) + e S ≤ Z S := fun S => by
    rw [hedef, ← ENNReal.ofReal_add (mul_nonneg hθ0 (hy0 S)) (mul_nonneg hε.le (hv0 S))]
    exact (ENNReal.ofReal_le_ofReal (by linarith [hεv S])).trans (hyle S)
  have heZ : ∀ S, e S ≤ Z S := fun S => le_add_self.trans (hlow S)
  have hYZ : ∀ S, Y S + e S ≤ Z S := fun S => (tsub_add_cancel_of_le (heZ S)).le
  have hyY : ∀ S, ENNReal.ofReal (θ * y S) ≤ Y S := fun S =>
    ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top (hlow S)
  have hsuper : F.eval Y ≤ Y := by
    intro R
    have hd := F.eval_add_jacobian_le hy0 hθ0 hθ1.le hN hYZ hyY R
    rw [show F.eval Z R = Z R from congrFun F.eval_leastSolution R] at hd
    have hJR : ∑ S, e S * ENNReal.ofReal (J R S) = ENNReal.ofReal (ε * (J *ᵥ v) R) := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun S _ =>
        mul_nonneg hε.le (mul_nonneg (hJnn R S) (hv0 S))]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hedef, ← ENNReal.ofReal_mul (mul_nonneg hε.le (hv0 S))]
      ring_nf
    have hstep : e R ≤ ENNReal.ofReal (θ ^ N) * ∑ S, e S * ENNReal.ofReal (J R S) := by
      rw [hJR, ← ENNReal.ofReal_mul (pow_nonneg hθ0 N), hedef]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := mul_le_mul_of_nonneg_left (hJv R) (mul_nonneg hε.le (pow_nonneg hθ0 N))
      have h2 : ε * v R ≤ θ ^ N * r * (ε * v R) :=
        le_mul_of_one_le_left (mul_nonneg hε.le (hv0 R)) hθN
      nlinarith [h1, h2]
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top
      ((add_le_add_right hstep _).trans hd)
  have hZY := F.leastSolution_le_of_eval_le hsuper i₀
  have he0 : e i₀ ≠ 0 := by
    simp only [hedef, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos hε hi₀
  have hZ0 : Z i₀ ≠ 0 := fun h => he0 (le_antisymm (h ▸ heZ i₀) bot_le)
  exact absurd hZY (not_le.2 (ENNReal.sub_lt_self (hcon i₀ (hvC i₀ hi₀)) hZ0 he0))

/-- **The divergence bridge, read on a finite least solution**: if the least solution is finite
at every variable of `C`, then `ρ(𝔉′(y)|_C) ≤ 1` at every `y ∈ [0, ∞)^V` below the least solution
and positive on `C`. -/
theorem spectralRadius_jacobian_blockOn_le_one {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hyle : ∀ S, ENNReal.ofReal (y S) ≤ F.leastSolution S) {C : Set V}
    (hyC : ∀ S ∈ C, 0 < y S) (hfin : ∀ R ∈ C, F.leastSolution R ≠ ⊤) :
    spectralRadius ℂ (((F.jacobian y).blockOn C).map Complex.ofReal) ≤ 1 :=
  not_lt.1 fun hρ =>
    let ⟨R, hR, htop⟩ := F.exists_leastSolution_eq_top_of_one_lt_spectralRadius hy0 hyle hyC hρ
    hfin R hR htop

end Bridge

end MonotonePolySystem
