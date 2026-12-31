/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
import PricedGrammars.Classical.NonnegMatrix.Primitive
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution

/-!
# The generating-function limits behind Yaglom's theorem for a multitype process

Let `𝔉` be a probabilistic monotone polynomial system on a finite set `V` of types (the offspring
generating function of a multitype Galton–Watson process with finitely many offspring vectors per
type), critical and irreducible in the sense of Kolmogorov's estimate
`MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal`: the mean matrix `M = 𝔉′(𝟙)` is
irreducible with strictly positive fixed vectors `u ᵥ* M = u`, `M *ᵥ v = v`, `u ⬝ᵥ v = 1`, and
some monomial of degree at least two has positive coefficient.
Write `B = ½ u ⬝ᵥ 𝔉″(𝟙)[v, v] > 0`. This module proves that the orbit of `𝔉` started a distance
of order `1 / n` below `𝟙` is, after `n` steps, again of order `1 / n`:
`n (𝟙 − 𝔉^n(𝟙 − z_n)) → (c / (1 + c B)) v` whenever `n z_n → c v`, and, for a primitive `M`,
`n (𝟙 − 𝔉^n(𝟙 − z_n)) → (⟨u, w⟩ / (1 + ⟨u, w⟩ B)) v` whenever `n z_n → w ≥ 0`. These are
the analytic statements behind the Laplace transform of `Z_n / n` given survival in Yaglom's
limit theorem for a critical multitype process (Joffe and Spitzer).

## Main results

* `MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal_one_sub_smul` — **the Perron start**:
  under the standing hypotheses above (irreducible `M`, periodic allowed) and `c ≥ 0`,
  `n (𝟙 − 𝔉^n(𝟙 − (c / n) v)) → (c / (1 + c B)) v`.
* `MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal_one_sub` — **the sequence form**: under
  the same hypotheses, for `z_n ≥ 0` eventually with `n z_n → c v`, `c ≥ 0`,
  `n (𝟙 − 𝔉^n(𝟙 − z_n)) → (c / (1 + c B)) v` (at `c = 0` the limit is `0`).
* `MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal_one_sub_of_isPrimitive` — **every
  direction**: with `M` primitive instead of irreducible and the other standing hypotheses, for
  `z_n ≥ 0` eventually with `n z_n → w`,
  `n (𝟙 − 𝔉^n(𝟙 − z_n)) → (⟨u, w⟩ / (1 + ⟨u, w⟩ B)) v`.
* `MonotonePolySystem.le_one_sub_iterate_evalReal_one_sub`,
  `MonotonePolySystem.one_sub_iterate_evalReal_one_sub_le` — **the time-shift comparison**: a start
  `𝟙 − y` with `𝟙 − 𝔉^m(0) ≤ y ≤ 𝟙` (resp. `y ≤ 𝟙 − 𝔉^m(0)`) has
  `𝟙 − 𝔉^{j+m}(0) ≤ 𝟙 − 𝔉^j(𝟙 − y)` (resp. `≥`) for every `j`; no criticality is assumed.
* `MonotonePolySystem.eventually_lt_mul_one_sub_iterate_evalReal_one_sub`,
  `MonotonePolySystem.eventually_mul_one_sub_iterate_evalReal_one_sub_lt` — the two one-sided
  asymptotic bounds: under the standing hypotheses, `c > 0` and `j_n / n → 1`, a start with
  `(c / n) v ≤ y_n ≤ 𝟙` (resp. `y_n ≤ (c / n) v`) eventually gives
  `n (𝟙 − 𝔉^{j_n}(𝟙 − y_n)) > b` (resp. `< b`) eventually, for every `b` below (resp. above)
  `(c / (1 + c B)) v`, coordinatewise.
* `MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal_one_sub_of_bounds` — the sandwich
  criterion combining the two bounds after a fixed number of preliminary steps.
* `MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal_comp` — Kolmogorov's estimate along
  times with `m_n / n → a > 0`: `n (𝟙 − 𝔉^{m_n}(0)) → (a B)⁻¹ v`.
* `MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal_one_sub_pow` — **the derivative at
  `𝟙`**: for any probabilistic system, `y_n ≥ 0` eventually and `n y_n → w`,
  `n (𝟙 − 𝔉^N(𝟙 − y_n)) → M^N w` for each fixed `N`
  (`MonotonePolySystem.tendsto_mul_one_sub_evalReal_one_sub` at `N = 1`).
* `MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal_of_tendsto` — **along a sequence
  approaching `𝟙`**: for a probabilistic `𝔉` with a monomial of degree at least two, strictly
  positive `u ᵥ* M = u`, `M *ᵥ v = v`, `u ⬝ᵥ v = 1`, and `s_n ∈ [0, 1]^V`: at an irreducible `M`,
  `n (𝟙 − s_n) → c v` gives `n (𝟙 − 𝔉^n(s_n)) → (c / (1 + c B)) v`; at a primitive `M`,
  `n (𝟙 − s_n) → z` gives `n (𝟙 − 𝔉^n(s_n)) → (⟨u, z⟩ / (1 + ⟨u, z⟩ B)) v`.
* Supporting statements: `MonotonePolySystem.iterate_evalReal_le_iterate_evalReal` (the real
  iterates are monotone on the nonnegative orthant),
  `MonotonePolySystem.iterate_evalReal_le_one_of_le_one`,
  `MonotonePolySystem.iterate_evalReal_nonneg_of_nonneg`,
  `MonotonePolySystem.dotProduct_hessianOne_pos` (`u ⬝ᵥ 𝔉″(𝟙)[v, v] > 0`).

## Modeling decisions

* The process enters only through its generating function: `1 − 𝔉^n(s)_R` is read as one minus
  the generating function of the `n`-th generation from one type-`R` ancestor, the real iteration
  of `MonotonePolySystem.evalReal`; no random process is built here. The map
  `y ↦ 𝟙 − 𝔉(𝟙 − y)` is not given a name: every statement is written with `𝔉` itself.
* The standing hypotheses are those of `MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal`,
  with the same binders, and `B = u ⬝ᵥ MonotonePolySystem.hessianOne v / 2` is written out in
  each limit. Only `u ⬝ᵥ v = 1` is assumed; the limits are unchanged under `u ↦ t u`,
  `v ↦ v / t`.
* The route is the time-shift sandwich, not the reciprocal telescope of the one-type proof: the
  orbit `𝟙 − 𝔉^m(0)` from zero is known to be `≈ v / (m B)` (Kolmogorov's estimate), so a start
  `(c / n) v` lies between two points of that orbit, at times `≈ n / (c B)`; monotonicity of `𝔉`
  on `[0, 1]^V` carries the two bounds `n` steps forward, and the limit follows as the times are
  squeezed. For a general direction `w` the primitive mean matrix first turns `M^N w` into a
  vector within any margin of `⟨u, w⟩ v` (`Matrix.IsPrimitive.tendsto_pow_mulVec`, in
  `PricedGrammars/Classical/NonnegMatrix/Primitive.lean`), and the derivative of `𝔉` at `𝟙` (the
  second-order expansion `MonotonePolySystem.abs_one_sub_evalReal_one_sub_sub_le`) transports
  this to `𝟙 − 𝔉^N(𝟙 − z_n)` at scale `1 / n`.
* Nonnegativity `z_n ≥ 0` is assumed only eventually, and `z_n ≤ 𝟙` is not assumed: `n z_n`
  converging forces `z_n → 0`, so `z_n ≤ 𝟙` holds eventually; at `w = 0` (or `c = 0`) the
  limit is `0`.

## Scope

* Finitely many offspring vectors per type (a polynomial system): offspring laws of infinite
  support with finite second moments are not covered, the second-order expansion used being the
  cubic polynomial one.
* The limit theorems assume an irreducible critical mean matrix (as Kolmogorov's estimate
  does); the reducible case and the subcritical and supercritical cases are not treated.
* The every-direction form needs a primitive mean matrix. At an irreducible periodic one it fails:
  the two-type system `𝔉_A(Y) = Y_B ^ 2`, `𝔉_B(Y) = (1 + Y_A) / 2` (critical, irreducible, of
  period two) started at `z_n = (1 / n, 0)` has `n (𝟙 − 𝔉^n(𝟙 − z_n))_B = 0` at every even `n`,
  so it converges to no positive multiple of `v`; the example at the end of the module proves
  this. The Perron-start and sequence forms need no primitivity.
* Only the generating-function limits are stated here, with no rate of convergence. The
  conditioned Laplace transform and the exponential limit law of `⟨Z_n, v⟩ / n` are in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/YaglomLimit.lean`, and the vector
  form `Z_n / n → W u` in law in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/YaglomVector.lean`.

## References

* A. Joffe and F. Spitzer, *On multitype branching processes with `ρ ≤ 1`*, J. Math. Anal. Appl.
  19 (1967), §3.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, §V.5.

## Tags

multitype Galton–Watson process, critical branching, Yaglom's theorem, generating function,
Kolmogorov's estimate, primitive matrix
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V}

/-- The real iterates of a monotone polynomial system keep a nonnegative start nonnegative. -/
theorem iterate_evalReal_nonneg_of_nonneg {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (n : ℕ) (R : V) :
    0 ≤ (F.evalReal)^[n] x R := by
  induction n generalizing R with
  | zero => exact hx R
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact F.evalReal_nonneg ih R

/-- The real iterates of a probabilistic system keep a start in `[0, 1]^V` at most `1`. -/
theorem iterate_evalReal_le_one_of_le_one (hF : F.IsProbabilistic) {x : V → ℝ}
    (hx0 : ∀ S, 0 ≤ x S) (hx1 : ∀ S, x S ≤ 1) (n : ℕ) (R : V) :
    (F.evalReal)^[n] x R ≤ 1 := by
  induction n generalizing R with
  | zero => exact hx1 R
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact F.evalReal_le_one hF (iterate_evalReal_nonneg_of_nonneg hx0 n) ih R

/-- The real iterates of a monotone polynomial system are monotone on the nonnegative orthant. -/
theorem iterate_evalReal_le_iterate_evalReal {x y : V → ℝ} (hx : ∀ S, 0 ≤ x S)
    (hxy : ∀ S, x S ≤ y S) (n : ℕ) (R : V) :
    (F.evalReal)^[n] x R ≤ (F.evalReal)^[n] y R := by
  induction n generalizing R with
  | zero => exact hxy R
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact evalReal_le_evalReal (iterate_evalReal_nonneg_of_nonneg hx n) ih R

/-- **Time-shift comparison, upper side.** A start `𝟙 − y` with `y ≤ 𝟙 − 𝔉^m(0)` lies above
the orbit from zero at time `m`, so after `j` more steps `𝟙 − 𝔉^j(𝟙 − y) ≤ 𝟙 − 𝔉^{j+m}(0)`. -/
theorem one_sub_iterate_evalReal_one_sub_le {y : V → ℝ} {m : ℕ}
    (hy : ∀ S, y S ≤ 1 - (F.evalReal)^[m] 0 S) (j : ℕ) (R : V) :
    1 - (F.evalReal)^[j] (1 - y) R ≤ 1 - (F.evalReal)^[j + m] 0 R := by
  rw [Function.iterate_add_apply]
  have := iterate_evalReal_le_iterate_evalReal (F := F) (F.iterate_evalReal_nonneg m)
    (fun S ↦ show (F.evalReal)^[m] 0 S ≤ (1 - y) S by
      simp only [Pi.sub_apply, Pi.one_apply]; linarith [hy S]) j R
  linarith

/-- **Time-shift comparison, lower side.** A start `𝟙 − y` with `𝟙 − 𝔉^m(0) ≤ y ≤ 𝟙` lies
below the orbit from zero at time `m`, so after `j` more steps
`𝟙 − 𝔉^{j+m}(0) ≤ 𝟙 − 𝔉^j(𝟙 − y)`. -/
theorem le_one_sub_iterate_evalReal_one_sub {y : V → ℝ} {m : ℕ} (hy1 : ∀ S, y S ≤ 1)
    (hy : ∀ S, 1 - (F.evalReal)^[m] 0 S ≤ y S) (j : ℕ) (R : V) :
    1 - (F.evalReal)^[j + m] 0 R ≤ 1 - (F.evalReal)^[j] (1 - y) R := by
  rw [Function.iterate_add_apply]
  have := iterate_evalReal_le_iterate_evalReal (F := F) (x := 1 - y)
    (fun S ↦ by simp only [Pi.sub_apply, Pi.one_apply]; linarith [hy1 S])
    (fun S ↦ show (1 - y) S ≤ (F.evalReal)^[m] 0 S by
      simp only [Pi.sub_apply, Pi.one_apply]; linarith [hy S]) j R
  linarith

/-- **Kolmogorov's estimate along a sequence of times.** For a probabilistic `𝔉` with irreducible
mean matrix `M`, strictly positive `u`, `v` with `u ᵥ* M = u`, `M *ᵥ v = v` and `u ⬝ᵥ v = 1`, and a
monomial of degree at least two with positive coefficient, if `m_n / n → a > 0` then
`n (𝟙 − 𝔉^{m_n}(0)) → (a B)⁻¹ v` with `B = ½ u ⬝ᵥ 𝔉″(𝟙)[v, v]`. -/
theorem tendsto_mul_one_sub_iterate_evalReal_comp (hF : F.IsProbabilistic)
    (hM : F.meanMatrix.IsIrreducible) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) {m : ℕ → ℕ} {a : ℝ}
    (ha : 0 < a) (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) • (1 - (F.evalReal)^[m n] 0)) atTop
      (𝓝 ((a * (u ⬝ᵥ F.hessianOne v / 2))⁻¹ • v)) := by
  have hK := F.tendsto_mul_one_sub_iterate_evalReal hF hM hu hv hum hvm huv hnl
  have hmr : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop := by
    refine (hm.pos_mul_atTop ha tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    exact div_mul_cancel₀ _ this
  have hmn : Tendsto m atTop atTop := tendsto_natCast_atTop_iff.1 hmr
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) / m n) atTop (𝓝 a⁻¹) :=
    (hm.inv₀ ha.ne').congr fun n ↦ inv_div _ _
  have h := hinv.smul (hK.comp hmn)
  rw [smul_smul, ← mul_inv] at h
  refine h.congr' ?_
  filter_upwards [hmn.eventually_ne_atTop 0] with n hn
  have : (m n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp only [Function.comp_apply, smul_smul, div_mul_cancel₀ _ this]

/-- `u ⬝ᵥ 𝔉″(𝟙)[v, v] > 0` for positive `u`, `v` when some monomial of degree at least two has
positive coefficient. -/
theorem dotProduct_hessianOne_pos {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) : 0 < u ⬝ᵥ F.hessianOne v := by
  obtain ⟨R, k, hk, h2⟩ := hnl
  exact Finset.sum_pos' (fun S _ ↦ mul_nonneg (hu S).le (F.hessianOne_nonneg (fun T ↦ (hv T).le) S))
    ⟨R, Finset.mem_univ R, mul_pos (hu R) (F.hessianOne_pos hv hk h2)⟩

/-- **The lower one-sided bound.** Under the hypotheses of Kolmogorov's estimate, let `c > 0`, `j_n
/ n → 1`, and let `(c / n) v ≤ y_n ≤ 𝟙` eventually. Then for every type `R` and every `b < (c / (1 +
c B)) v_R`, eventually `b < n (𝟙 − 𝔉^{j_n}(𝟙 − y_n))_R`. Here `F` is probabilistic (`𝔉(𝟙) = 𝟙`) with
irreducible mean matrix, `u` and `v` are its strictly positive left and right fixed vectors with `u
· v = 1`, and some term of `F` with positive coefficient has degree at least two. -/
theorem eventually_lt_mul_one_sub_iterate_evalReal_one_sub (hF : F.IsProbabilistic)
    (hM : F.meanMatrix.IsIrreducible) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) {c : ℝ} (hc : 0 < c)
    {y : ℕ → V → ℝ} {j : ℕ → ℕ} (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / n) atTop (𝓝 1))
    (hy : ∀ᶠ n : ℕ in atTop, ∀ S, c / n * v S ≤ y n S ∧ y n S ≤ 1) (R : V) {b : ℝ}
    (hb : b < c / (1 + c * (u ⬝ᵥ F.hessianOne v / 2)) * v R) :
    ∀ᶠ n : ℕ in atTop, b < n * (1 - (F.evalReal)^[j n] (1 - y n) R) := by
  set B := u ⬝ᵥ F.hessianOne v / 2 with hBdef
  have hB : 0 < B := by have := dotProduct_hessianOne_pos (F := F) hu hv hnl; positivity
  have hval : ((((c * B)⁻¹ + 1) * B)⁻¹ * v R) = c / (1 + c * B) * v R := by
    field_simp
  have hcont : ContinuousAt (fun a : ℝ ↦ ((a + 1) * B)⁻¹ * v R) (c * B)⁻¹ := by
    refine ContinuousAt.mul ?_ continuousAt_const
    refine ContinuousAt.inv₀ (by fun_prop) ?_
    have : 0 < (c * B)⁻¹ := by positivity
    positivity
  obtain ⟨a, ha0, hab⟩ : ∃ a, (c * B)⁻¹ < a ∧ b < ((a + 1) * B)⁻¹ * v R := by
    have h1 := (hcont.eventually (eventually_gt_nhds (hval ▸ hb))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (c * B)⁻¹))
    obtain ⟨a, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨a, h3, h2⟩
  have ha : 0 < a := lt_trans (by positivity) ha0
  have hfl : Tendsto (fun n : ℕ ↦ (⌊a * n⌋₊ : ℝ) / n) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  have hK1 := tendsto_mul_one_sub_iterate_evalReal_comp hF hM hu hv hum hvm huv hnl ha hfl
  have hK2 := tendsto_mul_one_sub_iterate_evalReal_comp hF hM hu hv hum hvm huv hnl
    (m := fun n ↦ j n + ⌊a * n⌋₊) (by positivity : (0 : ℝ) < 1 + a) (by
      refine (hj.add hfl).congr fun n ↦ ?_
      push_cast
      rw [add_div])
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ S, (n : ℝ) * (1 - (F.evalReal)^[⌊a * n⌋₊] 0 S) < c * v S := by
    refine eventually_all.2 fun S ↦ ?_
    have hS := (tendsto_pi_nhds.1 hK1) S
    simp only [Pi.smul_apply, smul_eq_mul] at hS
    refine hS.eventually (eventually_lt_nhds ?_)
    have hlt : (a * B)⁻¹ < c := by
      rw [inv_lt_comm₀ (by positivity) hc]
      calc c⁻¹ = (c * B)⁻¹ * B := by field_simp
        _ < a * B := mul_lt_mul_of_pos_right ha0 hB
    exact mul_lt_mul_of_pos_right hlt (hv S)
  have h2 : ∀ᶠ n : ℕ in atTop, b < (n : ℝ) * (1 - (F.evalReal)^[j n + ⌊a * n⌋₊] 0 R) := by
    have hR := (tendsto_pi_nhds.1 hK2) R
    simp only [Pi.smul_apply, smul_eq_mul] at hR
    refine hR.eventually (eventually_gt_nhds ?_)
    rwa [add_comm 1 a]
  filter_upwards [hy, h1, h2, eventually_gt_atTop 0] with n hyn h1n h2n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hle := le_one_sub_iterate_evalReal_one_sub (F := F) (y := y n) (m := ⌊a * n⌋₊)
    (fun S ↦ (hyn S).2) (fun S ↦ ?_) (j n) R
  · exact h2n.trans_le (mul_le_mul_of_nonneg_left hle hn'.le)
  · refine le_trans ?_ (hyn S).1
    rw [div_mul_eq_mul_div, le_div_iff₀ hn', mul_comm]
    exact (h1n S).le

/-- **The upper one-sided bound.** Under the hypotheses of Kolmogorov's estimate, let `c > 0`, `j_n
/ n → 1`, and let `y_n ≤ (c / n) v` eventually. Then for every type `R` and every `b > (c / (1 + c
B)) v_R`, eventually `n (𝟙 − 𝔉^{j_n}(𝟙 − y_n))_R < b`. Here `F` is probabilistic (`𝔉(𝟙) = 𝟙`) with
irreducible mean matrix, `u` and `v` are its strictly positive left and right fixed vectors with `u
· v = 1`, and some term of `F` with positive coefficient has degree at least two. -/
theorem eventually_mul_one_sub_iterate_evalReal_one_sub_lt (hF : F.IsProbabilistic)
    (hM : F.meanMatrix.IsIrreducible) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) {c : ℝ} (hc : 0 < c)
    {y : ℕ → V → ℝ} {j : ℕ → ℕ} (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / n) atTop (𝓝 1))
    (hy : ∀ᶠ n : ℕ in atTop, ∀ S, y n S ≤ c / n * v S) (R : V) {b : ℝ}
    (hb : c / (1 + c * (u ⬝ᵥ F.hessianOne v / 2)) * v R < b) :
    ∀ᶠ n : ℕ in atTop, n * (1 - (F.evalReal)^[j n] (1 - y n) R) < b := by
  set B := u ⬝ᵥ F.hessianOne v / 2 with hBdef
  have hB : 0 < B := by have := dotProduct_hessianOne_pos (F := F) hu hv hnl; positivity
  have hval : ((((c * B)⁻¹ + 1) * B)⁻¹ * v R) = c / (1 + c * B) * v R := by
    field_simp
  have hcont : ContinuousAt (fun a : ℝ ↦ ((a + 1) * B)⁻¹ * v R) (c * B)⁻¹ := by
    refine ContinuousAt.mul ?_ continuousAt_const
    refine ContinuousAt.inv₀ (by fun_prop) ?_
    have : 0 < (c * B)⁻¹ := by positivity
    positivity
  obtain ⟨a, ha0, hab⟩ : ∃ a, a ∈ Set.Ioo 0 (c * B)⁻¹ ∧ ((a + 1) * B)⁻¹ * v R < b := by
    have h1 := (hcont.eventually (eventually_lt_nhds (hval ▸ hb))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Iio (c * B)⁻¹))
    obtain ⟨a, h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < (c * B)⁻¹))).exists
    exact ⟨a, h3, h2⟩
  have ha : 0 < a := ha0.1
  have hfl : Tendsto (fun n : ℕ ↦ (⌊a * n⌋₊ : ℝ) / n) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  have hK1 := tendsto_mul_one_sub_iterate_evalReal_comp hF hM hu hv hum hvm huv hnl ha hfl
  have hK2 := tendsto_mul_one_sub_iterate_evalReal_comp hF hM hu hv hum hvm huv hnl
    (m := fun n ↦ j n + ⌊a * n⌋₊) (by positivity : (0 : ℝ) < 1 + a) (by
      refine (hj.add hfl).congr fun n ↦ ?_
      push_cast
      rw [add_div])
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ S, c * v S < (n : ℝ) * (1 - (F.evalReal)^[⌊a * n⌋₊] 0 S) := by
    refine eventually_all.2 fun S ↦ ?_
    have hS := (tendsto_pi_nhds.1 hK1) S
    simp only [Pi.smul_apply, smul_eq_mul] at hS
    refine hS.eventually (eventually_gt_nhds ?_)
    have hlt : c < (a * B)⁻¹ := by
      rw [lt_inv_comm₀ hc (by positivity)]
      calc a * B < (c * B)⁻¹ * B := mul_lt_mul_of_pos_right ha0.2 hB
        _ = c⁻¹ := by field_simp
    exact mul_lt_mul_of_pos_right hlt (hv S)
  have h2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (1 - (F.evalReal)^[j n + ⌊a * n⌋₊] 0 R) < b := by
    have hR := (tendsto_pi_nhds.1 hK2) R
    simp only [Pi.smul_apply, smul_eq_mul] at hR
    refine hR.eventually (eventually_lt_nhds ?_)
    rwa [add_comm 1 a]
  filter_upwards [hy, h1, h2, eventually_gt_atTop 0] with n hyn h1n h2n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hle := one_sub_iterate_evalReal_one_sub_le (F := F) (y := y n) (m := ⌊a * n⌋₊)
    (fun S ↦ ?_) (j n) R
  · exact (mul_le_mul_of_nonneg_left hle hn'.le).trans_lt h2n
  · refine (hyn S).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hn']
    linarith [h1n S]

/-- **The sandwich criterion.** Under the hypotheses of Kolmogorov's estimate, let `z_n ∈ [0, 1]^V`
hold eventually and `c ≥ 0`. If for every `c' ∈ (0, c)` some fixed number `N` of steps brings `𝟙 −
𝔉^N(𝟙 − z_n)` above `(c' / n) v` eventually, and for every `c' > c` some `N` brings it below `(c' /
n) v` eventually, then `n (𝟙 − 𝔉^n(𝟙 − z_n)) → (c / (1 + c B)) v`. Here `F` is probabilistic (`𝔉(𝟙)
= 𝟙`) with irreducible mean matrix, `u` and `v` are its strictly positive left and right fixed
vectors with `u · v = 1`, and some term of `F` with positive coefficient has degree at least two. -/
theorem tendsto_mul_one_sub_iterate_evalReal_one_sub_of_bounds (hF : F.IsProbabilistic)
    (hM : F.meanMatrix.IsIrreducible) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) {z : ℕ → V → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hz : ∀ᶠ n : ℕ in atTop, ∀ S, 0 ≤ z n S ∧ z n S ≤ 1)
    (hlow : ∀ c', 0 < c' → c' < c → ∃ N : ℕ, ∀ᶠ n : ℕ in atTop, ∀ S,
      c' / n * v S ≤ 1 - (F.evalReal)^[N] (1 - z n) S)
    (hup : ∀ c', c < c' → ∃ N : ℕ, ∀ᶠ n : ℕ in atTop, ∀ S,
      1 - (F.evalReal)^[N] (1 - z n) S ≤ c' / n * v S) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) • (1 - (F.evalReal)^[n] (1 - z n))) atTop
      (𝓝 ((c / (1 + c * (u ⬝ᵥ F.hessianOne v / 2))) • v)) := by
  set B := u ⬝ᵥ F.hessianOne v / 2 with hBdef
  have hB : 0 < B := by have := dotProduct_hessianOne_pos (F := F) hu hv hnl; positivity
  have hjN : ∀ N : ℕ, Tendsto (fun n : ℕ ↦ ((n - N : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    intro N
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (N : ℝ))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Nat.cast_sub (by omega), sub_div, div_self this]
  have hiter : ∀ N : ℕ, ∀ᶠ n : ℕ in atTop, ∀ R,
      1 - (F.evalReal)^[n - N] (1 - (1 - (F.evalReal)^[N] (1 - z n))) R =
        1 - (F.evalReal)^[n] (1 - z n) R := by
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn R
    rw [sub_sub_cancel, ← Function.iterate_add_apply, Nat.sub_add_cancel hn]
  have hz' : ∀ᶠ n : ℕ in atTop, (∀ S, 0 ≤ (1 - z n) S) ∧ ∀ S, (1 - z n) S ≤ 1 := by
    filter_upwards [hz] with n hzn
    exact ⟨fun S ↦ by simp only [Pi.sub_apply, Pi.one_apply]; linarith [hzn S],
      fun S ↦ by simp only [Pi.sub_apply, Pi.one_apply]; linarith [hzn S]⟩
  have hle1 : ∀ N : ℕ, ∀ᶠ n : ℕ in atTop, ∀ S, 1 - (F.evalReal)^[N] (1 - z n) S ≤ 1 := by
    intro N
    filter_upwards [hz'] with n hzn S
    linarith [iterate_evalReal_nonneg_of_nonneg (F := F) hzn.1 N S]
  have hcont : ∀ R, ContinuousAt (fun x : ℝ ↦ x / (1 + x * B) * v R) c := by
    intro R
    refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) continuousAt_const
    have : 0 ≤ c * B := by positivity
    linarith
  refine tendsto_pi_nhds.2 fun R ↦ tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply] at hb ⊢
    rcases hc.eq_or_lt with rfl | hc0
    · simp only [zero_div, zero_mul] at hb
      filter_upwards [hz'] with n hzn
      have := iterate_evalReal_le_one_of_le_one hF hzn.1 hzn.2 n R
      have : (0 : ℝ) ≤ n * (1 - (F.evalReal)^[n] (1 - z n) R) :=
        mul_nonneg (Nat.cast_nonneg n) (by linarith)
      linarith
    · obtain ⟨c', hbc, hc'⟩ : ∃ c', b < c' / (1 + c' * B) * v R ∧ c' ∈ Set.Ioo 0 c := by
        have h1 := ((hcont R).eventually (eventually_gt_nhds hb)).filter_mono
          (nhdsWithin_le_nhds (s := Set.Iio c))
        exact (h1.and (Ioo_mem_nhdsLT hc0)).exists
      obtain ⟨N, hN⟩ := hlow c' hc'.1 hc'.2
      have h := eventually_lt_mul_one_sub_iterate_evalReal_one_sub hF hM hu hv hum hvm huv hnl
        hc'.1 (hjN N) (y := fun n ↦ 1 - (F.evalReal)^[N] (1 - z n))
        (by filter_upwards [hN, hle1 N] with n h1 h2 S; exact ⟨h1 S, h2 S⟩) R hbc
      filter_upwards [h, hiter N] with n h1 h2
      rwa [h2 R] at h1
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply] at hb ⊢
    obtain ⟨c', hbc, hc'⟩ : ∃ c', c' / (1 + c' * B) * v R < b ∧ c' ∈ Set.Ioi c := by
      have h1 := ((hcont R).eventually (eventually_lt_nhds hb)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi c))
      exact (h1.and self_mem_nhdsWithin).exists
    obtain ⟨N, hN⟩ := hup c' hc'
    have h := eventually_mul_one_sub_iterate_evalReal_one_sub_lt hF hM hu hv hum hvm huv hnl
      (hc.trans_lt hc') (hjN N) (y := fun n ↦ 1 - (F.evalReal)^[N] (1 - z n)) hN R hbc
    filter_upwards [h, hiter N] with n h1 h2
    rwa [h2 R] at h1

/-- **Yaglom's generating-function limit, sequence form** (irreducible, periodic allowed). For a
probabilistic `𝔉` with irreducible mean matrix `M`, strictly positive `u`, `v` with `u ᵥ* M = u`,
`M *ᵥ v = v` and `u ⬝ᵥ v = 1`, and a monomial of degree at least two with positive coefficient, and
for `z_n ≥ 0` eventually with `n z_n → c v`, `c ≥ 0`, `n (𝟙 − 𝔉^n(𝟙 − z_n)) → (c / (1 + c B)) v`
with `B = ½ u ⬝ᵥ 𝔉″(𝟙)[v, v]`. -/
theorem tendsto_mul_one_sub_iterate_evalReal_one_sub (hF : F.IsProbabilistic)
    (hM : F.meanMatrix.IsIrreducible) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) {z : ℕ → V → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hz0 : ∀ᶠ n : ℕ in atTop, ∀ S, 0 ≤ z n S)
    (hz : Tendsto (fun n : ℕ ↦ (n : ℝ) • z n) atTop (𝓝 (c • v))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) • (1 - (F.evalReal)^[n] (1 - z n))) atTop
      (𝓝 ((c / (1 + c * (u ⬝ᵥ F.hessianOne v / 2))) • v)) := by
  have hz1 : ∀ᶠ n : ℕ in atTop, ∀ S, z n S ≤ 1 := by
    have h0 : Tendsto z atTop (𝓝 0) := by
      have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).smul hz
      rw [zero_smul] at h
      refine h.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [Function.comp_apply, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]
    exact eventually_all.2 fun S ↦ (tendsto_pi_nhds.1 h0 S).eventually
      (eventually_le_nhds zero_lt_one)
  have hzS : ∀ S, Tendsto (fun n : ℕ ↦ (n : ℝ) * z n S) atTop (𝓝 (c * v S)) := fun S ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul] using tendsto_pi_nhds.1 hz S
  refine tendsto_mul_one_sub_iterate_evalReal_one_sub_of_bounds hF hM hu hv hum hvm huv hnl hc
    (by filter_upwards [hz0, hz1] with n h0 h1 S; exact ⟨h0 S, h1 S⟩)
    (fun c' _ hc' ↦ ⟨0, ?_⟩) (fun c' hc' ↦ ⟨0, ?_⟩)
  · have h := eventually_all.2 fun S ↦ (hzS S).eventually
      (eventually_gt_nhds (mul_lt_mul_of_pos_right hc' (hv S)))
    filter_upwards [h, eventually_gt_atTop 0] with n hn hn0 S
    simp only [Function.iterate_zero_apply, Pi.sub_apply, Pi.one_apply, sub_sub_cancel]
    rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.2 hn0)]
    linarith [hn S]
  · have h := eventually_all.2 fun S ↦ (hzS S).eventually
      (eventually_lt_nhds (mul_lt_mul_of_pos_right hc' (hv S)))
    filter_upwards [h, eventually_gt_atTop 0] with n hn hn0 S
    simp only [Function.iterate_zero_apply, Pi.sub_apply, Pi.one_apply, sub_sub_cancel]
    rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.2 hn0)]
    linarith [hn S]

/-- **Yaglom's generating-function limit at a Perron start** (irreducible, periodic allowed). For a
probabilistic `𝔉` with irreducible mean matrix `M`, strictly positive `u`, `v` with `u ᵥ* M = u`,
`M *ᵥ v = v` and `u ⬝ᵥ v = 1`, and a monomial of degree at least two with positive coefficient, and
for `c ≥ 0`, `n (𝟙 − 𝔉^n(𝟙 − (c / n) v)) → (c / (1 + c B)) v` with `B = ½ u ⬝ᵥ 𝔉″(𝟙)[v, v]`. -/
theorem tendsto_mul_one_sub_iterate_evalReal_one_sub_smul (hF : F.IsProbabilistic)
    (hM : F.meanMatrix.IsIrreducible) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) • (1 - (F.evalReal)^[n] (1 - (c / n) • v))) atTop
      (𝓝 ((c / (1 + c * (u ⬝ᵥ F.hessianOne v / 2))) • v)) := by
  refine tendsto_mul_one_sub_iterate_evalReal_one_sub hF hM hu hv hum hvm huv hnl hc
    (Eventually.of_forall fun n S ↦ ?_) (tendsto_const_nhds.congr' ?_)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (div_nonneg hc (Nat.cast_nonneg n)) (hv S).le
  · filter_upwards [eventually_ne_atTop 0] with n hn
    rw [smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]

/-- **The derivative of a probabilistic system at `𝟙`, at scale `1 / n`.** For `y_n ≥ 0`
eventually with `n y_n → w`, `n (𝟙 − 𝔉(𝟙 − y_n)) → M w`, `M` the mean matrix. -/
theorem tendsto_mul_one_sub_evalReal_one_sub (hF : F.IsProbabilistic) {y : ℕ → V → ℝ}
    {w : V → ℝ} (hy0 : ∀ᶠ n : ℕ in atTop, ∀ S, 0 ≤ y n S)
    (hy : Tendsto (fun n : ℕ ↦ (n : ℝ) • y n) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) • (1 - F.evalReal (1 - y n))) atTop
      (𝓝 (F.meanMatrix *ᵥ w)) := by
  have hy1 : ∀ᶠ n : ℕ in atTop, ∀ S, y n S ≤ 1 := by
    have h0 : Tendsto y atTop (𝓝 0) := by
      have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).smul hy
      rw [zero_smul] at h
      refine h.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [Function.comp_apply, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]
    exact eventually_all.2 fun S ↦ (tendsto_pi_nhds.1 h0 S).eventually
      (eventually_le_nhds zero_lt_one)
  set t : ℕ → ℝ := fun n ↦ ∑ S, (n : ℝ) * y n S with htdef
  have ht : Tendsto t atTop (𝓝 (∑ S, w S)) := tendsto_finsetSum _ fun S _ ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul] using tendsto_pi_nhds.1 hy S
  have hMy : Tendsto (fun n : ℕ ↦ F.meanMatrix *ᵥ ((n : ℝ) • y n)) atTop
      (𝓝 (F.meanMatrix *ᵥ w)) :=
    ((continuous_const.matrix_mulVec continuous_id).tendsto w).comp hy
  refine tendsto_pi_nhds.2 fun R ↦ ?_
  set C2 := ∑ k, F.coeff R k * (∑ S, (F.exponent R k S : ℝ)) ^ 2
  set C3 := ∑ k, F.coeff R k * (∑ S, (F.exponent R k S : ℝ)) ^ 3
  have hg : Tendsto (fun n : ℕ ↦ (C2 / 2 * t n ^ 2 + C3 * t n ^ 3 / n) / n) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ ↦ C3 * t n ^ 3 / n) atTop (𝓝 0) :=
      ((ht.pow 3).const_mul _).div_atTop tendsto_natCast_atTop_atTop
    exact (((ht.pow 2).const_mul _).add h3).div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - F.evalReal (1 - y n) R) -
      (F.meanMatrix *ᵥ ((n : ℝ) • y n)) R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hy0, hy1, eventually_gt_atTop 0] with n h0 h1 hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hexp := F.abs_one_sub_evalReal_one_sub_sub_le hF h0 h1 R
    have hH0 := F.hessianOne_nonneg h0 R
    have hH := F.hessianOne_le h0 R
    have hts : t n = n * ∑ S, y n S := by simp only [htdef, Finset.mul_sum]
    set s := ∑ S, y n S
    rw [abs_le] at hexp
    have hD : |1 - F.evalReal (1 - y n) R - (F.meanMatrix *ᵥ y n) R| ≤
        C2 / 2 * s ^ 2 + C3 * s ^ 3 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, Real.norm_eq_abs,
      abs_mul, abs_of_pos hn', hts]
    calc (n : ℝ) * |1 - F.evalReal (1 - y n) R - (F.meanMatrix *ᵥ y n) R|
        ≤ n * (C2 / 2 * s ^ 2 + C3 * s ^ 3) := mul_le_mul_of_nonneg_left hD hn'.le
      _ = (C2 / 2 * (n * s) ^ 2 + C3 * (n * s) ^ 3 / n) / n := by
        field_simp
  have h := (tendsto_pi_nhds.1 hMy R).add he
  rw [add_zero] at h
  refine h.congr fun n ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply]
  ring

/-- **The derivative of the `N`-th iterate at `𝟙`, at scale `1 / n`.** For a probabilistic
system, `y_n ≥ 0` eventually with `n y_n → w`, and each fixed `N`,
`n (𝟙 − 𝔉^N(𝟙 − y_n)) → M^N w`, `M` the mean matrix. -/
theorem tendsto_mul_one_sub_iterate_evalReal_one_sub_pow [DecidableEq V]
    (hF : F.IsProbabilistic) {y : ℕ → V → ℝ} {w : V → ℝ}
    (hy0 : ∀ᶠ n : ℕ in atTop, ∀ S, 0 ≤ y n S)
    (hy : Tendsto (fun n : ℕ ↦ (n : ℝ) • y n) atTop (𝓝 w)) (N : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) • (1 - (F.evalReal)^[N] (1 - y n))) atTop
      (𝓝 (F.meanMatrix ^ N *ᵥ w)) := by
  have hy1 : ∀ᶠ n : ℕ in atTop, ∀ S, y n S ≤ 1 := by
    have h0 : Tendsto y atTop (𝓝 0) := by
      have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).smul hy
      rw [zero_smul] at h
      refine h.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [Function.comp_apply, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]
    exact eventually_all.2 fun S ↦ (tendsto_pi_nhds.1 h0 S).eventually
      (eventually_le_nhds zero_lt_one)
  induction N with
  | zero => simpa only [Function.iterate_zero_apply, sub_sub_cancel, pow_zero,
      Matrix.one_mulVec] using hy
  | succ N ih =>
    have h := tendsto_mul_one_sub_evalReal_one_sub hF
      (y := fun n ↦ 1 - (F.evalReal)^[N] (1 - y n)) (by
        filter_upwards [hy0, hy1] with n h0 h1 S
        have := iterate_evalReal_le_one_of_le_one hF (x := 1 - y n)
          (fun S ↦ by simp only [Pi.sub_apply, Pi.one_apply]; linarith [h1 S])
          (fun S ↦ by simp only [Pi.sub_apply, Pi.one_apply]; linarith [h0 S]) N S
        simp only [Pi.sub_apply, Pi.one_apply]
        linarith) ih
    rw [Matrix.mulVec_mulVec, ← pow_succ'] at h
    refine h.congr fun n ↦ ?_
    rw [sub_sub_cancel, Function.iterate_succ_apply']

/-- **Yaglom's generating-function limit in every direction** (primitive mean matrix). Let `𝔉`
be probabilistic with primitive mean matrix `M`, strictly positive `u ᵥ* M = u`, `M *ᵥ v = v`,
`u ⬝ᵥ v = 1`, and a monomial of degree at least two with positive coefficient. For `z_n ≥ 0`
eventually with `n z_n → w`,
`n (𝟙 − 𝔉^n(𝟙 − z_n)) → (⟨u, w⟩ / (1 + ⟨u, w⟩ B)) v` with `B = ½ u ⬝ᵥ 𝔉″(𝟙)[v, v]`. -/
theorem tendsto_mul_one_sub_iterate_evalReal_one_sub_of_isPrimitive [DecidableEq V]
    (hF : F.IsProbabilistic) (hprim : F.meanMatrix.IsPrimitive) {u v : V → ℝ}
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u)
    (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) {z : ℕ → V → ℝ} {w : V → ℝ}
    (hz0 : ∀ᶠ n : ℕ in atTop, ∀ S, 0 ≤ z n S)
    (hz : Tendsto (fun n : ℕ ↦ (n : ℝ) • z n) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) • (1 - (F.evalReal)^[n] (1 - z n))) atTop
      (𝓝 ((u ⬝ᵥ w / (1 + u ⬝ᵥ w * (u ⬝ᵥ F.hessianOne v / 2))) • v)) := by
  have hM : F.meanMatrix.IsIrreducible := hprim.isIrreducible
  have hz1 : ∀ᶠ n : ℕ in atTop, ∀ S, z n S ≤ 1 := by
    have h0 : Tendsto z atTop (𝓝 0) := by
      have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).smul hz
      rw [zero_smul] at h
      refine h.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [Function.comp_apply, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]
    exact eventually_all.2 fun S ↦ (tendsto_pi_nhds.1 h0 S).eventually
      (eventually_le_nhds zero_lt_one)
  have hw0 : ∀ S, 0 ≤ w S := fun S ↦ by
    refine ge_of_tendsto (tendsto_pi_nhds.1 hz S) ?_
    filter_upwards [hz0] with n hn
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg n) (hn S)
  have hc : 0 ≤ u ⬝ᵥ w := Finset.sum_nonneg fun S _ ↦ mul_nonneg (hu S).le (hw0 S)
  have hpow := hprim.tendsto_pow_mulVec hu hv one_pos (by rw [hum, one_smul])
    (by rw [hvm, one_smul]) huv w
  simp only [one_pow, inv_one, one_smul] at hpow
  have hpowS : ∀ S, Tendsto (fun N : ℕ ↦ (F.meanMatrix ^ N *ᵥ w) S) atTop
      (𝓝 (u ⬝ᵥ w * v S)) := fun S ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul] using tendsto_pi_nhds.1 hpow S
  have hGS : ∀ N S, Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (F.evalReal)^[N] (1 - z n) S)) atTop
      (𝓝 ((F.meanMatrix ^ N *ᵥ w) S)) := fun N S ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply] using
      tendsto_pi_nhds.1 (tendsto_mul_one_sub_iterate_evalReal_one_sub_pow hF hz0 hz N) S
  refine tendsto_mul_one_sub_iterate_evalReal_one_sub_of_bounds hF hM hu hv hum hvm huv hnl hc
    (by filter_upwards [hz0, hz1] with n h0 h1 S; exact ⟨h0 S, h1 S⟩)
    (fun c' _ hc' ↦ ?_) (fun c' hc' ↦ ?_)
  · obtain ⟨N, hN⟩ := (eventually_all.2 fun S ↦ (hpowS S).eventually
      (eventually_gt_nhds (mul_lt_mul_of_pos_right hc' (hv S)))).exists
    refine ⟨N, ?_⟩
    have h := eventually_all.2 fun S ↦ (hGS N S).eventually (eventually_gt_nhds (hN S))
    filter_upwards [h, eventually_gt_atTop 0] with n hn hn0 S
    rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.2 hn0)]
    linarith [hn S]
  · obtain ⟨N, hN⟩ := (eventually_all.2 fun S ↦ (hpowS S).eventually
      (eventually_lt_nhds (mul_lt_mul_of_pos_right hc' (hv S)))).exists
    refine ⟨N, ?_⟩
    have h := eventually_all.2 fun S ↦ (hGS N S).eventually (eventually_lt_nhds (hN S))
    filter_upwards [h, eventually_gt_atTop 0] with n hn hn0 S
    rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.2 hn0)]
    linarith [hn S]

end MonotonePolySystem

/-! ### Along a sequence approaching `𝟙` -/

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Yaglom's analytic core along a sequence approaching `𝟙`.** For a probabilistic system with a
critical mean matrix `M` (strictly positive `u`, `v` with `u ᵥ* M = u`, `M *ᵥ v = v` and
`u ⬝ᵥ v = 1`) and a monomial of degree at least two with positive coefficient, and `s_n ∈ [0, 1]^V`:
at an irreducible mean matrix, `n (𝟙 − s_n) → c v` gives `n (𝟙 − 𝔉^n(s_n)) → (c / (1 + cB)) v`; at a
primitive one, `n (𝟙 − s_n) → z` gives `n (𝟙 − 𝔉^n(s_n)) → (⟨u, z⟩ / (1 + ⟨u, z⟩ B)) v`. Here
`B = ½ u ⬝ᵥ 𝔉″(𝟙)[v, v]`. -/
theorem tendsto_mul_one_sub_iterate_evalReal_of_tendsto (F : MonotonePolySystem V)
    (hF : F.IsProbabilistic) (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u)
    (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1) (s : ℕ → V → ℝ)
    (hs : ∀ n, s n ∈ Set.Icc (0 : V → ℝ) 1) :
    let B : ℝ := (∑ T, u T * ∑ k, F.coeff T k *
      ((∑ S, (F.exponent T k S : ℝ) * v S) ^ 2 - ∑ S, (F.exponent T k S : ℝ) * v S ^ 2)) / 2
    (F.meanMatrix.IsIrreducible → ∀ c : ℝ,
      Tendsto (fun n : ℕ => (n : ℝ) • (1 - s n)) atTop (𝓝 (c • v)) →
      Tendsto (fun n : ℕ => (n : ℝ) • (1 - F.evalReal^[n] (s n))) atTop
        (𝓝 ((c / (1 + c * B)) • v))) ∧
    (F.meanMatrix.IsPrimitive → ∀ z : V → ℝ,
      Tendsto (fun n : ℕ => (n : ℝ) • (1 - s n)) atTop (𝓝 z) →
      Tendsto (fun n : ℕ => (n : ℝ) • (1 - F.evalReal^[n] (s n))) atTop
        (𝓝 ((u ⬝ᵥ z / (1 + u ⬝ᵥ z * B)) • v))) := by
  intro B
  have hz0 : ∀ᶠ n : ℕ in atTop, ∀ S, 0 ≤ (1 - s n) S := Eventually.of_forall fun n S => by
    simp only [Pi.sub_apply, Pi.one_apply, sub_nonneg]
    exact (hs n).2 S
  have hss : ∀ n, 1 - (1 - s n) = s n := fun n => sub_sub_cancel 1 (s n)
  refine ⟨fun hM c hc => ?_, fun hprim z hz => ?_⟩
  · rcases isEmpty_or_nonempty V with hV | ⟨⟨R⟩⟩
    · exact tendsto_const_nhds.congr fun n => Subsingleton.elim _ _
    have hc0 : 0 ≤ c := by
      have h := (continuous_apply R).continuousAt.tendsto.comp hc
      have hge : ∀ n : ℕ, 0 ≤ ((n : ℝ) • (1 - s n)) R := fun n => by
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
        exact mul_nonneg n.cast_nonneg (sub_nonneg.2 ((hs n).2 R))
      have h0 := ge_of_tendsto' h hge
      simp only [Pi.smul_apply, smul_eq_mul] at h0
      exact nonneg_of_mul_nonneg_left h0 (hv R)
    have h := F.tendsto_mul_one_sub_iterate_evalReal_one_sub hF hM hu hv hum hvm huv hnl hc0
      hz0 hc
    simp only [hss] at h
    exact h
  · have h := F.tendsto_mul_one_sub_iterate_evalReal_one_sub_of_isPrimitive hF hprim hu hv hum
      hvm huv hnl hz0 hz
    simp only [hss] at h
    exact h

end MonotonePolySystem

namespace MonotonePolySystem

/-! ### The periodic witness

Primitivity cannot be weakened to irreducibility in
`MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal_one_sub_of_isPrimitive`: the two-type
system `𝔉_0(Y) = Y_1 ^ 2`, `𝔉_1(Y) = (1 + Y_0) / 2` is probabilistic, critical and irreducible
with mean matrix `!![0, 2; 1 / 2, 0]` of period two, `u = (1 / 4, 1 / 2)`, `v = (2, 1)`, and
started at `z_n = (1 / n, 0)` (so `n z_n → (1, 0)`) the vector `n (𝟙 − 𝔉^n(𝟙 − z_n))` has second
coordinate `0` at every even `n`: it converges to no positive multiple of `v`. -/

example : ∃ F : MonotonePolySystem.{0, 0} (Fin 2), F.IsProbabilistic ∧ F.meanMatrix.IsIrreducible ∧
    (∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) ∧
    ∃ u v : Fin 2 → ℝ, (∀ R, 0 < u R) ∧ (∀ R, 0 < v R) ∧ u ᵥ* F.meanMatrix = u ∧
      F.meanMatrix *ᵥ v = v ∧ u ⬝ᵥ v = 1 ∧
      ∃ z : ℕ → Fin 2 → ℝ, (∀ n S, 0 ≤ z n S) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) • z n) atTop (𝓝 ![1, 0]) ∧
        ∀ ℓ : ℝ, 0 < ℓ → ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) • (1 - (F.evalReal)^[n] (1 - z n)))
          atTop (𝓝 (ℓ • v)) := by
  let F : MonotonePolySystem (Fin 2) :=
    { Monomial := fun _ ↦ Fin 2
      monomialFintype := fun _ ↦ inferInstance
      coeff := ![![1, 0], ![1 / 2, 1 / 2]]
      coeff_nonneg := by intro R k; fin_cases R <;> fin_cases k <;> norm_num
      exponent := ![![![0, 2], ![0, 0]], ![![0, 0], ![1, 0]]] }
  have hev : ∀ s : Fin 2 → ℝ, F.evalReal s = ![s 1 ^ 2, 1 / 2 + 1 / 2 * s 0] := by
    intro s; funext R
    fin_cases R <;> simp [MonotonePolySystem.evalReal, F, Fin.sum_univ_two, Fin.prod_univ_two]
  have hM : F.meanMatrix = !![0, 2; 1 / 2, 0] := by
    ext R S
    fin_cases R <;> fin_cases S <;>
      simp [MonotonePolySystem.meanMatrix, F, Fin.sum_univ_two]
  refine ⟨F, ?_, ?_, ⟨0, 0, by simp [F], by simp [F, Fin.sum_univ_two]⟩, ![1 / 4, 1 / 2], ![2, 1],
    ?_, ?_, ?_, ?_, ?_, fun n ↦ ![(n : ℝ)⁻¹, 0], ?_, ?_, ?_⟩
  · rw [MonotonePolySystem.IsProbabilistic, hev]; funext R; fin_cases R <;> norm_num
  · rw [hM, Matrix.isIrreducible_iff_exists_pow_pos]
    · intro i j
      fin_cases i <;> fin_cases j
      · exact ⟨2, by norm_num, by simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
      · exact ⟨1, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, by simp⟩
      · exact ⟨2, by norm_num, by simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro R; fin_cases R <;> norm_num
  · intro R; fin_cases R <;> norm_num
  · rw [hM]; funext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  · rw [hM]; funext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]; norm_num
  · intro n S; fin_cases S <;> simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    funext S; fin_cases S <;> simp [hn]
  · intro ℓ hℓ h
    have hinv : ∀ s : Fin 2 → ℝ, s 1 = 1 → (F.evalReal)^[2] s 1 = 1 := by
      intro s hs
      simp [hev, hs]; norm_num
    have heven : ∀ k : ℕ, ∀ s : Fin 2 → ℝ, s 1 = 1 → (F.evalReal)^[2 * k] s 1 = 1 := by
      intro k
      induction k with
      | zero => intro s hs; simpa using hs
      | succ k ih =>
        intro s hs
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply]
        exact ih _ (hinv s hs)
    have h1 := (tendsto_pi_nhds.1 h 1).comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
    have h0 : ∀ k : ℕ, ((fun n : ℕ ↦ ((n : ℝ) • (1 - (F.evalReal)^[n] (1 - ![(n : ℝ)⁻¹, 0]))) 1) ∘
        (fun k ↦ 2 * k)) k = 0 := by
      intro k
      simp only [Function.comp_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
      rw [heven k _ (by simp)]; ring
    have := tendsto_nhds_unique (h1.congr h0) tendsto_const_nhds
    simp at this
    linarith

end MonotonePolySystem
