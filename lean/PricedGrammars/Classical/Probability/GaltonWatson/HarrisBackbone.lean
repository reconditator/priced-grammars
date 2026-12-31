/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Order.Antidiag.Prod
public import PricedGrammars.Classical.Probability.GaltonWatson.ProbGenFun
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Harris's backbone decomposition at the level of generating functions

Let `p` be an offspring law on `ℕ` (`p k ≥ 0`, `∑ p k = 1`) with generating function
`f = genFun p` and extinction probability `q = extinctionProb p`, and suppose the process is
supercritical in the sense `q < 1`. Harris's backbone decomposition (the skeleton and the dual
process) splits the children of every individual into those whose line of descent dies out and
those whose line survives. This module proves the generating-function form of that split, as in
Athreya and Ney: the **dual law** `p̂ k = p k q^(k-1)` with generating function `f(q s) / q`,
the **backbone law** `p̃` with generating function `(f(q + (1 - q) s) - q) / (1 - q)`, their
iterates, and the one-generation identities the decomposition rests on. Read probabilistically,
the dual law is the offspring law of the process conditioned on extinction, and the backbone law
is the offspring law of the individuals with an infinite line of descent, counting only their
children with an infinite line; those readings are not formalised here (see Scope).

## Main definitions

* `GaltonWatson.dualLaw` — `p̂ k = p k qᵏ / q`.
* `GaltonWatson.backboneLaw` — `p̃ 0 = 0` and
  `p̃ k = (1 - q)⁻¹ ∑ⱼ p (j + k) C(j + k, k) qʲ (1 - q)ᵏ` for `k ≥ 1`.

## Main results

The results assume `p k ≥ 0` and `HasSum p 1`, except the identities between `genFun p` and
`genFun (dualLaw p)`, which need neither; the further hypotheses are listed per item.

* `GaltonWatson.genFun_dualLaw`, `GaltonWatson.iterate_genFun_dualLaw` — the dual generating
  function is `s ↦ f(q s) / q`, and (for `q ≠ 0`) its `n`-th iterate is `s ↦ f^[n](q s) / q`.
* `GaltonWatson.hasSum_dualLaw` — for `q > 0` the dual law is a probability law.
* `GaltonWatson.hasSum_natCast_mul_dualLaw`, `GaltonWatson.deriv_genFun_extinctionProb_lt_one`
  — for `0 < q < 1` the dual law has mean `f′(q)` (the derivative of `f` at `q`, which exists:
  `GaltonWatson.hasDerivAt_genFun`), and `f′(q) < 1`; no moment of `p` is assumed.
* `GaltonWatson.extinctionProb_dualLaw` — for `0 < q < 1` the dual process dies out:
  `extinctionProb (dualLaw p) = 1`.
* `GaltonWatson.hasSum_backboneLaw`, `GaltonWatson.genFun_backboneLaw` — for `q < 1` the
  backbone law is a probability law with `p̃ 0 = 0`, and on `[0, 1]` its generating function is
  `s ↦ (f(q + (1 - q) s) - q) / (1 - q)`.
* `GaltonWatson.hasSum_natCast_mul_backboneLaw` — for `q < 1` and finite mean `m` of `p`, the
  backbone law has mean `m`.
* `GaltonWatson.iterate_genFun_backboneLaw` — for `q < 1`, on `[0, 1]` the `n`-th iterate of the
  backbone generating function is `s ↦ (f^[n](q + (1 - q) s) - q) / (1 - q)`.
* `GaltonWatson.extinctionProb_backboneLaw` — for `q < 1` the backbone never dies out:
  `extinctionProb (backboneLaw p) = 0`.
* `GaltonWatson.genFun_eq_mul_genFun_dualLaw`,
  `GaltonWatson.iterate_genFun_eq_mul_iterate_genFun_dualLaw`,
  `GaltonWatson.genFun_extinctionProb_add_mul`,
  `GaltonWatson.iterate_genFun_extinctionProb_add_mul` — the two readings of `f` and of its
  iterates: `f^[n] x = q f̂^[n](x / q)` (for `q ≠ 0`, every real `x`) and
  `f^[n](q + (1 - q) s) = q + (1 - q) f̃^[n] s` (for `q < 1`, `s ∈ [0, 1]`).
* `GaltonWatson.hasSum_genFun_extinctionProb_mul_add_mul` — the bivariate generating-function
  identity of the two-class split by extinction: the weights `p (a + b) C(a + b, b) qᵃ (1 - q)ᵇ`
  of the pairs `(a, b)` (children whose line dies out, children whose line survives) sum, against
  `uᵃ vᵇ`, to `f(q u + (1 - q) v)` on `[0, 1]²` (the identity only; their nonnegativity and total
  mass one are not stated separately).
* `GaltonWatson.hasSum_backbone_offspring` — for `q < 1`, the same identity for an individual with a
  surviving line: the weights `p (a + b) C(a + b, b) qᵃ (1 - q)ᵇ / (1 - q)` for `b ≥ 1` sum, against
  `uᵃ vᵇ` on `[0, 1]²`, to `(f(q u + (1 - q) v) - f(q u)) / (1 - q)`.
* `GaltonWatson.hasSum_genFun_add` — the general two-class split: for `x, y ≥ 0`, `x + y ≤ 1`,
  the terms `p (a + b) C(a + b, b) xᵃ yᵇ` sum to `f(x + y)`.

## Modeling decisions

* As in `PricedGrammars/Classical/Probability/GaltonWatson/ProbGenFun.lean`, the law is a
  function `p : ℕ → ℝ` with `0 ≤ p k` and `HasSum p 1`, and `q` is `extinctionProb p`, the least
  fixed point of `f` in `[0, 1]`. "Supercritical" is the hypothesis `extinctionProb p < 1`, not a
  hypothesis on the mean; no non-degeneracy hypothesis is needed (`0 < q < 1` already forces mass at
  some `k ≥ 2`).
* `dualLaw` is written `p k qᵏ / q`, which equals `p k q^(k-1)` for `k ≥ 1` and gives
  `p̂ 0 = p 0 / q`; at `q = 0` it is the zero function, and no statement about it as a law is
  made there (`hasSum_dualLaw` assumes `q > 0`).
* `backboneLaw` is written with the backbone count `k` and the dead count `j`, so that no
  natural-number subtraction occurs; at `q = 1` the division by `1 - q` is by zero, and the
  statements about it as a law assume `q < 1`.
* The mean of the dual law is identified with `deriv (genFun p) q`, the two-sided derivative of
  the real function `genFun p` at `q < 1`; the mean of the backbone law is a `HasSum` statement.

## Scope

* Generating functions only. No branching process, tree or conditioning is constructed: the
  statements that the process conditioned on extinction is the Galton–Watson process with law
  `dualLaw p`, and that the individuals with an infinite line of descent form a Galton–Watson
  tree with law `backboneLaw p` decorated with independent dual trees, are not proved; the
  bivariate identities are their one-generation generating-function form.
* Single-type processes only.
* The converse direction (`m > 1 ⟹ q < 1`) is proved in another module
  (`GaltonWatson.extinctionProb_lt_one`) and not here; supercriticality enters only as `q < 1`.
* The backbone identities are proved for `s ∈ [0, 1]` (and `u, v ∈ [0, 1]`); the dual identities
  hold for every real argument.

## References

* T. E. Harris, *Branching processes*, Ann. Math. Statist. 19 (1948).
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), §I.12.

## Tags

Galton–Watson process, supercritical, backbone decomposition, dual process, generating function
-/

@[expose] public section

noncomputable section

open Filter Finset Set Topology

namespace GaltonWatson

variable {p : ℕ → ℝ}

/-! ### Series over pairs, binomial sums and the derivative inside the unit interval -/

/-- A nonnegative family on `ℕ × ℕ` whose antidiagonal sums have sum `a` has sum `a`. -/
theorem hasSum_of_hasSum_sum_antidiagonal {g : ℕ × ℕ → ℝ} (hg : ∀ ab, 0 ≤ g ab) {a : ℝ}
    (h : HasSum (fun n ↦ ∑ ab ∈ antidiagonal n, g ab) a) : HasSum g a := by
  let e := HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hfib : ∀ n, HasSum (fun c : antidiagonal n ↦ (g ∘ e) ⟨n, c⟩)
      (∑ ab ∈ antidiagonal n, g ab) := fun n ↦ (antidiagonal n).hasSum g
  have hs : Summable (g ∘ e) :=
    (summable_sigma_of_nonneg fun _ ↦ hg _).2
      ⟨fun _ ↦ Summable.of_finite, h.summable.congr fun n ↦ ((hfib n).tsum_eq).symm⟩
  rw [← e.hasSum_iff, ← (hs.hasSum.sigma hfib).unique h]
  exact hs.hasSum

/-- **The binomial mean along an antidiagonal**:
`∑_{a + b = n} b C(n, b) xᵃ yᵇ = n y (x + y)ⁿ⁻¹`. -/
theorem sum_antidiagonal_natCast_mul_choose_mul_pow (x y : ℝ) (n : ℕ) :
    ∑ ab ∈ antidiagonal n, (ab.2 : ℝ) * (n.choose ab.2 : ℝ) * x ^ ab.1 * y ^ ab.2 =
      n * y * (x + y) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.antidiagonal_succ', sum_cons, sum_map, Nat.add_sub_cancel, (Commute.all x y).add_pow',
      mul_sum]
    simp only [Function.Embedding.coe_prodMap, Function.Embedding.coe_refl,
      Function.Embedding.coeFn_mk, Prod.map_fst, Prod.map_snd, id_eq, Nat.succ_eq_add_one,
      Nat.cast_zero, zero_mul, zero_add, nsmul_eq_mul]
    refine sum_congr rfl fun ab hab ↦ ?_
    rw [mem_antidiagonal] at hab
    have h := Nat.add_one_mul_choose_eq n ab.2
    rw [← hab, Nat.choose_symm_add] at *
    have h' : ((ab.1 + ab.2 + 1 : ℕ) : ℝ) * ((ab.1 + ab.2).choose ab.2 : ℕ) =
        ((ab.1 + ab.2 + 1).choose (ab.2 + 1) : ℕ) * ((ab.2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h' ⊢
    rw [pow_succ]
    linear_combination (x ^ ab.1 * y ^ ab.2 * y) * h'.symm

/-- **Splitting the children into two classes.** For `x, y ≥ 0` with `x + y ≤ 1`, the double series
of `p (a + b) C(a + b, b) xᵃ yᵇ` over the pairs `(a, b)` sums to `genFun p (x + y)`. When
`x + y = 1` these are the masses of the numbers `(a, b)` of children in two classes, each child
falling in the classes independently with probabilities `x` and `y`. Here `p` is nonnegative and
sums to one. -/
theorem hasSum_genFun_add (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    HasSum (fun ab : ℕ × ℕ ↦
      p (ab.1 + ab.2) * ((ab.1 + ab.2).choose ab.2 : ℝ) * x ^ ab.1 * y ^ ab.2)
      (genFun p (x + y)) := by
  refine hasSum_of_hasSum_sum_antidiagonal (fun ab ↦ by have := hp (ab.1 + ab.2); positivity) ?_
  have e : ∀ n, ∑ ab ∈ antidiagonal n,
      p (ab.1 + ab.2) * ((ab.1 + ab.2).choose ab.2 : ℝ) * x ^ ab.1 * y ^ ab.2 =
        p n * (x + y) ^ n := by
    intro n
    rw [(Commute.all x y).add_pow', mul_sum]
    refine sum_congr rfl fun ab hab ↦ ?_
    rw [mem_antidiagonal] at hab
    subst hab
    rw [Nat.choose_symm_add, nsmul_eq_mul]
    ring
  simp only [e]
  exact (summable_genFun hp hp1 ⟨by positivity, hxy⟩).hasSum

theorem summable_natCast_mul_pow_sub_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ (k : ℝ) * r ^ (k - 1) := by
  rw [← summable_nat_add_iff 1]
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr0])
  have h0 := summable_geometric_of_lt_one hr0 hr1
  refine (h1.add h0).congr fun k ↦ ?_
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

theorem summable_mul_natCast_mul_pow_sub_one (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {s : ℝ}
    (hs : |s| < 1) : Summable fun k : ℕ ↦ p k * (k * s ^ (k - 1)) := by
  refine (summable_natCast_mul_pow_sub_one (abs_nonneg s) hs).of_norm_bounded fun k ↦ ?_
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp k), Nat.abs_cast, abs_pow]
  exact mul_le_of_le_one_left (by positivity) (le_hasSum hp1 k fun j _ ↦ hp j)

/-- Inside the unit interval the generating function is differentiable, with the termwise derivative
`∑ₖ pₖ k sᵏ⁻¹`. Here `p` is nonnegative and sums to one, and `|s| < 1`. -/
theorem hasDerivAt_genFun (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (genFun p) (∑' k, p k * (k * s ^ (k - 1))) s := by
  set r := (|s| + 1) / 2 with hr
  have hr0' : 0 < r := by positivity
  have hr0 : 0 ≤ r := hr0'.le
  have hr1 : r < 1 := by rw [hr]; linarith
  have hsr : |s| < r := by rw [hr]; linarith
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (-r) r)
    (g := fun k y ↦ p k * y ^ k) (g' := fun k y ↦ p k * (k * y ^ (k - 1)))
    (y₀ := 0) (summable_natCast_mul_pow_sub_one hr0 hr1) isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ (hasDerivAt_pow k y).const_mul (p k)) (fun k y hy ↦ ?_)
    ⟨by linarith, by linarith⟩ ?_ (abs_lt.1 hsr)
  · simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp k), Nat.abs_cast, abs_pow]
    rw [← one_mul ((k : ℝ) * r ^ (k - 1))]
    refine mul_le_mul (le_hasSum hp1 k fun j _ ↦ hp j) ?_ (by positivity) zero_le_one
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y)
      (abs_lt.2 hy).le _) (Nat.cast_nonneg k)
  · exact summable_genFun hp hp1 ⟨le_rfl, zero_le_one⟩

/-! ### The dual law: the process conditioned on extinction -/

/-- **Harris's dual law** `p̂ k = p k q^(k-1)` of an offspring law `p` with extinction
probability `q = extinctionProb p`, written `p k qᵏ / q`; it is a law when `q > 0`
(`hasSum_dualLaw`). JUNK VALUE: `0` at every `k` where `q = 0`. -/
def dualLaw (p : ℕ → ℝ) (k : ℕ) : ℝ := p k * extinctionProb p ^ k / extinctionProb p

theorem dualLaw_nonneg (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) (k : ℕ) : 0 ≤ dualLaw p k := by
  have := (extinctionProb_mem_Icc hp hp1).1
  have := hp k
  unfold dualLaw
  positivity

/-- The generating function of the dual law is `s ↦ genFun p (q s) / q`. Here `q` is the extinction
probability of `p`. -/
theorem genFun_dualLaw (s : ℝ) :
    genFun (dualLaw p) s = genFun p (extinctionProb p * s) / extinctionProb p := by
  simp only [genFun, dualLaw, ← tsum_div_const, mul_pow]
  congr 1 with k
  ring

/-- The dual law is a probability law when the extinction probability is positive. Here `p` is
nonnegative and sums to one. -/
theorem hasSum_dualLaw (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) (hq0 : 0 < extinctionProb p) :
    HasSum (dualLaw p) 1 := by
  have h := (summable_genFun hp hp1 (extinctionProb_mem_Icc hp hp1)).hasSum.div_const
    (extinctionProb p)
  rwa [← genFun, genFun_extinctionProb hp hp1, div_self hq0.ne'] at h

/-- The mean of the dual law is `f′(q)`, the derivative of the generating function `f` of `p` at the
extinction probability `q`. Here `p` is nonnegative and sums to one, and `0 < q < 1`. -/
theorem hasSum_natCast_mul_dualLaw (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hq0 : 0 < extinctionProb p) (hq1 : extinctionProb p < 1) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * dualLaw p k) (deriv (genFun p) (extinctionProb p)) := by
  have hq : |extinctionProb p| < 1 := by rwa [abs_of_pos hq0]
  rw [(hasDerivAt_genFun hp hp1 hq).deriv]
  convert (summable_mul_natCast_mul_pow_sub_one hp hp1 hq).hasSum using 1
  funext k
  cases k with
  | zero => simp
  | succ j =>
    rw [dualLaw, Nat.add_sub_cancel, pow_succ]
    field_simp

/-- **The dual law is subcritical**: when `0 < q < 1`, its mean `f′(q)` is `< 1`. The chord of the
convex generating function from `(q, q)` to `(1, 1)` has slope `1`. Here `p` is nonnegative and sums
to one, `f` is its generating function and `q` its extinction probability. -/
theorem deriv_genFun_extinctionProb_lt_one (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hq0 : 0 < extinctionProb p) (hq1 : extinctionProb p < 1) :
    deriv (genFun p) (extinctionProb p) < 1 := by
  set q := extinctionProb p with hqdef
  have hqI : q ∈ Icc (0 : ℝ) 1 := extinctionProb_mem_Icc hp hp1
  have hfq : genFun p q = q := genFun_extinctionProb hp hp1
  have hq : |q| < 1 := by rwa [abs_of_pos hq0]
  have h1q : (1 - q) ≠ 0 := sub_ne_zero.2 hq1.ne'
  -- the chord: `∑ p k ∑_{i<k} qⁱ = 1`
  have hA : HasSum (fun k ↦ p k * ∑ i ∈ range k, q ^ i) 1 := by
    have h := (hp1.sub (summable_genFun hp hp1 hqI).hasSum).div_const (1 - q)
    rw [← genFun, hfq, div_self h1q] at h
    have e : (fun k ↦ (p k - p k * q ^ k) / (1 - q)) = fun k ↦ p k * ∑ i ∈ range k, q ^ i :=
      funext fun k ↦ by
        rw [div_eq_iff h1q, mul_assoc, mul_comm _ (1 - q), mul_neg_geom_sum]; ring
    rwa [e] at h
  have hD := (summable_mul_natCast_mul_pow_sub_one hp hp1 hq).hasSum
  rw [← (hasDerivAt_genFun hp hp1 hq).deriv] at hD
  have hd := hA.sub hD
  have hterm : ∀ k : ℕ, (k : ℝ) * q ^ (k - 1) ≤ ∑ i ∈ range k, q ^ i := fun k ↦ by
    simpa using sum_le_sum fun i (hi : i ∈ range k) ↦
      pow_le_pow_of_le_one hqI.1 hqI.2 (Nat.le_sub_one_of_lt (mem_range.1 hi))
  have hnn : ∀ k, 0 ≤ p k * ∑ i ∈ range k, q ^ i - p k * (k * q ^ (k - 1)) := fun k ↦ by
    rw [← mul_sub]; exact mul_nonneg (hp k) (sub_nonneg.2 (hterm k))
  -- some mass sits at `k ≥ 2`
  obtain ⟨k, hk2, hpk⟩ : ∃ k, 2 ≤ k ∧ 0 < p k := by
    by_contra hne
    push Not at hne
    have hz : ∀ k, k ∉ range 2 → p k = 0 := fun k hk ↦
      le_antisymm (hne k (by simp at hk; omega)) (hp k)
    have hsum : p 0 + p 1 = 1 := by
      have := (hasSum_sum_of_ne_finset_zero hz).unique hp1
      simpa [sum_range_succ] using this
    have hfq' : genFun p q = p 0 + p 1 * q := by
      rw [genFun, tsum_eq_sum (s := range 2) fun k hk ↦ by simp [hz k hk]]
      simp [sum_range_succ]
    have hp0 : p 0 = 0 := by
      have : p 0 * (1 - q) = 0 := by linear_combination hfq'.symm.trans hfq - q * hsum
      exact (mul_eq_zero.1 this).resolve_right h1q
    have h0 : (0 : ℝ) ∈ {t ∈ Icc (0 : ℝ) 1 | genFun p t = t} :=
      ⟨⟨le_rfl, zero_le_one⟩, by rw [genFun_zero, hp0]⟩
    exact absurd ((isLeast_extinctionProb hp hp1).2 h0) (not_le.2 hq0)
  have hpos : 0 < p k * ∑ i ∈ range k, q ^ i - p k * (k * q ^ (k - 1)) := by
    rw [← mul_sub]
    refine mul_pos hpk (sub_pos.2 ?_)
    have hlt : ∀ i ∈ range k, q ^ (k - 1) ≤ q ^ i := fun i hi ↦
      pow_le_pow_of_le_one hqI.1 hqI.2 (Nat.le_sub_one_of_lt (mem_range.1 hi))
    calc (k : ℝ) * q ^ (k - 1) = ∑ i ∈ range k, q ^ (k - 1) := by simp
      _ < ∑ i ∈ range k, q ^ i :=
        sum_lt_sum hlt ⟨0, mem_range.2 (by omega), by
          simpa using pow_lt_one₀ hqI.1 hq1 (by omega : k - 1 ≠ 0)⟩
  have := lt_of_lt_of_le hpos (le_hasSum hd k fun j _ ↦ hnn j)
  linarith

/-- **The iterates of the dual generating function** are the conjugates
`s ↦ (genFun p)^[n] (q s) / q` of the iterates of `genFun p`. Here the extinction probability `q` of
`p` is not zero. -/
theorem iterate_genFun_dualLaw (hq0 : extinctionProb p ≠ 0) (n : ℕ) (s : ℝ) :
    (genFun (dualLaw p))^[n] s = (genFun p)^[n] (extinctionProb p * s) / extinctionProb p := by
  induction n with
  | zero => simp [hq0]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, genFun_dualLaw, Function.iterate_succ_apply',
      mul_div_cancel₀ _ hq0]

/-- **The dual process dies out**: when `0 < q < 1`, the extinction probability of the dual law is
`1`. Here `p` is nonnegative and sums to one, and `q` is its extinction probability. -/
theorem extinctionProb_dualLaw (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hq0 : 0 < extinctionProb p) (hq1 : extinctionProb p < 1) :
    extinctionProb (dualLaw p) = 1 := by
  have hm := hasSum_natCast_mul_dualLaw hp hp1 hq0 hq1
  have hlt := deriv_genFun_extinctionProb_lt_one hp hp1 hq0 hq1
  refine extinctionProb_eq_one (dualLaw_nonneg hp hp1) (hasSum_dualLaw hp hp1 hq0) hm hlt.le
    fun h ↦ ?_
  have := le_hasSum hm 1 fun j _ ↦ mul_nonneg (Nat.cast_nonneg j) (dualLaw_nonneg hp hp1 j)
  simp only [Nat.cast_one, one_mul, h] at this
  linarith

/-! ### The backbone law: the surviving lines -/

/-- **Harris's backbone law** of an offspring law `p` with extinction probability
`q = extinctionProb p`: `p̃ 0 = 0` and, for `k ≥ 1`,
`p̃ k = (1 - q)⁻¹ ∑ⱼ p (j + k) C(j + k, k) qʲ (1 - q)ᵏ`; read probabilistically, the law of the
number of children with an infinite line of descent of an individual that has one. It is a law
when `q < 1` (`hasSum_backboneLaw`). JUNK VALUE: `0` at every `k` where `q = 1`. -/
def backboneLaw (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else
    (∑' j, p (j + k) * ((j + k).choose k : ℝ) * extinctionProb p ^ j *
      (1 - extinctionProb p) ^ k) / (1 - extinctionProb p)

theorem backboneLaw_zero : backboneLaw p 0 = 0 := by simp [backboneLaw]

theorem backboneLaw_nonneg (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) (k : ℕ) :
    0 ≤ backboneLaw p k := by
  have hq := extinctionProb_mem_Icc hp hp1
  have h1q : 0 ≤ 1 - extinctionProb p := sub_nonneg.2 hq.2
  unfold backboneLaw
  split_ifs
  · exact le_rfl
  · exact div_nonneg (tsum_nonneg fun j ↦ by have := hp (j + k); have := hq.1; positivity) h1q

/-- The `k`-th column of the one-generation split at `(q, 1 - q)`: it sums to `(1 - q) p̃ k`, plus
`q` at `k = 0`. Here `p` is nonnegative and sums to one, `q < 1` is its extinction probability and
`p̃` its backbone law. -/
theorem hasSum_choose_mul_extinctionProb_pow (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hq1 : extinctionProb p < 1) (k : ℕ) :
    HasSum (fun j ↦ p (j + k) * ((j + k).choose k : ℝ) * extinctionProb p ^ j *
        (1 - extinctionProb p) ^ k)
      ((1 - extinctionProb p) * backboneLaw p k + if k = 0 then extinctionProb p else 0) := by
  have hq := extinctionProb_mem_Icc hp hp1
  have h1q : 1 - extinctionProb p ≠ 0 := sub_ne_zero.2 hq1.ne'
  have H := hasSum_genFun_add hp hp1 hq.1 (sub_nonneg.2 hq.2) (by linarith)
  have hs := H.summable.comp_injective (i := fun j : ℕ ↦ (j, k)) fun _ _ h ↦ (Prod.mk.inj h).1
  have hval : ∑' j, p (j + k) * ((j + k).choose k : ℝ) * extinctionProb p ^ j *
      (1 - extinctionProb p) ^ k =
        (1 - extinctionProb p) * backboneLaw p k + if k = 0 then extinctionProb p else 0 := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [backboneLaw_zero, mul_zero, zero_add, ↓reduceIte, add_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero]
      exact genFun_extinctionProb hp hp1
    · simp only [backboneLaw, hk, ↓reduceIte, add_zero]
      rw [mul_div_cancel₀ _ h1q]
  rw [← hval]
  exact hs.hasSum

/-- The generating series of the backbone law at `s ∈ [0, 1]`. Here `p` is nonnegative and sums to
one, and its extinction probability is below one. -/
theorem hasSum_backboneLaw_mul_pow (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hq1 : extinctionProb p < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasSum (fun k ↦ backboneLaw p k * s ^ k)
      ((genFun p (extinctionProb p + (1 - extinctionProb p) * s) - extinctionProb p) /
        (1 - extinctionProb p)) := by
  have hq := extinctionProb_mem_Icc hp hp1
  have h1q : 1 - extinctionProb p ≠ 0 := sub_ne_zero.2 hq1.ne'
  have h1q' : 0 ≤ 1 - extinctionProb p := sub_nonneg.2 hq.2
  have H := hasSum_genFun_add hp hp1 hq.1 (mul_nonneg h1q' hs.1)
    (by nlinarith [hs.2] : extinctionProb p + (1 - extinctionProb p) * s ≤ 1)
  have H' := ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 H).prod_fiberwise fun k ↦
    ((hasSum_choose_mul_extinctionProb_pow hp hp1 hq1 k).mul_right (s ^ k)).congr_fun
      fun j ↦ by
        simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
          mul_pow]
        ring
  refine ((H'.sub (hasSum_ite_eq 0 (extinctionProb p))).div_const
    (1 - extinctionProb p)).congr_fun fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp [backboneLaw_zero]
  · simp only [hk, ↓reduceIte, add_zero, sub_zero]
    field_simp

/-- **The backbone law is a probability law** when `q < 1`. Here `p` is nonnegative and sums to one,
and `q` is its extinction probability. -/
theorem hasSum_backboneLaw (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hq1 : extinctionProb p < 1) : HasSum (backboneLaw p) 1 := by
  have h := hasSum_backboneLaw_mul_pow hp hp1 hq1 ⟨zero_le_one, le_rfl⟩
  simp only [one_pow, mul_one, add_sub_cancel, genFun_one hp1] at h
  rwa [div_self (sub_ne_zero.2 hq1.ne')] at h

/-- **The backbone generating function** at an extinction probability `q < 1`: `genFun (backboneLaw
p) s = (genFun p (q + (1 - q) s) - q) / (1 - q)` on `[0, 1]`. -/
theorem genFun_backboneLaw (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hq1 : extinctionProb p < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    genFun (backboneLaw p) s =
      (genFun p (extinctionProb p + (1 - extinctionProb p) * s) - extinctionProb p) /
        (1 - extinctionProb p) :=
  (hasSum_backboneLaw_mul_pow hp hp1 hq1 hs).tsum_eq

/-- **The backbone law has the mean of `p`**: with finite mean `m` and `q < 1`, the mean of the
backbone law is `m`. Here `p` is nonnegative and sums to one, and `q` is its extinction probability.
-/
theorem hasSum_natCast_mul_backboneLaw (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hq1 : extinctionProb p < 1) {m : ℝ} (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * backboneLaw p k) m := by
  have hq := extinctionProb_mem_Icc hp hp1
  have h1q : 1 - extinctionProb p ≠ 0 := sub_ne_zero.2 hq1.ne'
  have h1q' : 0 ≤ 1 - extinctionProb p := sub_nonneg.2 hq.2
  set q := extinctionProb p with hqdef
  have H : HasSum (fun ab : ℕ × ℕ ↦ (ab.2 : ℝ) * (p (ab.1 + ab.2) *
      ((ab.1 + ab.2).choose ab.2 : ℝ) * q ^ ab.1 * (1 - q) ^ ab.2)) (m * (1 - q)) := by
    refine hasSum_of_hasSum_sum_antidiagonal
      (fun ab ↦ by have := hp (ab.1 + ab.2); have := hq.1; positivity) ?_
    have e : ∀ n : ℕ, ∑ ab ∈ antidiagonal n, (ab.2 : ℝ) * (p (ab.1 + ab.2) *
        ((ab.1 + ab.2).choose ab.2 : ℝ) * q ^ ab.1 * (1 - q) ^ ab.2) =
          (n : ℝ) * p n * (1 - q) := by
      intro n
      have hb := sum_antidiagonal_natCast_mul_choose_mul_pow q (1 - q) n
      rw [add_sub_cancel, one_pow, mul_one] at hb
      calc _ = p n * ∑ ab ∈ antidiagonal n,
            (ab.2 : ℝ) * (n.choose ab.2 : ℝ) * q ^ ab.1 * (1 - q) ^ ab.2 := by
            rw [mul_sum]
            exact sum_congr rfl fun ab hab ↦ by rw [mem_antidiagonal.1 hab]; ring
        _ = n * p n * (1 - q) := by rw [hb]; ring
    simp only [e]
    exact hm.mul_right (1 - q)
  have H' := ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 H).prod_fiberwise fun k ↦
    (hasSum_choose_mul_extinctionProb_pow hp hp1 hq1 k).mul_left (k : ℝ)
  have := H'.div_const (1 - q)
  rw [mul_div_cancel_right₀ _ h1q] at this
  simp only [← hqdef] at this
  refine this.congr_fun fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp only [hk, ↓reduceIte, add_zero]
    field_simp

/-- **The iterates of the backbone generating function**: on `[0, 1]`,
`(genFun (backboneLaw p))^[n] s = ((genFun p)^[n] (q + (1 - q) s) - q) / (1 - q)`. Here `p` is
nonnegative and sums to one, and `q < 1` is its extinction probability. -/
theorem iterate_genFun_backboneLaw (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hq1 : extinctionProb p < 1) (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (genFun (backboneLaw p))^[n] s =
      ((genFun p)^[n] (extinctionProb p + (1 - extinctionProb p) * s) - extinctionProb p) /
        (1 - extinctionProb p) := by
  have h1q : 1 - extinctionProb p ≠ 0 := sub_ne_zero.2 hq1.ne'
  have hmaps : MapsTo (genFun (backboneLaw p)) (Icc 0 1) (Icc 0 1) := fun _ hx ↦
    genFun_mem_Icc (backboneLaw_nonneg hp hp1) (hasSum_backboneLaw hp hp1 hq1) hx
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    field_simp
    ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', genFun_backboneLaw hp hp1 hq1 (hmaps.iterate n hs), ih,
      Function.iterate_succ_apply']
    congr 3
    field_simp
    ring

/-- **The backbone never dies out**: when `q < 1`, the extinction probability of the backbone law is
`0`. Here `p` is nonnegative and sums to one, and `q` is its extinction probability. -/
theorem extinctionProb_backboneLaw (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hq1 : extinctionProb p < 1) : extinctionProb (backboneLaw p) = 0 := by
  have hb := hasSum_backboneLaw hp hp1 hq1
  have hnn := backboneLaw_nonneg hp hp1
  refine le_antisymm ((isLeast_extinctionProb hnn hb).2 ⟨⟨le_rfl, zero_le_one⟩, ?_⟩)
    (extinctionProb_mem_Icc hnn hb).1
  rw [genFun_zero, backboneLaw_zero]

/-! ### Harris's decomposition at the level of generating functions -/

/-- **The dual reading of `genFun p`**: `genFun p x = q · genFun (dualLaw p) (x / q)`. Here `q`, the
extinction probability of `p`, is not zero. -/
theorem genFun_eq_mul_genFun_dualLaw (hq0 : extinctionProb p ≠ 0) (x : ℝ) :
    genFun p x = extinctionProb p * genFun (dualLaw p) (x / extinctionProb p) := by
  rw [genFun_dualLaw, mul_div_cancel₀ _ hq0, mul_div_cancel₀ _ hq0]

/-- The `n`-step dual reading: `(genFun p)^[n] x = q · (genFun (dualLaw p))^[n] (x / q)`. Here `q`,
the extinction probability of `p`, is not zero. -/
theorem iterate_genFun_eq_mul_iterate_genFun_dualLaw (hq0 : extinctionProb p ≠ 0) (n : ℕ)
    (x : ℝ) :
    (genFun p)^[n] x = extinctionProb p * (genFun (dualLaw p))^[n] (x / extinctionProb p) := by
  rw [iterate_genFun_dualLaw hq0, mul_div_cancel₀ _ hq0, mul_div_cancel₀ _ hq0]

/-- **The backbone reading of `genFun p`**: on `[0, 1]`,
`genFun p (q + (1 - q) s) = q + (1 - q) · genFun (backboneLaw p) s`. Here `p` is nonnegative and
sums to one, and `q < 1` is its extinction probability. -/
theorem genFun_extinctionProb_add_mul (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hq1 : extinctionProb p < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    genFun p (extinctionProb p + (1 - extinctionProb p) * s) =
      extinctionProb p + (1 - extinctionProb p) * genFun (backboneLaw p) s := by
  rw [genFun_backboneLaw hp hp1 hq1 hs, mul_div_cancel₀ _ (sub_ne_zero.2 hq1.ne')]
  ring

/-- The `n`-step backbone reading: on `[0, 1]`,
`(genFun p)^[n] (q + (1 - q) s) = q + (1 - q) · (genFun (backboneLaw p))^[n] s`. Here `p` is
nonnegative and sums to one, and `q < 1` is its extinction probability. -/
theorem iterate_genFun_extinctionProb_add_mul (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hq1 : extinctionProb p < 1) (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (genFun p)^[n] (extinctionProb p + (1 - extinctionProb p) * s) =
      extinctionProb p + (1 - extinctionProb p) * (genFun (backboneLaw p))^[n] s := by
  rw [iterate_genFun_backboneLaw hp hp1 hq1 n hs, mul_div_cancel₀ _ (sub_ne_zero.2 hq1.ne')]
  ring

/-- **The joint law of the doomed and the surviving children** of one individual: the pairs `(a, b)`
(`a` children whose line dies out, `b` whose line survives) carry
`p (a + b) C(a + b, b) qᵃ (1 - q)ᵇ`, with bivariate generating function `genFun p (q u + (1 - q) v)`
on `[0, 1]²`. Here `p` is nonnegative and sums to one, and `q` is its extinction probability. -/
theorem hasSum_genFun_extinctionProb_mul_add_mul (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    HasSum (fun ab : ℕ × ℕ ↦ p (ab.1 + ab.2) * ((ab.1 + ab.2).choose ab.2 : ℝ) *
        extinctionProb p ^ ab.1 * (1 - extinctionProb p) ^ ab.2 * (u ^ ab.1 * v ^ ab.2))
      (genFun p (extinctionProb p * u + (1 - extinctionProb p) * v)) := by
  have hq := extinctionProb_mem_Icc hp hp1
  have h1q : 0 ≤ 1 - extinctionProb p := sub_nonneg.2 hq.2
  have H := hasSum_genFun_add hp hp1 (mul_nonneg hq.1 hu.1) (mul_nonneg h1q hv.1)
    (by nlinarith [hu.2, hv.2, hq.1, hq.2, hu.1, hv.1, mul_nonneg hq.1 (sub_nonneg.2 hu.2),
      mul_nonneg h1q (sub_nonneg.2 hv.2)])
  exact H.congr_fun fun ab ↦ by rw [mul_pow, mul_pow]; ring

/-- **The offspring of a backbone individual**: given that an individual's line survives
(`q < 1`), the pairs `(a, b)` of doomed and surviving children carry
`p (a + b) C(a + b, b) qᵃ (1 - q)ᵇ / (1 - q)` for `b ≥ 1` and nothing for `b = 0`, with bivariate
generating function `(genFun p (q u + (1 - q) v) - genFun p (q u)) / (1 - q)` on `[0, 1]²`.

Here `p` is nonnegative and sums to one, and `q` is its extinction probability.

Kept, though the proof does not read it: `q < 1`. The law is conditioned on survival, an event of
probability `1 − q`; at `q = 1` there is no such law. -/
theorem hasSum_backbone_offspring (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hq1 : extinctionProb p < 1) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    HasSum (fun ab : ℕ × ℕ ↦ if ab.2 = 0 then 0 else
        p (ab.1 + ab.2) * ((ab.1 + ab.2).choose ab.2 : ℝ) * extinctionProb p ^ ab.1 *
          (1 - extinctionProb p) ^ ab.2 / (1 - extinctionProb p) * (u ^ ab.1 * v ^ ab.2))
      ((genFun p (extinctionProb p * u + (1 - extinctionProb p) * v) -
        genFun p (extinctionProb p * u)) / (1 - extinctionProb p)) := by
  have hq := extinctionProb_mem_Icc hp hp1
  have h1q : 1 - extinctionProb p ≠ 0 := sub_ne_zero.2 hq1.ne'
  set J := fun ab : ℕ × ℕ ↦ p (ab.1 + ab.2) * ((ab.1 + ab.2).choose ab.2 : ℝ) *
    extinctionProb p ^ ab.1 * (1 - extinctionProb p) ^ ab.2 * (u ^ ab.1 * v ^ ab.2) with hJ
  have HJ : HasSum J _ := hasSum_genFun_extinctionProb_mul_add_mul hp hp1 hu hv
  have hqu : extinctionProb p * u ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hq.1 hu.1, mul_le_one₀ hq.2 hu.1 hu.2⟩
  have H0 : HasSum (fun ab : ℕ × ℕ ↦ if ab.2 = 0 then J ab else 0)
      (genFun p (extinctionProb p * u)) := by
    have hinj : Function.Injective fun a : ℕ ↦ (a, 0) := fun _ _ h ↦ (Prod.mk.inj h).1
    refine (hinj.hasSum_iff fun ab hab ↦ ?_).1 ?_
    · rw [if_neg]
      rintro h
      exact hab ⟨ab.1, Prod.ext rfl h.symm⟩
    · exact (summable_genFun hp hp1 hqu).hasSum.congr_fun fun a ↦ by simp [hJ, mul_pow]; ring
  refine ((HJ.sub H0).div_const (1 - extinctionProb p)).congr_fun fun ab ↦ ?_
  split_ifs with h
  · simp
  · rw [hJ, sub_zero]
    ring

end GaltonWatson
