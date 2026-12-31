/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.SizeStrataCoefficients

/-!
# Exponential moments of the size at countably many productions

Over finitely many rules, each with countably many productions, a positive charge `γ`, a share
profile `m` and a solved charge `x` price a law (the pricing output). If the shares carry an
exponential tail in the number of references, `Σ_p m_p t^{|p|} < ∞` for some `t > 1` at every rule,
then the pricing output finishes, has finite expected size, and the size has an exponential moment:
`E_R[(1 + ε)^{|τ|}] ≤ 1 + δ · (expected size)(R)` for some `ε, δ > 0`.

## Main results

* `CountableSkeleton.exists_exponentialMoment_pricingOutput` — the statement above, at a positive
  charge (no floor), a share profile (strictly positive shares summing to one at every rule), a
  solved charge, and finitely many rules.
* `CountableSkeleton.expectedSize_pricingOutput_ne_top` — finite expected size of the pricing output
  under the same hypotheses without the tail.
* `CountableSkeleton.exists_tsum_pricingOutput_mul_pow_le` — the tail of the shares passes to the
  pricing output, uniformly over the rules.
* `CountableSkeleton.exists_generatingMap_const_mul_le` — the supersolution of the size transform
  for rows summing to one with finite expected size and the passed tail.

* `CountableSkeleton.exists_common_exponent_of_forall_exists` — over finitely many rules, per-rule
  exponents give one exponent that serves every rule.
* `CountableSkeleton.exists_exponentialMoment_pricingOutput_perRule` — the exponential-moment
  theorem with the per-rule hypothesis: at every rule some `t > 1` with `Σ_p m_p t^{|p|} < ∞`.

## Modeling decisions

* The size of a derivation is its number of nodes, `Derivation.nodeCount`; the moment is a series
  over the finite derivations weighted by their mass under the pricing output.
* Quantities are in `ℝ≥0∞`; `ε` and `δ` are `ℝ≥0` coerced. The tail uses `ENNReal.ofReal t`.
* The tail hypothesis is stated on the shares, not on the pricing output.

## Scope

Finitely many rules are assumed (`[Finite V]`), and exponential tails of the number of references;
neither can be dropped (`PricedGrammars.Witness.CountableSizeExponentialMomentWitness`).
The exponent `ε` and constant `δ` are existential here, not explicit constants.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*}

/-- Second-order bound for a monomial in `1 + b S` with `0 ≤ b S ≤ a`. -/
theorem prod_one_add_pow_le (a : ℝ) (ha : 0 ≤ a) (b : V → ℝ) (hb0 : ∀ S, 0 ≤ b S)
    (hba : ∀ S, b S ≤ a) (c : V →₀ ℕ) :
    c.prod (fun S k => (1 + b S) ^ k) ≤
      1 + c.sum (fun S k => (k : ℝ) * b S) +
        (c.sum (fun S k => (k : ℝ) * b S)) ^ 2 * (1 + a) ^ c.degree := by
  have step : ∀ (c : V →₀ ℕ) (S : V), c.prod (fun S k => (1 + b S) ^ k) ≤
      1 + c.sum (fun S k => (k : ℝ) * b S) +
        (c.sum (fun S k => (k : ℝ) * b S)) ^ 2 * (1 + a) ^ c.degree →
      (c + Finsupp.single S 1).prod (fun S k => (1 + b S) ^ k) ≤
      1 + (c + Finsupp.single S 1).sum (fun S k => (k : ℝ) * b S) +
        ((c + Finsupp.single S 1).sum (fun S k => (k : ℝ) * b S)) ^ 2 *
          (1 + a) ^ (c + Finsupp.single S 1).degree := by
    intro c S ih
    rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.sum_add_index' (by simp) (fun _ _ _ => by push_cast; ring),
      Finsupp.prod_single_index (by simp), Finsupp.sum_single_index (by simp),
      map_add, Finsupp.degree_single]
    set s := c.sum (fun S k => (k : ℝ) * b S) with hs
    have hs0 : 0 ≤ s := Finsupp.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hb0 S)
    have hE : 1 ≤ (1 + a) ^ c.degree := one_le_pow₀ (by linarith)
    have hb := hb0 S
    have hba' := hba S
    set E := (1 + a) ^ c.degree
    set P := c.prod (fun S k => (1 + b S) ^ k)
    simp only [pow_add, pow_one, Nat.cast_one, one_mul]
    have h1 : P * (1 + b S) ≤ (1 + s + s ^ 2 * E) * (1 + b S) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : (1 + s + s ^ 2 * E) * (1 + b S) ≤
        1 + (s + b S) + (s + b S) ^ 2 * (E * (1 + a)) := by
      have : 1 + (s + b S) + (s + b S) ^ 2 * (E * (1 + a)) -
          (1 + s + s ^ 2 * E) * (1 + b S) =
          s ^ 2 * E * (a - b S) + s * b S * (2 * E * (1 + a) - 1) + b S ^ 2 * E * (1 + a) := by
        ring
      have h3 : 0 ≤ s ^ 2 * E * (a - b S) + s * b S * (2 * E * (1 + a) - 1) +
          b S ^ 2 * E * (1 + a) := by
        have : 0 ≤ 2 * E * (1 + a) - 1 := by nlinarith
        positivity
      linarith
    exact h1.trans h2
  have all : ∀ (S : V) (n : ℕ) (f : V →₀ ℕ), (f.prod (fun S k => (1 + b S) ^ k) ≤
      1 + f.sum (fun S k => (k : ℝ) * b S) +
        (f.sum (fun S k => (k : ℝ) * b S)) ^ 2 * (1 + a) ^ f.degree) →
      ((Finsupp.single S n + f).prod (fun S k => (1 + b S) ^ k) ≤
      1 + (Finsupp.single S n + f).sum (fun S k => (k : ℝ) * b S) +
        ((Finsupp.single S n + f).sum (fun S k => (k : ℝ) * b S)) ^ 2 *
          (1 + a) ^ (Finsupp.single S n + f).degree) := by
    intro S n f hf
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      have := step _ S ih
      rwa [show Finsupp.single S n + f + Finsupp.single S 1 =
        Finsupp.single S (n + 1) + f by rw [Finsupp.single_add]; abel] at this
  induction c using Finsupp.induction with
  | zero => simp
  | single_add S n f _ _ ih => exact all S n f ih

/-- A polynomial bound by a geometric sequence: for `u > 1` there is `C > 0` with `k² ≤ C·u^k` for
every `k`. -/
theorem exists_sq_le_mul_pow {u : ℝ} (hu : 1 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (k : ℝ) ^ 2 ≤ C * u ^ k := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 hu
  obtain ⟨C, hC⟩ := h.bddAbove_range
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun k => ?_⟩
  have := hC ⟨k, rfl⟩
  have hk : (0 : ℝ) < u ^ k := pow_pos (by linarith) k
  rw [div_le_iff₀ hk] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hk.le)

/-- The monomial bound at the base `1 + δ r(S)`, as an `ℝ≥0∞` inequality with a single `ofReal`.
Here `0 ≤ r(S) ≤ rb` for every `S`, `δ ≥ 0`, `1 + δ·rb ≤ u` and `k² ≤ C·u^k` for every `k`. -/
theorem prod_ofReal_le (c : V →₀ ℕ) (r : V → ℝ) (hr0 : ∀ S, 0 ≤ r S) {rb : ℝ}
    (hrb : ∀ S, r S ≤ rb) {δ u C : ℝ} (hδ : 0 ≤ δ) (hu : 1 + δ * rb ≤ u)
    (hC : ∀ k : ℕ, (k : ℝ) ^ 2 ≤ C * u ^ k) :
    (c.prod fun S k => ENNReal.ofReal (1 + δ * r S) ^ k) ≤
      ENNReal.ofReal (1 + δ * c.sum (fun S k => (k : ℝ) * r S) +
        δ ^ 2 * rb ^ 2 * C * (u ^ 2) ^ c.degree) := by
  have hC0 : 0 ≤ C := by simpa using hC 0
  have hb0 : ∀ S, 0 ≤ δ * r S := fun S => mul_nonneg hδ (hr0 S)
  have hrb0 : ∀ S, 0 ≤ rb := fun S => (hr0 S).trans (hrb S)
  have hba : ∀ S, δ * r S ≤ δ * rb := fun S => mul_le_mul_of_nonneg_left (hrb S) hδ
  have key : (c.prod fun S k => ENNReal.ofReal (1 + δ * r S) ^ k) =
      ENNReal.ofReal (c.prod fun S k => (1 + δ * r S) ^ k) := by
    unfold Finsupp.prod
    rw [ENNReal.ofReal_prod_of_nonneg (fun S _ => pow_nonneg (by linarith [hb0 S]) _)]
    exact Finset.prod_congr rfl fun S _ => (ENNReal.ofReal_pow (by linarith [hb0 S]) _).symm
  rw [key]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hV : Nonempty V
  swap
  · have hc : c = 0 := by
      ext S; exact absurd ⟨S⟩ hV
    subst hc
    simp only [Finsupp.prod_zero_index, Finsupp.sum_zero_index, mul_zero, add_zero, map_zero,
      pow_zero]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg δ) (sq_nonneg rb)) hC0]
  obtain ⟨S0⟩ := hV
  have hrb' : 0 ≤ rb := hrb0 S0
  have hδrb : 0 ≤ δ * rb := mul_nonneg hδ hrb'
  have h1 := prod_one_add_pow_le (δ * rb) hδrb (fun S => δ * r S) hb0 hba c
  have hsum : c.sum (fun S k => (k : ℝ) * (δ * r S)) = δ * c.sum (fun S k => (k : ℝ) * r S) := by
    simp only [Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [hsum] at h1
  set s := δ * c.sum (fun S k => (k : ℝ) * r S) with hs
  have hs0 : 0 ≤ s :=
    mul_nonneg hδ (Finsupp.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hr0 S))
  have hsle : s ≤ c.degree * (δ * rb) := by
    rw [hs, Finsupp.sum, Finsupp.degree_apply, Finset.mul_sum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun S _ => ?_
    have := hrb S
    have h0 : 0 ≤ (c S : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  have hE : (1 + δ * rb) ^ c.degree ≤ u ^ c.degree := pow_le_pow_left₀ (by linarith) hu _
  have hk := hC c.degree
  have hu0 : 0 ≤ u := by linarith
  calc _ ≤ _ := h1
    _ ≤ 1 + s + δ ^ 2 * rb ^ 2 * C * (u ^ 2) ^ c.degree := by
      have h2 : s ^ 2 ≤ ((c.degree : ℝ) * (δ * rb)) ^ 2 := pow_le_pow_left₀ hs0 hsle 2
      have h3 : s ^ 2 * (1 + δ * rb) ^ c.degree ≤ ((c.degree : ℝ) * (δ * rb)) ^ 2 * u ^ c.degree :=
        mul_le_mul h2 hE (by positivity) (by positivity)
      have h4 : ((c.degree : ℝ) * (δ * rb)) ^ 2 * u ^ c.degree =
          (δ * rb) ^ 2 * ((c.degree : ℝ) ^ 2 * u ^ c.degree) := by ring
      have h5 : (c.degree : ℝ) ^ 2 * u ^ c.degree ≤ C * u ^ c.degree * u ^ c.degree :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      have h6 : (δ * rb) ^ 2 * ((c.degree : ℝ) ^ 2 * u ^ c.degree) ≤
          (δ * rb) ^ 2 * (C * u ^ c.degree * u ^ c.degree) :=
        mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      have h7 : (δ * rb) ^ 2 * (C * u ^ c.degree * u ^ c.degree) =
          δ ^ 2 * rb ^ 2 * C * (u ^ 2) ^ c.degree := by
        rw [← pow_mul, mul_comm 2 c.degree, pow_mul]; ring
      linarith

/-- The constants of the supersolution: `δ` and `ε` with `(1 + ε)(1 + δ(r - 1) + δ²K) ≤ 1 + δ r` for
every `r ≤ rb`, and `1 + δ rb ≤ u`. Here `K > 0`, `rb ≥ 1` and `u > 1`, and `δ` and `ε` are
positive. -/
theorem exists_delta_epsilon {K rb u : ℝ} (hK : 0 < K) (hrb : 1 ≤ rb) (hu : 1 < u) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ 1 + δ * rb ≤ u ∧
      ∀ r : ℝ, r ≤ rb → (1 + ε) * (1 + δ * (r - 1) + δ ^ 2 * K) ≤ 1 + δ * r := by
  have hrb0 : 0 < rb := by linarith
  set δ := min (1 / (2 * K)) ((u - 1) / rb) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (div_pos (by linarith) hrb0)
  have h1 : δ * K ≤ 1 / 2 := by
    have : δ ≤ 1 / (2 * K) := min_le_left _ _
    calc δ * K ≤ 1 / (2 * K) * K := mul_le_mul_of_nonneg_right this hK.le
      _ = 1 / 2 := by field_simp
  have h2 : δ * rb ≤ u - 1 := by
    have : δ ≤ (u - 1) / rb := min_le_right _ _
    calc δ * rb ≤ (u - 1) / rb * rb := mul_le_mul_of_nonneg_right this hrb0.le
      _ = u - 1 := by field_simp
  have hpos : 0 < 1 + δ * rb := by positivity
  refine ⟨δ, δ / (2 * (1 + δ * rb)), hδ0, by positivity, by linarith, fun r hrr => ?_⟩
  set ε := δ / (2 * (1 + δ * rb)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have h3 : ε * (1 + δ * rb) = δ / 2 := by rw [hε]; field_simp
  have h4 : 1 + δ * (r - 1) + δ ^ 2 * K ≤ 1 + δ * r - δ / 2 := by nlinarith
  have h5 : ε * (1 + δ * r) ≤ δ / 2 := by
    rw [← h3]; exact mul_le_mul_of_nonneg_left (by nlinarith) hε0
  calc (1 + ε) * (1 + δ * (r - 1) + δ ^ 2 * K) ≤ (1 + ε) * (1 + δ * r - δ / 2) :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
    _ ≤ 1 + δ * r := by nlinarith [mul_nonneg hε0 hδ0.le]

/-- **Supersolution of the size transform.** Over finitely many rules, let `Q` be rows summing to
one with a finite vector `h` solving `h = 1 + M h` (`M` the mean matrix of `Q`), and with
`Σ_p Q(p|R) (u²)^{|p|}` bounded for some `u > 1`. Then for some `δ, ε > 0` the tree system of the
rows `(1 + ε)·Q` maps `1 + δ h` below itself. -/
theorem exists_generatingMap_const_mul_le [Finite V] {G : CountableSkeleton V}
    (Q : ∀ R, G.Production R → ℝ≥0∞) (hrow : ∀ R, ∑' p, Q R p = 1)
    (h : V → ℝ≥0∞) (hfin : ∀ S, h S ≠ ⊤) (hone : ∀ S, 1 ≤ h S)
    (hh : ∀ R, h R = 1 + (G.meanMatrix Q • h) R) {u Ct : ℝ} (hu : 1 < u) (hCt : 0 < Ct)
    (htail : ∀ R, ∑' p, Q R p * ENNReal.ofReal (u ^ 2) ^ G.refCount p ≤ ENNReal.ofReal Ct) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ R,
      G.generatingMap (fun R p => ENNReal.ofReal (1 + ε) * Q R p)
        (fun S => ENNReal.ofReal (1 + δ * (h S).toReal)) R ≤
          ENNReal.ofReal (1 + δ * (h R).toReal) := by
  obtain ⟨C', hC'0, hC'⟩ := exists_sq_le_mul_pow hu
  obtain ⟨rb0, hrb0⟩ := (Set.finite_range fun S => (h S).toReal).bddAbove
  have hrb1 : 1 ≤ max rb0 1 := le_max_right _ _
  have hrb : ∀ S, (h S).toReal ≤ max rb0 1 := fun S => (hrb0 ⟨S, rfl⟩).trans (le_max_left _ _)
  have hr1 : ∀ S, 1 ≤ (h S).toReal := fun S => by
    simpa using ENNReal.toReal_mono (hfin S) (hone S)
  have hr0 : ∀ S, 0 ≤ (h S).toReal := fun S => by linarith [hr1 S]
  obtain ⟨δ, ε, hδ, hε, hu', hineq⟩ :=
    exists_delta_epsilon (K := max rb0 1 ^ 2 * C' * Ct) (rb := max rb0 1) (u := u)
      (by positivity) hrb1 hu
  refine ⟨δ, ε, hδ, hε, fun R => ?_⟩
  set rb := max rb0 1 with hrbdef
  have hpt : ∀ p : G.Production R,
      (G.mult R p).prod (fun S k => ENNReal.ofReal (1 + δ * (h S).toReal) ^ k) ≤
        ENNReal.ofReal (1 + δ * (G.mult R p).sum (fun S k => (k : ℝ) * (h S).toReal) +
          δ ^ 2 * rb ^ 2 * C' * (u ^ 2) ^ G.refCount p) := fun p =>
    prod_ofReal_le _ _ hr0 hrb hδ.le hu' hC'
  have hsplit : ∀ p : G.Production R,
      ENNReal.ofReal (1 + δ * (G.mult R p).sum (fun S k => (k : ℝ) * (h S).toReal) +
          δ ^ 2 * rb ^ 2 * C' * (u ^ 2) ^ G.refCount p) =
        1 + ENNReal.ofReal δ * ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * h S +
          ENNReal.ofReal (δ ^ 2 * rb ^ 2 * C') * ENNReal.ofReal (u ^ 2) ^ G.refCount p := by
    intro p
    have hs0 : 0 ≤ (G.mult R p).sum (fun S k => (k : ℝ) * (h S).toReal) :=
      Finsupp.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hr0 S)
    have hw0 : 0 ≤ δ ^ 2 * rb ^ 2 * C' * (u ^ 2) ^ G.refCount p := by positivity
    have hδs : 0 ≤ δ * (G.mult R p).sum (fun S k => (k : ℝ) * (h S).toReal) :=
      mul_nonneg hδ.le hs0
    rw [ENNReal.ofReal_add (by linarith) hw0, ENNReal.ofReal_add (by norm_num) hδs,
      ENNReal.ofReal_one]
    congr 2
    · rw [ENNReal.ofReal_mul hδ.le]
      congr 1
      simp only [Finsupp.sum]
      rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => mul_nonneg (Nat.cast_nonneg _) (hr0 S))]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal (hfin S)]
    · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ δ ^ 2 * rb ^ 2 * C'),
        ENNReal.ofReal_pow (sq_nonneg u) (G.refCount p)]
  have hMh : (G.meanMatrix Q • h) R ≠ ⊤ := fun htop => hfin R (by rw [hh R, htop]; simp)
  have hAeq : (G.meanMatrix Q • h) R = ENNReal.ofReal ((G.meanMatrix Q • h) R).toReal :=
    (ENNReal.ofReal_toReal hMh).symm
  set A := ((G.meanMatrix Q • h) R).toReal with hA
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hhR : (h R).toReal = 1 + A := by
    rw [hh R, ENNReal.toReal_add (by simp) hMh, ENNReal.toReal_one]
  have hKC : 0 ≤ δ ^ 2 * rb ^ 2 * C' := by positivity
  have e : ∑' p : G.Production R, Q R p * (1 + ENNReal.ofReal δ *
        ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * h S +
        ENNReal.ofReal (δ ^ 2 * rb ^ 2 * C') * ENNReal.ofReal (u ^ 2) ^ G.refCount p) =
      1 + ENNReal.ofReal δ * (G.meanMatrix Q • h) R + ENNReal.ofReal (δ ^ 2 * rb ^ 2 * C') *
        ∑' p : G.Production R, Q R p * ENNReal.ofReal (u ^ 2) ^ G.refCount p := by
    have : ∀ p : G.Production R, Q R p * (1 + ENNReal.ofReal δ *
        ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * h S +
        ENNReal.ofReal (δ ^ 2 * rb ^ 2 * C') * ENNReal.ofReal (u ^ 2) ^ G.refCount p) =
        Q R p +
          ENNReal.ofReal δ * (Q R p * ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * h S) +
        ENNReal.ofReal (δ ^ 2 * rb ^ 2 * C') * (Q R p * ENNReal.ofReal (u ^ 2) ^ G.refCount p) :=
      fun p => by ring
    simp_rw [this]
    rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hrow,
      ← meanMatrix_smul_apply]
  calc G.generatingMap (fun R p => ENNReal.ofReal (1 + ε) * Q R p)
        (fun S => ENNReal.ofReal (1 + δ * (h S).toReal)) R
      = ∑' p : G.Production R, ENNReal.ofReal (1 + ε) * Q R p *
          (G.mult R p).prod (fun S k => ENNReal.ofReal (1 + δ * (h S).toReal) ^ k) := rfl
    _ ≤ ∑' p : G.Production R, ENNReal.ofReal (1 + ε) * (Q R p * (1 + ENNReal.ofReal δ *
        ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * h S +
        ENNReal.ofReal (δ ^ 2 * rb ^ 2 * C') * ENNReal.ofReal (u ^ 2) ^ G.refCount p)) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        rw [mul_assoc]
        gcongr
        exact (hpt p).trans (hsplit p).le
    _ = ENNReal.ofReal (1 + ε) * (1 + ENNReal.ofReal δ * (G.meanMatrix Q • h) R +
        ENNReal.ofReal (δ ^ 2 * rb ^ 2 * C') * ∑' p : G.Production R,
          Q R p * ENNReal.ofReal (u ^ 2) ^ G.refCount p) := by
        rw [ENNReal.tsum_mul_left, e]
    _ ≤ ENNReal.ofReal (1 + ε) * (1 + ENNReal.ofReal δ * ENNReal.ofReal A +
        ENNReal.ofReal (δ ^ 2 * rb ^ 2 * C') * ENNReal.ofReal Ct) := by
        rw [hAeq]
        gcongr
        exact htail R
    _ = ENNReal.ofReal ((1 + ε) * (1 + δ * A + δ ^ 2 * rb ^ 2 * C' * Ct)) := by
        have h1 : ENNReal.ofReal (δ ^ 2 * rb ^ 2 * C' * Ct) =
            ENNReal.ofReal (δ ^ 2 * rb ^ 2 * C') * ENNReal.ofReal Ct := ENNReal.ofReal_mul hKC
        have h2 : ENNReal.ofReal (δ * A) = ENNReal.ofReal δ * ENNReal.ofReal A :=
          ENNReal.ofReal_mul hδ.le
        have h3 : ENNReal.ofReal (1 + δ * A + δ ^ 2 * rb ^ 2 * C' * Ct) =
            1 + ENNReal.ofReal δ * ENNReal.ofReal A +
              ENNReal.ofReal (δ ^ 2 * rb ^ 2 * C') * ENNReal.ofReal Ct := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one, h2, h1]
        rw [ENNReal.ofReal_mul (p := 1 + ε) (by linarith), h3]
    _ ≤ ENNReal.ofReal (1 + δ * (h R).toReal) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := hineq _ (hrb R)
        rw [hhR] at this ⊢
        calc (1 + ε) * (1 + δ * A + δ ^ 2 * rb ^ 2 * C' * Ct)
            = (1 + ε) * (1 + δ * (1 + A - 1) + δ ^ 2 * (rb ^ 2 * C' * Ct)) := by ring
          _ ≤ _ := this

section Pricing

variable {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- The pricing output at a solved charge is a probability row. -/
theorem IsSolvedCharge.tsum_pricingOutput (hx : G.IsSolvedCharge γ m x) (R : V) :
    ∑' p, G.pricingOutput γ m x R p = 1 :=
  CountableSkeleton.tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)

/-- A finite vector, positive at every rule, over finitely many rules, has bounded ratios. -/
theorem exists_le_mul_of_pos [Finite V] (hpos : ∀ R, 0 < x R) (hfin : ∀ R, x R ≠ ⊤) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ R S, x R ≤ c * x S := by
  have := Fintype.ofFinite V
  refine ⟨∑ R', ∑ S', x R' / x S', ?_, fun R S => ?_⟩
  · exact ENNReal.sum_ne_top.mpr fun R' _ => ENNReal.sum_ne_top.mpr fun S' _ =>
      (ENNReal.div_lt_top (hfin R') (hpos S').ne').ne
  · calc x R = x R / x S * x S := (ENNReal.div_mul_cancel (hpos S).ne' (hfin S)).symm
      _ ≤ (∑ R', ∑ S', x R' / x S') * x S := by
        gcongr
        exact (Finset.single_le_sum (f := fun S' => x R / x S') (fun _ _ => zero_le)
          (Finset.mem_univ S)).trans
          (Finset.single_le_sum (f := fun R' => ∑ S', x R' / x S') (fun _ _ => zero_le)
            (Finset.mem_univ R))

/-- **The tail passes to the pricing output.** If `Σ_p m_p T^{|p|}` is finite at every rule, so is
`Σ_p P(p|R) T^{|p|}`, uniformly over the finitely many rules. Here `x` is a solved charge at the
shares `m`. -/
theorem exists_tsum_pricingOutput_mul_pow_le [Finite V]
    (hx : G.IsSolvedCharge γ m x) {T : ℝ≥0∞}
    (htail : ∀ R, ∑' p : G.Production R, m R p * T ^ G.refCount p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R, ∑' p : G.Production R,
      G.pricingOutput γ m x R p * T ^ G.refCount p ≤ C := by
  have := Fintype.ofFinite V
  obtain ⟨c, hc, hcx⟩ := exists_le_mul_of_pos hx.pos hx.ne_top
  have hpt : ∀ R (p : G.Production R), G.pricingOutput γ m x R p * T ^ G.refCount p ≤
      G.pricingOutput γ m x R p + c * (m R p * T ^ G.refCount p) := by
    intro R p
    by_cases h0 : G.refCount p = 0
    · rw [h0, pow_zero, mul_one]; exact le_self_add
    · have hne : G.mult R p ≠ 0 := fun h => h0 ((G.isTerminal_iff_refCount_eq_zero p).mp h)
      obtain ⟨S0, hS0⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hcS : 1 ≤ G.mult R p S0 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hS0)
      have hpc : x S0 ≤ G.prodCharge γ x p := by
        calc x S0 ≤ (G.mult R p S0 : ℝ≥0∞) * x S0 :=
              le_mul_of_one_le_left zero_le (by exact_mod_cast hcS)
          _ ≤ ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * x S :=
              Finset.single_le_sum (f := fun S => (G.mult R p S : ℝ≥0∞) * x S)
                (fun _ _ => zero_le) hS0
          _ ≤ _ := le_add_self
      have hdiv : x R / G.prodCharge γ x p ≤ c :=
        ENNReal.div_le_of_le_mul ((hcx R S0).trans (by gcongr))
      have hQ : G.pricingOutput γ m x R p ≤ c * m R p := by
        rw [pricingOutput_apply, mul_comm c, mul_div_assoc]
        exact mul_le_mul_right hdiv _
      calc G.pricingOutput γ m x R p * T ^ G.refCount p ≤ c * m R p * T ^ G.refCount p := by gcongr
        _ = c * (m R p * T ^ G.refCount p) := mul_assoc _ _ _
        _ ≤ _ := le_add_self
  refine ⟨∑ R, (1 + c * ∑' p : G.Production R, m R p * T ^ G.refCount p), ?_, fun R => ?_⟩
  · exact ENNReal.sum_ne_top.mpr fun R _ => ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hc (htail R)⟩
  · calc ∑' p : G.Production R, G.pricingOutput γ m x R p * T ^ G.refCount p
        ≤ ∑' p : G.Production R, (G.pricingOutput γ m x R p + c * (m R p * T ^ G.refCount p)) :=
          ENNReal.tsum_le_tsum (hpt R)
      _ = 1 + c * ∑' p : G.Production R, m R p * T ^ G.refCount p := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, hx.tsum_pricingOutput]
      _ ≤ _ := Finset.single_le_sum
          (f := fun R => 1 + c * ∑' p : G.Production R, m R p * T ^ G.refCount p)
          (fun _ _ => zero_le) (Finset.mem_univ R)

/-- The charge per node and the mean matrix of the pricing output split the solved charge. Here `γ`
is a positive charge, `m` a share profile and `x` a solved charge. -/
theorem chargePerNode_add_meanMatrix_smul_eq (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m)
    (hx : G.IsSolvedCharge γ m x) (R : V) :
    (G.chargePerNode γ (G.pricingOutput γ m x) +
      G.meanMatrix (G.pricingOutput γ m x) • x) R = x R := by
  rw [chargePerNode_add_meanMatrix_smul_pricingOutput hγ hx.ne_top R, hm.2 R, one_mul]

/-- **Finite expected size.** At a positive charge, shares of a share profile and a solved charge
over finitely many rules, the pricing output has finite expected size at every rule. -/
theorem expectedSize_pricingOutput_ne_top [Finite V] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareProfile m) (hx : G.IsSolvedCharge γ m x) (R : V) :
    G.expectedSize (G.pricingOutput γ m x) R ≠ ⊤ := by
  have := Fintype.ofFinite V
  set Q := G.pricingOutput γ m x with hQ
  have hsplit := chargePerNode_add_meanMatrix_smul_eq hγ hm hx
  have hdpos : ∀ R, 0 < G.chargePerNode γ Q R := fun R => by
    obtain ⟨p⟩ := G.nonempty R
    have hp : 0 < Q R p := pricingOutput_pos (hm.1 R p).1 (hx.pos R) hx.ne_top
    exact (pos_iff_ne_zero.mpr (mul_ne_zero hp.ne' (ENNReal.coe_pos.mpr (hγ R p)).ne')).trans_le
      (ENNReal.le_tsum (f := fun p => Q R p * γ R p) p)
  have hdle : ∀ R, G.chargePerNode γ Q R ≤ x R := fun R => by
    rw [← hsplit R]; exact le_self_add
  have hdtop : ∀ R, G.chargePerNode γ Q R ≠ ⊤ := fun R => ne_top_of_le_ne_top (hx.ne_top R) (hdle R)
  set c := ∑ R, (G.chargePerNode γ Q R)⁻¹ with hc
  have hcd : ∀ R, 1 ≤ c * G.chargePerNode γ Q R := fun R => by
    calc (1 : ℝ≥0∞) = (G.chargePerNode γ Q R)⁻¹ * G.chargePerNode γ Q R :=
          (ENNReal.inv_mul_cancel (hdpos R).ne' (hdtop R)).symm
      _ ≤ c * G.chargePerNode γ Q R := by
          gcongr
          exact Finset.single_le_sum (f := fun R => (G.chargePerNode γ Q R)⁻¹)
            (fun _ _ => zero_le) (Finset.mem_univ R)
  have hctop : c ≠ ⊤ := ENNReal.sum_ne_top.mpr fun R _ => ENNReal.inv_ne_top.mpr (hdpos R).ne'
  have hsup : (1 : V → ℝ≥0∞) + G.meanMatrix Q • (fun S => c * x S) ≤ fun S => c * x S := by
    intro R'
    have hM : (G.meanMatrix Q • fun S => c * x S) R' = c * (G.meanMatrix Q • x) R' := by
      simp only [NonnegKernel.smul_apply]
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun S => by ring
    rw [Pi.add_apply, hM, Pi.one_apply]
    calc 1 + c * (G.meanMatrix Q • x) R'
        ≤ c * G.chargePerNode γ Q R' + c * (G.meanMatrix Q • x) R' := by gcongr; exact hcd R'
      _ = c * x R' := by rw [← mul_add, ← hsplit R', Pi.add_apply]
  have hle := NonnegKernel.potential_le_of_le (G.meanMatrix Q) hsup
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hctop (hx.ne_top R)) (hle R)

/-- **Exponential moments of the size at countably many productions.** Over finitely many rules,
each with countably many productions, take a positive charge `γ`, a share profile `m` and a solved
charge `x`, and suppose `Σ_p m_p t^{|p|}` is finite at every rule for some `t > 1`.  Then the
pricing output is proper and finishes, has finite expected size, and for some `ε, δ > 0` the
derivations from every rule have `E[(1 + ε)^{|τ|}] ≤ 1 + δ·(expected size)`. -/
theorem exists_exponentialMoment_pricingOutput [Finite V] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareProfile m) (hx : G.IsSolvedCharge γ m x) {t : ℝ} (ht : 1 < t)
    (htail : ∀ R, ∑' p : G.Production R, m R p * ENNReal.ofReal t ^ G.refCount p ≠ ⊤) :
    (∀ R, ∑' p, G.pricingOutput γ m x R p = 1) ∧ G.IsFinishing (G.pricingOutput γ m x) ∧
      G.HasFiniteExpectedSize (G.pricingOutput γ m x) ∧
      ∃ ε δ : ℝ≥0, 0 < ε ∧ 0 < δ ∧ ∀ R,
        ∑' τ : G.Derivation R, G.derivMass (G.pricingOutput γ m x) τ *
          (1 + (ε : ℝ≥0∞)) ^ τ.nodeCount ≤
            1 + (δ : ℝ≥0∞) * G.expectedSize (G.pricingOutput γ m x) R := by
  set Q := G.pricingOutput γ m x with hQ
  have hrow : ∀ R, ∑' p, Q R p = 1 := hx.tsum_pricingOutput
  have hfs : G.HasFiniteExpectedSize Q := expectedSize_pricingOutput_ne_top hγ hm hx
  refine ⟨hrow, isFinishing_of_hasFiniteExpectedSize hx.pricedLaw hfs, hfs, ?_⟩
  obtain ⟨C, hCtop, hC⟩ := exists_tsum_pricingOutput_mul_pow_le (T := ENNReal.ofReal t) hx htail
  set h := G.expectedSize Q with hh
  have hhfix : ∀ R, h R = 1 + (G.meanMatrix Q • h) R := fun R =>
    congrFun (NonnegKernel.potential_eq (G.meanMatrix Q) (1 : V → ℝ≥0∞)) R
  have hone : ∀ S, 1 ≤ h S := fun S => by rw [hhfix S]; exact le_self_add
  have hu : 1 < Real.sqrt t := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one ht
  have hCt : 0 < max C.toReal 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, ε, hδ, hε, hsup⟩ := exists_generatingMap_const_mul_le Q hrow h hfs hone hhfix
    (u := Real.sqrt t) (Ct := max C.toReal 1) hu hCt (fun R => by
      rw [Real.sq_sqrt (by linarith)]
      exact (hC R).trans (by
        calc C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hCtop).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  refine ⟨ε.toNNReal, δ.toNNReal, Real.toNNReal_pos.mpr hε, Real.toNNReal_pos.mpr hδ, fun R => ?_⟩
  have hε' : ENNReal.ofReal (1 + ε) = 1 + (ε.toNNReal : ℝ≥0∞) := by
    rw [ENNReal.ofReal_add zero_le_one hε.le, ENNReal.ofReal_one]; rfl
  have hδ' : ENNReal.ofReal (1 + δ * (h R).toReal) = 1 + (δ.toNNReal : ℝ≥0∞) * h R := by
    rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hδ.le ENNReal.toReal_nonneg),
      ENNReal.ofReal_one, ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_toReal (hfs R)]
    rfl
  have hle : G.extinctionVector (fun R p => ENNReal.ofReal (1 + ε) * Q R p) ≤
      fun S => ENNReal.ofReal (1 + δ * (h S).toReal) :=
    extinctionVector_le_of_generatingMap_le fun S => hsup S
  calc ∑' τ : G.Derivation R, G.derivMass Q τ * (1 + (ε.toNNReal : ℝ≥0∞)) ^ τ.nodeCount
      = ∑' τ : G.Derivation R, G.derivMass (fun R p => ENNReal.ofReal (1 + ε) * Q R p) τ := by
        refine tsum_congr fun τ => ?_
        rw [derivMass_const_mul, hε', mul_comm]
    _ = G.extinctionVector (fun R p => ENNReal.ofReal (1 + ε) * Q R p) R := tsum_derivMass _ R
    _ ≤ _ := (hle R).trans_eq hδ'

/-- **The tail is monotone in the exponent.** -/
theorem tsum_mul_pow_mono (m : ∀ R, G.Production R → ℝ≥0∞) (R : V) {t t' : ℝ} (htt : t ≤ t') :
    ∑' p : G.Production R, m R p * ENNReal.ofReal t ^ G.refCount p ≤
      ∑' p : G.Production R, m R p * ENNReal.ofReal t' ^ G.refCount p :=
  ENNReal.tsum_le_tsum fun _ =>
    mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal htt) _)

/-- **One exponent for finitely many rules.** If at every rule some exponent above one gives a
finite tail, one exponent above one gives a finite tail at every rule (the least of them). -/
theorem exists_common_exponent_of_forall_exists [Finite V] (m : ∀ R, G.Production R → ℝ≥0∞)
    (h : ∀ R, ∃ t : ℝ, 1 < t ∧ ∑' p : G.Production R, m R p * ENNReal.ofReal t ^ G.refCount p ≠ ⊤) :
    ∃ t : ℝ, 1 < t ∧ ∀ R, ∑' p : G.Production R, m R p * ENNReal.ofReal t ^ G.refCount p ≠ ⊤ := by
  classical
  have := Fintype.ofFinite V
  choose t ht1 htt using h
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨2, one_lt_two, fun R => isEmptyElim R⟩
  refine ⟨Finset.univ.inf' Finset.univ_nonempty t, (Finset.lt_inf'_iff _).2 fun R _ => ht1 R,
    fun R => ne_top_of_le_ne_top (htt R) (tsum_mul_pow_mono m R ?_)⟩
  exact Finset.inf'_le _ (Finset.mem_univ R)

/-- **Exponential moments of the size, per-rule exponential tails.** Over finitely many rules,
each with countably many productions, a positive charge `γ`, a share profile `m` and a solved
charge `x`, suppose that at every rule `R` there is `t > 1` with `Σ_p m_p t^{|p|} < ∞`. Then the
pricing output is proper and finishes, has finite expected size, and for some `ε, δ > 0` the
derivations from every rule have `E[(1 + ε)^{|τ|}] ≤ 1 + δ·(expected size)`. -/
theorem exists_exponentialMoment_pricingOutput_perRule [Finite V]
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (htail : ∀ R, ∃ t : ℝ, 1 < t ∧
      ∑' p : G.Production R, m R p * ENNReal.ofReal t ^ G.refCount p ≠ ⊤) :
    (∀ R, ∑' p, G.pricingOutput γ m x R p = 1) ∧ G.IsFinishing (G.pricingOutput γ m x) ∧
      G.HasFiniteExpectedSize (G.pricingOutput γ m x) ∧
      ∃ ε δ : ℝ≥0, 0 < ε ∧ 0 < δ ∧ ∀ R,
        ∑' τ : G.Derivation R, G.derivMass (G.pricingOutput γ m x) τ *
          (1 + (ε : ℝ≥0∞)) ^ τ.nodeCount ≤
            1 + (δ : ℝ≥0∞) * G.expectedSize (G.pricingOutput γ m x) R := by
  obtain ⟨t, ht, hall⟩ := exists_common_exponent_of_forall_exists m htail
  exact exists_exponentialMoment_pricingOutput hγ hm hx ht hall

end Pricing

end CountableSkeleton

end PricedGrammars

end
