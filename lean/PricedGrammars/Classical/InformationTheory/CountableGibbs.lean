/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Classical.InformationTheory.RelativeEntropy
import PricedGrammars.Classical.InformationTheory.Gibbs

/-!
# The Gibbs inequality on an arbitrary index type: relative entropy and the uniform law

A law `q` on an index type `ι` (a real function with `q ≥ 0` and `HasSum q 1`) and a real
statistic `Γ` on `ι`. For a real `θ` at which the exponential sum `Z = Σ_i e^{−θΓ(i)}` converges,
the exponential-family law is `p_θ(i) = e^{−θΓ(i)}/Z`. Gibbs' inequality and the
maximum-entropy principle for `p_θ` (every law of mean `c` has entropy at most `θc + ln Z`, with
equality exactly at `p_θ`) are stated in `PricedGrammars.Classical.InformationTheory.Gibbs`
(`Real.tsum_negMulLog_le_neg_tsum_mul_log`, `Real.tsum_negMulLog_le_mul_add_log_tsum_exp`,
`Real.tsum_negMulLog_eq_mul_add_log_tsum_exp_iff`, `Real.hasSum_negMulLog_exp_neg_mul_div_tsum`).
This module records the same fact as the relative entropy of `q` to `p_θ`, in the
`ℝ≥0∞`-valued divergence `InformationTheory.discDiv`, and the special case of the uniform law on a
finite zero set.

## Main results

* `InformationTheory.gibbs_comparison` — the comparison form in one statement: for laws `q` and `p`
  with `p > 0` and `q·ln p` summable, the entropy series of `q` converges, it is at most
  `−Σ q·ln p`, with equality exactly when `q = p`.
* `InformationTheory.discDiv_exp_eq` — the relative entropy of a law `q` of mean `c` to
  `e^{−θΓ}/Z` is `Σ q·ln q + θc + ln Z`.
* `InformationTheory.discDiv_exp_eq_top` — at a nonnegative statistic and a `θ` with a convergent
  exponential sum at some `θ₀ < θ`, a law whose mean is infinite is at relative entropy `⊤`
  from `e^{−θΓ}/Z`.
* `InformationTheory.entropy_le_log_card` — for a nonnegative `g` whose zero set `{g = 0}` is finite
  and nonempty, every law under which `g` has mean zero has summable entropy series at most the
  logarithm of the size of `{g = 0}`, with equality exactly at the uniform law on it.
* `InformationTheory.hasSum_uniform` — the uniform law on a finite nonempty zero set is a law, and a
  function equal to `a` on the zero set has mean `a` under it.

## Modeling decisions

* **Laws are real functions.** A law is `q : ι → ℝ` with `q ≥ 0` and `HasSum q 1`; its mean is
  a `HasSum` and its entropy is `∑' i, Real.negMulLog (q i)`, always carried with its `Summable`
  conjunct so that no junk value of `tsum` is read.
* **No countability is assumed.** Summable families of reals have countable support, so the
  statements hold on every index type.
* **The partition sum is the real `tsum`**, `∑' i, Real.exp (−(θ·Γ i))`, with its convergence a
  hypothesis; it is then positive (the index type carries a law, so it is nonempty;
  `Real.tsum_exp_neg_mul_pos`).
* **The uniform law on the zero set** gives `1/|{g = 0}|` (`Nat.card` of the subtype) on
  `{g = 0}` and `0` off it.
* **The divergence** is `InformationTheory.discDiv` of the tables `ENNReal.ofReal ∘ q` and
  `ENNReal.ofReal ∘ p`.

## Scope

The equality clauses are pointwise identities of laws. The divergence at an infinite mean is `⊤`
only under a margin: a `θ₀ < θ` at which the exponential sum still converges, and a nonnegative
statistic. Without the margin the claim is not made. The uniform-law statements need the zero set
finite and nonempty.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, ch. 2 (the
  information inequality) and ch. 12 (maximum entropy).
* E. T. Jaynes, *Information theory and statistical mechanics*, Phys. Rev. 106 (1957), 620–630.

## Tags

Gibbs inequality, maximum entropy, exponential family, relative entropy
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace InformationTheory

variable {ι : Type*}

/-- **The Gibbs inequality, comparison form.** For laws `q` and `p` with `p` strictly positive and
`q·ln p` summable, the entropy series of `q` converges, it is at most `−Σ q·ln p`, and equality
holds exactly when `q = p`. -/
theorem gibbs_comparison {q p : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq : HasSum q 1)
    (hp0 : ∀ i, 0 < p i) (hp : HasSum p 1) (hqp : Summable fun i => q i * Real.log (p i)) :
    Summable (fun i => Real.negMulLog (q i)) ∧
      ∑' i, Real.negMulLog (q i) ≤ -∑' i, q i * Real.log (p i) ∧
      (∑' i, Real.negMulLog (q i) = -∑' i, q i * Real.log (p i) ↔ ∀ i, q i = p i) :=
  ⟨Real.summable_negMulLog_of_summable_mul_log hq0 hq hp0 hp hqp,
    Real.tsum_negMulLog_le_neg_tsum_mul_log hq0 hq hp0 hp hqp,
    (Real.tsum_negMulLog_eq_neg_tsum_mul_log_iff hq0 hq hp0 hp hqp).trans funext_iff⟩

/-- A law lives on a nonempty index type. -/
lemma nonempty_of_hasSum {q : ι → ℝ} (hq : HasSum q 1) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact zero_ne_one (hasSum_empty.unique hq)

/-- The logarithm of the exponential-family law `e^{−θΓ}/Z` of a statistic `Γ`, for any `Z > 0`. -/
lemma log_exp_div {Γ : ι → ℝ} {θ Z : ℝ} (hZ : 0 < Z) (i : ι) :
    Real.log (Real.exp (-(θ * Γ i)) / Z) = -(θ * Γ i) - Real.log Z := by
  rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]

/-- The divergence integrand at a nonnegative numerator and a positive denominator, without the
quotient. -/
lemma klTerm_eq_ofReal_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    klTerm a b = ENNReal.ofReal (a * Real.log a - a * Real.log b - a + b) := by
  rw [klTerm_eq_ofReal ha hb]
  congr 1
  rcases ha.eq_or_lt with h | h
  · subst h; simp
  · rw [Real.log_div h.ne' hb.ne']; ring

/-- **The relative entropy to the exponential-family law.** For a law `q` under which the statistic
`Γ` has mean `c`, and a convergent exponential sum `Z`, the divergence of `q` from `e^{−θΓ}/Z` is
`Σ q·ln q + θc + ln Z`. -/
theorem discDiv_exp_eq {Γ : ι → ℝ} {θ c : ℝ} (hZ : Summable fun i => Real.exp (-(θ * Γ i)))
    {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq : HasSum q 1) (hc : HasSum (fun i => q i * Γ i) c) :
    discDiv (fun i => ENNReal.ofReal (q i))
        (fun i => ENNReal.ofReal (Real.exp (-(θ * Γ i)) / ∑' j, Real.exp (-(θ * Γ j)))) =
      ENNReal.ofReal (∑' i, q i * Real.log (q i) + θ * c +
        Real.log (∑' i, Real.exp (-(θ * Γ i)))) := by
  have := nonempty_of_hasSum hq
  set Z := ∑' i, Real.exp (-(θ * Γ i)) with hZdef
  have hp0 := Real.exp_neg_mul_div_tsum_pos hZ
  have hp := Real.hasSum_exp_neg_mul_div_tsum hZ
  have hs := Real.summable_negMulLog_of_summable_exp_neg_mul hZ hq0 hq hc
  have hlog := Real.hasSum_mul_log_exp_neg_mul_div_tsum hZ hq hc
  have hqlogq : HasSum (fun i => q i * Real.log (q i)) (∑' i, q i * Real.log (q i)) := by
    have : Summable fun i => q i * Real.log (q i) := by
      simpa [Real.negMulLog] using hs.neg
    exact this.hasSum
  have hterm : ∀ i, klTerm (ENNReal.ofReal (q i)).toReal
      (ENNReal.ofReal (Real.exp (-(θ * Γ i)) / Z)).toReal =
      ENNReal.ofReal (q i * Real.log (q i) - q i * Real.log (Real.exp (-(θ * Γ i)) / Z) - q i
        + Real.exp (-(θ * Γ i)) / Z) := fun i => by
    rw [ENNReal.toReal_ofReal (hq0 i), ENNReal.toReal_ofReal (hp0 i).le]
    exact klTerm_eq_ofReal_sub (hq0 i) (hp0 i)
  have hnn : ∀ i, 0 ≤ q i * Real.log (q i) - q i * Real.log (Real.exp (-(θ * Γ i)) / Z) - q i
      + Real.exp (-(θ * Γ i)) / Z := fun i => by
    have := klReal_nonneg (hq0 i) (hp0 i)
    rcases (hq0 i).eq_or_lt with h | h
    · rw [← h]; simp only [zero_mul, sub_zero, zero_add]; exact (hp0 i).le
    · rwa [Real.log_div h.ne' (hp0 i).ne', mul_sub] at this
  have htot := ((hqlogq.sub hlog).sub hq).add hp
  rw [discDiv, tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg hnn htot.summable,
    htot.tsum_eq]
  congr 1
  ring

/-- **At an infinite mean the relative entropy is infinite**, under a margin. For a nonnegative
statistic `Γ`, a `θ₀ < θ` at which the exponential sum converges, and a law `q` whose mean
`Σ q·Γ` is infinite (read in `ℝ≥0∞`), the divergence of `q` from `e^{−θΓ}/Z` is `⊤`. -/
theorem discDiv_exp_eq_top {Γ : ι → ℝ} (hΓ : ∀ i, 0 ≤ Γ i) {θ₀ θ : ℝ} (hθ : θ₀ < θ)
    (hZ₀ : Summable fun i => Real.exp (-(θ₀ * Γ i))) {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i)
    (hq : HasSum q 1) (hinf : ∑' i, ENNReal.ofReal (q i * Γ i) = ⊤) :
    discDiv (fun i => ENNReal.ofReal (q i))
        (fun i => ENNReal.ofReal (Real.exp (-(θ * Γ i)) / ∑' j, Real.exp (-(θ * Γ j)))) = ⊤ := by
  have := nonempty_of_hasSum hq
  have hZ : Summable fun i => Real.exp (-(θ * Γ i)) :=
    Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le)
      (fun i => Real.exp_le_exp.2 (by nlinarith [hΓ i])) hZ₀
  set Z := ∑' i, Real.exp (-(θ * Γ i)) with hZdef
  have hZpos : 0 < Z := Real.tsum_exp_neg_mul_pos hZ
  refine discDiv_eq_top _ _ (fun _ => ENNReal.ofReal_ne_top) (fun _ => ENNReal.ofReal_ne_top)
    (u := fun i => (θ - θ₀) * Γ i) (fun i => mul_nonneg (sub_nonneg.2 hθ.le) (hΓ i)) ?_ ?_
  · have hterm : ∀ i, ENNReal.ofReal (q i) * ENNReal.ofReal ((θ - θ₀) * Γ i) =
        ENNReal.ofReal (θ - θ₀) * ENNReal.ofReal (q i * Γ i) := fun i => by
      rw [← ENNReal.ofReal_mul (hq0 i), ← ENNReal.ofReal_mul (sub_nonneg.2 hθ.le)]
      ring_nf
    rw [tsum_congr hterm, ENNReal.tsum_mul_left, hinf,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (sub_pos.2 hθ)).ne']
  · have hterm : ∀ i, ENNReal.ofReal (Real.exp (-(θ * Γ i)) / Z) *
        ENNReal.ofReal (Real.exp ((θ - θ₀) * Γ i)) =
        ENNReal.ofReal (Real.exp (-(θ₀ * Γ i)) / Z) := fun i => by
      rw [← ENNReal.ofReal_mul (div_pos (Real.exp_pos _) hZpos).le, div_mul_eq_mul_div,
        ← Real.exp_add]
      ring_nf
    rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg
      (fun i => (div_pos (Real.exp_pos _) hZpos).le) (hZ₀.div_const Z)]
    exact ENNReal.ofReal_ne_top

open Filter in
/-- **The uniform law on a finite nonempty set is the law of greatest entropy among the laws living
on it.** For a nonnegative `g` whose zero set `{g = 0}` is finite and nonempty, every law `q` with
`Σ q·g = 0` has a summable entropy series, entropy at most `ln |{g = 0}|`, with equality exactly
at the uniform law on `{g = 0}`. -/
theorem entropy_le_log_card {ι : Type*} {g : ι → ℝ} (hg : ∀ (i : ι), (0 : ℝ) ≤ g i)
    (hfin : {i | g i = (0 : ℝ)}.Finite) (hne : {i | g i = (0 : ℝ)}.Nonempty) {q : ι → ℝ}
    (hq0 : ∀ (i : ι), (0 : ℝ) ≤ q i) (hq : HasSum q (1 : ℝ))
    (hqg : HasSum (fun i ↦ q i * g i) (0 : ℝ)) : (Summable fun i ↦ (q i).negMulLog) ∧ ∑' (i : ι), (q
    i).negMulLog ≤ Real.log (↑(Nat.card { i // g i = (0 : ℝ) }) : ℝ) ∧ (∑' (i : ι), (q i).negMulLog
    = Real.log (↑(Nat.card { i // g i = (0 : ℝ) }) : ℝ) ↔ ∀ (i : ι), q i = if g i = (0 : ℝ) then (1
    : ℝ) / (↑(Nat.card { i // g i = (0 : ℝ) }) : ℝ) else (0 : ℝ)) := by
  classical
  set A := {i | g i = 0} with hA
  have hAfin : Finite A := hfin.to_subtype
  have : Nonempty A := hne.to_subtype
  have := Fintype.ofFinite A
  set N := Nat.card {i // g i = 0} with hN
  have hNpos : (0 : ℝ) < N := by
    rw [hN]; exact_mod_cast Nat.card_pos (α := A)
  -- the law lives on `A`
  have hsupp : ∀ i, g i ≠ 0 → q i = 0 := by
    have hz := (hasSum_zero_iff_of_nonneg fun i => mul_nonneg (hq0 i) (hg i)).1 hqg
    intro i hi
    have := congrFun hz i
    simp only [Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_right hi
  have hsuppH : Function.support (fun i => Real.negMulLog (q i)) ⊆ A := fun i hi => by
    by_contra h
    exact hi (by simp [hsupp i h])
  have hsuppq : Function.support q ⊆ A := fun i hi => by
    by_contra h
    exact hi (hsupp i h)
  -- restrict to `A`
  have hqA : HasSum (fun a : A => q a) 1 := by
    have := (hasSum_subtype_iff_of_support_subset hsuppq).2 hq
    exact this
  set p : A → ℝ := fun _ => 1 / (N : ℝ) with hp
  have hcardA : Fintype.card A = N := by rw [hN, ← Nat.card_eq_fintype_card]; rfl
  have hpA : HasSum p 1 := by
    have := hasSum_fintype p
    rwa [hp, Finset.sum_const, Finset.card_univ, hcardA, nsmul_eq_mul, mul_one_div_cancel
      hNpos.ne'] at this
  obtain ⟨hsA, hleA, hiffA⟩ := gibbs_comparison (fun a : A => hq0 a) hqA
    (fun _ => one_div_pos.2 hNpos) hpA (Summable.of_finite)
  have hlogsum : -∑' a : A, q a * Real.log (p a) = Real.log N := by
    simp only [hp, one_div, Real.log_inv, mul_neg, tsum_neg, neg_neg]
    rw [tsum_mul_right, hqA.tsum_eq, one_mul]
  have htsum : ∑' i, Real.negMulLog (q i) = ∑' a : A, Real.negMulLog (q a) :=
    (tsum_subtype_eq_of_support_subset hsuppH).symm
  have hsum : Summable fun i => Real.negMulLog (q i) := by
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun i hi => ?_
    have : g i ≠ 0 := by simpa [hA] using hi
    simp [hsupp i this]
  refine ⟨hsum, by rw [htsum, ← hlogsum]; exact hleA, ?_⟩
  rw [htsum, ← hlogsum, hiffA]
  constructor
  · intro h i
    by_cases hi : g i = 0
    · rw [if_pos hi]; exact h ⟨i, hi⟩
    · rw [if_neg hi]; exact hsupp i hi
  · intro h a
    have := h a
    rwa [if_pos (show g a = 0 from a.2)] at this

open Filter in
/-- The uniform law on a finite nonempty zero set is a law, and a function constant (`= a`) on
the zero set has mean `a` under it. -/
theorem hasSum_uniform {ι : Type*} {g : ι → ℝ} (hfin : {i | g i = (0 : ℝ)}.Finite)
    (hne : {i | g i = (0 : ℝ)}.Nonempty) (f : ι → ℝ) {a : ℝ}
    (hf : ∀ (i : ι), g i = (0 : ℝ) → f i = a) : HasSum (fun i ↦ if g i = (0 : ℝ) then (1 : ℝ) /
    (↑(Nat.card { j // g j = (0 : ℝ) }) : ℝ) else (0 : ℝ)) (1 : ℝ) ∧ HasSum (fun i ↦ (if g i = (0 :
    ℝ) then (1 : ℝ) / (↑(Nat.card { j // g j = (0 : ℝ) }) : ℝ) else (0 : ℝ)) * f i) a := by
  classical
  set A := {i | g i = 0} with hA
  have hAfin : Finite A := hfin.to_subtype
  have : Nonempty A := hne.to_subtype
  have := Fintype.ofFinite A
  have hNpos : (0 : ℝ) < Nat.card {j // g j = 0} := by exact_mod_cast Nat.card_pos (α := A)
  have hcard : (Finset.univ : Finset A).card = Nat.card {j // g j = 0} := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl
  have hsub : ∀ h : ι → ℝ, Function.support
      (fun i => (if g i = 0 then 1 / (Nat.card {j // g j = 0} : ℝ) else 0) * h i) ⊆ A :=
    fun h i hi => by
      by_contra hc
      exact hi (show (if g i = 0 then 1 / (Nat.card {j // g j = 0} : ℝ) else 0) * h i = 0 by
        rw [if_neg (show ¬ g i = 0 from hc), zero_mul])
  have key : ∀ (h : ι → ℝ) (c : ℝ), (∀ i, g i = 0 → h i = c) →
      HasSum (fun i => (if g i = 0 then 1 / (Nat.card {j // g j = 0} : ℝ) else 0) * h i) c := by
    intro h c hh
    have h1 := hasSum_fintype (fun b : A =>
      (if g b = 0 then 1 / (Nat.card {j // g j = 0} : ℝ) else 0) * h b)
    have h2 := (hasSum_subtype_iff_of_support_subset (hsub h)).1 h1
    convert h2 using 1
    rw [Finset.sum_congr rfl fun b _ => by
      rw [if_pos (show g b = 0 from b.2), hh b b.2], Finset.sum_const, hcard,
      nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul]
  refine ⟨?_, key f a hf⟩
  simpa only [mul_one] using key (fun _ => 1) 1 fun _ _ => rfl

end InformationTheory
