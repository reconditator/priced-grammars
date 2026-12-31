/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Classical.NonnegKernel.TabooSeries
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.ENNReal

/-!
# Growth rates of a nonnegative kernel

For a nonnegative kernel `K` on an arbitrary type `ι` (`NonnegKernel`) this module defines the
growth rates of its powers beside the convergence norm `NonnegKernel.convergenceNorm`
(the rate of the return masses `(K ^ n) i i`) and `ℓ∞` spectral radius
`NonnegKernel.linftySpectralRadius`:
* the **row growth rate** at a state, `limsup_n ((K ^ n • 1) i) ^ (1 / n)`, and its `liminf`
  companion (Bertacchi–Zucca's `M_w` and `M_w⁻`);
* whether the row growth rate is **attained**: the series of the row sums of the powers
  converges at its radius;
* the **bounded spectral radius**: the `ℓ∞` spectral radius where `K` acts on bounded functions
  (`‖K‖_∞ < ∞`), and `∞` where it does not;
* the **bounded Collatz–Wielandt number** at a state, `⨆ {ρ | ρ • u ≤ K • u}` over bounded
  `u ≥ 0` with `u i > 0` (Maillard–Tough's generalised principal eigenvalue).

## Main definitions

* `NonnegKernel.rowGrowthRate K i`, `NonnegKernel.lowerRowGrowthRate K i`.
* `NonnegKernel.IsRowGrowthRateAttained K i`.
* `NonnegKernel.boundedSpectralRadius K`.
* `NonnegKernel.boundedCollatzWielandt K i`.

## Main results

* `ENNReal.limsup_rpow_le_of_le_shift`, `ENNReal.liminf_rpow_le_of_le_shift` — the `n`-th root
  rate of a sequence does not decrease under a positive factor and a bounded shift of the index.
* `NonnegKernel.tendsto_linftyNorm_pow_rpow` — **Fekete**: `‖K ^ n‖_∞ ^ (1 / n)` converges to
  `linftySpectralRadius K` when `‖K‖_∞ < ∞`.
* `NonnegKernel.rowGrowthRate_eq_coeffGrowthRate`,
  `NonnegKernel.convergenceNorm_eq_coeffGrowthRate`,
  `NonnegKernel.radiusENNReal_transitionSeries` — the rates are the growth rates of the row-sum
  and transition series; the radius of `∑ n, (K ^ n) o o zⁿ` is `(convergenceNorm K o)⁻¹`.
* The chain, for every kernel: `NonnegKernel.convergenceNorm_le_rowGrowthRate`,
  `NonnegKernel.lowerRowGrowthRate_le_rowGrowthRate`,
  `NonnegKernel.rowGrowthRate_le_boundedSpectralRadius`, and
  `NonnegKernel.boundedCollatzWielandt_le_lowerRowGrowthRate` (Maillard–Tough Thm 2.11).
* `NonnegKernel.boundedSpectralRadius_eq_linftySpectralRadius` — the two agree where
  `‖K‖_∞ < ∞`; `NonnegKernel.linftySpectralRadius_le_boundedSpectralRadius` always.
* Monotonicity in `K` (`…_mono`), scaling by a finite `c` (`rowGrowthRate_smul`,
  `lowerRowGrowthRate_smul`, `convergenceNorm_smul`; `boundedCollatzWielandt_smul` for `c ≠ 0`),
  and the values at `0` and `1` (`…_zero`, `…_one`).

## Modeling decisions

* Rates take values in `[0, ∞]` and are defined for every kernel as `limsup`, `liminf`, infima or
  suprema; `x ^ (1 / n : ℝ)` at `n = 0` is `1` and does not affect a `limsup` or `liminf`.
* The bounded spectral radius follows the convention that a kernel which does not act on bounded
  functions has bounded spectral radius `∞`; it is one definition beside
  `linftySpectralRadius` (the plain Fekete infimum), with the relation proved.
* "Bounded" in `boundedSpectralRadius` and `boundedCollatzWielandt` means "acting on bounded
  functions": for `u : ι → [0, ∞]`, `⨆ j, u j ≠ ∞`.
* `boundedSpectralRadius` and `linftySpectralRadius` differ exactly when `‖K‖_∞ = ∞`
  while some later power has finite norm: on two states with `K 0 1 = ∞` and the other entries `0`,
  `K ^ 2 = 0`, so `linftySpectralRadius K = 0` while `boundedSpectralRadius K = ∞`.

## Scope

* `convergenceNorm ≤ boundedCollatzWielandt` (Maillard–Tough Thm 2.2) is not proved here; it is
  `NonnegKernel.convergenceNorm_le_boundedCollatzWielandt`, by finite approximation.
* Invariance over the states of an irreducible kernel is proved in
  `PricedGrammars/Classical/NonnegKernel/GlobalRateIrreducible.lean`; not for the bounded
  Collatz–Wielandt number.

## References

D. Bertacchi, F. Zucca, *Critical behaviors and critical values of branching random walks on
multigraphs*, J. Appl. Probab. 45 (2008); P. Maillard, O. Tough (generalised principal
eigenvalues of nonnegative kernels), Thms 2.2, 2.11; D. Vere-Jones, *Ergodic properties of
nonnegative matrices I*, Pacific J. Math. 22 (1967).

## Tags

nonnegative kernel, growth rate, spectral radius, Fekete's lemma, Collatz–Wielandt

-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter PowerSeries

namespace ENNReal

/-- `c ^ (1 / n) → 1` for `c` positive and finite. -/
theorem tendsto_rpow_one_div_nat {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) :
    Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have hpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
  have h := ((Real.continuousAt_const_rpow hpos.ne').tendsto).comp
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [Real.rpow_zero] at h
  have h2 := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_one] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_toReal hc]

/-- `(c * r ^ n) ^ (1 / n) → r` for `c` positive and finite, any `r`. -/
theorem tendsto_mul_pow_rpow_one_div {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) (r : ℝ≥0∞) :
    Tendsto (fun n : ℕ => (c * r ^ n) ^ (1 / (n : ℝ))) atTop (𝓝 r) := by
  have h := ENNReal.Tendsto.mul_const (tendsto_rpow_one_div_nat hc0 hc) (Or.inl one_ne_zero)
    (b := r)
  rw [one_mul] at h
  refine h.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  change c ^ (1 / (n : ℝ)) * r = (c * r ^ n) ^ (1 / (n : ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
    ENNReal.pow_rpow_inv_natCast (by omega)]

/-- `b ^ (n / (n + B)) → b` for `b` positive and finite. -/
theorem tendsto_rpow_div_add {b : ℝ≥0∞} (hb0 : b ≠ 0) (hb : b ≠ ⊤) (B : ℕ) :
    Tendsto (fun n : ℕ => b ^ ((n : ℝ) / (n + B))) atTop (𝓝 b) := by
  have hpos : 0 < b.toReal := ENNReal.toReal_pos hb0 hb
  have h := ((Real.continuousAt_const_rpow hpos.ne').tendsto).comp
    (tendsto_natCast_div_add_atTop (B : ℝ))
  rw [Real.rpow_one] at h
  have h2 := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_toReal hb] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_toReal hb]

/-- The lower bound behind the shift lemmas. -/
theorem le_rpow_of_mul_pow_le {c b x : ℝ≥0∞} (hc1 : c ≤ 1) {n s B : ℕ} (hn : 1 ≤ n)
    (hs : s ≤ B) (h : c * b ^ n ≤ x) :
    c ^ (1 / (n : ℝ)) * min b (b ^ ((n : ℝ) / (n + B))) ≤ x ^ (1 / ((n + s : ℕ) : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hns : (0 : ℝ) < ((n + s : ℕ) : ℝ) := by positivity
  have h1 : c ^ (1 / (n : ℝ)) ≤ c ^ (1 / ((n + s : ℕ) : ℝ)) := by
    refine ENNReal.rpow_le_rpow_of_exponent_ge hc1 ?_
    rw [div_le_div_iff₀ hns hn']
    push_cast
    linarith
  have h2 : min b (b ^ ((n : ℝ) / (n + B))) ≤ b ^ ((n : ℝ) / ((n + s : ℕ) : ℝ)) := by
    rcases le_total b 1 with hb1 | hb1
    · refine (min_le_left _ _).trans ?_
      conv_lhs => rw [← ENNReal.rpow_one b]
      refine ENNReal.rpow_le_rpow_of_exponent_ge hb1 ?_
      rw [div_le_one hns]
      push_cast
      linarith
    · refine (min_le_right _ _).trans (ENNReal.rpow_le_rpow_of_exponent_le hb1 ?_)
      have hB : (0 : ℝ) < n + B := by positivity
      rw [div_le_div_iff₀ hB hns]
      push_cast
      have : (s : ℝ) ≤ B := by exact_mod_cast hs
      nlinarith
  calc c ^ (1 / (n : ℝ)) * min b (b ^ ((n : ℝ) / (n + B)))
      ≤ c ^ (1 / ((n + s : ℕ) : ℝ)) * b ^ ((n : ℝ) / ((n + s : ℕ) : ℝ)) := mul_le_mul' h1 h2
    _ = (c * b ^ n) ^ (1 / ((n + s : ℕ) : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul, mul_one_div]
    _ ≤ x ^ (1 / ((n + s : ℕ) : ℝ)) := ENNReal.rpow_le_rpow h (by positivity)

/-- The limit behind the shift lemmas, for `0 < c ≤ 1` and `0 < b < ∞`: `c ^ (1 / n) * min b (b ^ (n
/ (n + B))) → b`. -/
theorem tendsto_rpow_one_div_mul_min {c b : ℝ≥0∞} (hc0 : c ≠ 0) (hc1 : c ≤ 1) (hb0 : b ≠ 0)
    (hb : b ≠ ⊤) (B : ℕ) :
    Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ)) * min b (b ^ ((n : ℝ) / (n + B)))) atTop (𝓝 b) := by
  have h1 := tendsto_rpow_one_div_nat hc0 (ne_top_of_le_ne_top one_ne_top hc1)
  have h2 : Tendsto (fun n : ℕ => min b (b ^ ((n : ℝ) / (n + B)))) atTop (𝓝 (min b b)) :=
    tendsto_const_nhds.min (tendsto_rpow_div_add hb0 hb B)
  rw [min_self] at h2
  have h := ENNReal.Tendsto.mul h1 (Or.inl one_ne_zero) h2 (Or.inr one_ne_top)
  rwa [one_mul] at h

/-- **Rates under a bounded shift.** If `c * y n ≤ x (n + s n)` with `c ≠ 0` and `s n ≤ B`, then
`limsup y_n ^ (1 / n) ≤ limsup x_n ^ (1 / n)`. -/
theorem limsup_rpow_le_of_le_shift {x y : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ 0) (B : ℕ)
    (h : ∀ n, ∃ s ≤ B, c * y n ≤ x (n + s)) :
    limsup (fun n : ℕ => y n ^ (1 / (n : ℝ))) atTop ≤
      limsup (fun n : ℕ => x n ^ (1 / (n : ℝ))) atTop := by
  set c' := min c 1 with hc'
  have hc'0 : c' ≠ 0 := by simp [hc', hc]
  have hc'1 : c' ≤ 1 := min_le_right _ _
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  obtain ⟨b', hbb', hb'L⟩ := exists_between hb
  have hb'0 : b' ≠ 0 := (lt_of_le_of_lt zero_le hbb').ne'
  have hev := (tendsto_rpow_one_div_mul_min hc'0 hc'1 hb'0 hb'L.ne_top B).eventually
    (lt_mem_nhds hbb')
  have hfreq := (frequently_lt_of_lt_limsup (by isBoundedDefault) hb'L).and_eventually
    (hev.and (eventually_ge_atTop 1))
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [frequently_atTop] at hfreq ⊢
  intro N
  obtain ⟨n, hnN, hyn, hgn, hn1⟩ := hfreq N
  obtain ⟨s, hsB, hs⟩ := h n
  refine ⟨n + s, by omega, ?_⟩
  have hy : b' ^ n ≤ y n := by
    calc b' ^ n ≤ (y n ^ (1 / (n : ℝ))) ^ n := by gcongr
      _ = y n := by rw [one_div, ENNReal.rpow_inv_natCast_pow (by omega)]
  have hx : c' * b' ^ n ≤ x (n + s) :=
    (mul_le_mul' (min_le_left _ _) hy).trans hs
  exact hgn.le.trans (le_rpow_of_mul_pow_le hc'1 hn1 hsB hx)

/-- **Lower rates under a shift.** If `c * y n ≤ x (n + a)` with `c ≠ 0`, then
`liminf y_n ^ (1 / n) ≤ liminf x_n ^ (1 / n)`. -/
theorem liminf_rpow_le_of_le_shift {x y : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ 0) (a : ℕ)
    (h : ∀ n, c * y n ≤ x (n + a)) :
    liminf (fun n : ℕ => y n ^ (1 / (n : ℝ))) atTop ≤
      liminf (fun n : ℕ => x n ^ (1 / (n : ℝ))) atTop := by
  set c' := min c 1 with hc'
  have hc'0 : c' ≠ 0 := by simp [hc', hc]
  have hc'1 : c' ≤ 1 := min_le_right _ _
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  obtain ⟨b', hbb', hb'L⟩ := exists_between hb
  have hb'0 : b' ≠ 0 := (lt_of_le_of_lt zero_le hbb').ne'
  have hev := (tendsto_rpow_one_div_mul_min hc'0 hc'1 hb'0 hb'L.ne_top a).eventually
    (lt_mem_nhds hbb')
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((eventually_lt_of_lt_liminf hb'L
    (by isBoundedDefault)).and hev).and (eventually_ge_atTop 1))
  refine le_liminf_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨N + a, fun m hm => ?_⟩)
  obtain ⟨n, rfl⟩ : ∃ n, m = n + a := ⟨m - a, by omega⟩
  obtain ⟨⟨hyn, hgn⟩, hn1⟩ := hN n (by omega)
  have hy : b' ^ n ≤ y n := by
    calc b' ^ n ≤ (y n ^ (1 / (n : ℝ))) ^ n := by gcongr
      _ = y n := by rw [one_div, ENNReal.rpow_inv_natCast_pow (by omega)]
  have hx : c' * b' ^ n ≤ x (n + a) := (mul_le_mul' (min_le_left _ _) hy).trans (h n)
  exact hgn.le.trans (le_rpow_of_mul_pow_le hc'1 hn1 le_rfl hx)

end ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-! ## Definitions -/

/-- The **row growth rate** at `i`: `limsup_n ((K ^ n • 1) i) ^ (1 / n)`, the exponential growth
rate of the total mass of the paths of length `n` from `i` (Bertacchi–Zucca's `M_w(i)`). -/
def rowGrowthRate (K : NonnegKernel ι) (i : ι) : ℝ≥0∞ :=
  limsup (fun n : ℕ => ((K ^ n • fun _ => (1 : ℝ≥0∞)) i) ^ (1 / (n : ℝ))) atTop

/-- The **lower row growth rate** at `i`: the `liminf` companion of `NonnegKernel.rowGrowthRate`
(Bertacchi–Zucca's `M_w⁻(i)`). -/
def lowerRowGrowthRate (K : NonnegKernel ι) (i : ι) : ℝ≥0∞ :=
  liminf (fun n : ℕ => ((K ^ n • fun _ => (1 : ℝ≥0∞)) i) ^ (1 / (n : ℝ))) atTop

/-- The row growth rate at `i` is **attained**: the row-sum series converges at its radius,
`∑' n, (rowGrowthRate K i)⁻¹ ^ n * (K ^ n • 1) i < ∞`. At rate `∞` (radius `0`) this always
holds (the value at `0` is `1`); at rate `0` (radius `∞`) it says the row sums of `K ^ n` at `i`
vanish for every `n ≥ 1`. -/
def IsRowGrowthRateAttained (K : NonnegKernel ι) (i : ι) : Prop :=
  (rowSumSeries K i).ConvergesAtRadius

/-- The **bounded spectral radius**: the `ℓ∞` spectral radius where `K` acts on bounded functions
(`linftyNorm K < ∞`), and `∞` where it does not. -/
def boundedSpectralRadius (K : NonnegKernel ι) : ℝ≥0∞ :=
  if linftyNorm K = ⊤ then ⊤ else linftySpectralRadius K

/-- The **bounded Collatz–Wielandt number** at `i`: the supremum of the `ρ` with `ρ • u ≤ K • u`
for some bounded `u ≥ 0` with `u i ≠ 0` (Maillard–Tough's generalised principal eigenvalue). -/
def boundedCollatzWielandt (K : NonnegKernel ι) (i : ι) : ℝ≥0∞ :=
  ⨆ (ρ : ℝ≥0∞) (u : ι → ℝ≥0∞) (_ : (⨆ j, u j) ≠ ⊤) (_ : u i ≠ 0) (_ : ρ • u ≤ K • u), ρ

theorem le_boundedCollatzWielandt {K : NonnegKernel ι} {i : ι} {ρ : ℝ≥0∞} {u : ι → ℝ≥0∞}
    (hu : (⨆ j, u j) ≠ ⊤) (hui : u i ≠ 0) (h : ρ • u ≤ K • u) : ρ ≤ boundedCollatzWielandt K i :=
  le_iSup_of_le ρ (le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le hui (le_iSup_of_le h le_rfl))))

theorem boundedCollatzWielandt_le {K : NonnegKernel ι} {i : ι} {a : ℝ≥0∞}
    (h : ∀ (ρ : ℝ≥0∞) (u : ι → ℝ≥0∞), (⨆ j, u j) ≠ ⊤ → u i ≠ 0 → ρ • u ≤ K • u → ρ ≤ a) :
    boundedCollatzWielandt K i ≤ a :=
  iSup_le fun ρ => iSup_le fun u => iSup_le fun hu => iSup_le fun hui => iSup_le fun h' =>
    h ρ u hu hui h'

/-! ## The rates as growth rates of series -/

/-- **The row growth rate is the coefficient growth rate of the row-sum series** at `i`. -/
theorem rowGrowthRate_eq_coeffGrowthRate (K : NonnegKernel ι) (i : ι) :
    rowGrowthRate K i = coeffGrowthRate (rowSumSeries K i) := by
  simp [rowGrowthRate, coeffGrowthRate, coeff_rowSumSeries]

theorem isRowGrowthRateAttained_iff (K : NonnegKernel ι) (i : ι) :
    IsRowGrowthRateAttained K i ↔
      evalENNReal (rowSumSeries K i) (rowGrowthRate K i)⁻¹ ≠ ⊤ := by
  rw [IsRowGrowthRateAttained, ConvergesAtRadius, radiusENNReal,
    rowGrowthRate_eq_coeffGrowthRate]

/-- **The convergence norm is the coefficient growth rate of the transition series** at `o`. -/
theorem convergenceNorm_eq_coeffGrowthRate (K : NonnegKernel ι) (o : ι) :
    convergenceNorm K o = coeffGrowthRate (transitionSeries K o o) := by
  simp [convergenceNorm, coeffGrowthRate, coeff_transitionSeries]

/-- The radius of the transition series at `o` is the inverse of the convergence norm. -/
theorem radiusENNReal_transitionSeries (K : NonnegKernel ι) (o : ι) :
    radiusENNReal (transitionSeries K o o) = (convergenceNorm K o)⁻¹ := by
  rw [radiusENNReal, convergenceNorm_eq_coeffGrowthRate]

/-! ## The chain -/

/-- **The lower row growth rate is at most the row growth rate** at the same state. -/
theorem lowerRowGrowthRate_le_rowGrowthRate (K : NonnegKernel ι) (i : ι) :
    lowerRowGrowthRate K i ≤ rowGrowthRate K i :=
  liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)

theorem pow_apply_self_le_pow_smul_one (K : NonnegKernel ι) (n : ℕ) (i : ι) :
    (K ^ n) i i ≤ (K ^ n • fun _ => (1 : ℝ≥0∞)) i := by
  rw [smul_apply]
  simpa using ENNReal.le_tsum (f := fun j => (K ^ n) i j) i

/-- The convergence norm is at most the row growth rate. -/
theorem convergenceNorm_le_rowGrowthRate (K : NonnegKernel ι) (i : ι) :
    convergenceNorm K i ≤ rowGrowthRate K i :=
  limsup_le_limsup (Eventually.of_forall fun n =>
    ENNReal.rpow_le_rpow (pow_apply_self_le_pow_smul_one K n i) (by positivity))
    (by isBoundedDefault) (by isBoundedDefault)

theorem pow_smul_one_le_linftyNorm (K : NonnegKernel ι) (n : ℕ) (i : ι) :
    (K ^ n • fun _ => (1 : ℝ≥0∞)) i ≤ linftyNorm (K ^ n) := by
  rw [smul_apply]
  simpa using tsum_le_linftyNorm (K ^ n) i

/-- The `limsup` half of Fekete's lemma for the norms of the powers: for `m ≥ 1`,
`limsup_n ‖K ^ n‖_∞ ^ (1 / n) ≤ ‖K ^ m‖_∞ ^ (1 / m)`, where `‖K‖_∞ < ∞`. -/
theorem limsup_linftyNorm_pow_rpow_le {K : NonnegKernel ι} (hK : linftyNorm K ≠ ⊤) {m : ℕ}
    (hm : 1 ≤ m) :
    limsup (fun n : ℕ => linftyNorm (K ^ n) ^ (1 / (n : ℝ))) atTop ≤
      linftyNorm (K ^ m) ^ (1 / (m : ℝ)) := by
  set A := linftyNorm (K ^ m) with hA
  set M := max 1 (linftyNorm K) with hM
  have hMtop : M ≠ ⊤ := max_ne_top ENNReal.one_ne_top hK
  have hM1 : 1 ≤ M := le_max_left _ _
  have hAtop : A ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.pow_ne_top hK) (linftyNorm_pow_le K m)
  -- the norm of `K ^ n` is at most `A ^ (n / m) * M ^ m`
  have hbound : ∀ n, linftyNorm (K ^ n) ≤ A ^ (n / m) * M ^ m := by
    intro n
    have hn : K ^ n = (K ^ m) ^ (n / m) * K ^ (n % m) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [hn]
    refine (linftyNorm_mul_le _ _).trans (mul_le_mul' (linftyNorm_pow_le _ _) ?_)
    calc linftyNorm (K ^ (n % m)) ≤ linftyNorm K ^ (n % m) := linftyNorm_pow_le K _
      _ ≤ M ^ (n % m) := by gcongr; exact le_max_right _ _
      _ ≤ M ^ m := pow_le_pow_right₀ hM1 (Nat.mod_lt _ (by omega)).le
  rcases eq_or_ne A 0 with hA0 | hA0
  · refine limsup_le_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨m, fun n hn => ?_⟩)
    have hq : n / m ≠ 0 := (Nat.div_pos hn (by omega)).ne'
    have h0 : linftyNorm (K ^ n) = 0 := by
      have := hbound n
      rwa [hA0, zero_pow hq, zero_mul, nonpos_iff_eq_zero] at this
    have hnpos : (0 : ℝ) < 1 / (n : ℝ) := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    rw [h0, ENNReal.zero_rpow_of_pos hnpos]
    exact zero_le
  set D := max 1 A⁻¹ with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDtop : D ≠ ⊤ := max_ne_top ENNReal.one_ne_top (ENNReal.inv_ne_top.2 hA0)
  set E := M ^ m * D with hE
  have hE0 : E ≠ 0 := mul_ne_zero (pow_ne_zero _ (zero_lt_one.trans_le hM1).ne')
    (zero_lt_one.trans_le hD1).ne'
  have hEtop : E ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hMtop) hDtop
  have hlim : Tendsto (fun n : ℕ => A ^ (1 / (m : ℝ)) * E ^ (1 / (n : ℝ))) atTop
      (𝓝 (A ^ (1 / (m : ℝ)))) := by
    have h := ENNReal.Tendsto.const_mul (ENNReal.tendsto_rpow_one_div_nat hE0 hEtop)
      (Or.inl one_ne_zero) (a := A ^ (1 / (m : ℝ)))
    rwa [mul_one] at h
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup (eventually_atTop.2 ⟨1, fun n hn => ?_⟩) (by isBoundedDefault)
    (by isBoundedDefault)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set q := n / m with hq
  have hqm : q * m ≤ n := Nat.div_mul_le_self n m
  have hqm' : n < (q + 1) * m := by
    have := Nat.lt_div_mul_add (a := n) (b := m) (by omega)
    rw [hq]; nlinarith [Nat.div_add_mod n m, Nat.mod_lt n (show m > 0 by omega)]
  -- `A ^ (q / n) ≤ A ^ (1 / m) * D ^ (1 / n)`
  have hAq : (A ^ q) ^ (1 / (n : ℝ)) ≤ A ^ (1 / (m : ℝ)) * D ^ (1 / (n : ℝ)) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    rcases le_total 1 A with h1A | hA1
    · refine (ENNReal.rpow_le_rpow_of_exponent_le h1A ?_).trans
        (le_mul_of_one_le_right zero_le (ENNReal.one_le_rpow hD1 (by positivity)))
      rw [mul_one_div, div_le_div_iff₀ hnR hmR]
      have : ((q * m : ℕ) : ℝ) ≤ n := by exact_mod_cast hqm
      push_cast at this
      linarith
    · have hexp : 1 / (m : ℝ) - 1 / (n : ℝ) ≤ (q : ℝ) * (1 / (n : ℝ)) := by
        have h2 : (n : ℝ) < ((q : ℝ) + 1) * m := by exact_mod_cast hqm'
        rw [div_sub_div _ _ hmR.ne' hnR.ne', mul_one_div, div_le_div_iff₀ (by positivity) hnR]
        nlinarith
      calc A ^ ((q : ℝ) * (1 / (n : ℝ))) ≤ A ^ (1 / (m : ℝ) - 1 / (n : ℝ)) :=
            ENNReal.rpow_le_rpow_of_exponent_ge hA1 hexp
        _ = A ^ (1 / (m : ℝ)) * A⁻¹ ^ (1 / (n : ℝ)) := by
            rw [ENNReal.rpow_sub _ _ hA0 hAtop, div_eq_mul_inv, ENNReal.inv_rpow]
        _ ≤ A ^ (1 / (m : ℝ)) * D ^ (1 / (n : ℝ)) := by
            gcongr
            exact le_max_right _ _
  calc linftyNorm (K ^ n) ^ (1 / (n : ℝ)) ≤ (A ^ q * M ^ m) ^ (1 / (n : ℝ)) :=
        ENNReal.rpow_le_rpow (hbound n) (by positivity)
    _ = (A ^ q) ^ (1 / (n : ℝ)) * (M ^ m) ^ (1 / (n : ℝ)) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ A ^ (1 / (m : ℝ)) * D ^ (1 / (n : ℝ)) * (M ^ m) ^ (1 / (n : ℝ)) := by gcongr
    _ = A ^ (1 / (m : ℝ)) * E ^ (1 / (n : ℝ)) := by
        rw [hE, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        ring

/-- **Fekete's lemma for the norms of the powers**: where `‖K‖_∞ < ∞`, `‖K ^ n‖_∞ ^ (1 / n)`
converges to `linftySpectralRadius K`. -/
theorem tendsto_linftyNorm_pow_rpow {K : NonnegKernel ι} (hK : linftyNorm K ≠ ⊤) :
    Tendsto (fun n : ℕ => linftyNorm (K ^ n) ^ (1 / (n : ℝ))) atTop
      (𝓝 (linftySpectralRadius K)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ (by isBoundedDefault) (by isBoundedDefault)
  · exact le_liminf_of_le (by isBoundedDefault)
      (eventually_atTop.2 ⟨1, fun n hn => linftySpectralRadius_le_of_pos K hn⟩)
  · refine le_iInf fun m => ?_
    have h := limsup_linftyNorm_pow_rpow_le hK (m := m + 1) (by omega)
    push_cast at h
    exact h

/-- **Where `K` acts on bounded functions the two radii agree**: if `‖K‖_∞ < ∞`, then the bounded
spectral radius is the `ℓ∞` spectral radius. -/
theorem boundedSpectralRadius_eq_linftySpectralRadius {K : NonnegKernel ι}
    (hK : linftyNorm K ≠ ⊤) : boundedSpectralRadius K = linftySpectralRadius K := by
  rw [boundedSpectralRadius, if_neg hK]

theorem boundedSpectralRadius_eq_top {K : NonnegKernel ι} (hK : linftyNorm K = ⊤) :
    boundedSpectralRadius K = ⊤ := by
  rw [boundedSpectralRadius, if_pos hK]

/-- **The `ℓ∞` spectral radius is at most the bounded spectral radius**, for every kernel. -/
theorem linftySpectralRadius_le_boundedSpectralRadius (K : NonnegKernel ι) :
    linftySpectralRadius K ≤ boundedSpectralRadius K := by
  by_cases hK : linftyNorm K = ⊤
  · rw [boundedSpectralRadius_eq_top hK]; exact le_top
  · rw [boundedSpectralRadius_eq_linftySpectralRadius hK]

/-- The row growth rate is at most the bounded spectral radius. -/
theorem rowGrowthRate_le_boundedSpectralRadius (K : NonnegKernel ι) (i : ι) :
    rowGrowthRate K i ≤ boundedSpectralRadius K := by
  by_cases hK : linftyNorm K = ⊤
  · rw [boundedSpectralRadius_eq_top hK]; exact le_top
  rw [boundedSpectralRadius_eq_linftySpectralRadius hK,
    ← (tendsto_linftyNorm_pow_rpow hK).limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun n =>
    ENNReal.rpow_le_rpow (pow_smul_one_le_linftyNorm K n i) (by positivity))
    (by isBoundedDefault) (by isBoundedDefault)

/-- Iterating `ρ • u ≤ K • u`. -/
theorem pow_smul_le_pow_smul_of_le_smul {K : NonnegKernel ι} {u : ι → ℝ≥0∞} {ρ : ℝ≥0∞}
    (h : ρ • u ≤ K • u) (n : ℕ) : ρ ^ n • u ≤ K ^ n • u := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ρ ^ (n + 1) • u = ρ ^ n • (ρ • u) := by rw [pow_succ, mul_smul]
      _ ≤ ρ ^ n • (K • u) := fun j => by
          simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact h j
      _ = K • (ρ ^ n • u) := (smul_comm _ _ _).symm
      _ ≤ K • (K ^ n • u) := smul_mono_right K ih
      _ = K ^ (n + 1) • u := ((pow_succ_smul K n u).2).symm

/-- **The bounded Collatz–Wielandt number is at most the lower row growth rate** (Maillard–Tough Thm
2.11). -/
theorem boundedCollatzWielandt_le_lowerRowGrowthRate (K : NonnegKernel ι) (i : ι) :
    boundedCollatzWielandt K i ≤ lowerRowGrowthRate K i := by
  refine boundedCollatzWielandt_le fun ρ u hu hui h => ?_
  set U := ⨆ j, u j with hU
  have hU0 : U ≠ 0 := fun h0 => hui (le_antisymm ((le_iSup u i).trans h0.le) zero_le)
  have hc0 : u i / U ≠ 0 := ENNReal.div_ne_zero.2 ⟨hui, hu⟩
  have hctop : u i / U ≠ ⊤ := ENNReal.div_ne_top (ne_top_of_le_ne_top hu (le_iSup u i)) hU0
  have hbound : ∀ n, u i / U * ρ ^ n ≤ (K ^ n • fun _ => (1 : ℝ≥0∞)) i := by
    intro n
    have h1 : ρ ^ n * u i ≤ (K ^ n • u) i := by
      simpa using pow_smul_le_pow_smul_of_le_smul h n i
    have h2 : (K ^ n • u) i ≤ (K ^ n • fun _ => U) i :=
      smul_mono_right _ (fun j => le_iSup u j) i
    have h3 : (K ^ n • fun _ => U) i = (K ^ n • fun _ => (1 : ℝ≥0∞)) i * U := by
      rw [smul_apply, smul_apply, ← ENNReal.tsum_mul_right]
      simp
    calc u i / U * ρ ^ n = ρ ^ n * u i * U⁻¹ := by rw [ENNReal.div_eq_inv_mul]; ring
      _ ≤ (K ^ n • fun _ => (1 : ℝ≥0∞)) i * U * U⁻¹ :=
          mul_le_mul_left ((h1.trans h2).trans h3.le) _
      _ = (K ^ n • fun _ => (1 : ℝ≥0∞)) i := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hU0 hu, mul_one]
  rw [← (ENNReal.tendsto_mul_pow_rpow_one_div hc0 hctop ρ).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n =>
    ENNReal.rpow_le_rpow (hbound n) (by positivity)) (by isBoundedDefault) (by isBoundedDefault)

/-! ## Monotonicity, scaling, values -/

theorem mul_le_mul_of_le {K K' L L' : NonnegKernel ι} (hK : K ≤ L) (hK' : K' ≤ L') :
    K * K' ≤ L * L' := fun i k => by
  rw [mul_apply, mul_apply]
  exact ENNReal.tsum_le_tsum fun j => mul_le_mul' (hK i j) (hK' j k)

theorem pow_le_pow_of_le {K L : NonnegKernel ι} (h : K ≤ L) (n : ℕ) : K ^ n ≤ L ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact mul_le_mul_of_le ih h

theorem rowGrowthRate_mono {K L : NonnegKernel ι} (h : K ≤ L) (i : ι) :
    rowGrowthRate K i ≤ rowGrowthRate L i :=
  limsup_le_limsup (Eventually.of_forall fun n => ENNReal.rpow_le_rpow
    (smul_mono_left (pow_le_pow_of_le h n) _ i) (by positivity))
    (by isBoundedDefault) (by isBoundedDefault)

theorem lowerRowGrowthRate_mono {K L : NonnegKernel ι} (h : K ≤ L) (i : ι) :
    lowerRowGrowthRate K i ≤ lowerRowGrowthRate L i :=
  liminf_le_liminf (Eventually.of_forall fun n => ENNReal.rpow_le_rpow
    (smul_mono_left (pow_le_pow_of_le h n) _ i) (by positivity))
    (by isBoundedDefault) (by isBoundedDefault)

theorem convergenceNorm_mono {K L : NonnegKernel ι} (h : K ≤ L) (i : ι) :
    convergenceNorm K i ≤ convergenceNorm L i :=
  limsup_le_limsup (Eventually.of_forall fun n => ENNReal.rpow_le_rpow
    (pow_le_pow_of_le h n i i) (by positivity)) (by isBoundedDefault) (by isBoundedDefault)

theorem linftyNorm_mono {K L : NonnegKernel ι} (h : K ≤ L) : linftyNorm K ≤ linftyNorm L :=
  iSup_le fun i => (ENNReal.tsum_le_tsum fun j => h i j).trans (tsum_le_linftyNorm L i)

theorem linftySpectralRadius_mono {K L : NonnegKernel ι} (h : K ≤ L) :
    linftySpectralRadius K ≤ linftySpectralRadius L :=
  iInf_mono fun n => ENNReal.rpow_le_rpow (linftyNorm_mono (pow_le_pow_of_le h _))
    (by positivity)

theorem boundedSpectralRadius_mono {K L : NonnegKernel ι} (h : K ≤ L) :
    boundedSpectralRadius K ≤ boundedSpectralRadius L := by
  by_cases hL : linftyNorm L = ⊤
  · rw [boundedSpectralRadius_eq_top hL]; exact le_top
  have hK : linftyNorm K ≠ ⊤ := ne_top_of_le_ne_top hL (linftyNorm_mono h)
  rw [boundedSpectralRadius_eq_linftySpectralRadius hK,
    boundedSpectralRadius_eq_linftySpectralRadius hL]
  exact linftySpectralRadius_mono h

theorem boundedCollatzWielandt_mono {K L : NonnegKernel ι} (h : K ≤ L) (i : ι) :
    boundedCollatzWielandt K i ≤ boundedCollatzWielandt L i :=
  boundedCollatzWielandt_le fun _ _ hu hui h' =>
    le_boundedCollatzWielandt hu hui (h'.trans (smul_mono_left h _))

theorem smul_pow_smul_one (K : NonnegKernel ι) (c : ℝ≥0∞) (n : ℕ) (i : ι) :
    ((c • K) ^ n • fun _ => (1 : ℝ≥0∞)) i = c ^ n * (K ^ n • fun _ => (1 : ℝ≥0∞)) i := by
  rw [smul_pow, smul_assoc, Pi.smul_apply, smul_eq_mul]

/-- Scaling the kernel by a finite `c` scales the row growth rate. -/
theorem rowGrowthRate_smul (K : NonnegKernel ι) {c : ℝ≥0∞} (hc : c ≠ ⊤) (i : ι) :
    rowGrowthRate (c • K) i = c * rowGrowthRate K i := by
  rw [rowGrowthRate, rowGrowthRate, ← ENNReal.limsup_const_mul_of_ne_top hc]
  refine limsup_congr (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  rw [smul_pow_smul_one, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
    ENNReal.pow_rpow_inv_natCast (by omega)]

/-- Scaling the kernel by a finite `c` scales the convergence norm. -/
theorem convergenceNorm_smul (K : NonnegKernel ι) {c : ℝ≥0∞} (hc : c ≠ ⊤) (i : ι) :
    convergenceNorm (c • K) i = c * convergenceNorm K i := by
  rw [convergenceNorm, convergenceNorm, ← ENNReal.limsup_const_mul_of_ne_top hc]
  refine limsup_congr (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  rw [smul_pow, smul_kernel_apply, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
    ENNReal.pow_rpow_inv_natCast (by omega)]

theorem rowGrowthRate_zero (i : ι) : rowGrowthRate (0 : NonnegKernel ι) i = 0 := by
  refine le_antisymm (limsup_le_of_le (by isBoundedDefault)
    (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)) zero_le
  have hnpos : (0 : ℝ) < 1 / (n : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  rw [zero_pow (by omega), zero_smul, Pi.zero_apply, ENNReal.zero_rpow_of_pos hnpos]

theorem rowGrowthRate_one (i : ι) : rowGrowthRate (1 : NonnegKernel ι) i = 1 := by
  rw [rowGrowthRate]
  simp

theorem lowerRowGrowthRate_zero (i : ι) : lowerRowGrowthRate (0 : NonnegKernel ι) i = 0 :=
  le_antisymm ((lowerRowGrowthRate_le_rowGrowthRate _ i).trans (rowGrowthRate_zero i).le) zero_le

theorem lowerRowGrowthRate_one (i : ι) : lowerRowGrowthRate (1 : NonnegKernel ι) i = 1 := by
  rw [lowerRowGrowthRate]
  simp

/-- Scaling the kernel by a finite `c` scales the lower row growth rate. -/
theorem lowerRowGrowthRate_smul (K : NonnegKernel ι) {c : ℝ≥0∞} (hc : c ≠ ⊤) (i : ι) :
    lowerRowGrowthRate (c • K) i = c * lowerRowGrowthRate K i := by
  have h := Monotone.map_liminf_of_continuousAt (F := atTop) (f := fun x : ℝ≥0∞ => c * x)
    (fun a b hab => by dsimp only; gcongr)
    (fun n : ℕ => ((K ^ n • fun _ => (1 : ℝ≥0∞)) i) ^ (1 / (n : ℝ)))
    (ENNReal.continuous_const_mul hc).continuousAt (by isBoundedDefault) (by isBoundedDefault)
  rw [lowerRowGrowthRate, lowerRowGrowthRate, h]
  refine liminf_congr (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  rw [Function.comp_apply, smul_pow_smul_one, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    one_div, ENNReal.pow_rpow_inv_natCast (by omega)]

/-- Scaling the kernel by `c ∉ {0, ∞}` scales the bounded Collatz–Wielandt number. -/
theorem boundedCollatzWielandt_smul (K : NonnegKernel ι) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (i : ι) : boundedCollatzWielandt (c • K) i = c * boundedCollatzWielandt K i := by
  have hcc : c * c⁻¹ = 1 := ENNReal.mul_inv_cancel hc0 hc
  have hcc' : c⁻¹ * c = 1 := ENNReal.inv_mul_cancel hc0 hc
  refine le_antisymm (boundedCollatzWielandt_le fun ρ u hu hui h => ?_) ?_
  · have h' : (c⁻¹ * ρ) • u ≤ K • u := fun j => by
      have hj := h j
      rw [smul_assoc, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hj
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
      calc c⁻¹ * (ρ * u j) ≤ c⁻¹ * (c * (K • u) j) := by gcongr
        _ = (K • u) j := by rw [← mul_assoc, hcc', one_mul]
    calc ρ = c * (c⁻¹ * ρ) := by rw [← mul_assoc, hcc, one_mul]
      _ ≤ c * boundedCollatzWielandt K i := by gcongr; exact le_boundedCollatzWielandt hu hui h'
  · have h2 : boundedCollatzWielandt K i ≤ c⁻¹ * boundedCollatzWielandt (c • K) i :=
      boundedCollatzWielandt_le fun ρ u hu hui h => by
        have h' : (c * ρ) • u ≤ (c • K) • u := fun j => by
          have hj := h j
          rw [Pi.smul_apply, smul_eq_mul] at hj
          rw [smul_assoc, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
          gcongr
        calc ρ = c⁻¹ * (c * ρ) := by rw [← mul_assoc, hcc', one_mul]
          _ ≤ c⁻¹ * boundedCollatzWielandt (c • K) i := by
              gcongr; exact le_boundedCollatzWielandt hu hui h'
    calc c * boundedCollatzWielandt K i ≤ c * (c⁻¹ * boundedCollatzWielandt (c • K) i) := by
          gcongr
      _ = boundedCollatzWielandt (c • K) i := by rw [← mul_assoc, hcc, one_mul]

theorem convergenceNorm_zero (i : ι) : convergenceNorm (0 : NonnegKernel ι) i = 0 := by
  refine le_antisymm ((convergenceNorm_le_rowGrowthRate _ i).trans (rowGrowthRate_zero i).le)
    zero_le

theorem convergenceNorm_one (i : ι) : convergenceNorm (1 : NonnegKernel ι) i = 1 := by
  rw [convergenceNorm]
  simp

theorem boundedSpectralRadius_zero : boundedSpectralRadius (0 : NonnegKernel ι) = 0 := by
  have h0 : linftyNorm (0 : NonnegKernel ι) = 0 := by simp [linftyNorm]
  rw [boundedSpectralRadius_eq_linftySpectralRadius (by rw [h0]; exact ENNReal.zero_ne_top)]
  exact le_antisymm ((linftySpectralRadius_le_linftyNorm _).trans h0.le) zero_le

theorem boundedCollatzWielandt_one (i : ι) : boundedCollatzWielandt (1 : NonnegKernel ι) i = 1 := by
  refine le_antisymm (boundedCollatzWielandt_le fun ρ u hu hui h => ?_)
    (le_boundedCollatzWielandt (u := fun _ => 1)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun _ => le_rfl)) one_ne_zero (by simp))
  have hi := h i
  rw [one_smul, Pi.smul_apply, smul_eq_mul] at hi
  have huitop : u i ≠ ⊤ := ne_top_of_le_ne_top hu (le_iSup u i)
  exact (ENNReal.mul_le_mul_iff_left hui huitop).1 (by rw [one_mul]; exact hi)

theorem boundedCollatzWielandt_zero (i : ι) :
    boundedCollatzWielandt (0 : NonnegKernel ι) i = 0 := by
  refine le_antisymm (boundedCollatzWielandt_le fun ρ u hu hui h => ?_) zero_le
  have hi := h i
  rw [zero_smul, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, nonpos_iff_eq_zero,
    mul_eq_zero] at hi
  rcases hi with h0 | h0
  · exact h0.le
  · exact absurd h0 hui

end NonnegKernel
