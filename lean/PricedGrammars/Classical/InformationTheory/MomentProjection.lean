/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing

/-!
# The moment-matching projection onto an exponential family: the Pythagorean identity

Fix a strictly positive reference table `q` on an index type `ι` and a statistic
`T : ι → (κ → ℝ)` with finitely many coordinates. The exponential family of `(q, T)` is the set
of laws `p_θ(i) = e^{⟨θ, T i⟩}·q i / Z(θ)`, `θ ∈ κ → ℝ`, at the parameters where the normaliser
`Z(θ) = Σ_i e^{⟨θ, T i⟩}·q i` converges. For a law `μ` under which `T` has a finite mean, a
member `p_{θ*}` whose mean of `T` is the mean of `T` under `μ` (the moment-matching, or `m`-,
projection of `μ`) satisfies, for every member `p_θ`,

`KL(μ ‖ p_θ) = KL(μ ‖ p_{θ*}) + KL(p_{θ*} ‖ p_θ)` in `[0, ∞]`,

so `p_{θ*}` is the member closest to `μ` in relative entropy and, when `KL(μ ‖ p_{θ*})` is
finite, the only member at that divergence. The identity rests on a statement about three
tables that asks no parametrisation: when `ln ν − ln p` has the same mean under `μ` and under
`ν` (`ν`, `p` laws, `μ ≥ 0`, each charged only where the next is),
`KL(μ ‖ p) = KL(μ ‖ ν) + KL(ν ‖ p)`.

## Main definitions

* `InformationTheory.expFamilyNormalizer q T θ` — the normaliser `Σ_i e^{⟨θ, T i⟩}·q i`.
* `InformationTheory.expFamilyLaw q T θ` — the member `e^{⟨θ, T i⟩}·q i / Z(θ)`.

## Main results

* `InformationTheory.discDiv_eq_add_of_tsum_mul_log_eq` — **the Pythagorean identity along a
  log-ratio**: for laws `ν, p ≥ 0` and a table `μ ≥ 0` (no normalisation asked of it), with `μ`
  charged only where `ν` is and `ν` only where `p` is, and `μ·(ln ν − ln p)` and
  `ν·(ln ν − ln p)` summable to the same sum, `KL(μ ‖ p) = KL(μ ‖ ν) + KL(ν ‖ p)`;
  `InformationTheory.discDiv_eq_add_of_tsum_mul_log_eq_of_pos` is the case `p > 0`.
* `InformationTheory.discDiv_expFamilyLaw_eq_add` — **the Pythagorean identity of the
  moment-matching projection**: for a strictly positive reference, two parameters of convergent
  normaliser, and a law `μ` with finite means of `T` equal to the means of `T` under `p_{θ*}`,
  `KL(μ ‖ p_θ) = KL(μ ‖ p_{θ*}) + KL(p_{θ*} ‖ p_θ)`.
* `InformationTheory.discDiv_expFamilyLaw_le` — under the same hypotheses
  `KL(μ ‖ p_{θ*}) ≤ KL(μ ‖ p_θ)`.
* `InformationTheory.expFamilyLaw_eq_of_discDiv_eq` — under the same hypotheses, a member at the
  same finite divergence from `μ` as `p_{θ*}` is `p_{θ*}` (uniqueness of the projection).
* `InformationTheory.hasSum_expFamilyLaw`, `InformationTheory.expFamilyLaw_pos`,
  `InformationTheory.expFamilyNormalizer_pos` — a member at a parameter of convergent normaliser
  is a strictly positive law (nonempty index type, strictly positive reference).
* `InformationTheory.log_expFamilyLaw_sub_log` — the log-ratio of two members is affine in `T`;
  `InformationTheory.hasSum_mul_sum_mul_add` — the mean of an affine function of `T`;
  `InformationTheory.discDiv_ofReal` — the divergence of two nonnegative real tables as the sum
  of the integrand.

## Modeling decisions

* **Laws are real functions** `ι → ℝ`, nonnegative with `HasSum · 1`; no countability is
  assumed (summable real families have countable support). Means are real `tsum`s carried with
  their summability, so no junk value of `tsum` is read.
* **The divergence** is `InformationTheory.discDiv` of the tables `ENNReal.ofReal ∘ μ` and
  `ENNReal.ofReal ∘ p`, the relative entropy in `[0, ∞]` on the nonnegative integrand
  `a·ln(a/b) − a + b`.
* **The parameter space is `κ → ℝ`** with `κ` finite, and the pairing is
  `⟨θ, T i⟩ = Σ_k θ k · T i k`; a family with finitely many sufficient statistics is the
  case `κ = Fin d`.
* **The moment-matching hypothesis** is stated as `HasSum (fun i => p_{θ*} i · T i k) (m k)` at the
  means `m k = Σ_i μ i · T i k` of `μ`, one coordinate at a time; it carries the finiteness of
  the means of `T` under `p_{θ*}`.
* **The reference is strictly positive.** Points of zero reference mass carry zero mass under
  every member, and a law charging one is at divergence `⊤` from every member, so removing them
  from the index type first loses nothing; the strict positivity makes every member strictly
  positive.

## Scope

* The existence of a moment-matching parameter `θ*` is not claimed: the theorems assume one. No
  convexity or differentiability of `ln Z` is proved here.
* The identity holds in `[0, ∞]`: `KL(μ ‖ p_{θ*})` may be `⊤`, in which case it says only that both
  sides are `⊤`; the uniqueness statement asks it finite.
* The normaliser must converge at both parameters used, and the means of `T` must be finite
  under `μ` (and under `p_{θ*}`, which the matching hypothesis carries).
* Only finitely many sufficient statistics; families on a general measurable space are not
  treated.

## References

* I. Csiszár, *I-divergence geometry of probability distributions and minimization problems*,
  Ann. Probab. 3 (1975), 146–158.
* S. Amari and H. Nagaoka, *Methods of Information Geometry*, AMS, 2000, §3.4 (the Pythagorean
  relation of the `m`-projection).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, §11.6.

## Tags

exponential family, moment matching, m-projection, relative entropy, Pythagorean identity
-/

@[expose] public section

open scoped ENNReal

namespace InformationTheory

variable {ι : Type*}

/-- The divergence of two real tables read through `ENNReal.ofReal`, at nonnegative entries, is the
sum of the integrand on the real entries. -/
theorem discDiv_ofReal {μ p : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hp : ∀ i, 0 ≤ p i) :
    discDiv (fun i => ENNReal.ofReal (μ i)) (fun i => ENNReal.ofReal (p i)) =
      ∑' i, klTerm (μ i) (p i) := by
  unfold discDiv
  exact tsum_congr fun i => by rw [ENNReal.toReal_ofReal (hμ i), ENNReal.toReal_ofReal (hp i)]

/-- **The Pythagorean identity along a log-ratio, against a strictly positive law.** For a law
`p > 0`, a law `ν ≥ 0` and a table `μ ≥ 0` charged only where `ν` is, such that the log-ratio
`ln ν − ln p` is summable against `μ` and against `ν` with the same sum,
`KL(μ ‖ p) = KL(μ ‖ ν) + KL(ν ‖ p)` in `[0, ∞]`. -/
theorem discDiv_eq_add_of_tsum_mul_log_eq_of_pos {μ ν p : ι → ℝ} (hμ0 : ∀ i, 0 ≤ μ i)
    (hν0 : ∀ i, 0 ≤ ν i) (hν : HasSum ν 1) (hp0 : ∀ i, 0 < p i) (hp : HasSum p 1)
    (hμν : ∀ i, 0 < μ i → 0 < ν i)
    (hμL : Summable fun i => μ i * (Real.log (ν i) - Real.log (p i)))
    (hνL : Summable fun i => ν i * (Real.log (ν i) - Real.log (p i)))
    (heq : ∑' i, μ i * (Real.log (ν i) - Real.log (p i)) =
      ∑' i, ν i * (Real.log (ν i) - Real.log (p i))) :
    discDiv (fun i => ENNReal.ofReal (μ i)) (fun i => ENNReal.ofReal (p i)) =
      discDiv (fun i => ENNReal.ofReal (μ i)) (fun i => ENNReal.ofReal (ν i)) +
        discDiv (fun i => ENNReal.ofReal (ν i)) (fun i => ENNReal.ofReal (p i)) := by
  set L : ι → ℝ := fun i => Real.log (ν i) - Real.log (p i) with hLdef
  -- the mean of the log-ratio under `ν` is nonnegative: it is the real divergence of `ν` from `p`
  have hterm : ∀ i, 0 ≤ ν i * L i - ν i + p i := fun i => by
    rcases (hν0 i).eq_or_lt with h | h
    · rw [← h, zero_mul, sub_zero, zero_add]
      exact (hp0 i).le
    · have := klReal_nonneg h.le (hp0 i)
      rwa [Real.log_div h.ne' (hp0 i).ne'] at this
  have hsumterm : HasSum (fun i => ν i * L i - ν i + p i)
      (∑' i, ν i * L i - 1 + 1) := (hνL.hasSum.sub hν).add hp
  have hS : 0 ≤ ∑' i, ν i * L i := by
    have := hsumterm.nonneg hterm
    linarith
  have hνs : ∑' i, ν i = 1 := hν.tsum_eq
  have h1 := tsum_klTerm_eq_add (x := μ) (y := p) (z := ν) (L := L) hμ0 hp0 hp
    hν0 hν.summable hνs.le hμν (fun i _ => rfl) hμL (heq ▸ hS)
  have h2 := tsum_klTerm_eq_add (x := ν) (y := p) (z := ν) (L := L) hν0 hp0 hp
    hν0 hν.summable hνs.le (fun i h => h) (fun i _ => rfl) hνL hS
  rw [hνs, sub_self, ENNReal.ofReal_zero, add_zero] at h1 h2
  rw [discDiv_ofReal hμ0 (fun i => (hp0 i).le), discDiv_ofReal hμ0 hν0,
    discDiv_ofReal hν0 (fun i => (hp0 i).le), h1, h2,
    tsum_congr fun i => klTerm_self_eq_zero (hν0 i), tsum_zero, zero_add, heq]

/-- **The Pythagorean identity along a log-ratio.** For laws `ν ≥ 0`, `p ≥ 0` and a table `μ ≥ 0`
with `μ` charged only where `ν` is and `ν` only where `p` is, such that the log-ratio
`ln ν − ln p` is summable against `μ` and against `ν` with the same sum,
`KL(μ ‖ p) = KL(μ ‖ ν) + KL(ν ‖ p)` in `[0, ∞]`. -/
theorem discDiv_eq_add_of_tsum_mul_log_eq {μ ν p : ι → ℝ} (hμ0 : ∀ i, 0 ≤ μ i)
    (hν0 : ∀ i, 0 ≤ ν i) (hν : HasSum ν 1) (hp0 : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    (hμν : ∀ i, 0 < μ i → 0 < ν i) (hνp : ∀ i, 0 < ν i → 0 < p i)
    (hμL : Summable fun i => μ i * (Real.log (ν i) - Real.log (p i)))
    (hνL : Summable fun i => ν i * (Real.log (ν i) - Real.log (p i)))
    (heq : ∑' i, μ i * (Real.log (ν i) - Real.log (p i)) =
      ∑' i, ν i * (Real.log (ν i) - Real.log (p i))) :
    discDiv (fun i => ENNReal.ofReal (μ i)) (fun i => ENNReal.ofReal (p i)) =
      discDiv (fun i => ENNReal.ofReal (μ i)) (fun i => ENNReal.ofReal (ν i)) +
        discDiv (fun i => ENNReal.ofReal (ν i)) (fun i => ENNReal.ofReal (p i)) := by
  set S : Set ι := {i | 0 < p i} with hSdef
  have hpS : ∀ i, i ∉ S → p i = 0 := fun i hi => le_antisymm (not_lt.1 hi) (hp0 i)
  have hνS : ∀ i, i ∉ S → ν i = 0 := fun i hi =>
    le_antisymm (not_lt.1 fun h => hi (hνp i h)) (hν0 i)
  have hμS : ∀ i, i ∉ S → μ i = 0 := fun i hi =>
    le_antisymm (not_lt.1 fun h => hi (hνp i (hμν i h))) (hμ0 i)
  -- every divergence and every series below lives on `S`
  have hres : ∀ a b : ι → ℝ, (∀ i, i ∉ S → a i = 0) → (∀ i, i ∉ S → b i = 0) →
      discDiv (fun i => ENNReal.ofReal (a i)) (fun i => ENNReal.ofReal (b i)) =
        discDiv (fun i : S => ENNReal.ofReal (a i)) (fun i : S => ENNReal.ofReal (b i)) := by
    intro a b haS hbS
    unfold discDiv
    refine (tsum_subtype_eq_of_support_subset fun i hi => ?_).symm
    by_contra hiS
    apply hi
    beta_reduce
    rw [haS i hiS, hbS i hiS, ENNReal.ofReal_zero, ENNReal.toReal_zero]
    exact klTerm_self_eq_zero le_rfl
  have hsupp : ∀ f : ι → ℝ, (∀ i, i ∉ S → f i = 0) → Function.support f ⊆ S :=
    fun f hf i hi => by_contra fun h => hi (hf i h)
  have hsumS : ∀ f : ι → ℝ, (∀ i, i ∉ S → f i = 0) → ∀ a, HasSum f a →
      HasSum (fun i : S => f i) a := fun f hf a h =>
    (hasSum_subtype_iff_of_support_subset (hsupp f hf)).2 h
  have hμLS : ∀ i, i ∉ S → μ i * (Real.log (ν i) - Real.log (p i)) = 0 := fun i hi => by
    rw [hμS i hi, zero_mul]
  have hνLS : ∀ i, i ∉ S → ν i * (Real.log (ν i) - Real.log (p i)) = 0 := fun i hi => by
    rw [hνS i hi, zero_mul]
  rw [hres μ p hμS hpS, hres μ ν hμS hνS, hres ν p hνS hpS]
  exact discDiv_eq_add_of_tsum_mul_log_eq_of_pos (fun i => hμ0 i) (fun i => hν0 i)
    (hsumS ν hνS 1 hν) (fun i => i.2) (hsumS p hpS 1 hp) (fun i => hμν i)
    (hsumS _ hμLS _ hμL.hasSum).summable (hsumS _ hνLS _ hνL.hasSum).summable
    ((hsumS _ hμLS _ hμL.hasSum).tsum_eq.trans (heq.trans (hsumS _ hνLS _ hνL.hasSum).tsum_eq.symm))

variable {κ : Type*} [Fintype κ]

/-- **The normaliser of the exponential family** of a reference table `q` and a statistic `T` at
the parameter `θ`: `Z(θ) = Σ_i e^{⟨θ, T i⟩}·q i` (the real `tsum`, `0` where it diverges). -/
noncomputable def expFamilyNormalizer (q : ι → ℝ) (T : ι → κ → ℝ) (θ : κ → ℝ) : ℝ :=
  ∑' i, Real.exp (∑ k, θ k * T i k) * q i

/-- **The member of the exponential family** of `(q, T)` at the parameter `θ`: the law
`e^{⟨θ, T i⟩}·q i / Z(θ)`. JUNK VALUE: `0` where `Z(θ) = 0` or its series diverges. -/
noncomputable def expFamilyLaw (q : ι → ℝ) (T : ι → κ → ℝ) (θ : κ → ℝ) (i : ι) : ℝ :=
  Real.exp (∑ k, θ k * T i k) * q i / expFamilyNormalizer q T θ

/-- The normaliser at a parameter of convergence is positive (strictly positive reference,
nonempty index type). -/
theorem expFamilyNormalizer_pos [Nonempty ι] {q : ι → ℝ} (hq : ∀ i, 0 < q i) (T : ι → κ → ℝ)
    {θ : κ → ℝ} (hZ : Summable fun i => Real.exp (∑ k, θ k * T i k) * q i) :
    0 < expFamilyNormalizer q T θ :=
  hZ.tsum_pos (fun i => (mul_pos (Real.exp_pos _) (hq i)).le) (Classical.arbitrary ι)
    (mul_pos (Real.exp_pos _) (hq _))

/-- A member at a parameter of convergence is strictly positive. Here the reference `q` is strictly
positive. -/
theorem expFamilyLaw_pos [Nonempty ι] {q : ι → ℝ} (hq : ∀ i, 0 < q i) (T : ι → κ → ℝ)
    {θ : κ → ℝ} (hZ : Summable fun i => Real.exp (∑ k, θ k * T i k) * q i) (i : ι) :
    0 < expFamilyLaw q T θ i :=
  div_pos (mul_pos (Real.exp_pos _) (hq i)) (expFamilyNormalizer_pos hq T hZ)

/-- A member at a parameter of convergence is a law. Here the reference `q` is strictly positive. -/
theorem hasSum_expFamilyLaw [Nonempty ι] {q : ι → ℝ} (hq : ∀ i, 0 < q i) (T : ι → κ → ℝ)
    {θ : κ → ℝ} (hZ : Summable fun i => Real.exp (∑ k, θ k * T i k) * q i) :
    HasSum (expFamilyLaw q T θ) 1 := by
  have h := hZ.hasSum.div_const (expFamilyNormalizer q T θ)
  rwa [← expFamilyNormalizer, div_self (expFamilyNormalizer_pos hq T hZ).ne'] at h

/-- The log-ratio of two members is affine in the statistic. Here the reference `q` is strictly
positive and both parameters have a convergent normaliser. -/
theorem log_expFamilyLaw_sub_log [Nonempty ι] {q : ι → ℝ} (hq : ∀ i, 0 < q i)
    (T : ι → κ → ℝ) {θ θ' : κ → ℝ}
    (hZ : Summable fun i => Real.exp (∑ k, θ k * T i k) * q i)
    (hZ' : Summable fun i => Real.exp (∑ k, θ' k * T i k) * q i) (i : ι) :
    Real.log (expFamilyLaw q T θ' i) - Real.log (expFamilyLaw q T θ i) =
      ∑ k, (θ' k - θ k) * T i k +
        (Real.log (expFamilyNormalizer q T θ) - Real.log (expFamilyNormalizer q T θ')) := by
  have hZp := expFamilyNormalizer_pos hq T hZ
  have hZp' := expFamilyNormalizer_pos hq T hZ'
  unfold expFamilyLaw
  rw [Real.log_div (mul_pos (Real.exp_pos _) (hq i)).ne' hZp'.ne',
    Real.log_div (mul_pos (Real.exp_pos _) (hq i)).ne' hZp.ne',
    Real.log_mul (Real.exp_pos _).ne' (hq i).ne', Real.log_mul (Real.exp_pos _).ne' (hq i).ne',
    Real.log_exp, Real.log_exp]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- The mean of an affine function `Σ_k d k · T i k + e` of the statistic under a law `μ` with
finite means `m k` of the coordinates of `T` is `Σ_k d k · m k + e`. -/
theorem hasSum_mul_sum_mul_add {μ : ι → ℝ} (hμ : HasSum μ 1) (T : ι → κ → ℝ)
    {m : κ → ℝ} (hm : ∀ k, HasSum (fun i => μ i * T i k) (m k)) (d : κ → ℝ) (e : ℝ) :
    HasSum (fun i => μ i * (∑ k, d k * T i k + e)) (∑ k, d k * m k + e) := by
  have hsum : HasSum (fun i => ∑ k, d k * (μ i * T i k)) (∑ k, d k * m k) :=
    hasSum_sum fun k _ => (hm k).mul_left (d k)
  have h := hsum.add (hμ.mul_left e)
  rw [mul_one] at h
  convert h using 1
  funext i
  rw [mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · ring

/-- **The Pythagorean identity of the moment-matching projection.** Let `q > 0` be a reference
table, `T` a statistic with finitely many coordinates, `θ` and `θ*` two parameters at which the
normaliser converges, and `μ` a law under which every coordinate of `T` has a finite mean `m k`.
If `p_{θ*}` has the same means, `Σ_i p_{θ*}(i)·T i k = m k` for every `k`, then
`KL(μ ‖ p_θ) = KL(μ ‖ p_{θ*}) + KL(p_{θ*} ‖ p_θ)` in `[0, ∞]`. -/
theorem discDiv_expFamilyLaw_eq_add {q : ι → ℝ} (hq : ∀ i, 0 < q i) (T : ι → κ → ℝ)
    {θ θs : κ → ℝ} (hZ : Summable fun i => Real.exp (∑ k, θ k * T i k) * q i)
    (hZs : Summable fun i => Real.exp (∑ k, θs k * T i k) * q i)
    {μ : ι → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ : HasSum μ 1) {m : κ → ℝ}
    (hμT : ∀ k, HasSum (fun i => μ i * T i k) (m k))
    (hmatch : ∀ k, HasSum (fun i => expFamilyLaw q T θs i * T i k) (m k)) :
    discDiv (fun i => ENNReal.ofReal (μ i)) (fun i => ENNReal.ofReal (expFamilyLaw q T θ i)) =
      discDiv (fun i => ENNReal.ofReal (μ i))
          (fun i => ENNReal.ofReal (expFamilyLaw q T θs i)) +
        discDiv (fun i => ENNReal.ofReal (expFamilyLaw q T θs i))
          (fun i => ENNReal.ofReal (expFamilyLaw q T θ i)) := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one (hasSum_empty.unique hμ)
  have hlog := log_expFamilyLaw_sub_log hq T hZ hZs
  set e := Real.log (expFamilyNormalizer q T θ) - Real.log (expFamilyNormalizer q T θs)
  have hA := hasSum_mul_sum_mul_add hμ T hμT (fun k => θs k - θ k) e
  have hB := hasSum_mul_sum_mul_add (hasSum_expFamilyLaw hq T hZs) T hmatch (fun k => θs k - θ k) e
  simp only [← hlog] at hA hB
  exact discDiv_eq_add_of_tsum_mul_log_eq_of_pos hμ0 (fun i => (expFamilyLaw_pos hq T hZs i).le)
    (hasSum_expFamilyLaw hq T hZs) (expFamilyLaw_pos hq T hZ) (hasSum_expFamilyLaw hq T hZ)
    (fun i _ => expFamilyLaw_pos hq T hZs i) hA.summable hB.summable
    (hA.tsum_eq.trans hB.tsum_eq.symm)

/-- **The moment-matching member is the closest member**: `KL(μ ‖ p_{θ*}) ≤ KL(μ ‖ p_θ)` for every
parameter `θ` of convergent normaliser. Here `q` is strictly positive, the normaliser converges at
`θ*`, and `μ` is a law under which every coordinate of `T` has a finite mean, which is also its mean
under `p_{θ*}`. -/
theorem discDiv_expFamilyLaw_le {q : ι → ℝ} (hq : ∀ i, 0 < q i) (T : ι → κ → ℝ)
    {θ θs : κ → ℝ} (hZ : Summable fun i => Real.exp (∑ k, θ k * T i k) * q i)
    (hZs : Summable fun i => Real.exp (∑ k, θs k * T i k) * q i)
    {μ : ι → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ : HasSum μ 1) {m : κ → ℝ}
    (hμT : ∀ k, HasSum (fun i => μ i * T i k) (m k))
    (hmatch : ∀ k, HasSum (fun i => expFamilyLaw q T θs i * T i k) (m k)) :
    discDiv (fun i => ENNReal.ofReal (μ i)) (fun i => ENNReal.ofReal (expFamilyLaw q T θs i)) ≤
      discDiv (fun i => ENNReal.ofReal (μ i)) (fun i => ENNReal.ofReal (expFamilyLaw q T θ i)) :=
  (discDiv_expFamilyLaw_eq_add hq T hZ hZs hμ0 hμ hμT hmatch).symm ▸ le_self_add

/-- **The moment-matching member is the only closest member**: if `KL(μ ‖ p_{θ*})` is finite and a
member `p_θ` is at the same divergence from `μ`, then `p_θ = p_{θ*}`. Here `q` is strictly positive,
the normaliser converges at `θ` and at `θ*`, and `μ` is a law under which every coordinate of `T`
has a finite mean, which is also its mean under `p_{θ*}`. -/
theorem expFamilyLaw_eq_of_discDiv_eq {q : ι → ℝ} (hq : ∀ i, 0 < q i) (T : ι → κ → ℝ)
    {θ θs : κ → ℝ} (hZ : Summable fun i => Real.exp (∑ k, θ k * T i k) * q i)
    (hZs : Summable fun i => Real.exp (∑ k, θs k * T i k) * q i)
    {μ : ι → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ : HasSum μ 1) {m : κ → ℝ}
    (hμT : ∀ k, HasSum (fun i => μ i * T i k) (m k))
    (hmatch : ∀ k, HasSum (fun i => expFamilyLaw q T θs i * T i k) (m k))
    (hfin : discDiv (fun i => ENNReal.ofReal (μ i))
      (fun i => ENNReal.ofReal (expFamilyLaw q T θs i)) ≠ ⊤)
    (heq : discDiv (fun i => ENNReal.ofReal (μ i))
        (fun i => ENNReal.ofReal (expFamilyLaw q T θ i)) =
      discDiv (fun i => ENNReal.ofReal (μ i)) (fun i => ENNReal.ofReal (expFamilyLaw q T θs i))) :
    expFamilyLaw q T θ = expFamilyLaw q T θs := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one (hasSum_empty.unique hμ)
  have h := discDiv_expFamilyLaw_eq_add hq T hZ hZs hμ0 hμ hμT hmatch
  rw [heq] at h
  have h0 := (ENNReal.add_right_inj hfin).1 (h.symm.trans (add_zero _).symm)
  rw [discDiv_ofReal (fun i => (expFamilyLaw_pos hq T hZs i).le)
    (fun i => (expFamilyLaw_pos hq T hZ i).le), ENNReal.tsum_eq_zero] at h0
  funext i
  exact ((klTerm_eq_zero_iff (expFamilyLaw_pos hq T hZs i).le
    (expFamilyLaw_pos hq T hZ i).le).1 (h0 i)).symm

end InformationTheory
