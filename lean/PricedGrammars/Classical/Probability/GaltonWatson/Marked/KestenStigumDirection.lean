/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ManyToOne
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Probability.Independence.Integration
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic
import PricedGrammars.Classical.Probability.GaltonWatson.KestenStigumVariance
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.AdditiveMartingale
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.FixedPointDichotomy
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum
import PricedGrammars.Classical.Probability.SecondMomentOnSet

/-!
# The direction and the variance of Kesten–Stigum's limit at countably many types

For the marked branching process of `MarkedGaltonWatson.markArrayLaw` with countably many types
and offspring counts at most `bd` (`(c R x).degree ≤ bd`), a bounded Perron vector
`M • v = ρ • v` of the mean kernel `M` with `ρ > 1` (`0 < inf v ≤ sup v < ∞`), a Doeblin
condition on `M` and a left eigenvector `Mᵀ • u = ρ • u` normalised by `⟨u, v⟩ = 1`, the
normalised generation `Z_n / ρ ^ n` converges to `W u`, `W` the limit of the additive martingale
`⟨Z_n, v⟩ / ρ ^ n`: tested against every bounded `f ≥ 0`, coordinatewise in particular, almost
surely and in mean square. Under offspring counts at most `bd` and the bounded Perron vector
alone, the variance of `W` is Harris's series.

## Main results

* `MarkedGaltonWatson.ae_tendsto_sum_generation_div`,
  `MarkedGaltonWatson.tendsto_lintegral_sq_sum_generation_div_sub` — under the hypotheses above,
  for every `f ≤ B < ∞`: `⟨Z_n, f⟩ / ρ ^ n → W ⟨u, f⟩` almost surely, and
  `𝔼[(⟨Z_n, f⟩ / ρ ^ n - W ⟨u, f⟩)²] → 0`.
* `MarkedGaltonWatson.ae_tendsto_generationVector_div`,
  `MarkedGaltonWatson.tendsto_lintegral_sq_generationVector_div_sub` — the coordinatewise form:
  almost surely `Z_n(S) / ρ ^ n → W u(S)` at every type `S` simultaneously, and in mean square at
  each type.
* `MarkedGaltonWatson.hasSum_variance_limitProcess_sum_generation_div` — Harris's variance
  formula: under offspring counts at most `bd` and a bounded Perron vector with `ρ > 1` (no Doeblin
  condition), `Var W = ∑_k ρ^{-2(k+1)} ∑_T M ^ k (R₀, T) σ²_T` with
  `σ²_T = 𝔼_T[⟨ξ, v⟩²] - (ρ v_T)²`, the variance of `⟨ξ_T, v⟩`.
* `MarkedGaltonWatson.lintegral_mul_sum_generation_add`,
  `MarkedGaltonWatson.lintegral_sq_sum_generation_add_add` — the branching property `k`
  generations ahead in mean form, and the exact second-moment identity
  `𝔼[(∑_{gen (m+k)} f)²] + 𝔼[∑_{gen m} m²] = 𝔼[(∑_{gen m} m)²] + 𝔼[∑_{gen m} s]` with
  `m = M ^ k • f` and `s` the `k`-step second moment, in `[0, ∞]`, with no moment hypothesis.
* `MarkedGaltonWatson.lintegral_ofReal_sq_sum_generation_add_sub_le` — under offspring counts at
  most `bd` and `f ≤ B < ∞`, the mean square of `∑_{gen (m+k)} f - ∑_{gen m} M ^ k • f` is at most
  `(bd ^ k B)² 𝔼|gen m|`.
* `MarkedGaltonWatson.radius_ne_top_of_degree_le` — bounded offspring counts make the eigenvalue
  of a bounded Perron vector finite, at a nonempty type set.
* `ENNReal.tendsto_nhds_zero_of_forall_le_add`,
  `MeasureTheory.tendsto_lintegral_ofReal_sq_sub_of_tendsto_eLpNorm` — a squeeze `k` steps ahead,
  and `L²` convergence read as mean squares.

## Modeling decisions

* `⟨Z_n, f⟩` is the sum of `f` over the types of the nodes of generation `n`, computed in
  `[0, ∞]`, and the normalised quantities are read as real numbers through `toReal` (they are
  finite under bounded offspring counts). `Z_n(S)` is `MarkedGaltonWatson.generationVector`.
* `W` is `MeasureTheory.Filtration.limitProcess` of the additive martingale of
  `MarkedGaltonWatson.martingale_sum_generation_div`; `ρ`, `v` are the fields of
  `NonnegKernel.BoundedPerronVector`, the Doeblin condition is `NonnegKernel.IsDoeblin`, and `u`
  is any left eigenvector with `⟨u, v⟩ = 1` (unique by
  `NonnegKernel.BoundedPerronVector.eq_of_transpose_smul_eq`, and it exists by
  `NonnegKernel.BoundedPerronVector.exists_transpose_smul_eq`).
* Mean squares are lower integrals of `ENNReal.ofReal` of real squares, so no integrability side
  condition is hidden in a statement.
* The route: `k` generations ahead, `⟨Z_{m+k}, f⟩` is `⟨Z_m, M ^ k f⟩` up to a deviation of mean
  square `O(bd^{2k} ρ^m)`, and `M ^ k f / ρ ^ k` is `v ⟨u, f⟩` up to `C g ^ k B` uniformly
  (`NonnegKernel.BoundedPerronVector.exists_pow_smul_le_add`); the deviations are summable in `m`
  for each `k`, and `k` is then sent to infinity.

## Scope

* The direction is proved for each bounded test function and coordinatewise; convergence in the
  `ℓ¹` norm over the types (the total variation of `Z_n / ρ ^ n - W u`) is not stated here.
* Bounded offspring counts are a hypothesis of every limit statement; the second-moment form of
  the offspring condition is not covered. The direction uses the Doeblin condition (through the
  uniform geometric convergence of `M ^ k / ρ ^ k`); the variance formula does not.
* `ρ > 1` is assumed; the critical and subcritical regimes are not treated here.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963.
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972, chapter V.
* H. Kesten, B. P. Stigum, *A limit theorem for multidimensional Galton–Watson processes*,
  Ann. Math. Statist. 37 (1966).

## Tags

branching process, Kesten–Stigum theorem, Harris's theorem, type direction, Perron vector,
Doeblin condition, countably many types
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace MarkedGaltonWatson

universe u v

variable {V : Type u} {P : V → Type v} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

/-! ### Means and second moments `k` generations ahead -/

/-- A sum over generation `m` of a function of the types is known at time `m`. -/
theorem measurable_filtration_sum_generation [Countable V] (hc : MeasurableChildren c) (m : ℕ)
    (R₀ : V) (h : V → ℝ≥0∞) :
    Measurable[filtration m] fun ω : Sample P => ∑ u ∈ generation c m R₀ ω, h (typeAt R₀ u) :=
  measurable_apply_of_measurableSet_eq (Z := fun _ : Sample P => ()) measurable_const
    (measurableSet_generation_eq hc m R₀)
    (F := fun t (_ : Unit) => ∑ u ∈ t, h (typeAt R₀ u)) fun _ => measurable_const

/-- **The branching property in mean form, `k` generations ahead**: for `g ≥ 0` known at time
`m`, `𝔼[g ∑_{gen (m + k)} f] = 𝔼[g ∑_{gen m} M ^ k • f]`. -/
theorem lintegral_mul_sum_generation_add [Countable V] (hc : MeasurableChildren c) (m k : ℕ)
    (R₀ : V) {g : Sample P → ℝ≥0∞} (hg : Measurable[filtration m] g) (f : V → ℝ≥0∞) :
    ∫⁻ ω, g ω * ∑ w ∈ generation c (m + k) R₀ ω, f (typeAt R₀ w) ∂markArrayLaw μ =
      ∫⁻ ω, g ω * ∑ u ∈ generation c m R₀ ω,
        (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • f) (typeAt R₀ u)
          ∂markArrayLaw μ := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, lintegral_mul_sum_generation_succ μ hc (m + k) R₀
      (hg.mono (filtration.mono (Nat.le_add_right m k)) le_rfl), ih, pow_succ, mul_smul]

/-- The `k`-step mean of a type: `𝔼_T[∑_{gen k} f] = (M ^ k • f)(T)`. Here `M` is the mean kernel
and every `μ R` is a probability law. -/
theorem lintegral_sum_generation_eq_pow_smul [Countable V] (hc : MeasurableChildren c) (k : ℕ)
    (T : V) (f : V → ℝ≥0∞) :
    ∫⁻ ω, ∑ w ∈ generation c k T ω, f (typeAt T w) ∂markArrayLaw μ =
      (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • f) T := by
  have h := lintegral_sum_generation μ hc (f := fun S (_ : P S) => f S)
    (fun _ => measurable_const) k T
  simp only [lintegral_const, measure_univ, mul_one] at h
  exact h

/-- **The second moment `k` generations ahead**: with `m_T = (M ^ k • f)(T)` and
`s_T = 𝔼_T[(∑_{gen k} f)²]`,
`𝔼[(∑_{gen (m + k)} f)²] + 𝔼[∑_{gen m} m²] = 𝔼[(∑_{gen m} m)²] + 𝔼[∑_{gen m} s]`, in `[0, ∞]`, with
no moment hypothesis. Here `M` is the mean kernel and every `μ R` is a probability law. -/
theorem lintegral_sq_sum_generation_add_add [Countable V] (hc : MeasurableChildren c)
    (m k : ℕ) (R₀ : V) (f : V → ℝ≥0∞) :
    ∫⁻ ω, (∑ w ∈ generation c (m + k) R₀ ω, f (typeAt R₀ w)) ^ 2 ∂markArrayLaw μ +
      ∫⁻ ω, ∑ u ∈ generation c m R₀ ω,
        ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • f) (typeAt R₀ u)) ^ 2
          ∂markArrayLaw μ =
    ∫⁻ ω, (∑ u ∈ generation c m R₀ ω,
        (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • f) (typeAt R₀ u)) ^ 2
          ∂markArrayLaw μ +
      ∫⁻ ω, ∑ u ∈ generation c m R₀ ω, ∫⁻ ω', (∑ w ∈ generation c k (typeAt R₀ u) ω',
        f (typeAt (typeAt R₀ u) w)) ^ 2 ∂markArrayLaw μ ∂markArrayLaw μ := by
  classical
  set mk : V → ℝ≥0∞ := MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • f with hmk
  set Y : V → Sample P → ℝ≥0∞ := fun T ω' => ∑ w ∈ generation c k T ω', f (typeAt T w) with hY
  set s2 : V → ℝ≥0∞ := fun T => ∫⁻ ω', Y T ω' ^ 2 ∂markArrayLaw μ with hs2
  have hYm : ∀ T, Measurable (Y T) := fun T => measurable_sum_generation hc k T fun _ =>
    measurable_const
  have hY1 : ∀ T, ∫⁻ ω', Y T ω' ∂markArrayLaw μ = mk T := fun T =>
    lintegral_sum_generation_eq_pow_smul μ hc k T f
  set F : Finset (Address V) → ({u : Address V | u.length = m} → Sample P) → ℝ≥0∞ :=
    fun t η => (∑ u ∈ t, if h : u.length = m then Y (typeAt R₀ u) (η ⟨u, h⟩) else 0) ^ 2
    with hF
  have hFm : ∀ t, Measurable (F t) := fun t => (Finset.measurable_sum t fun u _ => by
    by_cases h : u.length = m
    · simp only [h, dite_true]
      exact (hYm _).comp (measurable_pi_apply _)
    · simp only [h, dite_false]
      exact measurable_const).pow_const 2
  have hpt : ∀ ω : Sample P, (∑ w ∈ generation c (m + k) R₀ ω, f (typeAt R₀ w)) ^ 2 =
      F (generation c m R₀ ω) (subtreeSamples {u | u.length = m} ω) := fun ω => by
    rw [sum_generation_add]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [dif_pos (length_of_mem_generation hu)]
    simp only [hY, typeAt_append]
    rfl
  have key := lintegral_mul_comp_generation_subtreeSamples μ hc m R₀ (g := fun _ => 1)
    measurable_const hFm
  simp only [one_mul] at key
  have hin : ∀ ω, ∫⁻ ω', F (generation c m R₀ ω) (subtreeSamples {u | u.length = m} ω')
      ∂markArrayLaw μ + ∑ u ∈ generation c m R₀ ω, mk (typeAt R₀ u) ^ 2 =
        (∑ u ∈ generation c m R₀ ω, mk (typeAt R₀ u)) ^ 2 +
          ∑ u ∈ generation c m R₀ ω, s2 (typeAt R₀ u) := fun ω => by
    set t := generation c m R₀ ω
    have ht : ∀ u ∈ t, u.length = m := fun u hu => length_of_mem_generation hu
    have hFt : ∀ ω', F t (subtreeSamples {u | u.length = m} ω') =
        ∑ u ∈ t, ∑ w ∈ t, Y (typeAt R₀ u) (shift u ω') * Y (typeAt R₀ w) (shift w ω') :=
      fun ω' => by
        simp only [hF, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw => ?_
        rw [dif_pos (ht u hu), dif_pos (ht w hw)]
        rfl
    simp_rw [hFt]
    have hm : ∀ u w, Measurable fun ω' : Sample P =>
        Y (typeAt R₀ u) (shift u ω') * Y (typeAt R₀ w) (shift w ω') := fun u w =>
      ((hYm _).comp (measurable_shift u)).mul ((hYm _).comp (measurable_shift w))
    rw [lintegral_finsetSum _ fun u _ => Finset.measurable_sum _ fun w _ => hm u w]
    have hterm : ∀ u ∈ t, ∀ w ∈ t, ∫⁻ ω', Y (typeAt R₀ u) (shift u ω') *
        Y (typeAt R₀ w) (shift w ω') ∂markArrayLaw μ =
        if u = w then s2 (typeAt R₀ u) else mk (typeAt R₀ u) * mk (typeAt R₀ w) :=
      fun u hu w hw => by
      by_cases huw : u = w
      · subst huw
        rw [if_pos rfl]
        simp_rw [← sq]
        exact (measurePreserving_shift μ u).lintegral_comp ((hYm _).pow_const 2)
      · rw [if_neg huw]
        have hind : IndepFun (shift (P := P) u) (shift w) (markArrayLaw μ) :=
          (iIndepFun_subtreeSamples μ (isPrefixFree_setOf_length_eq m)).indepFun
            (i := ⟨u, ht u hu⟩) (j := ⟨w, ht w hw⟩) (by simpa using huw)
        rw [← hY1, ← hY1, ← (measurePreserving_shift μ u).lintegral_comp (hYm _),
          ← (measurePreserving_shift μ w).lintegral_comp (hYm _)]
        exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
          ((hYm _).comp (measurable_shift u)) ((hYm _).comp (measurable_shift w))
          (hind.comp (hYm _) (hYm _))
    rw [Finset.sum_congr rfl fun u hu => (lintegral_finsetSum _ fun w _ => hm u w).trans
      (Finset.sum_congr rfl fun w hw => hterm u hu w hw)]
    have hsplit : ∀ u ∈ t, (∑ w ∈ t, if u = w then s2 (typeAt R₀ u)
        else mk (typeAt R₀ u) * mk (typeAt R₀ w)) + mk (typeAt R₀ u) ^ 2 =
        (∑ w ∈ t, mk (typeAt R₀ u) * mk (typeAt R₀ w)) + s2 (typeAt R₀ u) := fun u hu => by
      have e1 : ∀ w, (if u = w then s2 (typeAt R₀ u) else mk (typeAt R₀ u) * mk (typeAt R₀ w)) =
          (if u = w then s2 (typeAt R₀ u) else 0) +
            (if u = w then 0 else mk (typeAt R₀ u) * mk (typeAt R₀ w)) := fun w => by
        split_ifs <;> simp
      have e2 : ∀ w, mk (typeAt R₀ u) * mk (typeAt R₀ w) =
          (if u = w then mk (typeAt R₀ u) ^ 2 else 0) +
            (if u = w then 0 else mk (typeAt R₀ u) * mk (typeAt R₀ w)) := fun w => by
        split_ifs with h
        · subst h; rw [sq, add_zero]
        · rw [zero_add]
      rw [Finset.sum_congr rfl fun w _ => e1 w, Finset.sum_add_distrib, Finset.sum_ite_eq,
        if_pos hu]
      conv_rhs => rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib,
        Finset.sum_ite_eq, if_pos hu]
      ring
    calc ∑ u ∈ t, (∑ w ∈ t, if u = w then s2 (typeAt R₀ u)
          else mk (typeAt R₀ u) * mk (typeAt R₀ w)) + ∑ u ∈ t, mk (typeAt R₀ u) ^ 2
        = ∑ u ∈ t, ((∑ w ∈ t, if u = w then s2 (typeAt R₀ u)
          else mk (typeAt R₀ u) * mk (typeAt R₀ w)) + mk (typeAt R₀ u) ^ 2) :=
          Finset.sum_add_distrib.symm
      _ = ∑ u ∈ t, ((∑ w ∈ t, mk (typeAt R₀ u) * mk (typeAt R₀ w)) + s2 (typeAt R₀ u)) :=
          Finset.sum_congr rfl hsplit
      _ = (∑ u ∈ t, mk (typeAt R₀ u)) ^ 2 + ∑ u ∈ t, s2 (typeAt R₀ u) := by
          rw [Finset.sum_add_distrib, sq, Finset.sum_mul_sum]
  have hmsq : Measurable fun ω : Sample P => ∑ u ∈ generation c m R₀ ω, mk (typeAt R₀ u) ^ 2 :=
    measurable_sum_generation hc m R₀ fun _ => measurable_const
  have hms : Measurable fun ω : Sample P => ∑ u ∈ generation c m R₀ ω, mk (typeAt R₀ u) :=
    measurable_sum_generation hc m R₀ fun _ => measurable_const
  simp_rw [hpt]
  rw [key, ← lintegral_add_right _ hmsq]
  simp_rw [hin]
  exact lintegral_add_left (hms.pow_const 2) _

omit [∀ R, MeasurableSpace (P R)] in
/-- Under offspring counts at most `bd` and `f ≤ B`, the sum of `f` over generation `n` is at most
`bd ^ n · B`. -/
theorem sum_generation_le_pow_mul {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd) {f : V → ℝ≥0∞}
    {B : ℝ≥0∞} (hfB : ∀ S, f S ≤ B) (n : ℕ) (R₀ : V) (ω : Sample P) :
    ∑ u ∈ generation c n R₀ ω, f (typeAt R₀ u) ≤ (bd : ℝ≥0∞) ^ n * B := by
  calc ∑ u ∈ generation c n R₀ ω, f (typeAt R₀ u) ≤ ∑ _u ∈ generation c n R₀ ω, B :=
        Finset.sum_le_sum fun u _ => hfB _
    _ = ((generation c n R₀ ω).card : ℝ≥0∞) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (bd : ℝ≥0∞) ^ n * B := by
        gcongr
        exact_mod_cast card_generation_le_pow hbd n R₀ ω

/-- Under offspring counts at most `bd` and `f ≤ B`, `(M ^ k • f)(T) ≤ bd ^ k · B`. Here `M` is the
mean kernel and every `μ R` is a probability law. -/
theorem pow_smul_le_pow_mul [Countable V] (hc : MeasurableChildren c) {bd : ℕ}
    (hbd : ∀ R x, (c R x).degree ≤ bd) {f : V → ℝ≥0∞} {B : ℝ≥0∞} (hfB : ∀ S, f S ≤ B)
    (k : ℕ) (T : V) :
    (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • f) T ≤ (bd : ℝ≥0∞) ^ k * B := by
  rw [← lintegral_sum_generation_eq_pow_smul μ hc k T f]
  exact lintegral_le_const (ae_of_all _ fun ω => sum_generation_le_pow_mul hbd hfB k T ω)

/-- For finite `a, b`, `(a - b)² + 2ab = a² + b²`, the square of the real difference read in
`[0, ∞]`. -/
theorem _root_.ENNReal.ofReal_sq_toReal_sub_add {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    ENNReal.ofReal ((a.toReal - b.toReal) ^ 2) + 2 * (a * b) = a ^ 2 + b ^ 2 := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_add
    ENNReal.ofReal_ne_top (by finiteness), ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  ring

/-- **The deviation `k` generations ahead**: under offspring counts at most `bd` and `f ≤ B < ∞`,
the mean square of `∑_{gen (m + k)} f - ∑_{gen m} M ^ k • f` is at most `(bd ^ k B)² 𝔼|gen m|`. Here
`M` is the mean kernel and every `μ R` is a probability law. -/
theorem lintegral_ofReal_sq_sum_generation_add_sub_le [Countable V] (hc : MeasurableChildren c)
    {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd) {f : V → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hfB : ∀ S, f S ≤ B) (m k : ℕ) (R₀ : V) :
    ∫⁻ ω, ENNReal.ofReal (((∑ w ∈ generation c (m + k) R₀ ω, f (typeAt R₀ w)).toReal -
        (∑ u ∈ generation c m R₀ ω, (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k •
          f) (typeAt R₀ u)).toReal) ^ 2) ∂markArrayLaw μ ≤
      ((bd : ℝ≥0∞) ^ k * B) ^ 2 * ∫⁻ ω, ((generation c m R₀ ω).card : ℝ≥0∞) ∂markArrayLaw μ := by
  set mk : V → ℝ≥0∞ := MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • f with hmk
  set X : Sample P → ℝ≥0∞ := fun ω => ∑ w ∈ generation c (m + k) R₀ ω, f (typeAt R₀ w)
  set Y : Sample P → ℝ≥0∞ := fun ω => ∑ u ∈ generation c m R₀ ω, mk (typeAt R₀ u)
  have hmkB : ∀ T, mk T ≤ (bd : ℝ≥0∞) ^ k * B := pow_smul_le_pow_mul μ hc hbd hfB k
  have hXt : ∀ ω, X ω ≠ ⊤ := fun ω => ne_top_of_le_ne_top (by finiteness)
    (sum_generation_le_pow_mul hbd hfB (m + k) R₀ ω)
  have hYb : ∀ ω, Y ω ≤ (bd : ℝ≥0∞) ^ m * ((bd : ℝ≥0∞) ^ k * B) := fun ω =>
    sum_generation_le_pow_mul hbd hmkB m R₀ ω
  have hYt : ∀ ω, Y ω ≠ ⊤ := fun ω => ne_top_of_le_ne_top (by finiteness) (hYb ω)
  have hXm : Measurable X := measurable_sum_generation hc (m + k) R₀ fun _ => measurable_const
  have hYF : Measurable[filtration m] Y := measurable_filtration_sum_generation hc m R₀ mk
  have hYm : Measurable Y := hYF.mono (filtration.le m) le_rfl
  have hXY : ∫⁻ ω, Y ω * X ω ∂markArrayLaw μ = ∫⁻ ω, Y ω * Y ω ∂markArrayLaw μ :=
    lintegral_mul_sum_generation_add μ hc m k R₀ hYF f
  have hY2 : ∫⁻ ω, Y ω ^ 2 ∂markArrayLaw μ ≠ ⊤ := ne_top_of_le_ne_top
    (b := ((bd : ℝ≥0∞) ^ m * ((bd : ℝ≥0∞) ^ k * B)) ^ 2) (by finiteness)
    (lintegral_le_const (ae_of_all _ fun ω => by gcongr; exact hYb ω))
  have h2 := lintegral_sq_sum_generation_add_add μ hc m k R₀ f
  have hid : ∫⁻ ω, ENNReal.ofReal (((X ω).toReal - (Y ω).toReal) ^ 2) ∂markArrayLaw μ +
      2 * ∫⁻ ω, Y ω ^ 2 ∂markArrayLaw μ =
      ∫⁻ ω, X ω ^ 2 ∂markArrayLaw μ + ∫⁻ ω, Y ω ^ 2 ∂markArrayLaw μ := by
    have e1 : ∫⁻ ω, (ENNReal.ofReal (((X ω).toReal - (Y ω).toReal) ^ 2) + 2 * (X ω * Y ω))
        ∂markArrayLaw μ = ∫⁻ ω, ENNReal.ofReal (((X ω).toReal - (Y ω).toReal) ^ 2)
          ∂markArrayLaw μ + 2 * ∫⁻ ω, Y ω ^ 2 ∂markArrayLaw μ := by
      have hm2 : Measurable fun ω => 2 * (X ω * Y ω) := (hXm.mul hYm).const_mul 2
      have hm1 : Measurable fun ω => X ω * Y ω := hXm.mul hYm
      rw [lintegral_add_right _ hm2, lintegral_const_mul 2 hm1]
      simp_rw [mul_comm (X _) (Y _)]
      rw [hXY]
      simp_rw [← sq]
    rw [← e1, lintegral_congr fun ω => ENNReal.ofReal_sq_toReal_sub_add (hXt ω) (hYt ω),
      lintegral_add_left (hXm.pow_const 2)]
  have hs2 : ∀ T, ∫⁻ ω', (∑ w ∈ generation c k T ω', f (typeAt T w)) ^ 2 ∂markArrayLaw μ ≤
      ((bd : ℝ≥0∞) ^ k * B) ^ 2 := fun T =>
    lintegral_le_const (ae_of_all _ fun ω' => by
      gcongr; exact sum_generation_le_pow_mul hbd hfB k T ω')
  have hS : ∫⁻ ω, ∑ u ∈ generation c m R₀ ω, ∫⁻ ω', (∑ w ∈ generation c k (typeAt R₀ u) ω',
      f (typeAt (typeAt R₀ u) w)) ^ 2 ∂markArrayLaw μ ∂markArrayLaw μ ≤
      ((bd : ℝ≥0∞) ^ k * B) ^ 2 * ∫⁻ ω, ((generation c m R₀ ω).card : ℝ≥0∞) ∂markArrayLaw μ := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun ω => ?_
    calc _ ≤ ∑ _u ∈ generation c m R₀ ω, ((bd : ℝ≥0∞) ^ k * B) ^ 2 :=
          Finset.sum_le_sum fun u _ => hs2 _
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine ENNReal.le_of_add_le_add_right (a := 2 * ∫⁻ ω, Y ω ^ 2 ∂markArrayLaw μ)
    (by finiteness) ?_
  rw [hid]
  calc ∫⁻ ω, X ω ^ 2 ∂markArrayLaw μ + ∫⁻ ω, Y ω ^ 2 ∂markArrayLaw μ
      ≤ (∫⁻ ω, Y ω ^ 2 ∂markArrayLaw μ + ((bd : ℝ≥0∞) ^ k * B) ^ 2 *
          ∫⁻ ω, ((generation c m R₀ ω).card : ℝ≥0∞) ∂markArrayLaw μ) +
          ∫⁻ ω, Y ω ^ 2 ∂markArrayLaw μ := by
        gcongr
        exact (le_self_add.trans h2.le).trans (add_le_add le_rfl hS)
    _ = _ := by ring

/-! ### Two limit lemmas -/

/-- **A sequence squeezed `k` steps ahead**: if `e (m + k) ≤ a k m + b k` for all `k, m`, with
`a k m → 0` as `m → ∞` for every `k` and `b k → 0`, then `e n → 0`, in `[0, ∞]`. -/
theorem _root_.ENNReal.tendsto_nhds_zero_of_forall_le_add {e : ℕ → ℝ≥0∞} {a : ℕ → ℕ → ℝ≥0∞}
    {b : ℕ → ℝ≥0∞} (ha : ∀ k, Tendsto (a k) atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ k m, e (m + k) ≤ a k m + b k) : Tendsto e atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 hb) _ hε2).exists
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 (ha k)) _ hε2)
  refine eventually_atTop.2 ⟨M + k, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  calc e (m + k) ≤ a k m + b k := h k m
    _ ≤ ε / 2 + ε / 2 := add_le_add (hM m (by omega)) hk
    _ = ε := ENNReal.add_halves ε

/-- **`L²` convergence as mean squares**: if `‖f n - g‖₂ → 0` then
`∫⁻ (f n - g)² → 0`, the squares read in `[0, ∞]`. -/
theorem _root_.MeasureTheory.tendsto_lintegral_ofReal_sq_sub_of_tendsto_eLpNorm {Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((f n ω - g ω) ^ 2) ∂ν) atTop (𝓝 0) := by
  have e : ∀ n, ∫⁻ ω, ENNReal.ofReal ((f n ω - g ω) ^ 2) ∂ν = eLpNorm (f n - g) 2 ν ^ (2 : ℝ) := by
    intro n
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
      ← lintegral_rpow_enorm_eq_rpow_eLpNorm' two_pos]
    refine lintegral_congr fun ω => ?_
    rw [Pi.sub_apply, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
      two_pos.le, Real.rpow_two, sq_abs]
  simp_rw [e]
  have := (ENNReal.continuous_rpow_const (y := 2)).tendsto 0 |>.comp h
  rw [ENNReal.zero_rpow_of_pos two_pos] at this
  exact this

/-! ### The direction of the limit -/

/-- **A bounded Perron vector of a kernel with bounded row sums has a finite eigenvalue**: under
offspring counts at most `bd`, the eigenvalue `ρ` of a bounded Perron vector `v` of the mean kernel
is finite, by `ρ ≤ bd sup v / inf v`. Here every `μ R` is a probability law. -/
theorem radius_ne_top_of_degree_le [Countable V] [Nonempty V] (hc : MeasurableChildren c)
    {bd : ℕ}
    (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pf : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector) :
    Pf.radius ≠ ⊤ := by
  obtain ⟨a, ha, hva⟩ := Pf.lower
  obtain ⟨b, hvb⟩ := Pf.upper
  obtain ⟨R⟩ := ‹Nonempty V›
  have h1 := pow_smul_le_pow_mul μ hc hbd hvb 1 R
  rw [pow_one, Pf.eq, Pi.smul_apply, smul_eq_mul] at h1
  intro htop
  rw [htop, ENNReal.top_mul (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast ha) (hva R)))] at h1
  exact absurd h1 (not_le.2 (by rw [pow_one]; exact ENNReal.mul_lt_top (by simp) (by simp)))

/-- The square of a sum of three reals, one of them bounded: `(p + q + r)² ≤ 3p² + 3r² + 3Q²`
when `|q| ≤ Q`. -/
theorem sq_add_add_le_of_abs_le {p q r Q : ℝ} (hq : |q| ≤ Q) :
    (p + q + r) ^ 2 ≤ 3 * p ^ 2 + 3 * r ^ 2 + 3 * Q ^ 2 := by
  have hq2 : q ^ 2 ≤ Q ^ 2 := by
    rw [← sq_abs q]; exact pow_le_pow_left₀ (abs_nonneg q) hq 2
  nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (p - r)]

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- **The pathwise comparison `k` generations ahead**: let `M ^ k • f` be within `ρ ^ k ε` of
`ρ ^ k v L` at every type, with `0 < ρ < ∞`, `ε < ∞`, `L < ∞` and `v ≥ a` for some `0 < a < ∞`. Then
for every sample and every real `w`, with `x = ∑_{gen (m + k)} f / ρ ^ (m + k)` and
`W_m = ∑_{gen m} v / ρ ^ m`, `(x - w L)² ≤ 3 A² + 3 L² (W_m - w)² + 3 (ε / a)² W_m²`, where `A` is
the deviation `(∑_{gen (m + k)} f - ∑_{gen m} M ^ k • f) / ρ ^ (m + k)`. Here `v` is a bounded
Perron vector of the mean kernel `M` at the eigenvalue `ρ`, and every `μ R` is a probability law. -/
theorem sq_sum_generation_div_sub_le
    (Pf : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρtop : Pf.radius ≠ ⊤) (hρ0 : Pf.radius ≠ 0) {f : V → ℝ≥0∞} {L ε a : ℝ≥0∞}
    (hLt : L ≠ ⊤) (hεt : ε ≠ ⊤) (ha : 0 < a) (hat : a ≠ ⊤) (hva : ∀ S, a ≤ Pf.vec S) (k : ℕ)
    (hK : ∀ T, (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • f) T ≤
        Pf.radius ^ k * (Pf.vec T * L + ε) ∧ Pf.radius ^ k * (Pf.vec T * L) ≤
          (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • f) T + Pf.radius ^ k * ε)
    (m : ℕ) (R₀ : V) (ω : Sample P) (w : ℝ) :
    (((∑ x ∈ generation c (m + k) R₀ ω, f (typeAt R₀ x)) / Pf.radius ^ (m + k)).toReal -
        w * L.toReal) ^ 2 ≤
      3 * (((∑ x ∈ generation c (m + k) R₀ ω, f (typeAt R₀ x)).toReal -
        (∑ x ∈ generation c m R₀ ω, (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k •
          f) (typeAt R₀ x)).toReal) / Pf.radius.toReal ^ (m + k)) ^ 2 +
      3 * (L.toReal ^ 2 * (((∑ x ∈ generation c m R₀ ω, Pf.vec (typeAt R₀ x)) /
        Pf.radius ^ m).toReal - w) ^ 2) +
      3 * ((ε.toReal / a.toReal) ^ 2 * ((∑ x ∈ generation c m R₀ ω, Pf.vec (typeAt R₀ x)) /
        Pf.radius ^ m).toReal ^ 2) := by
  set ρ := Pf.radius
  set v := Pf.vec
  set t := generation c m R₀ ω
  have hvt : ∀ S, v S ≠ ⊤ := Pf.vec_ne_top
  have hρr : 0 < ρ.toReal := ENNReal.toReal_pos hρ0 hρtop
  have har : 0 < a.toReal := ENNReal.toReal_pos ha.ne' hat
  have hmkt : ∀ T, (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k •
      f) T ≠ ⊤ := fun T => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top hρtop)
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (hvt T) hLt, hεt⟩)) (hK T).1
  -- per type
  have hT : ∀ T, |((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • f)
      T).toReal - ρ.toReal ^ k * ((v T).toReal * L.toReal)| ≤
      ρ.toReal ^ k * ε.toReal := fun T => by
    have h := ENNReal.abs_toReal_sub_le_of_le_add (a := (MultitypeGaltonWatson.meanKernel
        (offspringLaw c μ) ^ k • f) T)
      (b := ρ ^ k * (v T * L)) (e := ρ ^ k * ε) (hmkt T)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top hρtop) (ENNReal.mul_ne_top (hvt T) hLt))
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top hρtop) hεt)
      (by rw [← mul_add]; exact (hK T).1) (hK T).2
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using h
  set Y := ∑ x ∈ t, (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • f) (typeAt R₀ x)
  set Sv := ∑ x ∈ t, (v (typeAt R₀ x)).toReal
  set N := (t.card : ℝ)
  have hY : Y.toReal = ∑ x ∈ t, ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • f)
      (typeAt R₀ x)).toReal :=
    ENNReal.toReal_sum fun x _ => hmkt _
  have hSv : (∑ x ∈ t, v (typeAt R₀ x)).toReal = Sv := ENNReal.toReal_sum fun x _ => hvt _
  have hYS : |Y.toReal - ρ.toReal ^ k * L.toReal * Sv| ≤ N * (ρ.toReal ^ k * ε.toReal) := by
    rw [hY, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x ∈ t, |((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • f) (typeAt R₀
        x)).toReal -
          ρ.toReal ^ k * L.toReal * (v (typeAt R₀ x)).toReal|
        ≤ ∑ _x ∈ t, ρ.toReal ^ k * ε.toReal := Finset.sum_le_sum fun x _ => by
          have := hT (typeAt R₀ x)
          rwa [show ρ.toReal ^ k * ((v (typeAt R₀ x)).toReal * L.toReal) =
            ρ.toReal ^ k * L.toReal * (v (typeAt R₀ x)).toReal by ring] at this
      _ = N * (ρ.toReal ^ k * ε.toReal) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hNS : a.toReal * N ≤ Sv := by
    calc a.toReal * N = ∑ _x ∈ t, a.toReal := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ Sv := Finset.sum_le_sum fun x _ => ENNReal.toReal_mono (hvt _) (hva _)
  -- the three pieces
  set Xr := (∑ x ∈ generation c (m + k) R₀ ω, f (typeAt R₀ x)).toReal
  have hX : ((∑ x ∈ generation c (m + k) R₀ ω, f (typeAt R₀ x)) / ρ ^ (m + k)).toReal =
      Xr / ρ.toReal ^ (m + k) := by rw [ENNReal.toReal_div, ENNReal.toReal_pow]
  have hW : ((∑ x ∈ t, v (typeAt R₀ x)) / ρ ^ m).toReal = Sv / ρ.toReal ^ m := by
    rw [ENNReal.toReal_div, ENNReal.toReal_pow, hSv]
  rw [hX, hW]
  have hρm : 0 < ρ.toReal ^ m := pow_pos hρr m
  have hρk : 0 < ρ.toReal ^ k := pow_pos hρr k
  set q := Y.toReal / ρ.toReal ^ (m + k) - L.toReal * (Sv / ρ.toReal ^ m)
  have hq : |q| ≤ ε.toReal / a.toReal * (Sv / ρ.toReal ^ m) := by
    have e : q = (Y.toReal - ρ.toReal ^ k * L.toReal * Sv) / ρ.toReal ^ (m + k) := by
      simp only [q, pow_add]; field_simp
    rw [e, abs_div, abs_of_pos (pow_pos hρr _), div_le_iff₀ (pow_pos hρr _)]
    calc |Y.toReal - ρ.toReal ^ k * L.toReal * Sv| ≤ N * (ρ.toReal ^ k * ε.toReal) := hYS
      _ ≤ Sv / a.toReal * (ρ.toReal ^ k * ε.toReal) := by
          gcongr; rw [le_div_iff₀ har]; linarith
      _ = ε.toReal / a.toReal * (Sv / ρ.toReal ^ m) * ρ.toReal ^ (m + k) := by
          rw [pow_add]; field_simp
  have hsplit : Xr / ρ.toReal ^ (m + k) - w * L.toReal =
      (Xr - Y.toReal) / ρ.toReal ^ (m + k) + q + L.toReal * (Sv / ρ.toReal ^ m - w) := by
    simp only [q]; ring
  rw [hsplit]
  refine (sq_add_add_le_of_abs_le hq).trans (le_of_eq ?_)
  ring

/-- **The deviation, normalised**: under offspring counts at most `bd`, `f ≤ B < ∞` and a bounded
Perron vector `v ≥ a > 0` at a finite nonzero eigenvalue `ρ`, the mean square of
`(∑_{gen (m + k)} f - ∑_{gen m} M ^ k • f) / ρ ^ (m + k)` is at most
`(bd ^ k B)² (v R₀ / a) ρ^{-2k} · ρ^{-m}`. Here `M` is the mean kernel and every `μ R` is a
probability law. -/
theorem lintegral_ofReal_sq_sum_generation_add_sub_div_le [Countable V]
    (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pf : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρtop : Pf.radius ≠ ⊤) (hρ0 : Pf.radius ≠ 0) {a : ℝ≥0∞} (ha : 0 < a)
    (hva : ∀ S, a ≤ Pf.vec S) {f : V → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ⊤) (hfB : ∀ S, f S ≤ B)
    (m k : ℕ) (R₀ : V) :
    ∫⁻ ω, ENNReal.ofReal ((((∑ x ∈ generation c (m + k) R₀ ω, f (typeAt R₀ x)).toReal -
        (∑ x ∈ generation c m R₀ ω, (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k •
          f) (typeAt R₀ x)).toReal) / Pf.radius.toReal ^ (m + k)) ^ 2) ∂markArrayLaw μ ≤
      ((bd : ℝ≥0∞) ^ k * B) ^ 2 * (Pf.vec R₀ / a) * Pf.radius⁻¹ ^ (2 * k) *
        Pf.radius⁻¹ ^ m := by
  set ρ := Pf.radius with hρ
  set D : Sample P → ℝ := fun ω => (∑ x ∈ generation c (m + k) R₀ ω, f (typeAt R₀ x)).toReal -
    (∑ x ∈ generation c m R₀ ω, (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k •
      f) (typeAt R₀ x)).toReal
  have hρr : 0 < ρ.toReal := ENNReal.toReal_pos hρ0 hρtop
  have hpt : ∀ ω, ENNReal.ofReal ((D ω / ρ.toReal ^ (m + k)) ^ 2) =
      ENNReal.ofReal (D ω ^ 2) * ((ρ ^ (m + k)) ^ 2)⁻¹ := fun ω => by
    rw [div_pow, ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv, ← ENNReal.toReal_pow,
      ← ENNReal.toReal_pow, ENNReal.ofReal_toReal (by finiteness)]
  have hcard : ∫⁻ ω, ((generation c m R₀ ω).card : ℝ≥0∞) ∂markArrayLaw μ ≤
      ρ ^ m * Pf.vec R₀ / a := by
    have hat : a ≠ ⊤ := ne_top_of_le_ne_top (Pf.vec_ne_top R₀) (hva R₀)
    rw [ENNReal.le_div_iff_mul_le (Or.inl ha.ne') (Or.inl hat), ← lintegral_mul_const' _ _ hat,
      ← lintegral_sum_generation_of_eigen μ hc Pf.eq m R₀]
    refine lintegral_mono fun ω => ?_
    calc ((generation c m R₀ ω).card : ℝ≥0∞) * a = ∑ _x ∈ generation c m R₀ ω, a := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun x _ => hva _
  refine (le_of_eq (lintegral_congr fun ω => hpt ω)).trans ?_
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (pow_ne_zero _ (pow_ne_zero _ hρ0)))]
  calc (∫⁻ ω, ENNReal.ofReal (D ω ^ 2) ∂markArrayLaw μ) * ((ρ ^ (m + k)) ^ 2)⁻¹
      ≤ (((bd : ℝ≥0∞) ^ k * B) ^ 2 * (ρ ^ m * Pf.vec R₀ / a)) * ((ρ ^ (m + k)) ^ 2)⁻¹ := by
        gcongr
        exact (lintegral_ofReal_sq_sum_generation_add_sub_le μ hc hbd hB hfB m k R₀).trans
          (by gcongr)
    _ = ((bd : ℝ≥0∞) ^ k * B) ^ 2 * (Pf.vec R₀ / a) * ρ⁻¹ ^ (2 * k) * ρ⁻¹ ^ m *
          (ρ ^ m * ρ⁻¹ ^ m) := by
        rw [mul_div_assoc, ENNReal.inv_pow, ENNReal.inv_pow, ← pow_mul,
          show (m + k) * 2 = m + m + 2 * k by ring, pow_add, pow_add]
        ring
    _ = _ := by
        rw [← mul_pow, ENNReal.mul_inv_cancel hρ0 hρtop, one_pow, mul_one]

/-- `∑ u` is finite when `∑_S u S w S = 1` for a `w ≥ a > 0`. -/
theorem tsum_ne_top_of_tsum_mul_eq_one {u w : V → ℝ≥0∞} {a : ℝ≥0∞} (ha : 0 < a)
    (hwa : ∀ S, a ≤ w S) (huw : ∑' S, u S * w S = 1) : ∑' S, u S ≠ ⊤ := by
  intro h
  have : ∑' S, u S * a ≤ ∑' S, u S * w S := ENNReal.tsum_le_tsum fun S => by gcongr; exact hwa S
  rw [ENNReal.tsum_mul_right, h, ENNReal.top_mul ha.ne', huw] at this
  exact absurd this (by simp)

/-- **The type direction for a bounded test function, almost surely** (the direction half of the
Kesten–Stigum theorem at countably many types under a Doeblin condition): under offspring counts at
most `bd`, a bounded Perron vector `M • v = ρ • v` with `ρ > 1`, a Doeblin condition and a left
eigenvector `Mᵀ • u = ρ • u` with `⟨u, v⟩ = 1`, for every `f ≤ B < ∞`, almost surely
`⟨Z_n, f⟩ / ρ ^ n → W ⟨u, f⟩`, `W` the limit of the additive martingale. Here `M` is the mean kernel
and every `μ R` is a probability law. -/
theorem ae_tendsto_sum_generation_div [Countable V] (hc : MeasurableChildren c) {bd : ℕ}
    (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pf : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ1 : 1 < Pf.radius) {nD : ℕ} {cD : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin nD cD 𝔡)
    {u : V → ℝ≥0∞}
    (hu : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).transpose • u = Pf.radius • u)
    (huv : ∑' S, u S * Pf.vec S = 1) {f : V → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hfB : ∀ S, f S ≤ B) (R₀ : V) :
    ∀ᵐ ω ∂markArrayLaw μ, Tendsto
      (fun n => ((∑ x ∈ generation c n R₀ ω, f (typeAt R₀ x)) / Pf.radius ^ n).toReal) atTop
      (𝓝 (filtration.limitProcess
        (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal)
        (markArrayLaw μ) ω * (∑' S, u S * f S).toReal)) := by
  have : Nonempty V := ⟨R₀⟩
  have hρtop := radius_ne_top_of_degree_le μ hc hbd Pf
  have hρ0 : Pf.radius ≠ 0 := (zero_lt_one.trans hρ1).ne'
  obtain ⟨C, g, hCt, hg1, hK⟩ := Pf.exists_pow_smul_le_add hρtop hD
  obtain ⟨a', ha', hva'⟩ := Pf.lower
  set a : ℝ≥0∞ := (a' : ℝ≥0∞)
  have ha : 0 < a := ENNReal.coe_pos.2 ha'
  have hat : a ≠ ⊤ := ENNReal.coe_ne_top
  set L := ∑' S, u S * f S
  have hLt : L ≠ ⊤ := ne_top_of_le_ne_top (b := (∑' S, u S) * B)
    (ENNReal.mul_ne_top (tsum_ne_top_of_tsum_mul_eq_one ha hva' huv) hB) (by
      rw [← ENNReal.tsum_mul_right]; exact ENNReal.tsum_le_tsum fun S => by gcongr; exact hfB S)
  set ε : ℕ → ℝ≥0∞ := fun k => C * g ^ k * B
  have hεt : ∀ k, ε k ≠ ⊤ := fun k => by
    have : g ≠ ⊤ := ne_top_of_lt hg1
    simp only [ε]; finiteness
  set W := filtration.limitProcess
    (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal)
    (markArrayLaw μ)
  set Wn : ℕ → Sample P → ℝ := fun n ω =>
    ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal
  set A : ℕ → ℕ → Sample P → ℝ := fun k m ω =>
    (((∑ x ∈ generation c (m + k) R₀ ω, f (typeAt R₀ x)).toReal -
      (∑ x ∈ generation c m R₀ ω, (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k •
        f) (typeAt R₀ x)).toReal) / Pf.radius.toReal ^ (m + k)) ^ 2
  have hAnn : ∀ k m ω, 0 ≤ A k m ω := fun k m ω => sq_nonneg _
  have hAm : ∀ k m, Measurable fun ω => ENNReal.ofReal (A k m ω) := fun k m =>
    ((((measurable_sum_generation hc (m + k) R₀ fun _ => measurable_const).ennreal_toReal.sub
      (measurable_sum_generation hc m R₀ fun _ => measurable_const).ennreal_toReal).div_const
        _).pow_const 2).ennreal_ofReal
  -- the deviations vanish almost surely, for each `k`
  have hA : ∀ k, ∀ᵐ ω ∂markArrayLaw μ, Tendsto (fun m => A k m ω) atTop (𝓝 0) := fun k => by
    set Kk := ((bd : ℝ≥0∞) ^ k * B) ^ 2 * (Pf.vec R₀ / a) * Pf.radius⁻¹ ^ (2 * k)
    have hr : Pf.radius⁻¹ < 1 := ENNReal.inv_lt_one.2 hρ1
    have hsum : ∫⁻ ω, ∑' m, ENNReal.ofReal (A k m ω) ∂markArrayLaw μ ≠ ⊤ := by
      rw [lintegral_tsum fun m => (hAm k m).aemeasurable]
      refine ne_top_of_le_ne_top (b := ∑' m, Kk * Pf.radius⁻¹ ^ m) ?_
        (ENNReal.tsum_le_tsum fun m =>
          lintegral_ofReal_sq_sum_generation_add_sub_div_le μ hc hbd Pf hρtop hρ0 ha hva' hB
            hfB m k R₀)
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      exact ENNReal.mul_ne_top (by
        have := Pf.vec_ne_top R₀
        simp only [Kk]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness)
          (ENNReal.div_ne_top this ha.ne')) (by finiteness))
        (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne')
    filter_upwards [ae_lt_top (Measurable.tsum fun m => hAm k m) hsum] with ω hω
    have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    simpa [Function.comp_def, ENNReal.toReal_ofReal (hAnn k _ ω)] using h1
  have hWlim := ae_tendsto_limitProcess_sum_generation_div μ hc Pf.eq Pf.vec_ne_top hρ0 hρtop R₀
  filter_upwards [ae_all_iff.2 hA, hWlim] with ω hAω hWω
  -- the squeeze
  set x : ℕ → ℝ := fun n =>
    ((∑ x ∈ generation c n R₀ ω, f (typeAt R₀ x)) / Pf.radius ^ n).toReal
  have hbound : ∀ k m, ENNReal.ofReal ((x (m + k) - W ω * L.toReal) ^ 2) ≤
      ENNReal.ofReal (3 * A k m ω + 3 * (L.toReal ^ 2 * (Wn m ω - W ω) ^ 2) +
        3 * (((ε k).toReal / a.toReal) ^ 2 * |Wn m ω ^ 2 - W ω ^ 2|)) +
      ENNReal.ofReal (3 * (((ε k).toReal / a.toReal) ^ 2 * W ω ^ 2)) := fun k m => by
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    refine (sq_sum_generation_div_sub_le μ Pf hρtop hρ0 hLt (hεt k) ha hat hva' k
      (fun T => hK u hu huv f B hfB k T) m R₀ ω (W ω)).trans ?_
    have : Wn m ω ^ 2 ≤ |Wn m ω ^ 2 - W ω ^ 2| + W ω ^ 2 := by
      linarith [le_abs_self (Wn m ω ^ 2 - W ω ^ 2)]
    have hc0 : 0 ≤ ((ε k).toReal / a.toReal) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left this hc0]
  have hak : ∀ k, Tendsto (fun m => ENNReal.ofReal (3 * A k m ω + 3 * (L.toReal ^ 2 *
      (Wn m ω - W ω) ^ 2) + 3 * (((ε k).toReal / a.toReal) ^ 2 * |Wn m ω ^ 2 - W ω ^ 2|)))
      atTop (𝓝 0) := fun k => by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun m => Wn m ω - W ω) atTop (𝓝 0) := by
      have := hWω.sub_const (W ω); rwa [sub_self] at this
    have h2 : Tendsto (fun m => Wn m ω ^ 2 - W ω ^ 2) atTop (𝓝 0) := by
      have := (hWω.pow 2).sub_const (W ω ^ 2); rwa [sub_self] at this
    simpa using ((((hAω k).const_mul 3).add (((h1.pow 2).const_mul _).const_mul 3)).add
      ((h2.abs.const_mul _).const_mul 3))
  have hbk : Tendsto (fun k => ENNReal.ofReal (3 * (((ε k).toReal / a.toReal) ^ 2 * W ω ^ 2)))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have hg : g.toReal < 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hg1
    have he : Tendsto (fun k => (ε k).toReal) atTop (𝓝 0) := by
      simp only [ε, ENNReal.toReal_mul, ENNReal.toReal_pow]
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hg).const_mul
        C.toReal).mul_const B.toReal
    simpa using ((((he.div_const a.toReal).pow 2).mul_const (W ω ^ 2)).const_mul 3)
  have he := ENNReal.tendsto_nhds_zero_of_forall_le_add
    (e := fun n => ENNReal.ofReal ((x n - W ω * L.toReal) ^ 2)) hak hbk hbound
  have he' : Tendsto (fun n => (x n - W ω * L.toReal) ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
    simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using this
  have habs : Tendsto (fun n => |x n - W ω * L.toReal|) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp he'
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
  exact tendsto_iff_norm_sub_tendsto_zero.2 (by simpa [Real.norm_eq_abs] using habs)

/-- **The type direction for a bounded test function, in mean square**: under offspring counts at
most `bd`, a bounded Perron vector `M • v = ρ • v` with `ρ > 1`, a Doeblin condition and a left
eigenvector `Mᵀ • u = ρ • u` with `⟨u, v⟩ = 1`, for every `f ≤ B < ∞`,
`𝔼[(⟨Z_n, f⟩ / ρ ^ n - W ⟨u, f⟩)²] → 0`, the squares read in `[0, ∞]`. Here `M` is the mean kernel,
`W` the limit of the additive martingale, and every `μ R` is a probability law. -/
theorem tendsto_lintegral_sq_sum_generation_div_sub [Countable V] (hc : MeasurableChildren c)
    {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pf : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ1 : 1 < Pf.radius) {nD : ℕ} {cD : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin nD cD 𝔡)
    {u : V → ℝ≥0∞}
    (hu : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).transpose • u = Pf.radius • u)
    (huv : ∑' S, u S * Pf.vec S = 1) {f : V → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hfB : ∀ S, f S ≤ B) (R₀ : V) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((((∑ x ∈ generation c n R₀ ω, f (typeAt R₀ x)) /
        Pf.radius ^ n).toReal - filtration.limitProcess
          (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) /
            Pf.radius ^ n).toReal) (markArrayLaw μ) ω * (∑' S, u S * f S).toReal) ^ 2)
        ∂markArrayLaw μ) atTop (𝓝 0) := by
  have : Nonempty V := ⟨R₀⟩
  have hρtop := radius_ne_top_of_degree_le μ hc hbd Pf
  have hρ0 : Pf.radius ≠ 0 := (zero_lt_one.trans hρ1).ne'
  obtain ⟨C, g, hCt, hg1, hK⟩ := Pf.exists_pow_smul_le_add hρtop hD
  obtain ⟨a', ha', hva'⟩ := Pf.lower
  obtain ⟨b', hvb'⟩ := Pf.upper
  set a : ℝ≥0∞ := (a' : ℝ≥0∞)
  have ha : 0 < a := ENNReal.coe_pos.2 ha'
  have hat : a ≠ ⊤ := ENNReal.coe_ne_top
  set L := ∑' S, u S * f S
  have hLt : L ≠ ⊤ := ne_top_of_le_ne_top (b := (∑' S, u S) * B)
    (ENNReal.mul_ne_top (tsum_ne_top_of_tsum_mul_eq_one ha hva' huv) hB) (by
      rw [← ENNReal.tsum_mul_right]; exact ENNReal.tsum_le_tsum fun S => by gcongr; exact hfB S)
  set ε : ℕ → ℝ≥0∞ := fun k => C * g ^ k * B
  have hεt : ∀ k, ε k ≠ ⊤ := fun k => by
    have : g ≠ ⊤ := ne_top_of_lt hg1
    simp only [ε]; finiteness
  set W := filtration.limitProcess
    (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal)
    (markArrayLaw μ)
  set Wn : ℕ → Sample P → ℝ := fun n ω =>
    ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal
  set A : ℕ → ℕ → Sample P → ℝ := fun k m ω =>
    (((∑ x ∈ generation c (m + k) R₀ ω, f (typeAt R₀ x)).toReal -
      (∑ x ∈ generation c m R₀ ω, (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k •
        f) (typeAt R₀ x)).toReal) / Pf.radius.toReal ^ (m + k)) ^ 2
  have hAm : ∀ k m, Measurable fun ω => ENNReal.ofReal (A k m ω) := fun k m =>
    ((((measurable_sum_generation hc (m + k) R₀ fun _ => measurable_const).ennreal_toReal.sub
      (measurable_sum_generation hc m R₀ fun _ => measurable_const).ennreal_toReal).div_const
        _).pow_const 2).ennreal_ofReal
  have hWnm : ∀ m, Measurable (Wn m) := fun m =>
    ((measurable_sum_generation_div hc m R₀).mono (filtration.le m) le_rfl).ennreal_toReal
  have hWm : Measurable W := (Filtration.stronglyMeasurable_limitProcess.mono
    (iSup_le fun n => filtration.le n)).measurable
  -- the second-moment bound of the additive martingale
  have h2 := lintegral_sq_sum_le_of_degree_le μ hbd ha hat hva' hvb' Pf.radius
  set K := ((bd : ℝ≥0∞) * b') ^ 2 / a
  have hK2 : K ≠ ⊤ := ENNReal.div_ne_top (by finiteness) ha.ne'
  set Kw := Pf.vec R₀ ^ 2 + K * Pf.vec R₀ * (Pf.radius⁻¹ ^ 2 * (1 - Pf.radius⁻¹)⁻¹)
  have hWn2 : ∀ m, ∫⁻ ω, ENNReal.ofReal (Wn m ω ^ 2) ∂markArrayLaw μ ≤ Kw := fun m => by
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_))
      (lintegral_sq_sum_generation_div_le μ hc Pf.eq h2 hρ0 hρtop m R₀)
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ENNReal.div_ne_top
      (ENNReal.sum_ne_top.2 fun _ _ => Pf.vec_ne_top _) (pow_ne_zero _ hρ0))]
  have hL2 := tendsto_lintegral_ofReal_sq_sub_of_tendsto_eLpNorm
    (tendsto_eLpNorm_sum_generation_div_sub_limitProcess μ hc Pf.eq Pf.vec_ne_top h2 hK2 hρ1
      hρtop R₀)
  -- the bound `k` generations ahead
  set e : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, ENNReal.ofReal ((((∑ x ∈ generation c n R₀ ω,
    f (typeAt R₀ x)) / Pf.radius ^ n).toReal - W ω * L.toReal) ^ 2) ∂markArrayLaw μ
  have hbound : ∀ k m, e (m + k) ≤ (ENNReal.ofReal 3 * ∫⁻ ω, ENNReal.ofReal (A k m ω)
      ∂markArrayLaw μ + ENNReal.ofReal (3 * L.toReal ^ 2) *
        ∫⁻ ω, ENNReal.ofReal ((Wn m ω - W ω) ^ 2) ∂markArrayLaw μ) +
      ENNReal.ofReal (3 * ((ε k).toReal / a.toReal) ^ 2) * Kw := fun k m => by
    have hpt : ∀ ω, ENNReal.ofReal ((((∑ x ∈ generation c (m + k) R₀ ω, f (typeAt R₀ x)) /
        Pf.radius ^ (m + k)).toReal - W ω * L.toReal) ^ 2) ≤
        ENNReal.ofReal 3 * ENNReal.ofReal (A k m ω) +
          ENNReal.ofReal (3 * L.toReal ^ 2) * ENNReal.ofReal ((Wn m ω - W ω) ^ 2) +
          ENNReal.ofReal (3 * ((ε k).toReal / a.toReal) ^ 2) * ENNReal.ofReal (Wn m ω ^ 2) :=
      fun ω => by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((sq_sum_generation_div_sub_le μ Pf hρtop hρ0 hLt (hεt k)
        ha hat hva' k (fun T => hK u hu huv f B hfB k T) m R₀ ω (W ω)).trans (le_of_eq ?_))
      ring
    refine (lintegral_mono hpt).trans ?_
    have m1 : Measurable fun ω => ENNReal.ofReal 3 * ENNReal.ofReal (A k m ω) :=
      (hAm k m).const_mul _
    have m2 : Measurable fun ω => ENNReal.ofReal ((Wn m ω - W ω) ^ 2) :=
      (((hWnm m).sub hWm).pow_const 2).ennreal_ofReal
    have m3 : Measurable fun ω => ENNReal.ofReal (Wn m ω ^ 2) :=
      ((hWnm m).pow_const 2).ennreal_ofReal
    have m12 : Measurable fun ω => ENNReal.ofReal 3 * ENNReal.ofReal (A k m ω) +
        ENNReal.ofReal (3 * L.toReal ^ 2) * ENNReal.ofReal ((Wn m ω - W ω) ^ 2) :=
      m1.add (m2.const_mul _)
    rw [lintegral_add_left m12, lintegral_add_left m1,
      lintegral_const_mul _ (hAm k m), lintegral_const_mul _ m2, lintegral_const_mul _ m3]
    gcongr
    exact hWn2 m
  refine ENNReal.tendsto_nhds_zero_of_forall_le_add (e := e) (fun k => ?_) ?_ hbound
  · -- `a k m → 0`
    set Kk := ((bd : ℝ≥0∞) ^ k * B) ^ 2 * (Pf.vec R₀ / a) * Pf.radius⁻¹ ^ (2 * k)
    have hKk : Kk ≠ ⊤ := by
      have := Pf.vec_ne_top R₀
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness)
        (ENNReal.div_ne_top this ha.ne')) (by finiteness)
    have hA : Tendsto (fun m => ∫⁻ ω, ENNReal.ofReal (A k m ω) ∂markArrayLaw μ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le)
        fun m => lintegral_ofReal_sq_sum_generation_add_sub_div_le μ hc hbd Pf hρtop hρ0 ha hva'
          hB hfB m k R₀
      simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ENNReal.inv_lt_one.2 hρ1)) (Or.inr hKk)
    have hL2' : Tendsto (fun m => ∫⁻ ω, ENNReal.ofReal ((Wn m ω - W ω) ^ 2) ∂markArrayLaw μ)
        atTop (𝓝 0) := hL2
    have h := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 3) hA
      (Or.inr ENNReal.ofReal_ne_top)).add (ENNReal.Tendsto.const_mul
        (a := ENNReal.ofReal (3 * L.toReal ^ 2)) hL2' (Or.inr ENNReal.ofReal_ne_top))
    rw [mul_zero, mul_zero, add_zero] at h
    exact h
  · -- `b k → 0`
    have hg : g.toReal < 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hg1
    have he : Tendsto (fun k => (ε k).toReal) atTop (𝓝 0) := by
      simp only [ε, ENNReal.toReal_mul, ENNReal.toReal_pow]
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hg).const_mul
        C.toReal).mul_const B.toReal
    have hKw : Kw ≠ ⊤ := sq_add_mul_inv_ne_top (Pf.vec_ne_top R₀) hK2 hρ1
    have h3 : Tendsto (fun k => ENNReal.ofReal (3 * ((ε k).toReal / a.toReal) ^ 2)) atTop
        (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa using ((he.div_const a.toReal).pow 2).const_mul 3
    simpa using ENNReal.Tendsto.mul_const h3 (Or.inr hKw)

omit [∀ R, MeasurableSpace (P R)] in
/-- The sum over generation `n` of the indicator of a type `S` is the type-`S` count. -/
theorem sum_generation_indicator_eq (n : ℕ) (R₀ S : V) (ω : Sample P) :
    ∑ x ∈ generation c n R₀ ω, ({S} : Set V).indicator (1 : V → ℝ≥0∞) (typeAt R₀ x) =
      (generationVector c n R₀ ω S : ℝ≥0∞) := by
  classical
  rw [generationVector, Finsupp.finsetSum_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.single_apply, Set.indicator_apply]
  by_cases h : typeAt R₀ x = S <;> simp [h]

omit [∀ R, MeasurableSpace (P R)] [∀ R, IsProbabilityMeasure (μ R)] in
/-- The normalised type-`S` count as a real number. -/
theorem toReal_sum_generation_indicator_div (n : ℕ) (R₀ S : V) (ω : Sample P) (ρ : ℝ≥0∞) :
    ((∑ x ∈ generation c n R₀ ω, ({S} : Set V).indicator (1 : V → ℝ≥0∞) (typeAt R₀ x)) /
      ρ ^ n).toReal = (generationVector c n R₀ ω S : ℝ) / ρ.toReal ^ n := by
  rw [ENNReal.toReal_div, ENNReal.toReal_pow, sum_generation_indicator_eq,
    ENNReal.toReal_natCast]

omit [∀ R, MeasurableSpace (P R)] [∀ R, IsProbabilityMeasure (μ R)] in
/-- Pairing with the indicator of a type reads the coordinate. -/
theorem tsum_mul_indicator_eq (u : V → ℝ≥0∞) (S : V) :
    ∑' T, u T * ({S} : Set V).indicator (1 : V → ℝ≥0∞) T = u S := by
  classical
  simp [Set.indicator_apply, mul_ite]

/-- **The type direction, coordinatewise, almost surely** (Kesten–Stigum's direction at countably
many types under a Doeblin condition): under offspring counts at most `bd`, a bounded Perron vector
`M • v = ρ • v` with `ρ > 1`, a Doeblin condition and a left eigenvector `Mᵀ • u = ρ • u` with
`⟨u, v⟩ = 1`, almost surely `Z_n(S) / ρ ^ n → W u(S)` at every type `S`, `W` the limit of the
additive martingale. Here `M` is the mean kernel and every `μ R` is a probability law. -/
theorem ae_tendsto_generationVector_div [Countable V] (hc : MeasurableChildren c) {bd : ℕ}
    (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pf : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ1 : 1 < Pf.radius) {nD : ℕ} {cD : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin nD cD 𝔡)
    {u : V → ℝ≥0∞}
    (hu : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).transpose • u = Pf.radius • u)
    (huv : ∑' S, u S * Pf.vec S = 1) (R₀ : V) :
    ∀ᵐ ω ∂markArrayLaw μ, ∀ S, Tendsto
      (fun n => (generationVector c n R₀ ω S : ℝ) / Pf.radius.toReal ^ n) atTop
      (𝓝 (filtration.limitProcess
        (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal)
        (markArrayLaw μ) ω * (u S).toReal)) := by
  refine ae_all_iff.2 fun S => ?_
  filter_upwards [ae_tendsto_sum_generation_div μ hc hbd Pf hρ1 hD hu huv
    (f := ({S} : Set V).indicator 1) ENNReal.one_ne_top
    (fun T => Set.indicator_le_self' (fun _ _ => zero_le_one) T |>.trans le_rfl) R₀] with ω hω
  simpa only [toReal_sum_generation_indicator_div, tsum_mul_indicator_eq] using hω

/-- **The type direction, coordinatewise, in mean square**: under offspring counts at most `bd`, a
bounded Perron vector `M • v = ρ • v` with `ρ > 1`, a Doeblin condition and a left eigenvector
`Mᵀ • u = ρ • u` with `⟨u, v⟩ = 1`, at every type `S`, `𝔼[(Z_n(S) / ρ ^ n - W u(S))²] → 0`, the
squares read in `[0, ∞]`. Here `M` is the mean kernel, `W` the limit of the additive martingale, and
every `μ R` is a probability law. -/
theorem tendsto_lintegral_sq_generationVector_div_sub [Countable V] (hc : MeasurableChildren c)
    {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pf : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ1 : 1 < Pf.radius) {nD : ℕ} {cD : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin nD cD 𝔡)
    {u : V → ℝ≥0∞}
    (hu : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).transpose • u = Pf.radius • u)
    (huv : ∑' S, u S * Pf.vec S = 1) (R₀ S : V) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (((generationVector c n R₀ ω S : ℝ) /
        Pf.radius.toReal ^ n - filtration.limitProcess
          (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) /
            Pf.radius ^ n).toReal) (markArrayLaw μ) ω * (u S).toReal) ^ 2)
        ∂markArrayLaw μ) atTop (𝓝 0) := by
  have h := tendsto_lintegral_sq_sum_generation_div_sub μ hc hbd Pf hρ1 hD hu huv
    (f := ({S} : Set V).indicator 1) ENNReal.one_ne_top
    (fun T => Set.indicator_le_self' (fun _ _ => zero_le_one) T |>.trans le_rfl) R₀
  simpa only [toReal_sum_generation_indicator_div, tsum_mul_indicator_eq] using h

/-! ### The variance of the limit -/

/-- The children's sum of `v` read on the sample: `𝔼[(∑_{gen 1} v)²]` from a type `T` is the second
moment `∫ (∑_S c T x S v S)² dμ_T`. Here every `μ R` is a probability law. -/
theorem lintegral_sq_sum_generation_one [Countable V] (hc : MeasurableChildren c)
    (v : V → ℝ≥0∞) (T : V) :
    ∫⁻ ω, (∑ w ∈ generation c 1 T ω, v (typeAt T w)) ^ 2 ∂markArrayLaw μ =
      ∫⁻ x, (∑' S, (c T x S : ℝ≥0∞) * v S) ^ 2 ∂μ T := by
  have hroot : MeasurePreserving (fun ω : Sample P => ω [] T) (markArrayLaw μ) (μ T) :=
    (measurePreserving_eval_infinitePi μ T).comp (measurePreserving_eval_infinitePi _ [])
  have hmeas : Measurable fun x : P T => (∑' S, (c T x S : ℝ≥0∞) * v S) ^ 2 :=
    measurable_apply_of_measurableSet_eq measurable_id (hc.measurableSet_eq T id)
      (F := fun f (_ : P T) => (∑' S, (f S : ℝ≥0∞) * v S) ^ 2) fun _ => measurable_const
  rw [← hroot.lintegral_comp hmeas]
  refine lintegral_congr fun ω => ?_
  rw [sum_generation_one]
  exact congrArg (· ^ 2) (sum_slots_eq_tsum _ _)

/-- **The second moment along an eigenvector, exactly**: for `M • v = ρ • v`, with
`s T = ∫ (∑_S c T x S v S)² dμ_T`,
`𝔼[(∑_{gen (n+1)} v)²] + ρ² (M ^ n • v²)(R₀) = ρ² 𝔼[(∑_{gen n} v)²] + (M ^ n • s)(R₀)`. Here `M` is
the mean kernel and every `μ R` is a probability law. -/
theorem lintegral_sq_sum_generation_succ_add [Countable V] (hc : MeasurableChildren c)
    {v : V → ℝ≥0∞} {ρ : ℝ≥0∞}
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v) (n : ℕ) (R₀ : V) :
    ∫⁻ ω, (∑ w ∈ generation c (n + 1) R₀ ω, v (typeAt R₀ w)) ^ 2 ∂markArrayLaw μ +
      ρ ^ 2 * (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n • fun T => v T ^ 2) R₀ =
    ρ ^ 2 * ∫⁻ ω, (∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) ^ 2 ∂markArrayLaw μ +
      (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n •
        fun T => ∫⁻ x, (∑' S, (c T x S : ℝ≥0∞) * v S) ^ 2 ∂μ T) R₀ := by
  have h := lintegral_sq_sum_generation_add_add μ hc n 1 R₀ v
  simp only [pow_one, hv, Pi.smul_apply, smul_eq_mul] at h
  have hs : Measurable fun ω : Sample P => (∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) ^ 2 :=
    (measurable_sum_generation hc n R₀ fun _ => measurable_const).pow_const 2
  simp_rw [mul_pow, ← Finset.mul_sum, mul_pow] at h
  rw [lintegral_const_mul _ (measurable_sum_generation hc n R₀ fun _ => measurable_const),
    lintegral_const_mul _ hs, lintegral_sum_generation_eq_pow_smul μ hc n R₀ (fun T => v T ^ 2)]
    at h
  simp_rw [lintegral_sq_sum_generation_one μ hc v] at h
  rwa [lintegral_sum_generation_eq_pow_smul μ hc n R₀
    (fun T => ∫⁻ x, (∑' S, (c T x S : ℝ≥0∞) * v S) ^ 2 ∂μ T)] at h

/-- **Harris's variance formula at countably many types**: under offspring counts at most `bd` and a
bounded Perron vector `M • v = ρ • v` with `ρ > 1`, the variance of the limit `W` of the additive
martingale from `R₀` is the sum of the series `∑_k ρ^{-2(k+1)} ∑_T M ^ k (R₀, T) σ²_T`, where
`σ²_T = 𝔼_T[⟨ξ, v⟩²] - (ρ v_T)²` is the variance of `⟨ξ_T, v⟩` (its mean is `(M • v)(T) = ρ v_T`).
Here `M` is the mean kernel and every `μ R` is a probability law. -/
theorem hasSum_variance_limitProcess_sum_generation_div [Countable V]
    (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pf : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ1 : 1 < Pf.radius) (R₀ : V) :
    HasSum (fun k => (∑' T, ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k) R₀
        T).toReal * ((∫⁻ x, (∑' S, (c T x S : ℝ≥0∞) * Pf.vec S) ^ 2 ∂μ T).toReal -
          (Pf.radius * Pf.vec T).toReal ^ 2)) / Pf.radius.toReal ^ (2 * (k + 1)))
      (Var[filtration.limitProcess
        (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal)
        (markArrayLaw μ); markArrayLaw μ]) := by
  have : Nonempty V := ⟨R₀⟩
  have hρtop := radius_ne_top_of_degree_le μ hc hbd Pf
  have hρ0 : Pf.radius ≠ 0 := (zero_lt_one.trans hρ1).ne'
  obtain ⟨a', ha', hva'⟩ := Pf.lower
  obtain ⟨b', hvb'⟩ := Pf.upper
  set ρ := Pf.radius
  set v := Pf.vec
  set s : V → ℝ≥0∞ := fun T => ∫⁻ x, (∑' S, (c T x S : ℝ≥0∞) * v S) ^ 2 ∂μ T
  have hvt : ∀ T, v T ≠ ⊤ := Pf.vec_ne_top
  have hsb : ∀ T, s T ≤ ((bd : ℝ≥0∞) ^ 1 * b') ^ 2 := fun T => by
    simp only [s]
    rw [← lintegral_sq_sum_generation_one μ hc v T]
    exact lintegral_le_const (ae_of_all _ fun ω => by
      gcongr; exact sum_generation_le_pow_mul hbd hvb' 1 T ω)
  have hst : ∀ T, s T ≠ ⊤ := fun T => ne_top_of_le_ne_top (by finiteness) (hsb T)
  have hσ : ∀ T, 0 ≤ (s T).toReal - (ρ * v T).toReal ^ 2 := fun T => by
    have hY : Measurable fun ω : Sample P => ∑ w ∈ generation c 1 T ω, v (typeAt T w) :=
      measurable_sum_generation hc 1 T fun _ => measurable_const
    have hJ := sq_lintegral_le_measure_mul_lintegral_sq (μ := markArrayLaw μ) hY.aemeasurable
      MeasurableSet.univ fun x hx => absurd (Set.mem_univ x) hx
    rw [measure_univ, one_mul] at hJ
    rw [lintegral_sum_generation_eq_pow_smul μ hc 1 T v, pow_one, Pf.eq,
      lintegral_sq_sum_generation_one μ hc v T] at hJ
    rw [sub_nonneg, ← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono (hst T) hJ
  -- the second moments
  set E : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, (∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) ^ 2
    ∂markArrayLaw μ
  have hEt : ∀ n, E n ≠ ⊤ := fun n => ne_top_of_le_ne_top (b := ((bd : ℝ≥0∞) ^ n * b') ^ 2)
    (by finiteness) (lintegral_le_const (ae_of_all _ fun ω => by
      gcongr; exact sum_generation_le_pow_mul hbd hvb' n R₀ ω))
  have hpow : ∀ n (h : V → ℝ≥0∞) (B : ℝ≥0∞), B ≠ ⊤ → (∀ T, h T ≤ B) →
      (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n • h) R₀ ≠ ⊤ := fun n h B hB hhB => by
    rw [← lintegral_sum_generation_eq_pow_smul μ hc n R₀ h]
    exact ne_top_of_le_ne_top (b := (bd : ℝ≥0∞) ^ n * B) (by finiteness)
      (lintegral_le_const (ae_of_all _ fun ω => sum_generation_le_pow_mul hbd hhB n R₀ ω))
  have hmv : ∀ n, (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n • fun T => v T ^
      2) R₀ ≠ ⊤ :=
    fun n =>
    hpow n _ ((b' : ℝ≥0∞) ^ 2) (by finiteness) fun T => by gcongr; exact hvb' T
  have hms : ∀ n, (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n •
      s) R₀ ≠ ⊤ := fun n => hpow n s _ (by finiteness) hsb
  have htoR : ∀ n (h : V → ℝ≥0∞), (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n •
      h) R₀ ≠ ⊤ → (∀ T, h T ≠ ⊤) →
      ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n • h)
          R₀).toReal = ∑' T, ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^
              n) R₀ T).toReal * (h T).toReal ∧
        Summable fun T => ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n) R₀
            T).toReal * (h T).toReal := fun n h hne _ => by
    rw [NonnegKernel.smul_apply] at hne ⊢
    refine ⟨?_, ?_⟩
    · rw [ENNReal.tsum_toReal_eq fun T => ENNReal.ne_top_of_tsum_ne_top hne T]
      simp_rw [ENNReal.toReal_mul]
    · simpa only [ENNReal.toReal_mul] using ENNReal.summable_toReal hne
  -- the series term
  have hterm : ∀ n, ∑' T, ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n) R₀
      T).toReal * ((s T).toReal - (ρ * v T).toReal ^ 2) =
      ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n • s)
          R₀).toReal - ρ.toReal ^ 2 * ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n •
              fun T => v T ^ 2) R₀).toReal :=
    fun n => by
    obtain ⟨e1, s1⟩ := htoR n s (hms n) hst
    obtain ⟨e2, s2⟩ := htoR n (fun T => v T ^ 2) (hmv n) fun T => ENNReal.pow_ne_top (hvt T)
    rw [e1, e2, ← tsum_mul_left, ← Summable.tsum_sub s1 (s2.mul_left _)]
    refine tsum_congr fun T => ?_
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]
    ring
  -- the step
  have hstep : ∀ n, (E (n + 1)).toReal + ρ.toReal ^ 2 * ((MultitypeGaltonWatson.meanKernel
      (offspringLaw c μ) ^ n • fun T => v T ^ 2) R₀).toReal =
      ρ.toReal ^ 2 * (E n).toReal + ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n • s)
          R₀).toReal := fun n => by
    have h := lintegral_sq_sum_generation_succ_add μ hc Pf.eq n R₀
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_add (hEt _) (ENNReal.mul_ne_top (ENNReal.pow_ne_top hρtop) (hmv n)),
      ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.pow_ne_top hρtop) (hEt n)) (hms n),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow] at h'
  -- the real second moments of the martingale
  have hρr : 0 < ρ.toReal := ENNReal.toReal_pos hρ0 hρtop
  have hint : ∀ n, ∫ ω, ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n).toReal ^ 2
      ∂markArrayLaw μ = (E n).toReal / ρ.toReal ^ (2 * n) := fun n => by
    have hX := (measurable_sum_generation_div (v := v) (ρ := ρ) hc n R₀).mono
      (filtration.le n) le_rfl
    simp_rw [← ENNReal.toReal_pow]
    rw [integral_toReal (hX.pow_const 2).aemeasurable (ae_of_all _ fun ω => (ENNReal.pow_ne_top
      (ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun _ _ => hvt _) (pow_ne_zero _ hρ0))).lt_top)]
    simp_rw [div_eq_mul_inv, mul_pow]
    rw [lintegral_mul_const _ ((measurable_sum_generation hc n R₀ fun _ =>
      measurable_const).pow_const 2), ENNReal.toReal_mul, ← ENNReal.inv_pow,
      ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_pow, ← pow_mul, mul_comm n 2]
    simp only [ENNReal.toReal_pow]
    rfl
  set t : ℕ → ℝ := fun k => (∑' T, ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k) R₀
      T).toReal * ((s T).toReal -
    (ρ * v T).toReal ^ 2)) / ρ.toReal ^ (2 * (k + 1))
  have hpartial : ∀ n, ∑ k ∈ Finset.range n, t k =
      (E n).toReal / ρ.toReal ^ (2 * n) - (v R₀).toReal ^ 2 := fun n => by
    induction n with
    | zero => simp [E, ENNReal.toReal_pow]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [t, hterm]
      have h := hstep n
      have hρn : ρ.toReal ^ (2 * n) ≠ 0 := by positivity
      have hρ2 : ρ.toReal ^ 2 ≠ 0 := by positivity
      rw [show (E (n + 1)).toReal = ρ.toReal ^ 2 * (E n).toReal +
        ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n • s) R₀).toReal -
        ρ.toReal ^ 2 * ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n •
          fun T => v T ^ 2) R₀).toReal by linarith,
        show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
      field_simp
      ring
  -- the limit
  have h2 := lintegral_sq_sum_le_of_degree_le μ hbd (ENNReal.coe_pos.2 ha') ENNReal.coe_ne_top
    hva' hvb' ρ
  have hK : ((bd : ℝ≥0∞) * b') ^ 2 / (a' : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (by finiteness) (by exact_mod_cast ha'.ne')
  have hL2 := memLp_sum_generation_div μ hc Pf.eq hvt h2 hK hρ1 hρtop R₀
  have hW := Filtration.memLp_limitProcess_of_integral_sq_le (ℱ := filtration) hL2
    (integral_sq_sum_generation_div_le μ hc Pf.eq hvt h2 hK hρ1 hρtop R₀)
  have hlim := tendsto_integral_sq_of_tendsto_eLpNorm_two hL2 hW
    (tendsto_eLpNorm_sum_generation_div_sub_limitProcess μ hc Pf.eq hvt h2 hK hρ1 hρtop R₀)
  have hlim' := hlim.congr fun n => hint n
  rw [variance_eq_sub hW, integral_limitProcess_sum_generation_div μ hc Pf.eq hvt h2 hK hρ1
    hρtop R₀]
  refine (hasSum_iff_tendsto_nat_of_nonneg (f := t) (fun k => div_nonneg (tsum_nonneg fun T =>
    mul_nonneg ENNReal.toReal_nonneg (hσ T)) (by positivity)) _).2 ?_
  simp_rw [hpartial]
  simpa only [Pi.pow_apply] using hlim'.sub_const ((v R₀).toReal ^ 2)

end MarkedGaltonWatson
