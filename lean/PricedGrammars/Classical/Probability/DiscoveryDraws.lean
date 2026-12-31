/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.Classical.Probability.CountingFunction
public import PricedGrammars.Classical.Probability.KarlinOccupancy
public import PricedGrammars.Classical.Probability.Occupancy
import PricedGrammars.Classical.Probability.DiscoveryCeiling
import PricedGrammars.Classical.Probability.DiscoveryEndpoint
import PricedGrammars.Classical.Probability.DiscoveryReduction

/-!
# Repeated draws from one law on a countable set: the counting ceiling and the discovery exponent

Fix a probability law on a countable set and draw from it independently for ever. Two numbers
describe how fast the sample exhausts the set: the **counting function** `ν(x)`, the number of
values of mass at least `1/x`, and the **distinct count** `U(N)`, the number of distinct values
among the first `N` draws. This file ties them together at one law, at the order of the powered
mass sum.

The elementary half is Markov's inequality on the atom masses: at every nonnegative order `β` the
counting function is capped by `x^β` times the `β`-th powered sum of the atoms. The probabilistic
half is the occupancy sandwich: the expected distinct count of `N` draws is at least `(1 − e⁻¹)`
times `ν(N)` and, for `0 < β ≤ 1`, at most `N^β` times that same powered sum. Together they make the
exponent of the powered sum an upper bound on the almost-sure exponent of `U(N)`, and — with a
counting floor of the same exponent — its exact value.

## Main results

* `ProbabilityTheory.Occupancy.nu_le_rpow_mul_tsum` — the counting ceiling `ν(x) ≤ x^β Y(β)` at
  every positive horizon and every nonnegative order.
* `ProbabilityTheory.Occupancy.mul_nu_le_lintegral_distinctCount` — the occupancy floor
  `(1 − e⁻¹)·ν(N) ≤ 𝔼 U(N)` on the expected distinct count of a batch of `N ≥ 1` draws, in the
  extended reals.
* `ProbabilityTheory.Occupancy.integral_distinctCount_le_toReal` — the occupancy ceiling `𝔼 U(N) ≤
  Y(β)·N^β`
  read as a Bochner integral, at `0 < β ≤ 1` with `Y(β)` finite.
* `ProbabilityTheory.Occupancy.exists_const_mul_rpow_integral_distinctCount_le` — the ceiling with
  one constant per slack: `E[U(N)] ≤ c·N^(γ+ε)` for `N ≥ 1`, when `0 ≤ γ < 1` and the powered sum is
  finite at every order in `(γ, 1)`.
* `ProbabilityTheory.Occupancy.ae_limsup_log_distinctCountUpto_le` — **the almost-sure ceiling**:
  the upper exponent of the distinct count is at most any `γ ∈ [0, 1)` such that the powered sum
  is finite at every order in `(γ, 1)`, including `γ = 0`.
* `ProbabilityTheory.Occupancy.ae_tendsto_log_distinctCountUpto_of_zero`,
  `ProbabilityTheory.Occupancy.ae_tendsto_log_distinctCountUpto` — **the almost-sure exponent**: the
  two-sided
  statement, at a vanishing exponent and at a positive one with a counting floor.

## Modeling decisions

* **One law, drawn for ever.** The almost-sure statements are at the constant family
  `fun _ : ℕ => P` and the infinite product it generates; the batch bounds
  (`mul_nu_le_lintegral_distinctCount`, `integral_distinctCount_le_toReal`,
  `exists_const_mul_rpow_integral_distinctCount_le`) are at the finite product
  `Measure.pi fun _ : Fin N => P`.
* **Lemmas from other modules.** The batch mean read against the infinite product
  (`ProbabilityTheory.Occupancy.lintegral_prefixSample_distinctCount` of `AlmostSureExponent`), the
  occupancy
  ceiling in the extended reals
  (`ProbabilityTheory.Occupancy.lintegral_distinctCount_le_rpow_mul_tsum` of
  `Occupancy`), the trivial floor `1 ≤ 𝔼 U(N)`
  (`ProbabilityTheory.Occupancy.one_le_integral_distinctCount` of
  `DiscoveryEndpoint`) and the trivial floor on the lower exponent
  (`ProbabilityTheory.Occupancy.zero_le_liminf_log_distinctCountUpto` of `DiscoveryCeiling`) are
  used here.
* **The powered sum is an extended real.** No finiteness of the powered sum is assumed in the
  bounds themselves: where it is infinite the ceiling is vacuous, which is the correct reading.
  Finiteness enters only where a real-valued constant is produced.
* **A vanishing exponent is not excluded.** The batch ceiling carries the exponent `γ + ε` with a
  strictly positive slack `ε`. The almost-sure ceiling is stated at every `γ ∈ [0, 1)` by
  intersecting over a null sequence of slacks, so a law whose powered sum is finite at every
  positive order is covered.
* **The floor is the counting function, not the mean.** The almost-sure floor takes an eventual
  polynomial lower bound on the counting function; nothing here produces such a bound, and no
  statement asserts one.

## Scope

1. **No sharpness.** Nothing here says the counting ceiling or either occupancy bound is attained,
   nor that the almost-sure ceiling is an equality without a counting floor.
2. **No ratio limit.** The convergence of `U(N)/ν(N)` is not treated here; only the logarithmic
   exponent is.
3. **No regular variation.** Nothing here assumes or proves regular variation of the counting
   function.
4. **Nothing about the law's origin.** The law is an arbitrary probability measure on a countable
   measurable space with measurable singletons; no structure of the set drawn from is used.

## References

* S. Karlin, *Central limit theorems for certain infinite urn schemes*, J. Math. Mech. 17 (1967),
  373–401.
* A. Gnedin, B. Hansen and J. Pitman, *Notes on the occupancy problem with infinitely many boxes*,
  Probab. Surveys 4 (2007), 146–171.

## Tags

occupancy, distinct count, counting function, Markov inequality, almost-sure exponent, powered sum
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace ProbabilityTheory.Occupancy

/-! ### The counting ceiling at one law -/

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **The counting ceiling**: at every positive horizon and every nonnegative order, the number of
atoms of mass at least `1/x` is at most `x^β` times the `β`-th powered sum of the atom masses.
Markov's inequality on the atom masses, read in the extended reals. -/
theorem nu_le_rpow_mul_tsum (P : Measure T) [IsProbabilityMeasure P] {x β : ℝ} (hx : 0 < x)
    (hβ : 0 ≤ β) :
    (ProbabilityTheory.Occupancy.nu (ProbabilityTheory.Occupancy.atomMass P) x : ℝ≥0∞)
      ≤ ENNReal.ofReal x ^ β * ∑' τ : T, P {τ} ^ β := by
  classical
  have hsum : Summable (ProbabilityTheory.Occupancy.atomMass P)
      := ProbabilityTheory.Occupancy.summable_atomMass P
  have hfin : (ProbabilityTheory.Occupancy.heavySet (ProbabilityTheory.Occupancy.atomMass P)
      x).Finite :=
    ProbabilityTheory.Occupancy.finite_heavySet hsum hx
  have hcard : (ProbabilityTheory.Occupancy.nu (ProbabilityTheory.Occupancy.atomMass P) x : ℝ)
      ≤ x ^ β * ∑ τ ∈ hfin.toFinset, ProbabilityTheory.Occupancy.atomMass P τ ^ β := by
    have hmem : ∀ τ ∈ hfin.toFinset, 1 / x ≤ ProbabilityTheory.Occupancy.atomMass P τ := by
      intro τ hτ
      exact ProbabilityTheory.Occupancy.mem_heavySet_iff.1 (hfin.mem_toFinset.1 hτ)
    have := ProbabilityTheory.Occupancy.card_le_rpow_mul_sum (p
        := ProbabilityTheory.Occupancy.atomMass P) hx hβ hmem
    rwa [ProbabilityTheory.Occupancy.nu, Set.ncard_eq_toFinset_card _ hfin]
  have hatom : ∀ τ : T, ENNReal.ofReal (ProbabilityTheory.Occupancy.atomMass P τ) = P {τ} := fun τ
      =>
    ENNReal.ofReal_toReal (measure_ne_top P {τ})
  calc (ProbabilityTheory.Occupancy.nu (ProbabilityTheory.Occupancy.atomMass P) x : ℝ≥0∞)
      = ENNReal.ofReal ((ProbabilityTheory.Occupancy.nu (ProbabilityTheory.Occupancy.atomMass P) x :
          ℝ)) := by
        rw [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (x ^ β * ∑ τ ∈ hfin.toFinset, ProbabilityTheory.Occupancy.atomMass P τ ^ β)
        :=
        ENNReal.ofReal_le_ofReal hcard
    _ = ENNReal.ofReal x ^ β * ∑ τ ∈ hfin.toFinset, P {τ} ^ β := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hx.le β), ENNReal.ofReal_rpow_of_pos hx,
          ENNReal.ofReal_sum_of_nonneg
            (fun τ _ => Real.rpow_nonneg (ProbabilityTheory.Occupancy.atomMass_nonneg P τ) β)]
        refine congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
        rw [← ENNReal.ofReal_rpow_of_nonneg (ProbabilityTheory.Occupancy.atomMass_nonneg P τ) hβ,
            hatom τ]
    _ ≤ ENNReal.ofReal x ^ β * ∑' τ : T, P {τ} ^ β := by
        gcongr
        exact ENNReal.sum_le_tsum _

/-! ### The occupancy sandwich on a batch -/

/-- **The occupancy floor at a batch**: the expected number of distinct values among `N` draws from
one law is at least `(1 − e⁻¹)` times the number of atoms of mass at least `1/N`, for `N ≥ 1`. -/
theorem mul_nu_le_lintegral_distinctCount (P : Measure T) [IsProbabilityMeasure P] {N : ℕ}
    (hN : 1 ≤ N) :
    ENNReal.ofReal (1 - Real.exp (-1)) *
        (ProbabilityTheory.Occupancy.nu (ProbabilityTheory.Occupancy.atomMass P) (N : ℝ) : ℝ≥0∞)
      ≤ ∫⁻ ω : Fin N → T, (Occupancy.distinctCount ω : ℝ≥0∞) ∂(Measure.pi fun _ : Fin N => P) := by
  classical
  have hsum : Summable (ProbabilityTheory.Occupancy.atomMass P)
      := ProbabilityTheory.Occupancy.summable_atomMass P
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfin : (ProbabilityTheory.Occupancy.heavySet (ProbabilityTheory.Occupancy.atomMass P) (N :
      ℝ)).Finite :=
    ProbabilityTheory.Occupancy.finite_heavySet hsum hN0
  have hsub : ProbabilityTheory.Occupancy.heavySet (ProbabilityTheory.Occupancy.atomMass P) (N : ℝ)
      ⊆ {τ : T | 1 ≤ Occupancy.hits (fun _ : Fin N => P) τ} := by
    intro τ hτ
    have hτ' : 1 / (N : ℝ) ≤ ProbabilityTheory.Occupancy.atomMass P τ :=
      ProbabilityTheory.Occupancy.mem_heavySet_iff.1 hτ
    have hreal : (1 : ℝ) ≤ (N : ℝ) * ProbabilityTheory.Occupancy.atomMass P τ := by
      rw [mul_comm]
      exact (div_le_iff₀ hN0).1 hτ'
    have hE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((N : ℝ) * ProbabilityTheory.Occupancy.atomMass P τ) := by
      simpa using ENNReal.ofReal_le_ofReal hreal
    have hatom : ENNReal.ofReal (ProbabilityTheory.Occupancy.atomMass P τ) = P {τ} :=
      ENNReal.ofReal_toReal (measure_ne_top P {τ})
    have hhits : Occupancy.hits (fun _ : Fin N => P) τ
        = ENNReal.ofReal ((N : ℝ) * ProbabilityTheory.Occupancy.atomMass P τ) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, hatom, Occupancy.hits]
      simp [Finset.sum_const]
    change (1 : ℝ≥0∞) ≤ Occupancy.hits (fun _ : Fin N => P) τ
    rw [hhits]
    exact hE
  refine le_trans ?_ (Occupancy.mul_encard_le_lintegral_distinctCount (fun _ : Fin N => P))
  gcongr
  have hcast : ((ProbabilityTheory.Occupancy.heavySet (ProbabilityTheory.Occupancy.atomMass P) (N :
      ℝ)).encard : ℕ∞)
      ≤ ({τ : T | 1 ≤ Occupancy.hits (fun _ : Fin N => P) τ}.encard : ℕ∞) :=
    Set.encard_mono hsub
  have hnu : (ProbabilityTheory.Occupancy.nu (ProbabilityTheory.Occupancy.atomMass P) (N : ℝ) : ℕ∞)
      = ((ProbabilityTheory.Occupancy.heavySet (ProbabilityTheory.Occupancy.atomMass P) (N :
          ℝ)).encard : ℕ∞) :=
    (hfin.encard_eq_coe_toFinset_card ▸ by
      rw [ProbabilityTheory.Occupancy.nu, Set.ncard_eq_toFinset_card _ hfin])
  have := (ENat.toENNReal_le).2 (hnu ▸ hcast)
  simpa using this

/-! ### The batch mean as a Bochner integral -/

/-- The occupancy ceiling, read as a Bochner integral against a finite powered sum. -/
theorem integral_distinctCount_le_toReal (P : Measure T) [IsProbabilityMeasure P] {N : ℕ} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hY : ∑' τ : T, P {τ} ^ β ≠ ⊤) :
    ∫ ω : Fin N → T, (Occupancy.distinctCount ω : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      ≤ (∑' τ : T, P {τ} ^ β).toReal * (N : ℝ) ^ β := by
  have hle := lintegral_distinctCount_le_rpow_mul_tsum P (N := N) hβ0 hβ1
  rw [ProbabilityTheory.Occupancy.lintegral_distinctCount_eq_ofReal] at hle
  have hne : (N : ℝ≥0∞) ^ β * ∑' τ : T, P {τ} ^ β ≠ ⊤ :=
    ENNReal.mul_ne_top (by
      refine ENNReal.rpow_ne_top_of_nonneg hβ0.le ?_
      exact ENNReal.natCast_ne_top N) hY
  have := (ENNReal.ofReal_le_iff_le_toReal hne).1 hle
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast, mul_comm] at this

/-- The occupancy ceiling with one constant per slack: if the powered sum is finite at every order
in `(γ, 1)`, where `0 ≤ γ < 1`, every slack `ε > 0` has a constant `c > 0` with
`E[U(N)] ≤ c·N^(γ+ε)`. -/
theorem exists_const_mul_rpow_integral_distinctCount_le (P : Measure T) [IsProbabilityMeasure P]
    {γ : ℝ} (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hY : ∀ β : ℝ, γ < β → β < 1 → ∑' τ : T, P {τ} ^ β ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      ∫ ω : Fin N → T, (Occupancy.distinctCount ω : ℝ) ∂(Measure.pi fun _ : Fin N => P)
        ≤ c * (N : ℝ) ^ (γ + ε) := by
  set β : ℝ := γ + min ε ((1 - γ) / 2) with hβdef
  have hmin : 0 < min ε ((1 - γ) / 2) := lt_min hε (by linarith)
  have hβ0 : 0 < β := by have := hmin; simp only [hβdef]; linarith
  have hβ1 : β < 1 := by
    have h2 : min ε ((1 - γ) / 2) ≤ (1 - γ) / 2 := min_le_right _ _
    simp only [hβdef]; linarith
  have hYβ := hY β (by simp only [hβdef]; linarith) hβ1
  refine ⟨(∑' τ : T, P {τ} ^ β).toReal + 1, by positivity, fun N hN => ?_⟩
  have hNle : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmono : (N : ℝ) ^ β ≤ (N : ℝ) ^ (γ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hNle
      (by have := min_le_left ε ((1 - γ) / 2); simp only [hβdef]; linarith)
  calc ∫ ω : Fin N → T, (Occupancy.distinctCount ω : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      ≤ (∑' τ : T, P {τ} ^ β).toReal * (N : ℝ) ^ β :=
        integral_distinctCount_le_toReal P hβ0 hβ1.le hYβ
    _ ≤ ((∑' τ : T, P {τ} ^ β).toReal + 1) * (N : ℝ) ^ (γ + ε) := by
        have h1 : (0 : ℝ) ≤ (∑' τ : T, P {τ} ^ β).toReal := ENNReal.toReal_nonneg
        have h2 : (0 : ℝ) ≤ (N : ℝ) ^ β := Real.rpow_nonneg (by linarith) _
        nlinarith [Real.rpow_nonneg (show (0:ℝ) ≤ (N:ℝ) by linarith) (γ + ε)]

/-! ### The almost-sure exponent of the distinct count -/

/-- **The almost-sure ceiling.** If the powered sum is finite at every order strictly between `γ`
and one, then almost every run has upper exponent at most `γ`. The order `γ` itself may be zero,
where the ceiling does not reach: the conclusion is obtained by intersecting it over a null sequence
of slacks. Here `0 ≤ γ < 1`. -/
theorem ae_limsup_log_distinctCountUpto_le (P : Measure T) [IsProbabilityMeasure P] {γ : ℝ}
    (hγ : 0 ≤ γ) (hlt : γ < 1) (hY : ∀ β : ℝ, γ < β → β < 1 → ∑' τ : T, P {τ} ^ β ≠ ⊤) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      limsup (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log
          N) atTop
        ≤ γ := by
  have key : ∀ n : ℕ, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      limsup (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log
          N) atTop
        ≤ γ + (1 - γ) / (n + 1) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hδ : 0 < (1 - γ) / (n + 1) := by
      apply div_pos (by linarith) hn
    refine ProbabilityTheory.Occupancy.ae_limsup_log_distinct_le (μ := fun _ : ℕ => P)
      (β := γ + (1 - γ) / (n + 1)) (by linarith) ?_
    intro ε hε
    obtain ⟨c, hc, hle⟩ := exists_const_mul_rpow_integral_distinctCount_le P hγ hlt hY
      (ε := (1 - γ) / (n + 1) + ε) (by linarith)
    refine ⟨c, hc, fun N hN => ?_⟩
    have := hle N hN
    rwa [show γ + ((1 - γ) / (n + 1) + ε) = γ + (1 - γ) / (n + 1) + ε by ring] at this
  rw [← ae_all_iff] at key
  filter_upwards [key] with ω hω
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 - γ) / ε)
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlt' : (1 - γ) / (n + 1) < ε := by
    rw [div_lt_iff₀ hn0]
    have h1 : (1 - γ) / ε < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hε] at h1
    linarith
  exact le_trans (hω n) (by linarith)

/-- **The almost-sure exponent at a vanishing order**: if the powered sum is finite at every order
in `(0,1)`, the exponent of the distinct count tends to zero almost surely. -/
theorem ae_tendsto_log_distinctCountUpto_of_zero (P : Measure T) [IsProbabilityMeasure P]
    (hY : ∀ β : ℝ, 0 < β → β < 1 → ∑' τ : T, P {τ} ^ β ≠ ⊤) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log
          N)
        atTop (𝓝 0) := by
  refine ProbabilityTheory.Occupancy.ae_tendsto_log_distinct ?_ ?_
  · exact Filter.Eventually.of_forall fun ω => zero_le_liminf_log_distinctCountUpto ω
  · exact ae_limsup_log_distinctCountUpto_le P le_rfl one_pos hY

/-- **The almost-sure exponent with a counting floor**: at a positive order past which the powered
sum is finite, and with the counting function eventually at least `N^β` for every `β` below that
order, the exponent of the distinct count tends to it almost surely. Here the order lies in
`(0, 1)`. -/
theorem ae_tendsto_log_distinctCountUpto (P : Measure T) [IsProbabilityMeasure P] {γ : ℝ}
    (hγ : 0 < γ) (hlt : γ < 1) (hY : ∀ β : ℝ, γ < β → β < 1 → ∑' τ : T, P {τ} ^ β ≠ ⊤)
    (hfloor : ∀ β : ℝ, 0 < β → β < γ → ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ β ≤ ProbabilityTheory.Occupancy.nuR (ProbabilityTheory.Occupancy.atomMass P) (N :
          ℝ)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log
          N)
        atTop (𝓝 γ) := by
  have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  refine ProbabilityTheory.Occupancy.ae_tendsto_log_of_counting_exponent (fun _ : ℕ => P) hγ
    (k := 1 - Real.exp (-1)) (by linarith)
    (ν := fun _ N => ProbabilityTheory.Occupancy.nuR (ProbabilityTheory.Occupancy.atomMass P) (N :
        ℝ)) ?_ ?_ hfloor ?_
  · intro _ N hN
    have hlow := mul_nu_le_lintegral_distinctCount P hN
    rw [ProbabilityTheory.Occupancy.lintegral_distinctCount_eq_ofReal] at hlow
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hI : (0 : ℝ) ≤ ∫ ω : Fin N → T, (Occupancy.distinctCount ω : ℝ)
        ∂(Measure.pi fun _ : Fin N => P) :=
      le_trans zero_le_one (one_le_integral_distinctCount P hN)
    rw [ProbabilityTheory.Occupancy.nuR_of_pos hN0]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by linarith)] at hlow
    exact (ENNReal.ofReal_le_ofReal_iff hI).1 hlow
  · intro N hN
    exact lt_of_lt_of_le zero_lt_one (one_le_integral_distinctCount P hN)
  · intro ε hε
    exact exists_const_mul_rpow_integral_distinctCount_le P hγ.le hlt hY hε

end ProbabilityTheory.Occupancy
