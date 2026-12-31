/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.WindowCount
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Census.WideningGrid
public import PricedGrammars.Pricing.ComponentPassSolve
import PricedGrammars.Classical.Convex.GradedPressure
import PricedGrammars.DerivationLaw.Census.CensusCountingRegular
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.PricedDiscoveryLaw
import PricedGrammars.DerivationLaw.Collision.PoweredSystemFloor

/-!
# The raw exponent a widening grid reads is a counting floor

A widening parameter grid reads, at a horizon `x`, finitely many tuples `(n, β, u, u', a, δ)` off
the stratum sums `S_n(·)` of the derivations from a start, and reads the raw exponent
`certExponent`: the largest value `log((1 − ε₊ − ε₋) S_n(β) e^{β(a−δ)n}) / log x` over the tuples
that qualify. This file proves that reading honest and proves the facts about the grid that its
tightness uses; tightness is in
`PricedGrammars.DerivationLaw.Census.FlooredCertificateFromDrawnRows`. Every statement here is
stated at the raw reading, which may be negative; the floored
certificate is `max 0` of it (`WideningGrid.flooredCertExponent`, module `CertificateFloor`), and
the word "certificate" in this file names the Chernoff argument, never a number.

The mechanism is one Chernoff window per tuple. At the grade `n` the derivations whose
information `−log P` lies in the window `[(a−δ)n, (a+δ)n]` carry, under the `β`-powered weights,
at least the mass `1 − ε₊ − ε₋`: the two error terms are exactly the two Chernoff tails at the
shifted orders `β − u` and `β + u'`. Each window derivation has probability at least
`e^{−(a+δ)n}` and powered weight at most `e^{−β(a−δ)n}`, which turns the mass into a count at the
horizon `e^{(a+δ)n}`.

## Main results

* `WideningCertificate.one_sub_le_bandMass` — the window mass is at least one minus the two tail
  bounds, whatever they are.
* `WideningCertificate.mul_le_bandCard` — the window count of one finite graded family at one
  tuple.
* `WideningCertificate.mul_le_countingFunction` — the tuple bound
  `(1 − ε₊ − ε₋) S_n(β) e^{β(a−δ)n} ≤ ν(e^{(a+δ)n})` at priced rows, for `β ≥ 0` and positive shifts
  `u, u'`.
* `WideningCertificate.rpow_certExponent_le_countingFunction` — `x ^ certExponent ≤ ν(x)` at priced
  rows, at every horizon `x > 1` where a tuple qualifies.
* `WideningCertificate.certExponent_le_one` — at priced rows the raw reading never exceeds one at
  any horizon `x > 1`.
* `WideningCertificate.certificate_bounds` — the three statements above, packaged.
* `WideningCertificate.countingFunction_le_self`, `WideningCertificate.value_eq_log_div`,
  `WideningCertificate.toReal_strataSum_antitone` — the ceiling `ν(x) ≤ x` at priced rows and
  `x > 0`, the value of a qualifying tuple as a logarithm, and the stratum sums of priced rows
  decreasing in the order.
* `WideningCertificate.eventually_slack`, `WideningCertificate.le_ceil_mul_div`,
  `WideningCertificate.floor_mul_div_le`, `WideningCertificate.exists_mem_gridTuples_near`,
  `WideningCertificate.mul_div_le_quarter` — steps of the tightness: Chernoff slacks at every
  small shift and rounding to the grid's lattice.

## Modeling decisions

* **Drawn rows.** The rows are the output of a priced grammar or the drawn rows of a
  cut pricing (`Skeleton.IsDrawnRows`), on a skeleton; properness, positivity and
  subcriticality are derived from these, not assumed.
* **No hypothesis beyond the tuple's shape in the tuple bound.** The tuple bound needs only
  `β ≥ 0` and positive shifts `u, u'`; it holds also when `ε₊ + ε₋ ≥ 1` (its left side is then
  nonpositive) and at an empty grade (where the left side vanishes).
* **Analysis-only tilt.** The `β`-powered weights of a finite grade are a device of the counting
  argument (`ProbabilityTheory.QuasiPower.tiltMass`); no row, law or probability is edited.
* **The raw reading, not the certificate.** `WideningGrid.certExponent` is the raw grid reading
  and may be negative; the certificate is `max 0` of it. The counting bound and the ceiling
  are carried across to the certificate in the module `CertificateFloor`, which is the floored
  reading's home; nothing here is a statement about that number.

## Scope

1. **No tightness here.** Nothing here says the reading approaches the discovery exponent.
2. **No computation model.** Nothing here counts operations or models rounding of the arithmetic.
-/

@[expose] public section

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace WideningCertificate

open ProbabilityTheory.QuasiPower

section Finite

variable {T : Type*} [Fintype T]

/-- **The window mass is at least one minus the two tail bounds.** If the upper tail `{b ≤ −log p}`
carries tilted mass at most `εU` and the lower tail `{−log p ≤ a}` at most `εL`, the window
`{a ≤ −log p ≤ b}` carries at least `1 − εU − εL`. Here `p` is strictly positive, the tilt is at an
order `γ` and the sum of `p^γ` is positive. -/
theorem one_sub_le_bandMass {p : T → ℝ} {γ : ℝ} (hp0 : ∀ τ, 0 < p τ)
    (hSγ : 0 < gradedSum p γ) {a b εU εL : ℝ}
    (hU : (Finset.univ.filter (fun τ => b ≤ logStat p τ)).sum (tiltMass p γ) ≤ εU)
    (hL : (Finset.univ.filter (fun τ => logStat p τ ≤ a)).sum (tiltMass p γ) ≤ εL) :
    1 - εU - εL ≤ (Finset.univ.filter
      (fun τ => a ≤ logStat p τ ∧ logStat p τ ≤ b)).sum (tiltMass p γ) := by
  classical
  set U := Finset.univ.filter (fun τ => b ≤ logStat p τ) with hUdef
  set L := Finset.univ.filter (fun τ => logStat p τ ≤ a) with hLdef
  set B := Finset.univ.filter (fun τ => a ≤ logStat p τ ∧ logStat p τ ≤ b) with hBdef
  have hnn : ∀ τ, 0 ≤ tiltMass p γ τ := fun τ => tiltMass_nonneg hp0 τ
  have hsub : Bᶜ ⊆ U ∪ L := by
    intro τ hτ
    have hnotB : ¬ (a ≤ logStat p τ ∧ logStat p τ ≤ b) := by
      have h := Finset.mem_compl.mp hτ
      rw [hBdef, Finset.mem_filter] at h
      exact fun hp => h ⟨Finset.mem_univ _, hp⟩
    rw [Finset.mem_union, hUdef, hLdef, Finset.mem_filter, Finset.mem_filter]
    rcases not_and_or.mp hnotB with h | h
    · exact Or.inr ⟨Finset.mem_univ _, (not_le.mp h).le⟩
    · exact Or.inl ⟨Finset.mem_univ _, (not_le.mp h).le⟩
  have hBc : Bᶜ.sum (tiltMass p γ) ≤ U.sum (tiltMass p γ) + L.sum (tiltMass p γ) := by
    have h1 : Bᶜ.sum (tiltMass p γ) ≤ (U ∪ L).sum (tiltMass p γ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun τ _ _ => hnn τ)
    have h2 := Finset.sum_union_inter (s₁ := U) (s₂ := L) (f := tiltMass p γ)
    have h3 : 0 ≤ (U ∩ L).sum (tiltMass p γ) := Finset.sum_nonneg fun τ _ => hnn τ
    linarith
  have hsplit : B.sum (tiltMass p γ) + Bᶜ.sum (tiltMass p γ) = 1 := by
    rw [Finset.sum_add_sum_compl]; exact tiltMass_sum_eq_one hSγ
  linarith

/-- **The window count of a finite graded family at one tuple.** With the Chernoff error terms
`ε₊ = e^{−ub} S(β−u)/S(β)` and `ε₋ = e^{u'a} S(β+u')/S(β)`, the window `[a, b]` of the information
statistic has at least `(1 − ε₊ − ε₋) S(β) e^{βa}` atoms. Here `p` is strictly positive, `S(β)` is
the sum of `p^β`, `β ≥ 0` and `u, u' > 0`. -/
theorem mul_le_bandCard {p : T → ℝ} (hp0 : ∀ τ, 0 < p τ) {β u u' a b : ℝ} (hβ : 0 ≤ β)
    (hu : 0 < u) (hu' : 0 < u') :
    (1 - Real.exp (-(u * b)) * gradedSum p (β - u) / gradedSum p β
        - Real.exp (u' * a) * gradedSum p (β + u') / gradedSum p β) * gradedSum p β *
        Real.exp (β * a)
      ≤ (Finset.bandCard p a b : ℝ) := by
  rcases (gradedSum_nonneg (fun τ => (hp0 τ).le) β).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, zero_mul]
    exact Nat.cast_nonneg _
  · have hU := upperTail_chernoff hp0 β b u hu
    have hL := lowerTail_chernoff hp0 β a u' hu'
    rw [← mul_div_assoc] at hU hL
    have hmass := one_sub_le_bandMass hp0 hpos hU hL
    rw [Finset.bandCard_def]
    exact card_ge_of_mass hp0 hβ hpos hmass (fun τ hτ => (Finset.Band.mem_iff.1 hτ).1)

end Finite

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **The tuple bound.** At priced rows on a skeleton, every tuple with
`β ≥ 0` and positive shifts `u, u'` certifies
`(1 − ε₊ − ε₋) S_n(β) e^{β(a−δ)n} ≤ ν(e^{(a+δ)n})`. -/
theorem mul_le_countingFunction (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (p : WideningGrid.Tuple) (hβ : 0 ≤ p.β) (hu : 0 < p.u) (hu' : 0 < p.u') :
    (1 - WideningGrid.epsPlus (G.strataSum Q s) p - WideningGrid.epsMinus (G.strataSum Q s) p) *
        (G.strataSum Q s p.n p.β).toReal * Real.exp (p.β * (p.a - p.δ) * p.n) ≤
      (G.countingFunction Q s (Real.exp ((p.a + p.δ) * p.n)) : ℝ) := by
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have h := mul_le_bandCard (CensusCountingRegular.stratumProb_pos hQ hQp s p.n)
    (a := (p.a - p.δ) * p.n) (b := (p.a + p.δ) * p.n) hβ hu hu'
  have hc : (Finset.bandCard (DerivationLaw.GradedStratumFamily.stratumProb
      (G.rowsLaw Q hQp) p.n s) ((p.a - p.δ) * p.n) ((p.a + p.δ) * p.n) : ℝ) ≤
      (G.countingFunction Q s (Real.exp ((p.a + p.δ) * p.n)) : ℝ) := by
    exact_mod_cast CensusCountingRegular.bandCard_le_countingFunction hQ hQp s p.n _ _
  refine le_trans (le_of_eq ?_) (h.trans hc)
  simp only [WideningGrid.epsPlus, WideningGrid.epsMinus,
    CensusCountingRegular.toReal_strataSum_eq_gradedSum hQ hQp, mul_assoc]

/-- **The counting function at the horizon is at most the horizon**, at priced rows and a positive
horizon. -/
theorem countingFunction_le_self (hQ : Skeleton.IsDrawnRows G Q)
    (s : V) {x : ℝ} (hx : 0 < x) : (G.countingFunction Q s x : ℝ) ≤ x := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have h := PricedDiscoveryLaw.countingFunction_le_rpow_mul_poweredSum hQ s
    zero_le_one hx
  rw [BatchCollision.poweredSum_one_eq_one hQ s, ENNReal.rpow_one, mul_one] at h
  have := ENNReal.toReal_le_of_le_ofReal hx.le h
  rwa [ENNReal.toReal_natCast] at this

/-- The value of a qualifying tuple is the logarithm of its tuple bound over `log x`, and the
tuple bound is positive. -/
theorem value_eq_log_div {S : ℕ → ℝ → ℝ≥0∞} {x : ℝ} {p : WideningGrid.Tuple}
    (hq : WideningGrid.Qualifies S x p) :
    0 < (1 - WideningGrid.epsPlus S p - WideningGrid.epsMinus S p) * (S p.n p.β).toReal *
        Real.exp (p.β * (p.a - p.δ) * p.n) ∧
      WideningGrid.value S x p = Real.log ((1 - WideningGrid.epsPlus S p -
        WideningGrid.epsMinus S p) * (S p.n p.β).toReal * Real.exp (p.β * (p.a - p.δ) * p.n)) /
        Real.log x := by
  obtain ⟨-, -, hS, -, heps⟩ := hq
  exact ⟨mul_pos (mul_pos (by linarith) hS) (Real.exp_pos _), rfl⟩

/-- **The counting bound at the raw reading.** At priced rows, at every horizon `x > 1` where some
tuple of the grid qualifies, `x ^ certExponent ≤ ν(x)`. The exponent is the raw grid reading; the
same bound at the certificate is `CertificateFloor.rpow_flooredCertExponent_le_countingFunction`. -/
theorem rpow_certExponent_le_countingFunction
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) (g : WideningGrid) {x : ℝ} (hx : 1 < x)
    (h : ∃ p ∈ WideningGrid.gridTuples g x, WideningGrid.Qualifies (G.strataSum Q s) x p) :
    x ^ WideningGrid.certExponent g (G.strataSum Q s) x ≤ (G.countingFunction Q s x : ℝ) := by
  obtain ⟨p, hg, hq, hval⟩ := WideningGrid.exists_qualifies_value_eq_certExponent h
  obtain ⟨-, -, -, ⟨hβ, -⟩, ⟨hu, -⟩, ⟨hu', -⟩, -⟩ := WideningGrid.mem_gridTuples_iff.1 hg
  obtain ⟨hLpos, hv⟩ := value_eq_log_div hq
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  rw [← hval, hv, Real.rpow_def_of_pos hx0, mul_div_cancel₀ _ hlog.ne', Real.exp_log hLpos]
  refine (mul_le_countingFunction hQ s p hβ.le hu hu').trans ?_
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  exact_mod_cast ProbabilityTheory.Occupancy.nu_mono (PricedDiscoveryLaw.summable_prob hQ
      s)
    (Real.exp_pos _) hq.2.2.2.1

/-- **The raw reading is at most one** at priced rows, at every horizon `x > 1`. -/
theorem certExponent_le_one (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (g : WideningGrid) {x : ℝ} (hx : 1 < x) :
    WideningGrid.certExponent g (G.strataSum Q s) x ≤ 1 := by
  by_cases h : ∃ p ∈ WideningGrid.gridTuples g x, WideningGrid.Qualifies (G.strataSum Q s) x p
  · obtain ⟨p, hg, hq, hval⟩ := WideningGrid.exists_qualifies_value_eq_certExponent h
    obtain ⟨-, -, -, ⟨hβ, -⟩, ⟨hu, -⟩, ⟨hu', -⟩, -⟩ := WideningGrid.mem_gridTuples_iff.1 hg
    obtain ⟨hLpos, hv⟩ := value_eq_log_div hq
    have hx0 : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos hx
    have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
    have hle := (mul_le_countingFunction hQ s p hβ.le hu hu').trans
      ((show ((G.countingFunction Q s (Real.exp ((p.a + p.δ) * p.n)) : ℕ) : ℝ) ≤
          (G.countingFunction Q s x : ℝ) by
        exact_mod_cast ProbabilityTheory.Occupancy.nu_mono (PricedDiscoveryLaw.summable_prob
            hQ s)
          (Real.exp_pos _) hq.2.2.2.1).trans (countingFunction_le_self hQ s hx0))
    rw [← hval, hv, div_le_one hlog]
    exact Real.log_le_log hLpos hle
  · rw [WideningGrid.certExponent_eq_zero_of_forall_not_qualifies
      fun p hp hq => h ⟨p, hp, hq⟩]
    exact zero_le_one

/-- **The three bounds at the raw reading**, at priced rows, packaged: the tuple bound for every
tuple with `β ≥ 0` and `u, u′ > 0`, the counting bound at every horizon `x > 1` where a tuple
qualifies, and the ceiling `certExponent ≤ 1` at every horizon `x > 1`. The same three at the
certificate are `CertificateFloor.flooredCertificate_bounds`.

The first bound is read at the tuples of the grid, which have these signs; where the two errors add
up to one or more it says nothing. -/
theorem certificate_bounds (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (g : WideningGrid) :
    (∀ p : WideningGrid.Tuple, 0 ≤ p.β → 0 < p.u → 0 < p.u' →
      (1 - WideningGrid.epsPlus (G.strataSum Q s) p - WideningGrid.epsMinus (G.strataSum Q s) p) *
          (G.strataSum Q s p.n p.β).toReal * Real.exp (p.β * (p.a - p.δ) * p.n) ≤
        (G.countingFunction Q s (Real.exp ((p.a + p.δ) * p.n)) : ℝ)) ∧
    (∀ x : ℝ, 1 < x →
      (∃ p ∈ WideningGrid.gridTuples g x, WideningGrid.Qualifies (G.strataSum Q s) x p) →
      x ^ WideningGrid.certExponent g (G.strataSum Q s) x ≤ (G.countingFunction Q s x : ℝ)) ∧
    ∀ x : ℝ, 1 < x → WideningGrid.certExponent g (G.strataSum Q s) x ≤ 1 :=
  ⟨fun p hβ hu hu' => mul_le_countingFunction hQ s p hβ hu hu',
    fun _ hx h => rpow_certExponent_le_countingFunction hQ s g hx h,
    fun _ hx => certExponent_le_one hQ s g hx⟩

/-- **The stratum sums decrease in the order**, at priced rows. -/
theorem toReal_strataSum_antitone (hQ : Skeleton.IsDrawnRows G Q)
    (s : V) (n : ℕ) : Antitone fun β : ℝ => (G.strataSum Q s n β).toReal := by
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  intro x y hxy
  simp only [CensusCountingRegular.toReal_strataSum_eq_gradedSum hQ hQp]
  refine ConvexPressure.gradedSum_antitone (CensusCountingRegular.stratumProb_pos hQ hQp s n)
    (fun τ => ?_) hxy
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  exact DerivationLaw.weight_le_one _ _

end Graph

section Tightness

/-- **Differentiability gives the two Chernoff slacks at every small shift.** If `P` has derivative
`-lam` at `β`, then for every small enough `t > 0`, `P(β−t) − P(β) − t(lam+δ) ≤ −tδ/2` and
`P(β+t) − P(β) + t(lam−δ) ≤ −tδ/2`. Here `δ > 0`. -/
theorem eventually_slack {P : ℝ → ℝ} {β lam δ : ℝ} (hP : HasDerivAt P (-lam) β) (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), P (β - t) - P β - t * (lam + δ) ≤ -(t * δ / 2) ∧
      P (β + t) - P β + t * (lam - δ) ≤ -(t * δ / 2) := by
  have hslope : Tendsto (slope P β) (𝓝[≠] β) (𝓝 (-lam)) := hasDerivAt_iff_tendsto_slope.1 hP
  have hev : ∀ᶠ y in 𝓝[≠] β, slope P β y ∈ Set.Ioo (-lam - δ / 2) (-lam + δ / 2) :=
    hslope.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hshift : ∀ c : ℝ, c ≠ 0 → Tendsto (fun t : ℝ => β + c * t) (𝓝[>] 0) (𝓝[≠] β) := by
    intro c hc
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun t : ℝ => β + c * t) (𝓝 0) (𝓝 (β + c * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
      rw [mul_zero, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left]
      exact mul_ne_zero hc ht'.ne'
  filter_upwards [self_mem_nhdsWithin, (hshift 1 one_ne_zero).eventually hev,
    (hshift (-1) (by norm_num)).eventually hev] with t ht h1 h2
  have ht' : (0 : ℝ) < t := ht
  simp only [Set.mem_Ioo, slope_def_field, one_mul, neg_one_mul] at h1 h2
  rw [show β + t - β = t by ring] at h1
  rw [show β + -t - β = -t by ring, ← sub_eq_add_neg] at h2
  have e1 := (div_lt_iff₀ ht').1 h1.2
  have e2 := (lt_div_iff_of_neg (neg_lt_zero.2 ht')).1 h2.1
  constructor <;> nlinarith

/-- Rounding up to the lattice `(1/k)ℤ`, `k > 0`: `z ≤ ⌈zk⌉/k < z + 1/k`. -/
theorem le_ceil_mul_div {k : ℝ} (hk : 0 < k) (z : ℝ) :
    z ≤ (⌈z * k⌉ : ℝ) / k ∧ (⌈z * k⌉ : ℝ) / k < z + 1 / k := by
  constructor
  · rw [le_div_iff₀ hk]; exact Int.le_ceil _
  · rw [div_lt_iff₀ hk, add_mul, one_div_mul_cancel hk.ne']; exact Int.ceil_lt_add_one _

/-- Rounding down to the lattice `(1/k)ℤ`, `k > 0`: `z − 1/k < ⌊zk⌋/k ≤ z`. -/
theorem floor_mul_div_le {k : ℝ} (hk : 0 < k) (z : ℝ) :
    z - 1 / k < (⌊z * k⌋ : ℝ) / k ∧ (⌊z * k⌋ : ℝ) / k ≤ z := by
  constructor
  · rw [lt_div_iff₀ hk, sub_mul, one_div_mul_cancel hk.ne']
    linarith [Int.lt_floor_add_one (z * k)]
  · rw [div_le_iff₀ hk]; exact Int.floor_le _

/-- **A rounded tuple lies in the grid.** At a horizon `x > 1` whose refinement `K x` has
`1 / K x ≤ h`, for a grade `1 ≤ n ≤ log x / aMin x` and targets `β₀ ≤ 1`, `u₀ ∈ (h, β₀)`,
`δ₀ > 0` and `a₀ ≥ aMin x` with room `h` below `K x` and `aMax x`, the grid holds a tuple of
grade `n` whose parameters are the targets up to `h`: `β, u'` rounded up, `u` rounded down,
`a, δ` rounded up. -/
theorem exists_mem_gridTuples_near (g : WideningGrid) {x : ℝ} (hx : 1 < x) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ Real.log x / g.aMin x) {β₀ u₀ a₀ δ₀ h : ℝ} (hβ₀1 : β₀ ≤ 1)
    (hu₀ : h < u₀) (huβ : u₀ < β₀) (hδ₀ : 0 < δ₀) (hk : 1 / (g.K x : ℝ) ≤ h)
    (hku : u₀ + h ≤ g.K x) (hkδ : δ₀ + h ≤ g.K x) (ha : g.aMin x ≤ a₀)
    (ha' : a₀ + h ≤ g.aMax x) :
    ∃ p ∈ WideningGrid.gridTuples g x, p.n = n ∧ β₀ ≤ p.β ∧ p.β ≤ β₀ + h ∧ u₀ - h ≤ p.u ∧
      p.u ≤ u₀ ∧ u₀ ≤ p.u' ∧ p.u' ≤ u₀ + h ∧ a₀ ≤ p.a ∧ p.a ≤ a₀ + h ∧ δ₀ ≤ p.δ ∧
      p.δ ≤ δ₀ + h := by
  have hk1 : (1 : ℝ) ≤ g.K x := by exact_mod_cast g.one_le_K x hx
  have hk0 : (0 : ℝ) < g.K x := by linarith
  obtain ⟨hβ1, hβ2⟩ := le_ceil_mul_div hk0 β₀
  obtain ⟨hu1, hu2⟩ := floor_mul_div_le hk0 u₀
  obtain ⟨hu'1, hu'2⟩ := le_ceil_mul_div hk0 u₀
  obtain ⟨ha1, ha2⟩ := le_ceil_mul_div hk0 a₀
  obtain ⟨hδ1, hδ2⟩ := le_ceil_mul_div hk0 δ₀
  have hβle : (⌈β₀ * (g.K x : ℝ)⌉ : ℝ) / (g.K x : ℝ) ≤ 1 := by
    rw [div_le_one hk0]
    have h1 : ⌈β₀ * (g.K x : ℝ)⌉ ≤ ((g.K x : ℕ) : ℤ) :=
      Int.ceil_le.2 (by push_cast; exact mul_le_of_le_one_left hk0.le hβ₀1)
    exact_mod_cast h1
  refine ⟨⟨n, (⌈β₀ * (g.K x : ℝ)⌉ : ℝ) / (g.K x : ℝ), (⌊u₀ * (g.K x : ℝ)⌋ : ℝ) / (g.K x : ℝ),
    (⌈u₀ * (g.K x : ℝ)⌉ : ℝ) / (g.K x : ℝ), (⌈a₀ * (g.K x : ℝ)⌉ : ℝ) / (g.K x : ℝ),
    (⌈δ₀ * (g.K x : ℝ)⌉ : ℝ) / (g.K x : ℝ)⟩, ?_, rfl, hβ1, by linarith, by linarith, hu2, hu'1,
    by linarith, ha1, by linarith, hδ1, by linarith⟩
  exact WideningGrid.mem_gridTuples_iff.2 ⟨hx, ⟨hn1, hn⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, hβle⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- **An error term below a quarter.** If `S_n(β)` is at least `E₀ > 0`, the shifted stratum is at
most `E₁`, and `F · E₁ ≤ E₀ / 4` where `F` bounds the exponential factor, then
`ε = F' · S_n(β') / S_n(β) ≤ 1/4`. Here the shifted stratum `S_n(β')` and the factor `F'` are
nonnegative. -/
theorem mul_div_le_quarter {F F' E₀ E₁ S₀ S₁ : ℝ} (hE₀ : 0 < E₀) (h0 : E₀ ≤ S₀)
    (hS₁ : 0 ≤ S₁) (h1 : S₁ ≤ E₁) (hF : F' ≤ F) (hF' : 0 ≤ F') (hFE : F * E₁ ≤ 1 / 4 * E₀) :
    F' * S₁ / S₀ ≤ 1 / 4 := by
  rw [div_le_iff₀ (hE₀.trans_le h0)]
  calc F' * S₁ ≤ F * E₁ := mul_le_mul hF h1 hS₁ (hF'.trans hF)
    _ ≤ 1 / 4 * E₀ := hFE
    _ ≤ 1 / 4 * S₀ := by linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

end Tightness

end WideningCertificate

end PricedGrammars
