/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.WindowCount
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Census.GradedStratumFamily
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.PricedDiscoveryLaw

/-!
# The window count of a regular census

The derivations from a start rule are graded by the number of productions they apply, and the `β`-th
powered mass of a grade is that grade's **stratum sum**; the exponential growth rate of the stratum
sums in the grade is the **pressure**. This file proves the following at priced rows, from a
start below which a cycle is reachable. If the pressure has derivative `−λ` at an order `γ ≥ 0` and
the stratum sums at `γ` reach their growth rate along a set `A` of grades, then for all `δ, ε > 0`
the **counting function** of the derivation probabilities at the window horizon `e^{(λ+δ)n}` is at
least `e^{n(𝒫(γ) + γλ − γδ − ε)}/2` for every large grade `n ∈ A`. It does not state the floor at
every horizon, nor that the counting function is eventually above every power below the discovery
exponent.

The mechanism is a Chernoff window count on one grade, and nothing else. At a grade `n` the
derivations whose probability sits in a window `[e^{-(λ+δ)n}, e^{-(λ-δ)n}]` around the tilted mean
carry, by two Chernoff tails at shifted orders, at least half of the stratum's `γ`-mass; since each
of them weighs at least `e^{-(λ+δ)n}`, they are all counted by the counting function at the
horizon `e^{(λ+δ)n}`, and there are at least `e^{n(γλ − γδ − ε)}/2` of them. Reading the exponent
of that count at that horizon gives `γ(λ−δ)/(λ+δ)`, which exceeds any given power below `γ` once
`δ` and `ε` are small. The grades that supply a window are only those of the set `A`, so the
horizons they give form a grid rather than a half-line; passing from that grid to every horizon
(through the bounded gaps of `A`) is not done in this file.

The two Chernoff tails need the stratum sums bracketed by exponentials at three orders: a lower
bracket at the order `γ`, which is what convergence along the grade set supplies, and upper brackets
at two orders near it, which the growth rate supplies at every order with no convergence hypothesis
— an upper bound past every slack is what an exponential growth rate means. Both brackets are proved
at priced rows on a skeleton, from a start below which a cycle is reachable.

## Main results

* `CensusCountingRegular.bandCard_le_countingFunction` — a window of a grade is counted by the
  counting function at the window's horizon.
* `CensusCountingRegular.eventually_exp_le_countingFunction` — **the window count**: the counting
  function at the window horizons of the large grades of the set.

## Modeling decisions

* **The window count is the one.** The two Chernoff tails and the count of the window are
  not re-proved: the abstract window count on a finite grade is used as it stands, and what is
  added here is its instantiation at the grades of a drawn assignment, where the grade may be
  empty at some sizes and its nonemptiness has to be read off the lower bracket rather than
  assumed.
* **No escort law is formed.** The Chernoff tails are inequalities between stratum sums at three
  orders; no tilted probability row is built, and no probability is edited anywhere.
* **The grade set is a filter.** Convergence "along a set of grades" is convergence along the
  filter that set generates at infinity; no bounded-gap hypothesis is used by either theorem here.
* **The bracket at the two shifted orders needs no convergence.** The upper brackets hold at every
  order under the standing hypotheses (priced rows, a cycle reachable below the start); only
  the lower bracket at the order `γ` needs the convergence hypothesis, and only at that one order.
* **Brackets and grid come from other modules.** The two exponential brackets on the stratum sums
  and their reading on the finite grade are `PressureWeightForm`'s
  (`CensusCountingRegular.eventually_toReal_strataSum_le`,
  `CensusCountingRegular.eventually_le_toReal_strataSum`,
  `CensusCountingRegular.toReal_strataSum_eq_gradedSum`); the interpolation from a grid with
  bounded gaps to every horizon is `ProbabilityTheory.Occupancy.le_log_div_log_of_grid` of
  `DiscoveryEndpoint`.

## Scope

1. **Only the window count.** Not stated here: that census regularity implies counting
   regularity, the counting floor at every horizon, the converse, or that either holds without
   hypothesis.
2. **No rate.** The counting floor is an eventual statement with no estimate of when it starts,
   and no second-order term.
3. **No upper counting bound.** Nothing here bounds the counting function from above; the matching
   ceiling, Markov's inequality on the powered sum, is proved in another module
   (`PricedDiscoveryLaw.countingFunction_le_rpow_mul_poweredSum`).
4. **Nothing about the draws.** This file is deterministic: it says nothing about samples, about
   the distinct count of a batch, or about any almost-sure statement.

## Tags

census, stratum sum, pressure, counting function, window count, Chernoff bound, bounded gaps
-/

@[expose] public section

open Filter Topology MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CensusCountingRegular

open DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-! ### The strata as the graded sums of a stratum family -/

/-- **A window of a stratum is counted by the counting function**: every derivation of the window
has probability at least the reciprocal of the window's horizon. Here `Q` is proper drawn rows. -/
theorem bandCard_le_countingFunction [Nonempty ((R : V) × G.Production R)]
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) (n : ℕ) (a b : ℝ) :
    (Finset.bandCard (GradedStratumFamily.stratumProb (G.rowsLaw Q hQp) n s) a b : ℕ)
      ≤ G.countingFunction Q s (Real.exp b) := by
  classical
  have hfin : (ProbabilityTheory.Occupancy.heavySet (fun τ : G.Derivation s => τ.prob Q)
      (Real.exp b)).Finite :=
    ProbabilityTheory.Occupancy.finite_heavySet (PricedDiscoveryLaw.summable_prob hQ s)
      (Real.exp_pos b)
  have hsub : (((Finset.band (GradedStratumFamily.stratumProb (G.rowsLaw Q hQp) n s) a
        b).image GradedCensusStratum.Stratum.derivation : Finset (G.Derivation s)) :
        Set (G.Derivation s))
      ⊆ ProbabilityTheory.Occupancy.heavySet (fun τ : G.Derivation s => τ.prob Q) (Real.exp b) := by
    intro w hw
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hw
    obtain ⟨τ, hτ, rfl⟩ := hw
    have hge := Finset.Band.exp_neg_le_of_mem
      (stratumProb_pos hQ hQp s n) hτ
    rw [stratumProb_eq_prob hQp s n τ] at hge
    refine ProbabilityTheory.Occupancy.mem_heavySet_iff.2 ?_
    rwa [one_div, ← Real.exp_neg]
  have hinj : Function.Injective
      (GradedCensusStratum.Stratum.derivation (G := G) (n := n) (R := s)) :=
    fun _ _ h => Subtype.ext h
  have hcard := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj] at hcard
  exact hcard

/-! ### The window count at the strata of a drawn assignment -/

/-- **The counting function is exponentially large at the window horizons.** Where the strata
converge to the growth rate along a set of sizes and the growth rate is differentiable at the order,
every large size of that set contributes a window of derivations of one size, all of probability at
least the reciprocal of the window horizon, whose number is the exponential of the size times the
tangent intercept up to the slacks. Here `Q` is priced rows, a cyclic component is reachable
from `s`, the order `γ` is nonnegative and the slacks `δ` and `ε` are positive. -/
theorem eventually_exp_le_countingFunction [Nonempty ((R : V) × G.Production R)]
    (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) {A : Set ℕ} {γ lam δ ε : ℝ} (hγ : 0 ≤ γ)
    (hδ : 0 < δ) (hε : 0 < ε) (hderiv : HasDerivAt (G.realPressure Q s) (-lam) γ)
    (hconv : G.StrataConvergeAlong Q s A γ) :
    ∀ᶠ n : ℕ in atTop ⊓ 𝓟 A,
      1 / 2 * Real.exp ((n : ℝ) * (G.realPressure Q s γ + γ * lam - γ * δ - ε))
        ≤ (G.countingFunction Q s (Real.exp ((lam + δ) * (n : ℝ))) : ℝ) := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  obtain ⟨t, ht, hslackU, hslackL⟩ := Finset.exists_slack_of_hasDerivAt hderiv hδ
  set e : ℝ := min (t * δ / 8) ε with hedef
  have hepos : 0 < e := lt_min (by positivity) hε
  have het : e ≤ t * δ / 8 := min_le_left _ _
  have hee : e ≤ ε := min_le_right _ _
  have hbig : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 A, max (4 * Real.log 4 / (t * δ)) 1 ≤ (n : ℝ) :=
    Eventually.filter_mono inf_le_left
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)
  have hlow := eventually_le_toReal_strataSum hQ hcyc hconv hepos
  have hupd : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 A,
      (G.strataSum Q s n (γ - t)).toReal
        ≤ Real.exp ((n : ℝ) * (G.realPressure Q s (γ - t) + e)) :=
    Eventually.filter_mono inf_le_left
      (eventually_toReal_strataSum_le hQ hcyc (γ - t) hepos)
  have hupu : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 A,
      (G.strataSum Q s n (γ + t)).toReal
        ≤ Real.exp ((n : ℝ) * (G.realPressure Q s (γ + t) + e)) :=
    Eventually.filter_mono inf_le_left
      (eventually_toReal_strataSum_le hQ hcyc (γ + t) hepos)
  filter_upwards [hbig, hlow, hupd, hupu] with n hn hSlow hSdown hSup
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnA : 4 * Real.log 4 / (t * δ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hn
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < t * δ)] at hnA
  rw [toReal_strataSum_eq_gradedSum hQ hQp s γ n] at hSlow
  rw [toReal_strataSum_eq_gradedSum hQ hQp s (γ - t) n] at hSdown
  rw [toReal_strataSum_eq_gradedSum hQ hQp s (γ + t) n] at hSup
  have hne : Nonempty (GradedCensusStratum.Stratum G n s) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hzero : ProbabilityTheory.QuasiPower.gradedSum
        (GradedStratumFamily.stratumProb (G.rowsLaw Q hQp) n s) γ = 0 := by
      simp [ProbabilityTheory.QuasiPower.gradedSum]
    rw [hzero] at hSlow
    exact absurd hSlow (not_le.2 (Real.exp_pos _))
  have hquarter : ∀ x : ℝ, x ≤ -(t * δ / 4) → Real.exp ((n : ℝ) * x) ≤ 1 / 4 := by
    intro x hx
    have hstep : (n : ℝ) * x ≤ (n : ℝ) * (-(t * δ / 4)) :=
      mul_le_mul_of_nonneg_left hx hnpos.le
    have hlog4 : Real.log 4 ≤ (n : ℝ) * (t * δ / 4) := by nlinarith [hnA]
    calc Real.exp ((n : ℝ) * x) ≤ Real.exp ((n : ℝ) * (-(t * δ / 4))) :=
          Real.exp_le_exp.2 hstep
      _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.2 (by nlinarith [hlog4])
      _ = 1 / 4 := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
          norm_num
  have hsmallU : Real.exp ((n : ℝ) * (G.realPressure Q s (γ - t) - G.realPressure Q s γ
      - t * (lam + δ) + 2 * e)) ≤ 1 / 4 := hquarter _ (by linarith)
  have hsmallL : Real.exp ((n : ℝ) * (G.realPressure Q s (γ + t) - G.realPressure Q s γ
      + t * (lam - δ) + 2 * e)) ≤ 1 / 4 := hquarter _ (by linarith)
  have hband := Finset.Band.card_ge (stratumProb_pos hQ hQp s n) hγ ht ht hnpos hδ
    hSlow hSdown hSup hsmallU hsmallL
  have hcount : (Finset.bandCard
      (GradedStratumFamily.stratumProb (G.rowsLaw Q hQp) n s) ((lam - δ) * (n : ℝ))
      ((lam + δ) * (n : ℝ)) : ℝ)
      ≤ (G.countingFunction Q s (Real.exp ((lam + δ) * (n : ℝ))) : ℝ) := by
    exact_mod_cast bandCard_le_countingFunction hQ hQp s n ((lam - δ) * (n : ℝ))
      ((lam + δ) * (n : ℝ))
  refine le_trans ?_ (le_trans hband hcount)
  have hmono : Real.exp ((n : ℝ) * (G.realPressure Q s γ + γ * lam - γ * δ - ε))
      ≤ Real.exp ((n : ℝ) * (G.realPressure Q s γ + γ * lam - γ * δ - e)) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hnpos.le)
  linarith

/-! ### Census regularity gives counting regularity -/

end CensusCountingRegular

end PricedGrammars
