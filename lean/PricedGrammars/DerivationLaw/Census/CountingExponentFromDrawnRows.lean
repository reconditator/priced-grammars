/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.DerivationLaw.Census.CensusRegularityBelow
import PricedGrammars.Classical.Convex.ConvexDifferentiability
import PricedGrammars.Classical.Probability.DiscoveryEndpoint
import PricedGrammars.DerivationLaw.Census.CensusCountingRegular
import PricedGrammars.DerivationLaw.Census.CountingExponentLimsup
import PricedGrammars.DerivationLaw.Census.LinearComponentReturnFloor
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.PricedDiscoveryLaw

/-!
# The counting exponent of a start: from census regularity below the discovery exponent, and from
  the drawn rows alone

The derivations from a start rule are counted by horizon: `ν(x)` is how many of them have
probability at least `1/x`, and the exponent of that count is read as the ratio `ln ν(x) / ln x`.
At priced rows on a skeleton, the limit superior of that ratio is the
discovery exponent with no regularity hypothesis (`CountingExponentLimsup`). This module supplies
the lower half and hence the limit, in two steps.

* **Regularity below gives the floor.** Census regularity read only at the orders strictly below
  the discovery exponent gives an eventual floor at every such order. The proof reads the window
  count once, at an order `β₀` chosen strictly between the target `β₁` and the discovery exponent,
  inside the window the hypothesis provides and at a point where the growth rate is differentiable
  (the growth rate is convex, so it has at most countably many corners). The window count gives a
  floor at a geometric grid of horizons, the grid is interpolated to every horizon, and the
  exponent so obtained beats `β₁` once the two slack parameters are small. The growth rate at the
  discovery exponent itself is never read, so a corner there does no harm.
* **The drawn rows give regularity below.** At every skeleton whose rules all carry a production and
  a complete derivation, and at every priced row assignment, the floor holds with no
  regularity hypothesis. The argument splits on the exponential growth rate of the census from the
  start. If the census grows, the completed returns of a lowest dominant component carry the whole
  growth rate of that component, which delivers census regularity below the discovery exponent, and
  the first step applies. If it does not grow, the discovery exponent is zero and the ratio is
  nonnegative at every horizon past one.

Nothing about the shape of the skeleton is assumed: a production may carry any number of child
occurrences, and the components reachable from the start may branch freely.

## Main results

The floor from regularity below the discovery exponent:

* `CountingExponentFromDrawnRows.countingRegular_of_censusRegularBelow` — at priced rows,
  census regularity read below the discovery exponent gives
  counting regularity: every order below the discovery exponent is eventually a lower bound for
  `ln ν(x) / ln x`.

The exponent from the priced rows alone (every rule productive, any start):

* `Skeleton.countingRegular_of_isDrawnRows` — every order strictly below the discovery
  exponent is eventually a lower bound for `ln ν(x) / ln x`.
* `Skeleton.le_liminf_log_countingFunction_div_log_of_isDrawnRows` — the limit inferior of
  the ratio is at least the discovery exponent.
* `Skeleton.tendsto_log_countingFunction_div_log_of_isDrawnRows` — **the limit**: the ratio
  converges to the discovery exponent.
* `Skeleton.ae_tendsto_log_distinctCountUpto_of_isDrawnRows` — drawing derivations
  independently from the derivation law of the rows, the exponent of the number of DISTINCT
  derivations among the first `N` draws converges to the discovery exponent almost surely.

## Modeling decisions

* **Imported machinery is used as it stands.** The window count on a grade, the interpolation from a
  geometric grid of horizons to every horizon, the bracketing of the ratio in the unit interval, the
  limit superior (at priced rows), the growth rate carried by the completed returns
  of a lowest dominant component, the collapse of the discovery exponent when the census does not
  grow, and the almost-sure transfer to independent draws all come from the imported modules. What
  is proved here is the choice of the order at which the window count is read, the arithmetic that
  turns its exponent into a bound on a prescribed target, the case split on growth, and the two
  short arguments the degenerate case needs.
* **The order is chosen, not prescribed.** A counting floor that reads its hypothesis at the
  discovery exponent needs differentiability and convergence AT that order. The reading here is
  order-agnostic: the window count never mentions the discovery exponent, and the hypothesis is
  asked only on an interval below it.
* **The conditional statement stays alongside.** `countingRegular_of_censusRegularBelow` keeps its
  regularity hypothesis; the drawn-rows statements are offered for callers that have no regularity
  to offer.
* **Pricing coordinates.** The counting function counts derivations of the derivation law of the
  caller's rows by their probability, and the growth rate is the exponential rate of the powered
  stratum sums. No row is reweighted, floored, mixed or smoothed anywhere, and no family of laws is
  indexed by the order.
* **Every start, every skeleton.** The hypotheses are that every rule has a
  complete derivation and that the rows are the rows of a priced law — what an
  admissible grammar supplies at the general charge. No shape hypothesis (linear, path class, single
  dominant component, one cyclic component) appears, and none is used.

## Scope

1. **The ratio, not the count.** The convergence is of the normalised logarithm; no estimate of
   `ν(x)` itself is claimed. The limit of `ln ν(x) / ln x` is not regular variation of `ν`: the
   ratio can converge while `ν` oscillates by bounded factors.
2. **No rate.** The eventual bounds carry no estimate of the horizon past which they start, and the
   convergence carries no rate.
3. **One direction.** Only `regularity below → counting regularity` is proved; counting regularity
   is strictly weaker and nothing here recovers census regularity from it.
4. **The degenerate case says little.** Where the census does not grow the discovery exponent is
   zero and the statements reduce to nonnegativity of the ratio: true, but carrying no information
   about how many derivations there are.
5. **Nothing at the discovery exponent.** No differentiability, one-sided slope or corner
   statement about the growth rate at the discovery exponent is proved or used.
6. **The almost-sure statement is about draws, not about one derivation.** It reads a sequence of
   independent draws from one fixed law; nothing here follows a single derivation as it grows.

## Tags

counting function, discovery exponent, pressure, liminf, limsup, regularity hypothesis, drawn rows,
distinct draws
-/

@[expose] public section
section FloorFromRegularityBelow

namespace PricedGrammars

namespace CountingExponentFromDrawnRows

open Filter Topology Set

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-! ### An order inside the window at which the growth rate is differentiable -/

/-- **The growth rate is differentiable somewhere in every nonempty open interval of orders.** Where
a cyclic component is reachable the growth rate is convex on the line, and a convex function of one
variable has at most countably many corners, so no interval consists of corners. Here `Q` is priced
rows. -/
private theorem exists_differentiableAt_realPressure [Nonempty ((R : V) × G.Production R)]
    (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) {a b : ℝ} (hab : a < b) :
    ∃ β ∈ Ioo a b, DifferentiableAt ℝ (G.realPressure Q s) β :=
  ConvexOn.exists_differentiableAt_mem_Ioo_univ
    (Skeleton.convexOn_realPressure hQ hcyc) hab

/-! ### The counting floor at every order below the discovery exponent -/

/-- **Regularity below the discovery exponent forces the counting floor.** For a target order below
the discovery exponent, read the window count at an intermediate order that lies inside the window
the hypothesis provides and at which the growth rate is differentiable: there the growth rate is
nonnegative (it is antitone and vanishes at the discovery exponent) and its slope is strictly
negative (the growth rate is negative at order one), so the window count delivers a counting floor
on a geometric grid of horizons whose exponent beats the target once the slacks are small; the grid
is then interpolated to every horizon. Here `Q` is priced rows. -/
theorem countingRegular_of_censusRegularBelow
    (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hCR : G.CensusRegularBelow Q s) : G.CountingRegular Q s := by
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  have hcyc := hCR.not_isAcyclicBelow
  obtain ⟨hγ0, hγ1, hPγ, -⟩ :=
    Skeleton.discoveryExponent_root hQ hCR.censusGrowth_pos hcyc
  obtain ⟨ρ, hρ, hwindow⟩ := hCR.strata_converge_below
  set γ : ℝ := G.discoveryExponent Q s with hγdef
  have hconvex := Skeleton.convexOn_realPressure hQ hcyc
  have hP1 : G.realPressure Q s 1 < 0 :=
    Skeleton.realPressure_one_neg_of_not_isAcyclicBelow hQ hcyc
  have hpress := Skeleton.isPressure_realPressure hQ hCR.censusGrowth_pos (s := s)
  have hmono : ∀ x y : ℝ, 0 < x → x ≤ y →
      ((G.countingFunction Q s x : ℕ) : ℝ) ≤ ((G.countingFunction Q s y : ℕ) : ℝ) := by
    intro x y hx hxy
    exact_mod_cast ProbabilityTheory.Occupancy.nu_mono (PricedDiscoveryLaw.summable_prob hQ s)
      hx hxy
  have key : ∀ b : ℝ, 0 ≤ b → b < γ → ∀ᶠ x : ℝ in atTop,
      b ≤ Real.log (G.countingFunction Q s x) / Real.log x := by
    intro b hb0 hbγ
    obtain ⟨β, hβmem, hβdiff⟩ :=
      exists_differentiableAt_realPressure hQ hcyc (max_lt hbγ (by linarith) :
        max b (γ - ρ) < γ)
    have hbβ : b < β := lt_of_le_of_lt (le_max_left _ (γ - ρ)) hβmem.1
    have hβ0 : 0 ≤ β := le_trans hb0 hbβ.le
    have hβγ : β < γ := hβmem.2
    obtain ⟨A, hgapsA, hconvβ⟩ :=
      hwindow β ⟨lt_of_le_of_lt (le_max_right b (γ - ρ)) hβmem.1, hβγ⟩
    obtain ⟨K, hgaps⟩ := hgapsA
    set lam : ℝ := -deriv (G.realPressure Q s) β with hlamdef
    have hderiv : HasDerivAt (G.realPressure Q s) (-lam) β := by
      rw [hlamdef, neg_neg]
      exact hβdiff.hasDerivAt
    have hPβ : 0 ≤ G.realPressure Q s β := by
      have h := hpress.antitoneOn (mem_Ici.2 hβ0) (mem_Ici.2 hγ0.le) hβγ.le
      rwa [hPγ] at h
    have hβ1 : β < 1 := lt_trans hβγ hγ1
    have hlam : 0 < lam := by
      have hslope := hconvex.le_slope_of_hasDerivAt (mem_univ β) (mem_univ (1 : ℝ)) hβ1 hderiv
      have hneg : slope (G.realPressure Q s) β 1 < 0 := by
        rw [slope_def_field]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
    have hgb : 0 < β - b := by linarith
    have hden : 0 < 2 * (b + β + 1) := by linarith
    set δ : ℝ := (β - b) * lam / (2 * (b + β + 1)) with hδdef
    set ε : ℝ := (β - b) * lam / 4 with hεdef
    have hδ : 0 < δ := by
      rw [hδdef]
      positivity
    have hε : 0 < ε := by
      rw [hεdef]
      positivity
    have hδle : (b + β) * δ ≤ (β - b) * lam / 2 := by
      rw [hδdef, ← mul_div_assoc, div_le_div_iff₀ hden (by norm_num : (0:ℝ) < 2)]
      nlinarith
    have hc : b * (lam + δ) < G.realPressure Q s β + β * lam - β * δ - ε := by
      have hbase : b * (lam + δ) < β * lam - β * δ - ε := by
        rw [hεdef]
        nlinarith
      linarith
    have hgrid := CensusCountingRegular.eventually_exp_le_countingFunction hQ hcyc hβ0
      hδ hε hderiv hconvβ
    rw [eventually_inf_principal, eventually_atTop] at hgrid
    obtain ⟨n₀, hn₀⟩ := hgrid
    exact ProbabilityTheory.Occupancy.le_log_div_log_of_grid
      (f := fun x => ((G.countingFunction Q s x : ℕ) : ℝ)) hmono hgaps (r := lam + δ)
      (by linarith) (c := G.realPressure Q s β + β * lam - β * δ - ε) (n₀ := n₀)
      (fun n hn hnA => hn₀ n hn hnA) hb0 hc
  intro b hbγ
  rcases le_or_gt 0 b with hb0 | hb0
  · exact key b hb0 hbγ
  · exact (key 0 le_rfl hγ0).mono fun x hx => le_trans hb0.le hx

/-! ### The lower exponent and the limit -/

end CountingExponentFromDrawnRows

end PricedGrammars

end FloorFromRegularityBelow

section ExponentFromDrawnRows

open Filter Topology MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- The exponent read off the count is nonnegative past horizon one — no hypothesis on the census.
Here `Q` is drawn rows.
-/
private theorem eventually_nonneg_log_countingFunction_div_log
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    ∀ᶠ x : ℝ in atTop, 0 ≤ Real.log (G.countingFunction Q s x) / Real.log x := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (CountingExponentLimsup.log_countingFunction_div_log_mem hQ s hx).1

/-- The exponent read off the count never exceeds one past horizon one. Here `Q` is drawn rows. -/
private theorem eventually_log_countingFunction_div_log_le_one
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    ∀ᶠ x : ℝ in atTop, Real.log (G.countingFunction Q s x) / Real.log x ≤ 1 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (CountingExponentLimsup.log_countingFunction_div_log_mem hQ s hx).2

/-- **The counting floor at every order below the discovery exponent, with no regularity
hypothesis.** Where the census grows, the completed returns of a lowest dominant component carry its
growth rate, which gives regularity at the orders below the discovery exponent — and positive growth
already forbids an acyclic reach, so the counting limit applies. Where the census does not grow the
discovery exponent is zero and the ratio is nonnegative past horizon one. Here `G` is productive and
`Q` priced rows. -/
theorem countingRegular_of_isDrawnRows (hprod : G.Productive)
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    G.CountingRegular Q s := by
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  rcases lt_or_ge 0 (G.censusGrowth Q s) with hgrow | hdeg
  · exact CountingExponentFromDrawnRows.countingRegular_of_censusRegularBelow hQ
      (G.censusRegularBelow_of_linearDominant hprod Q hQ s
        (G.linearDominantReturnSumFloor hprod Q hQ s) hgrow
        (G.not_isAcyclicBelow_of_censusGrowth_pos hQ hgrow))
  · rw [G.countingRegular_iff,
      G.discoveryExponent_eq_zero_of_censusGrowth_nonpos hQ hdeg]
    intro b hb
    exact (eventually_nonneg_log_countingFunction_div_log hQ s).mono fun x hx =>
      hb.le.trans hx

/-- Where counting is regular from `s`, that is, every order below the discovery exponent is
eventually a lower bound for the exponent read off the count, the limit inferior of that exponent is
at least the discovery exponent; the ratio is cobounded below because it never exceeds one past
horizon one. Here `Q` is drawn rows. -/
private theorem le_liminf_of_countingRegular
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) (hCReg : G.CountingRegular Q s) :
    G.discoveryExponent Q s ≤
      liminf (fun x : ℝ => Real.log (G.countingFunction Q s x) / Real.log x) atTop := by
  have hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun x : ℝ => Real.log (G.countingFunction Q s x) / Real.log x) :=
    isCoboundedUnder_ge_of_eventually_le atTop
      (eventually_log_countingFunction_div_log_le_one hQ s)
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c', hcc', hc'γ⟩ := exists_between hc
  exact lt_of_lt_of_le hcc' (le_liminf_of_le hcob (hCReg c' hc'γ))

/-- **The lower counting exponent is at least the discovery exponent, with no regularity
hypothesis.** Here `G` is productive and `Q` priced rows. -/
theorem le_liminf_log_countingFunction_div_log_of_isDrawnRows
    (hprod : G.Productive) (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    G.discoveryExponent Q s ≤
      liminf (fun x : ℝ => Real.log (G.countingFunction Q s x) / Real.log x) atTop :=
  le_liminf_of_countingRegular hQ s (countingRegular_of_isDrawnRows hprod hQ s)

/-- **The counting exponent converges to the discovery exponent, with no regularity hypothesis.**
The limit superior is the discovery exponent at any priced rows; the limit inferior is now there
too, and the ratio is bounded in the unit interval past horizon one, so the two halves close the
limit. Here `G` is productive and `Q` is priced rows. -/
theorem tendsto_log_countingFunction_div_log_of_isDrawnRows
    (hprod : G.Productive) (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    Tendsto (fun x : ℝ => Real.log (G.countingFunction Q s x) / Real.log x) atTop
      (𝓝 (G.discoveryExponent Q s)) :=
  tendsto_of_le_liminf_of_limsup_le
    (le_liminf_log_countingFunction_div_log_of_isDrawnRows hprod hQ s)
    (le_of_eq (CountingExponentLimsup.limsup_log_countingFunction_div_log hQ s))
    (isBoundedUnder_of_eventually_le
      (eventually_log_countingFunction_div_log_le_one hQ s))
    (isBoundedUnder_of_eventually_ge
      (eventually_nonneg_log_countingFunction_div_log hQ s))

/-- **The exponent of the distinct count converges to the discovery exponent almost surely, with no
regularity hypothesis.** Drawing derivations independently from the derivation law of the rows, the
number of distinct derivations among the first `N` draws has exponent `ln U(N) / ln N`, and that
ratio converges to the discovery exponent for almost every sequence of draws. Here `G` is productive
and `Q` is proper drawn rows. -/
theorem ae_tendsto_log_distinctCountUpto_of_isDrawnRows (hprod : G.Productive)
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s),
      Tendsto (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log
          N)
        atTop (𝓝 (G.discoveryExponent Q s)) :=
  PricedDiscoveryLaw.ae_tendsto_log_distinctCountUpto hQ hQp s
    (countingRegular_of_isDrawnRows hprod hQ s)

end Skeleton

end PricedGrammars

end ExponentFromDrawnRows
