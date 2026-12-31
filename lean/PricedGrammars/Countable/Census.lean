/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.Classical.Probability.CountingFunction
public import PricedGrammars.Classical.Probability.LawExponent
public import PricedGrammars.Countable.DerivationMeasurable
public import PricedGrammars.Countable.Escort
import PricedGrammars.Classical.Probability.SublinearOccupancy
import PricedGrammars.Countable.DrawLaw
import PricedGrammars.Countable.NamedLaw

/-!
# The census, the pressure and the discovery exponent on a countable skeleton

For a row function `P` on a countable skeleton (a law, or any row of masses) and a start `s`,
the derivations from `s` are graded by their size. The **stratum sum** at size `n` and order `β`
is `S_n(β) = Σ_{|τ| = n} P(τ)^β`; the **census** `|Der_n(s)| = S_n(0)` counts the derivations of
size `n`; the **pressure** `𝒫(β) = limsup_n n⁻¹ ln S_n(β)` is their exponential growth rate and the
**census growth** is `b = 𝒫(0)`. The powered sums `Y_β(s) = Σ_τ P(τ)^β` give the **critical order**
`k_c(s) = inf {k : Y_k(s) < ∞}` and the **discovery exponent** `β* = inf {β ≥ 0 : Y_β(s) < ∞}`; the
**counting function** `ν(x)` counts the derivations of mass at least `1/x`. These are the objects
of a finite skeleton, read on every countable skeleton with no finiteness of rules or of productions
at a rule.

The module ties them to the general occupancy theory: the discovery exponent of a finishing law is
the exponent of its derivation law (`ProbabilityTheory.Occupancy.lawExponent`), and at every law
that finishes from `s` the number of distinct derivations among `N` independent draws is `o(N)`,
in mean and almost surely.

## Main definitions

* `CountableSkeleton.strataSum`, `CountableSkeleton.census` — `S_n(β)` and `|Der_n(s)|`.
* `CountableSkeleton.pressure`, `CountableSkeleton.censusGrowth` — `𝒫(β)` and `b`, in `EReal`.
* `CountableSkeleton.criticalOrder` — `k_c(s)`, in `EReal`.
* `CountableSkeleton.discoveryExponent` — `β*`, in `ℝ`.
* `CountableSkeleton.countingFunction` — `ν(x)`.

## Main results

* `CountableSkeleton.tsum_strataSum` — the strata add up to the powered sum; any row function.
* `CountableSkeleton.census_eq_encard` — the census counts the derivations of size `n`; it does
  not depend on the rows.
* `CountableSkeleton.poweredSum_le_poweredSum` — for a law, `Y_β` is nonincreasing in `β`.
* `CountableSkeleton.discoveryExponent_le`, `CountableSkeleton.le_discoveryExponent`,
  `CountableSkeleton.discoveryExponent_le_one` — the discovery exponent of a law lies in
  `[0, 1]` and is located by where its powered sums are finite.
* `CountableSkeleton.criticalOrder_le`, `CountableSkeleton.le_criticalOrder` — the same for the
  critical order.
* `CountableSkeleton.discoveryExponent_eq_lawExponent` — for any row function, the discovery
  exponent is the exponent of any measure on the derivations from `s` with the derivation masses as
  point masses.
* `CountableSkeleton.isLittleO_distinctCount_derivPMF` — **discovery is sublinear**: at every row
  function whose tree total is one at `s`, the number of distinct derivations among `N`
  independent draws from its derivation law is `o(N)` in mean and almost surely.
* `CountableSkeleton.strataSum_eq_tsum_production` — the root split of a stratum sum.

## Modeling decisions

* **Rows, not only laws.** The objects read a row function `P : ∀ R, G.Production R → ℝ≥0∞`,
  as the derivation masses `CountableSkeleton.derivMass` do; a law enters through
  `CountableSkeleton.ProperLaw.rows`. Statements that need the masses at most one take a law.
* **Conventions of the finite objects.** Masses are raised in `ℝ≥0∞` (`0^0 = 1`), so the census
  counts every derivation of the size, of positive mass or not; the pressure is
  `ExpGrowth.expGrowthSup` of the strata, `⊥` when they vanish eventually and `⊤` when they are
  infinite infinitely often; the critical order is an infimum in `EReal` (`⊥` when every real
  order has a finite powered sum, `⊤` when none has); the discovery exponent is a real `sInf`,
  JUNK VALUE `0` when no order `β ≥ 0` has a finite powered sum (never for a law, where `β = 1`
  qualifies). The counting function reads the masses as reals.
* **The derivation law is a `PMF`.** Independent draws use `CountableSkeleton.derivPMF`, defined
  where the tree total is one at the start; the derivations carry the discrete σ-algebra
  (`CountableSkeleton.Derivation.instMeasurableSpace`), the only σ-algebra on them with measurable
  points (`CountableSkeleton.Derivation.eq_instMeasurableSpace`).

## Scope

No value of the pressure is claimed in general: neither its convexity nor its finiteness, nor the
relation of the discovery exponent to its root. The counting exponent `lim ln ν(x)/ln x` and its
almost-sure discovery reading are the general occupancy statements of `ProbabilityTheory.Occupancy`,
applied through `CountableSkeleton.discoveryExponent_eq_lawExponent`; their regularity hypotheses
are not proved on a general countable skeleton.

## Tags

countable skeleton, census, strata, pressure, discovery exponent, critical order, occupancy
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Asymptotics

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-! ### The objects -/

/-- **The stratum sum** `S_n(β) = Σ_{|τ| = n} P(τ)^β` over the derivations from `s` of size `n`,
in `[0, ∞]`. -/
def strataSum (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) (n : ℕ) (β : ℝ) : ℝ≥0∞ :=
  ∑' τ : G.Derivation s, if τ.nodeCount = n then G.derivMass P τ ^ β else 0

/-- **The census** `|Der_n(s)| = S_n(0)`: the number of derivations from `s` of size `n`, in
`[0, ∞]`. -/
def census (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) (n : ℕ) : ℝ≥0∞ :=
  G.strataSum P s n 0

/-- **The pressure** `𝒫(β) = limsup_n n⁻¹ ln S_n(β)` from `s`, in `EReal`. -/
def pressure (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) (β : ℝ) : EReal :=
  ExpGrowth.expGrowthSup fun n => G.strataSum P s n β

/-- **The census growth** `b = 𝒫(0)` from `s`, in `EReal`. -/
def censusGrowth (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) : EReal :=
  G.pressure P s 0

/-- **The critical order** `k_c(s) = inf {k ∈ ℝ : Y_k(s) < ∞}` in `EReal`: `⊥` when every real order
has a finite powered sum, `⊤` when none has. -/
def criticalOrder (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) : EReal :=
  sInf ((fun k : ℝ => (k : EReal)) '' {k : ℝ | G.poweredSum P k s ≠ ⊤})

/-- **The discovery exponent** `β* = inf {β ≥ 0 : Y_β(s) < ∞}` from `s`. JUNK VALUE `0` when no
order `β ≥ 0` has a finite powered sum. -/
def discoveryExponent (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ G.poweredSum P β s ≠ ⊤}

/-- **The counting function** `ν(x) = #{τ : P(τ) ≥ 1/x}` over the derivations from `s`. JUNK VALUE:
`0` when infinitely many derivations qualify. -/
def countingFunction (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) (x : ℝ) : ℕ :=
  ProbabilityTheory.Occupancy.nu (fun τ : G.Derivation s => (G.derivMass P τ).toReal) x

variable {G}

/-! ### Strata and census -/

/-- **The strata add up to the powered sum**: `Σ_n S_n(β) = Y_β(s)`; any row function. -/
theorem tsum_strataSum (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) (β : ℝ) :
    ∑' n, G.strataSum P s n β = G.poweredSum P β s := by
  simp only [strataSum, poweredSum]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun τ => by simp [eq_comm]

/-- **The census counts derivations**: `|Der_n(s)|` is the number of derivations from `s` of size
`n`, whatever the rows. -/
theorem census_eq_encard (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) (n : ℕ) :
    G.census P s n = ({τ : G.Derivation s | τ.nodeCount = n}.encard : ℝ≥0∞) := by
  simp only [census, strataSum, ENNReal.rpow_zero]
  rw [← ENNReal.tsum_set_one, tsum_subtype {τ : G.Derivation s | τ.nodeCount = n} fun _ => 1]
  exact tsum_congr fun τ => by simp [Set.indicator_apply]

/-- **No derivation has size zero**: `S_0(β) = 0`. -/
theorem strataSum_zero (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) (β : ℝ) :
    G.strataSum P s 0 β = 0 :=
  ENNReal.tsum_eq_zero.2 fun τ => if_neg (Nat.one_le_iff_ne_zero.1 τ.one_le_nodeCount)

/-- **The mass of a derivation under finite rows is finite.** -/
theorem derivMass_ne_top {P : ∀ R, G.Production R → ℝ≥0∞} (hP : ∀ R p, P R p ≠ ⊤) {R : V}
    (τ : G.Derivation R) : G.derivMass P τ ≠ ⊤ := by
  induction τ with
  | node p ch ih =>
    rw [derivMass_node]
    exact ENNReal.mul_ne_top (hP _ p) (ENNReal.prod_ne_top fun S _ =>
      ENNReal.prod_ne_top fun i _ => ih S i)

/-- **The root split of a stratum sum**: the derivations from `R` of size `n` are a production
`p` of `R` with children, indexed by its references, whose sizes add up to `n − 1`. -/
theorem strataSum_eq_tsum_production (P : ∀ R, G.Production R → ℝ≥0∞) (R : V) (n : ℕ) (β : ℝ) :
    G.strataSum P R n β = ∑' p : G.Production R,
      ∑' c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S), G.Derivation x.1.1),
        if 1 + ∑ x, (c x).nodeCount = n then (P R p * ∏ x, G.derivMass P (c x)) ^ β else 0 := by
  rw [strataSum, tsum_derivation_eq]
  refine tsum_congr fun p => tsum_congr fun c => ?_
  rw [Derivation.nodeCount_node_eq_sum_ref, derivMass_node_eq_prod_ref, Equiv.apply_symm_apply]

/-! ### Powered sums of a law -/

/-- **The powered sums of a law are nonincreasing in the order**: `Y_{β'} ≤ Y_β` for `β ≤ β'`,
every derivation having mass at most one. -/
theorem poweredSum_le_poweredSum (P : G.ProperLaw) {β β' : ℝ} (h : β ≤ β') (s : V) :
    G.poweredSum P.rows β' s ≤ G.poweredSum P.rows β s :=
  ENNReal.tsum_le_tsum fun τ => ENNReal.rpow_le_rpow_of_exponent_ge (derivMass_le_one P τ) h

/-- **The discovery exponent is at most every nonnegative order of finite powered sum.** -/
theorem discoveryExponent_le (P : ∀ R, G.Production R → ℝ≥0∞) {s : V} {β : ℝ} (hβ : 0 ≤ β)
    (h : G.poweredSum P β s ≠ ⊤) : G.discoveryExponent P s ≤ β :=
  csInf_le ⟨0, fun _ hγ => hγ.1⟩ ⟨hβ, h⟩

/-- **The discovery exponent is nonnegative.** -/
theorem discoveryExponent_nonneg (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    0 ≤ G.discoveryExponent P s :=
  Real.sInf_nonneg fun _ hβ => hβ.1

/-- **The discovery exponent of a law is at most one**: `Y_1(s) ≤ 1`. -/
theorem discoveryExponent_le_one (P : G.ProperLaw) (s : V) :
    G.discoveryExponent P.rows s ≤ 1 :=
  discoveryExponent_le P.rows zero_le_one
    (ne_top_of_le_ne_top ENNReal.one_ne_top (poweredSum_le_one P le_rfl s))

/-- **A lower bound on the discovery exponent of a law**: if every order in `[0, β)` has an
infinite powered sum, then `β ≤ β*`. -/
theorem le_discoveryExponent (P : G.ProperLaw) {s : V} {β : ℝ}
    (h : ∀ γ, 0 ≤ γ → γ < β → G.poweredSum P.rows γ s = ⊤) :
    β ≤ G.discoveryExponent P.rows s := by
  refine le_csInf ⟨1, zero_le_one,
    ne_top_of_le_ne_top ENNReal.one_ne_top (poweredSum_le_one P le_rfl s)⟩ fun γ hγ => ?_
  by_contra hlt
  exact hγ.2 (h γ hγ.1 (not_le.1 hlt))

/-- **The critical order is at most every real order of finite powered sum.** -/
theorem criticalOrder_le (P : ∀ R, G.Production R → ℝ≥0∞) {s : V} {k : ℝ}
    (h : G.poweredSum P k s ≠ ⊤) : G.criticalOrder P s ≤ k :=
  sInf_le ⟨k, h, rfl⟩

/-- **A lower bound on the critical order**: if every real order below `c` has an infinite powered
sum, then `c ≤ k_c`. -/
theorem le_criticalOrder (P : ∀ R, G.Production R → ℝ≥0∞) {s : V} {c : EReal}
    (h : ∀ k : ℝ, (k : EReal) < c → G.poweredSum P k s = ⊤) : c ≤ G.criticalOrder P s := by
  refine le_sInf ?_
  rintro _ ⟨k, hk, rfl⟩
  by_contra hlt
  exact hk (h k (not_le.1 hlt))

/-! ### The occupancy theory of the derivation law -/

/-- **The discovery exponent is the exponent of the derivation law**: for any measure `μ` on the
derivations from `s` whose point masses are the derivation masses, `β*` is
`ProbabilityTheory.Occupancy.lawExponent μ`. -/
theorem discoveryExponent_eq_lawExponent (P : ∀ R, G.Production R → ℝ≥0∞) {s : V}
    (μ : Measure (G.Derivation s))
    (hμ : ∀ τ, μ {τ} = G.derivMass P τ) :
    G.discoveryExponent P s = ProbabilityTheory.Occupancy.lawExponent μ := by
  simp only [discoveryExponent, ProbabilityTheory.Occupancy.lawExponent, poweredSum, hμ]

/-- **Discovery is sublinear.** At every row function whose tree total is one at `s`, the
number of distinct derivations among `N` independent draws from the derivation law is `o(N)`: in
mean, and almost surely along an infinite sequence of draws. -/
theorem isLittleO_distinctCount_derivPMF (P : ∀ R, G.Production R → ℝ≥0∞) {s : V}
    (h : G.extinctionVector P s = 1) :
    (fun N : ℕ => ∫ ω, ((ProbabilityTheory.Occupancy.distinctCount ω : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin N => (G.derivPMF P h).toMeasure))
        =o[atTop] (fun N : ℕ => (N : ℝ)) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (G.derivPMF P h).toMeasure),
        (fun N : ℕ => ProbabilityTheory.Occupancy.distinctCountUpto N ω)
          =o[atTop] (fun N : ℕ => (N : ℝ)) :=
  ProbabilityTheory.Occupancy.isLittleO_distinctCount _

end CountableSkeleton

end PricedGrammars
