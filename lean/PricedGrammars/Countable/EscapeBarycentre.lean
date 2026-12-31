/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ReadOff
public import PricedGrammars.Countable.SpineEscapeLaw
import PricedGrammars.Classical.Analysis.ENNRealElementary
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.ProfileStopEscape
import PricedGrammars.Countable.StopEscapeSplit

/-!
# The shares as a barycentre over the minimal Martin boundary

For a row function `Q` with mean matrix `M_Q` and a point `ξ` of a Martin compactification of
`M_Q`, the **size-biased law at `ξ`** is `Q^sb_ξ(p|R) = Q(p|R)·Σ_S c_p(S)·Mk(S, ξ)/Mk(R, ξ)`, `Mk`
the extended Martin kernel: the size-biased row `Q(p|R)Σ_S c_p(S)𝔥(S)/𝔥(R)` of the library read at
the function `𝔥 = Mk(·, ξ)`. At a point of the minimal Martin boundary with `Mk(R, ξ) ≠ 0` it is a
probability vector; it vanishes at every production that references no rule where `Mk(·, ξ)` is
positive (terminal productions included), and where `Mk(R, ξ) = 0` it is zero.

At a solved charge `x` of a closed share profile `sp`, at a charge positive on every production and
with a rule `s` from which the mean matrix of the pricing output reaches every rule, the shares are,
at every rule `R`, the barycentre of the exact read-off of the pricing output and of the size-biased
laws at the points of the minimal boundary, the coefficients being the spine's escape law from `R`:
`sp(p|R) = (1 − esc(R))·rd(P_x)(p|R) + ∫⁻ ξ, P_x^sb_ξ(p|R) d(escape law from R)(ξ)`, the escape law
having total mass `esc(R)`. The same holds at the family point `x = Γ̄^γ_Q + 𝔥` of a proper law `Q`
of finite expected charge, `𝔥` finite and harmonic for the mean matrix of `Q`, with the exact
read-off of `Q` as the first term. The identities relate given objects; nothing here forms or
installs a law.

## Main definitions

* `CountableSkeleton.sizeBiasedAt G Q ξ R p` — the size-biased law at the point `ξ`.

## Main results

* `CountableSkeleton.tsum_sizeBiasedAt_eq_one` — a probability vector at a point of the minimal
  boundary where `Mk(R, ξ) ≠ 0`; `CountableSkeleton.sizeBiasedAt_eq_zero_of_forall_mem_support`,
  `CountableSkeleton.sizeBiasedAt_eq_zero_of_isTerminal` — vanishing; and
  `CountableSkeleton.sizeBiasedAt_eq_zero_of_martinKernelAt_eq_zero` — zero where `Mk(R, ξ) = 0`;
  `CountableSkeleton.measurable_sizeBiasedAt` — measurable in `ξ`. No hypothesis on the reference.
* `CountableSkeleton.IsSolvedCharge.lintegral_sizeBiasedAt_escapeLaw` — at a solved charge of a
  closed share profile, with reach from `s` and a finite tree-law visitation (any charge): the
  integral of the size-biased law against the escape law from `R` is `esc(R)` times the size-biased
  row at the harmonic part.
* `CountableSkeleton.IsSolvedCharge.eq_stop_add_lintegral_escapeLaw` — positive charge, a solved
  charge of a closed share profile, reach from `s`: the barycentre at every rule, with the escape
  law's mass `esc(R)` and the size-biased laws probability vectors on the minimal boundary;
  `CountableSkeleton.IsSolvedCharge.eq_stop_add_lintegral_escapeLaw_of_isIrreducible` — with an
  irreducible mean matrix, at every rule `s`. The same at any charge with a finite tree-law
  visitation from `s` is
  `IsSolvedCharge.eq_stop_add_lintegral_escapeLaw_of_treeLawVisitation_ne_top`.
* `CountableSkeleton.lawFamily_eq_stop_add_lintegral_escapeLaw` — positive charge, a proper law of
  finite expected charge, `𝔥` finite harmonic, reach from `s` for the law's mean matrix: the same
  at the family point, with the exact read-off `chartInv γ Q` of the law;
  `CountableSkeleton.lawFamily_eq_stop_add_lintegral_escapeLaw_of_isIrreducible`. With the escape
  law carried by the minimal boundary:
  `CountableSkeleton.lawFamily_barycentre_minimalMartinBoundary`.

## Modeling decisions

* **The size-biased law at a point** is defined on the compactification of the mean matrix of `Q`
  at any reference `π`; it is the library's size-biased row
  (`CountableSkeleton.tsum_sizeBiased_eq_one`, `CountableSkeleton.sizeBiased_tsum_eq`) at
  `𝔥 = Mk(·, ξ)`, by definition. The division is in
  `[0, ∞]`; since `Mk(·, ξ)` is excessive at every point, where `Mk(R, ξ) = 0` the numerator
  vanishes too and the value is `0 / 0 = 0`.
* **The first term.** At a solved charge it is `IsSolvedCharge.readOffPricedLaw`, the exact
  read-off of the law priced at `x`; when `x` is the least fixed point it is the read-off of the
  priced law `readOffPricedLaw γ sp` (`CountableSkeleton.IsSolvedCharge.readOffPricedLaw_eq`). At
  the family point of a law `Q` it is `chartInv γ Q`, the exact read-off of `Q`.
* **The family point.** At `x = Γ̄^γ_Q + 𝔥` and `sp = lawFamily γ Q x`, at a positive charge, for
  `Q` of finite expected charge and `𝔥` finite harmonic, `x` is a solved charge of the closed share
  profile `sp` whose pricing output is `Q`
  (`CountableSkeleton.isSolvedCharge_lawFamily_expectedCharge_add`); the escape law and the
  size-biased law are taken at that pricing output, and reach is asked of the mean matrix of `Q`.

## Scope

* Reach from one rule is assumed; when no rule reaches every rule nothing is claimed here.
* The barycentre is stated for the shares of a production at a rule; the countable barycentres
  of `CountableSkeleton.IsSolvedCharge.eq_stop_add_tsum_escape` stand beside it.

## References

R. S. Martin, *Minimal positive harmonic functions*, Trans. Amer. Math. Soc. 49 (1941) 137–172;
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

countable skeleton, size-biased law, barycentre, minimal Martin boundary, escape law, stop–escape
decomposition, exact read-off
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open NonnegKernel (MartinCompactification martinKernelAt minimalMartinBoundary)

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}

/-! ### The size-biased law at a point of the compactification -/

variable (G) in
/-- The **size-biased law at a point** `ξ` of a Martin compactification of the mean matrix of `Q`:
`Q(p|R)·Σ_S c_p(S)·Mk(S, ξ)/Mk(R, ξ)`, the size-biased row at the function `Mk(·, ξ)`. Where
`Mk(R, ξ) = 0` the value is `0`
(`CountableSkeleton.sizeBiasedAt_eq_zero_of_martinKernelAt_eq_zero`).
-/
def sizeBiasedAt (Q : ∀ R, G.Production R → ℝ≥0∞) {π : V → ℝ≥0∞}
    (ξ : MartinCompactification (G.meanMatrix Q) π) (R : V) (p : G.Production R) : ℝ≥0∞ :=
  Q R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * martinKernelAt S ξ) /
    martinKernelAt R ξ

variable {Q : ∀ R, G.Production R → ℝ≥0∞} {π : V → ℝ≥0∞}

/-- The numerator of the size-biased law at a point is at most `Mk(R, ξ)`: the extended kernel is
excessive at every point. -/
theorem mul_sum_mult_martinKernelAt_le (ξ : MartinCompactification (G.meanMatrix Q) π) {R : V}
    (p : G.Production R) :
    Q R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * martinKernelAt S ξ) ≤
      martinKernelAt R ξ := by
  have h := NonnegKernel.isExcessive_martinKernelAt ξ R
  rw [meanMatrix_smul_apply] at h
  exact (ENNReal.le_tsum (f := fun p => Q R p *
    ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * martinKernelAt S ξ) p).trans h

/-- **Where `Mk(R, ξ) = 0` the size-biased law at `ξ` is zero.** -/
theorem sizeBiasedAt_eq_zero_of_martinKernelAt_eq_zero
    {ξ : MartinCompactification (G.meanMatrix Q) π} {R : V} (h0 : martinKernelAt R ξ = 0)
    (p : G.Production R) : G.sizeBiasedAt Q ξ R p = 0 := by
  have h := mul_sum_mult_martinKernelAt_le ξ p
  rw [h0, nonpos_iff_eq_zero] at h
  rw [sizeBiasedAt, h, ENNReal.zero_div]

/-- **The size-biased law at a point of the minimal boundary is a probability vector** where
`Mk(R, ξ) ≠ 0`. -/
theorem tsum_sizeBiasedAt_eq_one {ξ : MartinCompactification (G.meanMatrix Q) π}
    (hξ : ξ ∈ minimalMartinBoundary (G.meanMatrix Q) π) {R : V} (h0 : martinKernelAt R ξ ≠ 0) :
    ∑' p, G.sizeBiasedAt Q ξ R p = 1 :=
  tsum_sizeBiased_eq_one hξ.2.1.isHarmonic h0 (hξ.2.1.ne_top R)

/-- **The size-biased law at a point vanishes at a production that references no rule where
`Mk(·, ξ)` is positive.** -/
theorem sizeBiasedAt_eq_zero_of_forall_mem_support
    (ξ : MartinCompactification (G.meanMatrix Q) π) {R : V} {p : G.Production R}
    (hp : ∀ S ∈ (G.mult R p).support, martinKernelAt S ξ = 0) : G.sizeBiasedAt Q ξ R p = 0 :=
  sizeBiased_eq_zero_of_forall_mem_support Q hp

/-- The size-biased law at a point vanishes at every terminal production. -/
theorem sizeBiasedAt_eq_zero_of_isTerminal (ξ : MartinCompactification (G.meanMatrix Q) π)
    {R : V} {p : G.Production R} (hp : G.IsTerminal p) : G.sizeBiasedAt Q ξ R p = 0 :=
  sizeBiasedAt_eq_zero_of_forall_mem_support ξ fun S hS => by
    rw [IsTerminal] at hp
    rw [hp] at hS
    exact absurd hS (Finset.notMem_empty S)

/-- The size-biased law at a point is measurable in the point. -/
theorem measurable_sizeBiasedAt (R : V) (p : G.Production R) :
    Measurable fun ξ : MartinCompactification (G.meanMatrix Q) π => G.sizeBiasedAt Q ξ R p :=
  (Measurable.const_mul (Finset.measurable_sum _ fun S _ =>
      (NonnegKernel.measurable_martinKernelAt S).const_mul _) _).div
    (NonnegKernel.measurable_martinKernelAt R)

/-! ### The integral against the escape law -/

variable {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- **The escape part of the shares as an integral**: at a solved charge of a closed share profile
and a rule `s` whose tree-law visitation of the pricing output is nonzero and finite at
every rule (any charge), the integral of the size-biased law at a point against the escape law
from `R` is `esc(R)` times the size-biased row at the harmonic part `𝔥`. -/
theorem IsSolvedCharge.lintegral_sizeBiasedAt_escapeLaw [DecidableEq V]
    (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0)
    (ht : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ ⊤) (R : V)
    (p : G.Production R) :
    ∫⁻ ξ, G.sizeBiasedAt (G.pricingOutput γ sp x) ξ R p ∂G.escapeLaw γ sp x s R =
      G.escapeProbability γ sp x R *
        (G.pricingOutput γ sp x R p *
          (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.harmonicPart γ sp x S) /
            G.harmonicPart γ sp x R) := by
  have : Countable V := G.countable_of_forall_treeLawVisitation_ne_zero _ hs
  have hπ := NonnegKernel.isMartinReference_single
    (fun R => (NonnegKernel.green_apply_ne_zero_iff _ s R).1 (hs R)) ht
  have hh := hx.isHarmonic_harmonicPart hm
  obtain ⟨-, -, -, hrep⟩ := escapeMeasure_represents hs ht hh hx.harmonicPart_ne_top
  rw [hx.escapeLaw_eq_withDensity hm hs ht R, lintegral_withDensity_eq_lintegral_mul _
    ((NonnegKernel.measurable_martinKernelAt R).div_const _) (measurable_sizeBiasedAt R p)]
  have e : ∀ ξ : MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1),
      martinKernelAt R ξ / x R * G.sizeBiasedAt (G.pricingOutput γ sp x) ξ R p =
      G.pricingOutput γ sp x R p *
        (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * martinKernelAt S ξ) * (x R)⁻¹ :=
    fun ξ => by
      rw [sizeBiasedAt, ENNReal.div_mul_div_cancel_of_le_of_ne_top
        (mul_sum_mult_martinKernelAt_le ξ p) (NonnegKernel.martinKernelAt_ne_top hπ R ξ),
        div_eq_mul_inv]
  simp only [Pi.mul_apply, e]
  rw [lintegral_mul_const _ ((Finset.measurable_sum _ fun S _ =>
      (NonnegKernel.measurable_martinKernelAt S).const_mul _).const_mul _),
    lintegral_const_mul _ (Finset.measurable_sum _ fun S _ =>
      (NonnegKernel.measurable_martinKernelAt S).const_mul _),
    lintegral_finsetSum _ fun S _ => (NonnegKernel.measurable_martinKernelAt S).const_mul _]
  simp_rw [lintegral_const_mul _ (NonnegKernel.measurable_martinKernelAt _), ← hrep]
  rw [escapeProbability_apply, ← div_eq_mul_inv, ENNReal.div_mul_div_cancel_of_le_of_ne_top
    ((ENNReal.le_tsum p).trans_eq (tsum_mul_sum_mult_eq_of_isHarmonic hh R))
    (hx.harmonicPart_ne_top R)]

/-! ### The barycentre at a solved charge -/

/-- **The shares are a barycentre over the minimal Martin boundary, with the spine's escape law as
coefficients** (no irreducibility): at a charge positive on every production, a solved charge `x`
of a closed share profile `sp` and a rule `s` from which the mean matrix of the pricing output
reaches every rule, at every rule `R` and production `p`,
`sp(p|R) = (1 − esc(R))·rd(P_x)(p|R) + ∫⁻ ξ, P_x^sb_ξ(p|R) d(escape law from R)`; the escape law
from `R` has total mass `esc(R)`; and the size-biased law at a point of the minimal boundary with
`Mk(R, ξ) ≠ 0` is a probability vector. -/
theorem IsSolvedCharge.eq_stop_add_lintegral_escapeLaw [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x)
    {s : V} (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0) :
    (∀ R (p : G.Production R), sp R p =
      (1 - G.escapeProbability γ sp x R) * hx.readOffPricedLaw R p +
        ∫⁻ ξ, G.sizeBiasedAt (G.pricingOutput γ sp x) ξ R p ∂G.escapeLaw γ sp x s R) ∧
    (∀ R, G.escapeLaw γ sp x s R Set.univ = G.escapeProbability γ sp x R) ∧
    ∀ (R : V) (ξ : MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)),
      ξ ∈ minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1) →
        martinKernelAt R ξ ≠ 0 → ∑' p, G.sizeBiasedAt (G.pricingOutput γ sp x) ξ R p = 1 := by
  refine ⟨fun R p => ?_, hx.escapeLaw_univ hm hs, fun R ξ hξ h0 => tsum_sizeBiasedAt_eq_one hξ h0⟩
  rw [hx.lintegral_sizeBiasedAt_escapeLaw hm hs (hx.treeLawVisitation_ne_top hγ hm s) R p]
  exact hx.eq_stop_add_escape_of_any_charge hm R p

/-- **The barycentre at an irreducible mean matrix of the pricing output**: the conclusion of
`CountableSkeleton.IsSolvedCharge.eq_stop_add_lintegral_escapeLaw` at every rule `s`. Here `γ` is a
positive charge, `sp` is a closed share profile and `x` is a solved charge at `sp`. -/
theorem IsSolvedCharge.eq_stop_add_lintegral_escapeLaw_of_isIrreducible [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x)
    (hK : (G.meanMatrix (G.pricingOutput γ sp x)).IsIrreducible) (s : V) :
    (∀ R (p : G.Production R), sp R p =
      (1 - G.escapeProbability γ sp x R) * hx.readOffPricedLaw R p +
        ∫⁻ ξ, G.sizeBiasedAt (G.pricingOutput γ sp x) ξ R p ∂G.escapeLaw γ sp x s R) ∧
    (∀ R, G.escapeLaw γ sp x s R Set.univ = G.escapeProbability γ sp x R) ∧
    ∀ (R : V) (ξ : MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)),
      ξ ∈ minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1) →
        martinKernelAt R ξ ≠ 0 → ∑' p, G.sizeBiasedAt (G.pricingOutput γ sp x) ξ R p = 1 :=
  hx.eq_stop_add_lintegral_escapeLaw hγ hm fun R =>
    (NonnegKernel.green_apply_ne_zero_iff _ s R).2 (hK s R).to_reflTransGen

/-! ### The barycentre at the family point of a law -/

/-- **The shares at the family point of a law are a barycentre over the minimal Martin boundary**
(no irreducibility): at a charge positive on every production, a proper law `Q` of finite expected
charge `y`, `𝔥` harmonic for its mean matrix and finite, and a rule `s` from which the mean matrix
of `Q` reaches every rule, the family of `Q` at `x = y + 𝔥` is, at every rule `R` and production
`p`, `(1 − esc(R))` times the exact read-off `chartInv γ Q` plus the integral of the size-biased
law at a point against the spine's escape law from `R` at that profile; the escape law has mass
`esc(R)`; the size-biased laws are probability vectors on the minimal boundary where
`Mk(R, ξ) ≠ 0`. The escape law and the size-biased law are taken at the pricing output of the
family at `x`, which is `Q` (`CountableSkeleton.isSolvedCharge_lawFamily_expectedCharge_add`).
-/
theorem lawFamily_eq_stop_add_lintegral_escapeLaw [DecidableEq V] (hγ : G.IsPositiveCharge γ)
    {Q : G.ProperLaw} (hΓ : G.HasFiniteExpectedCharge γ Q.rows) {𝔥 : V → ℝ≥0∞}
    (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥) (hfin : ∀ R, 𝔥 R ≠ ⊤) {s : V}
    (hs : ∀ R, (G.meanMatrix Q.rows).green s R ≠ 0) :
    (∀ R (p : G.Production R),
      G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥) R p =
        (1 - G.escapeProbability γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
            (G.expectedCharge γ Q.rows + 𝔥) R) * G.chartInv γ Q R p +
          ∫⁻ ξ, G.sizeBiasedAt (G.pricingOutput γ (G.lawFamily γ Q
              (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥)) ξ R p
            ∂G.escapeLaw γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
              (G.expectedCharge γ Q.rows + 𝔥) s R) ∧
    (∀ R, G.escapeLaw γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
        (G.expectedCharge γ Q.rows + 𝔥) s R Set.univ =
      G.escapeProbability γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
        (G.expectedCharge γ Q.rows + 𝔥) R) ∧
    ∀ (R : V) (ξ : MartinCompactification (G.meanMatrix (G.pricingOutput γ
        (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥)))
        (Pi.single s 1)),
      ξ ∈ minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ
        (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥)))
        (Pi.single s 1) →
      martinKernelAt R ξ ≠ 0 →
        ∑' p, G.sizeBiasedAt (G.pricingOutput γ (G.lawFamily γ Q
          (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥)) ξ R p = 1 := by
  obtain ⟨hx, hm, hP, hy⟩ := isSolvedCharge_lawFamily_expectedCharge_add hγ hΓ hh hfin
  have hs' : ∀ R, (G.meanMatrix (G.pricingOutput γ (G.lawFamily γ Q
      (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥))).green s R ≠ 0 := by
    rw [hP]; exact hs
  have hH : G.harmonicPart γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
      (G.expectedCharge γ Q.rows + 𝔥) = 𝔥 := by
    have e := hx.expectedCharge_add_harmonicPart hm
    rw [hy] at e
    funext R
    exact (ENNReal.add_right_inj (hΓ R)).1 (congrFun e R)
  refine ⟨fun R p => ?_, hx.escapeLaw_univ hm hs', fun R ξ hξ h0 => tsum_sizeBiasedAt_eq_one hξ h0⟩
  rw [hx.lintegral_sizeBiasedAt_escapeLaw hm hs' (hx.treeLawVisitation_ne_top hγ hm s) R p, hP, hH]
  exact lawFamily_eq_stop_add_escape hγ hΓ hh hfin R p

/-- **The barycentre at the family point of a law with an irreducible mean matrix**: the conclusion
of `CountableSkeleton.lawFamily_eq_stop_add_lintegral_escapeLaw` at every rule `s`. Here `γ` is a
positive charge, the expected charge of `Q` is finite, and `𝔥` is finite and harmonic under the mean
matrix of `Q`. -/
theorem lawFamily_eq_stop_add_lintegral_escapeLaw_of_isIrreducible [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw} (hΓ : G.HasFiniteExpectedCharge γ Q.rows)
    {𝔥 : V → ℝ≥0∞} (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥) (hfin : ∀ R, 𝔥 R ≠ ⊤)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (s : V) :
    (∀ R (p : G.Production R),
      G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥) R p =
        (1 - G.escapeProbability γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
            (G.expectedCharge γ Q.rows + 𝔥) R) * G.chartInv γ Q R p +
          ∫⁻ ξ, G.sizeBiasedAt (G.pricingOutput γ (G.lawFamily γ Q
              (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥)) ξ R p
            ∂G.escapeLaw γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
              (G.expectedCharge γ Q.rows + 𝔥) s R) ∧
    (∀ R, G.escapeLaw γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
        (G.expectedCharge γ Q.rows + 𝔥) s R Set.univ =
      G.escapeProbability γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
        (G.expectedCharge γ Q.rows + 𝔥) R) ∧
    ∀ (R : V) (ξ : MartinCompactification (G.meanMatrix (G.pricingOutput γ
        (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥)))
        (Pi.single s 1)),
      ξ ∈ minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ
        (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥)))
        (Pi.single s 1) →
      martinKernelAt R ξ ≠ 0 →
        ∑' p, G.sizeBiasedAt (G.pricingOutput γ (G.lawFamily γ Q
          (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥)) ξ R p = 1 :=
  lawFamily_eq_stop_add_lintegral_escapeLaw hγ hΓ hh hfin fun R =>
    (NonnegKernel.green_apply_ne_zero_iff _ s R).2 (hK s R).to_reflTransGen

end CountableSkeleton

end PricedGrammars
