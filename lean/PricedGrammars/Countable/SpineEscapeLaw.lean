/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EscapeDirections
public import PricedGrammars.Countable.SpinePath
import PricedGrammars.Classical.MeasureTheory.DiracDensity
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Classical.NonnegKernel.MartinRepresentation
import PricedGrammars.Classical.NonnegKernel.MinimalMartinBoundaryDoobTransform
import PricedGrammars.Countable.EscapeEquation

/-!
# The escaping spine converges: the escape law

At a solved charge `x` of a closed share profile `sp`, with `P = P_x` the pricing output, `M` its
mean matrix, `𝔥 = x − y` the harmonic part and `𝔎_x` the spine kernel (the transform of `M` by `x`),
let `s` be a rule from which `M` reaches every rule and whose tree-law visitation is finite
(automatic at a charge positive on every production). Read the spine's path law from any rule `R`.
On the event that the path never stops, it converges almost surely, in the Martin compactification
of `M` at the point reference `Pi.single s 1`, to a point of the minimal Martin boundary; its limit
is `NonnegKernel.martinLimit` of `M`. The **escape law** from `R` is the law of that limit on the
event that the path never stops: a measure on the compactification, of total mass the escape
probability `esc(R) = 𝔥(R)/x(R)`, carried by the minimal Martin boundary, and equal to the escape
measure of `𝔥` (`CountableSkeleton.escapeMeasure`) with density `Mk(R, ·)/x(R)`, `Mk` the extended
Martin kernel of `M` at `s`. From `s` itself it is the escape measure divided by `x(s)`; given that
the path never stops it is the escape measure normalised by `𝔥(s)`. No irreducibility is used; at a
positive charge an irreducible mean matrix gives the same at every rule. The law is read from the
spine's path law; nothing here forms or installs a law.

## Main definitions

* `CountableSkeleton.escapeLaw G γ sp x s R` — the escape law from `R`: the law of the Martin limit
  (at `Pi.single s 1`, in the compactification of the mean matrix of the pricing output) of the
  spine's path from `R`, on the event that it never stops.

## Main results

Standing: a solved charge `x` of a closed share profile, a rule `s` with the tree-law visitation
from `s` of the pricing output nonzero (reach) and finite at every rule; any charge.

* `CountableSkeleton.IsSolvedCharge.ae_tendsto_martinLimit_spinePathLaw` — from every rule `R`,
  almost surely on the event that the spine's path never stops, its rules converge in the
  compactification to its Martin limit, a point of the minimal Martin boundary.
* `CountableSkeleton.IsSolvedCharge.escapeLaw_eq_withDensity` — the escape law from `R` is the
  escape measure of `𝔥` with density `Mk(R, ·)/x(R)`;
  `CountableSkeleton.IsSolvedCharge.escapeLaw_univ` — its mass is `esc(R)`;
  `CountableSkeleton.IsSolvedCharge.escapeLaw_compl_minimalMartinBoundary` — it is carried by the
  minimal Martin boundary; `CountableSkeleton.IsSolvedCharge.lintegral_martinKernelAt_div` —
  `∫⁻ ξ, Mk(R, ξ)/x(R) ∂ν_𝔥 = esc(R)`.
* `CountableSkeleton.IsSolvedCharge.escapeLaw_self` — from `s`: the escape measure divided by
  `x(s)`; `CountableSkeleton.IsSolvedCharge.map_cond_spinePathLaw_martinLimit` — given that the
  path from `s` never stops, the law of its limit is the escape measure divided by `𝔥(s)` (where
  `𝔥(s) = 0` both sides are the zero measure).
* `CountableSkeleton.IsSolvedCharge.spinePath_escape_of_treeLawVisitation_ne_top` — the packaged
  statement (convergence to a minimal point, the law of the limit, its mass, its carrier, and the
  law from `s`); `CountableSkeleton.IsSolvedCharge.spinePath_escape` — the same at a charge positive
  on every production, with reach from `s` only;
  `CountableSkeleton.IsSolvedCharge.spinePath_escape_of_isIrreducible` — at a positive charge with
  an irreducible mean matrix, at every rule `s`.
* `CountableSkeleton.IsSolvedCharge.spinePathLaw_martinLimit` — the convergence and the law of the
  limit on survival in one statement; `CountableSkeleton.escapeLaw_eq_map` — the escape law is the
  image of the path law on survival under the Martin limit.
* `CountableSkeleton.harmonicPart_spineKernel_one` — the survival function of the spine kernel is
  the escape probability (`x` positive and finite).

## Modeling decisions

* **The limit is read in the compactification of the mean matrix.** The spine kernel is the
  transform of `M` by `x`; its compactification at `Pi.single s 1 · x` is homeomorphic to that of
  `M` at `Pi.single s 1`, fixing the rules and minimal boundary onto minimal boundary
  (`NonnegKernel.MartinCompactification.doobTransformHomeomorph`). The limit on paths is
  `NonnegKernel.martinLimit` of `M`, a function of the path alone; the proofs read it through the
  limit theorem of the substochastic spine kernel (`NonnegKernel.pathLaw_dirac_exit`) and the
  homeomorphism.
* **The escape law is total.** It is defined from the spine's path law (itself total) at every
  charge, share vector and vector; the theorems carry their hypotheses. Its arguments are the
  charge, the shares, the solved charge, the reference rule `s` and the start rule `R`.
* **The point reference.** Reach from `s` is `Gr_M(s, R) ≠ 0` for every rule `R`; it makes the rules
  countable, which the classical theorems use, and with a finite tree-law visitation makes the point
  mass at `s` a Martin reference. At a charge positive on every production the tree-law visitation
  is finite (`CountableSkeleton.IsSolvedCharge.treeLawVisitation_ne_top`).
* The statements that name `NonnegKernel.martinLimit` carry `[Nonempty V]`, which a rule supplies.

## Scope

* Reach from one rule is assumed; when no rule reaches every rule nothing is claimed here.
* The finite tree-law visitation is assumed or derived from a positive charge; at a nonnegative
  function in place of the charge that is not positive the row can be infinite and the point mass at
  `s` no Martin reference
  (`CountableSkeleton.PopulationLoopWitness.not_isMartinReference_pricingOutput`), and there nothing
  is claimed.
* The productions applied along the path and the root choice given the limit are not treated.

## References

R. S. Martin, *Minimal positive harmonic functions*, Trans. Amer. Math. Soc. 49 (1941) 137–172;
G. A. Hunt, *Markoff chains and Martin boundaries*, Illinois J. Math. 4 (1960) 313–340;
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

countable skeleton, spine, path law, escape probability, escape law, minimal Martin boundary,
Martin compactification, harmonic part
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology NonnegKernel
open MeasureTheory ProbabilityTheory Filter
open NonnegKernel (MartinCompactification martinKernelAt martinBoundary minimalMartinBoundary
  martinLimit)
open NonnegKernel.MartinCompactification (ofIndex doobTransformHomeomorph
  doobTransformHomeomorph_symm_ofIndex doobTransformHomeomorph_mem_minimalMartinBoundary_iff
  measurable_doobTransformHomeomorph measurable_doobTransformHomeomorph_symm)

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

variable (G) in
/-- The **escape law** from the rule `R`, seen from the reference rule `s`: the law of the Martin
limit (`NonnegKernel.martinLimit` of the mean matrix of the pricing output at `x`, at the point
reference `Pi.single s 1`) of the spine's path from `R`, on the event that the path never stops.
It is read from the spine's path law. -/
def escapeLaw [DecidableEq V] (γ : ∀ R, G.Production R → ℝ≥0) (sp : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (s R : V) :
    Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)) :=
  haveI : Nonempty V := ⟨s⟩
  ((G.spinePathLaw γ sp x R).restrict {ω | ∀ n, ω n ≠ none}).map
    (martinLimit (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))

/-- **The escape law is the image of the path law on survival**: the escape law from `R` is the
spine's path law from `R`, restricted to the event that the path never stops and mapped by the
Martin limit of the mean matrix of the pricing output at `x`, at the point reference
`Pi.single s 1`. -/
theorem escapeLaw_eq_map [DecidableEq V] [Nonempty V] (s R : V) :
    G.escapeLaw γ sp x s R =
      ((G.spinePathLaw γ sp x R).restrict {ω | ∀ n, ω n ≠ none}).map
        (martinLimit (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)) :=
  rfl

/-- **The survival function of the spine kernel is the escape probability**: for `x` positive and
finite at every rule, `⨅ n, Σ_S 𝔎_x^n(R, S) = 𝔥(R)/x(R)`. -/
theorem harmonicPart_spineKernel_one (hpos : ∀ S, x S ≠ 0) (hfin : ∀ S, x S ≠ ⊤) :
    (G.spineKernel γ sp x).harmonicPart 1 = G.escapeProbability γ sp x := by
  funext R
  rw [escapeProbability_eq_iInf hpos hfin, NonnegKernel.harmonicPart_apply]
  simp only [NonnegKernel.smul_apply, Pi.one_apply, mul_one]

/-- **The limit of the escaping spine, read in the compactification of the mean matrix**: almost
surely on survival the path converges to its Martin limit in the minimal Martin boundary, and the
law of the limit on survival is the escape measure with density `Mk(R, ·)/x(R)`. Here `sp` is a
closed share profile, `x` is a solved charge at `sp`, and the tree-law visitation from `s` of the
pricing output is nonzero and finite at every rule. -/
theorem IsSolvedCharge.spinePathLaw_martinLimit [DecidableEq V] [Nonempty V]
    (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0)
    (ht : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ ⊤) (R : V) :
    (∀ᵐ ω ∂G.spinePathLaw γ sp x R, (∀ n, ω n ≠ none) →
      martinLimit (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1) ω ∈
          minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1) ∧
        ∀ y : ℕ → V, (∀ n, ω n = some (y n)) →
          Tendsto (fun n => ofIndex (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1) (y n))
            atTop
            (𝓝 (martinLimit (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1) ω))) ∧
    ((G.spinePathLaw γ sp x R).restrict {ω | ∀ n, ω n ≠ none}).map
        (martinLimit (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)) =
      (G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x)).withDensity
        fun ξ => martinKernelAt R ξ / x R := by
  have : Countable V := G.countable_of_forall_treeLawVisitation_ne_zero _ hs
  set M := G.meanMatrix (G.pricingOutput γ sp x) with hM
  have hpos : ∀ R, x R ≠ 0 := fun R => (hx.pos R).ne'
  have hfin : ∀ R, x R ≠ ⊤ := hx.ne_top
  have hr := fun R => (NonnegKernel.green_apply_ne_zero_iff M s R).1 (hs R)
  have hπ : NonnegKernel.IsMartinReference M (Pi.single s 1) :=
    NonnegKernel.isMartinReference_single hr ht
  have hπ' := hπ.doobTransform hpos hfin
  have hK : (M.doobTransform x).IsSubstochastic := hx.isSubstochastic_spineKernel hm
  have h1 : (M.doobTransform x).harmonicPart 1 = fun j => G.harmonicPart γ sp x j / x j :=
    harmonicPart_spineKernel_one hpos hfin
  have hh := hx.isHarmonic_harmonicPart hm
  have hfh : ∀ R, G.harmonicPart γ sp x R ≠ ⊤ := hx.harmonicPart_ne_top
  have hmh : ∑' o, (Pi.single s 1 : V → ℝ≥0∞) o * G.harmonicPart γ sp x o ≠ ⊤ := by
    rw [NonnegKernel.tsum_single_mul]; exact hfh s
  have hm' : ∑' o, (Pi.single s 1 : V → ℝ≥0∞) o * x o *
      (M.doobTransform x).harmonicPart 1 o ≠ ⊤ := by
    rw [h1, NonnegKernel.tsum_mul_mul_div_eq hpos hfin]; exact hmh
  set Φ := doobTransformHomeomorph (K := M)
    (π := Pi.single s 1) hpos hfin with hΦ
  obtain ⟨hae, hlaw⟩ := NonnegKernel.pathLaw_dirac_exit hK hπ' hm' R
  have e : G.spinePathLaw γ sp x R =
      NonnegKernel.pathLaw (M.doobTransform x) hK (Measure.dirac (some R)) :=
    hx.spinePathLaw_eq hm R
  rw [e]
  -- almost surely on survival, the Martin limit of `M` is the image of that of the transform
  have key : ∀ᵐ ω ∂NonnegKernel.pathLaw (M.doobTransform x) hK (Measure.dirac (some R)),
      (∀ n, ω n ≠ none) →
        martinLimit M (Pi.single s 1) ω =
          Φ.symm (martinLimit (M.doobTransform x)
            (fun o => (Pi.single s 1 : V → ℝ≥0∞) o * x o) ω) ∧
        martinLimit M (Pi.single s 1) ω ∈ minimalMartinBoundary M (Pi.single s 1) ∧
        ∀ y : ℕ → V, (∀ n, ω n = some (y n)) →
          Tendsto (fun n => ofIndex M (Pi.single s 1) (y n)) atTop
            (𝓝 (martinLimit M (Pi.single s 1) ω)) := by
    filter_upwards [hae] with ω hω hsurv
    obtain ⟨hmin, htend⟩ := hω hsurv
    have hy : ∀ n, ω n = some ((ω n).getD s) := fun n => by
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hsurv n)
      rw [ha]
      rfl
    have hT : ∀ y : ℕ → V, (∀ n, ω n = some (y n)) →
        Tendsto (fun n => ofIndex M (Pi.single s 1) (y n)) atTop
          (𝓝 (Φ.symm (martinLimit (M.doobTransform x)
            (fun o => (Pi.single s 1 : V → ℝ≥0∞) o * x o) ω))) := fun y hy' => by
      have := (Φ.symm.continuous.tendsto _).comp (htend y hy')
      refine this.congr fun n => ?_
      exact doobTransformHomeomorph_symm_ofIndex hpos hfin (y n)
    have heq := NonnegKernel.martinLimit_eq_of_tendsto (hy) (hT _ hy)
    refine ⟨heq, ?_, fun y hy' => heq ▸ hT y hy'⟩
    rw [heq, ← doobTransformHomeomorph_mem_minimalMartinBoundary_iff hpos hfin,
      Homeomorph.apply_symm_apply]
    exact hmin
  refine ⟨key.mono fun ω h hs => (h hs).2, ?_⟩
  have hmeas := NonnegKernel.measurable_martinLimit (K := M.doobTransform x)
    (fun o => (Pi.single s 1 : V → ℝ≥0∞) o * x o)
  rw [Measure.map_congr (g := Φ.symm ∘ martinLimit (M.doobTransform x)
      (fun o => (Pi.single s 1 : V → ℝ≥0∞) o * x o)) ?_]
  swap
  · have hS : MeasurableSet {ω : ℕ → Option V | ∀ n, ω n ≠ none} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun n => NonnegKernel.measurableSet_setOf_eval n (· ≠ none)
    rw [Filter.EventuallyEq, ae_restrict_iff' hS]
    exact key.mono fun ω h hs => (h hs).1
  rw [← Measure.map_map (measurable_doobTransformHomeomorph_symm hpos hfin) hmeas, hlaw]
  have hh' : (M.doobTransform x).IsExcessive fun j => G.harmonicPart γ sp x j / x j :=
    (NonnegKernel.isExcessive_doobTransform_div_iff hpos hfin _).2 hh.isExcessive
  have hfin' : ∀ j, G.harmonicPart γ sp x j / x j ≠ ⊤ := fun j =>
    ENNReal.div_ne_top (hfh j) (hpos j)
  rw [NonnegKernel.martinRepresentingMeasure_congr _ _ hh' hfin' h1,
    NonnegKernel.martinRepresentingMeasure_doobTransform hpos hfin hπ hh hfh hmh hh' hfin',
    ← escapeMeasure_eq_martinRepresentingMeasure hh.isExcessive hfh,
    ← Measure.map_withDensity_comp _ (measurable_doobTransformHomeomorph hpos hfin)
      (NonnegKernel.measurable_martinKernelAt R),
    Measure.map_map (measurable_doobTransformHomeomorph_symm hpos hfin)
      (measurable_doobTransformHomeomorph hpos hfin),
    Homeomorph.symm_comp_self, Measure.map_id]
  rfl

/-- **The escaping spine converges to the minimal Martin boundary**: at a solved charge of a closed
share profile and a rule `s` with the tree-law visitation from `s` of the pricing output nonzero
and finite, from every rule `R`, almost surely on the event that the spine's path never stops,
its rules converge in the Martin compactification of that mean matrix at `Pi.single s 1` to the
Martin limit of the path, a point of the minimal Martin boundary. -/
theorem IsSolvedCharge.ae_tendsto_martinLimit_spinePathLaw [DecidableEq V] [Nonempty V]
    (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0)
    (ht : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ ⊤) (R : V) :
    ∀ᵐ ω ∂G.spinePathLaw γ sp x R, (∀ n, ω n ≠ none) →
      martinLimit (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1) ω ∈
          minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1) ∧
        ∀ y : ℕ → V, (∀ n, ω n = some (y n)) →
          Tendsto (fun n => ofIndex (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1) (y n))
            atTop
            (𝓝 (martinLimit (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1) ω)) :=
  (hx.spinePathLaw_martinLimit hm hs ht R).1

/-- **The escape law is the escape measure with density `Mk(R, ·)/x(R)`**: at a solved charge `x` of
a closed share profile and a rule `s` with the tree-law visitation from `s` of the pricing output
nonzero and finite at every rule, the escape law from `R` is the escape measure of the harmonic part
`𝔥` with density `ξ ↦ Mk(R, ξ)/x(R)`. -/
theorem IsSolvedCharge.escapeLaw_eq_withDensity [DecidableEq V] (hm : G.IsClosedShareProfile sp)
    (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0)
    (ht : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ ⊤) (R : V) :
    G.escapeLaw γ sp x s R =
      (G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x)).withDensity
        fun ξ => martinKernelAt R ξ / x R :=
  have : Nonempty V := ⟨s⟩
  (hx.spinePathLaw_martinLimit hm hs ht R).2

/-- **The mass of the escape law is the escape probability**: at a solved charge of a closed share
profile, with reach from `s`, the escape law from `R` has total mass `esc(R) = 𝔥(R)/x(R)`. -/
theorem IsSolvedCharge.escapeLaw_univ [DecidableEq V] (hm : G.IsClosedShareProfile sp)
    (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0) (R : V) :
    G.escapeLaw γ sp x s R Set.univ = G.escapeProbability γ sp x R := by
  have : Countable V := G.countable_of_forall_treeLawVisitation_ne_zero _ hs
  have : Nonempty V := ⟨s⟩
  rw [escapeLaw_eq_map, Measure.map_apply (NonnegKernel.measurable_martinLimit _)
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ,
    hx.spinePathLaw_escape_eq hm R]

/-- **The escape law is carried by the minimal Martin boundary**, at a solved charge `x` of a closed
share profile and a rule `s` with the tree-law visitation from `s` of the pricing output nonzero and
finite at every rule. -/
theorem IsSolvedCharge.escapeLaw_compl_minimalMartinBoundary [DecidableEq V]
    (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0)
    (ht : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ ⊤) (R : V) :
    G.escapeLaw γ sp x s R
      (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0 := by
  rw [hx.escapeLaw_eq_withDensity hm hs ht R]
  exact withDensity_absolutelyContinuous _ _
    (escapeMeasure_represents hs ht (hx.isHarmonic_harmonicPart hm) hx.harmonicPart_ne_top).2.1

/-- **The density integrates to the escape probability**: at a solved charge `x` of a closed share
profile and a rule `s` with the tree-law visitation from `s` of the pricing output nonzero and
finite at every rule, `∫⁻ ξ, Mk(R, ξ)/x(R) ∂ν_𝔥 = esc(R)` for the escape measure `ν_𝔥` of the
harmonic part. -/
theorem IsSolvedCharge.lintegral_martinKernelAt_div [DecidableEq V]
    (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0)
    (ht : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ ⊤) (R : V) :
    ∫⁻ ξ, martinKernelAt R ξ / x R
        ∂G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x) =
      G.escapeProbability γ sp x R := by
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (NonnegKernel.measurable_martinKernelAt R),
    ← (escapeMeasure_represents hs ht (hx.isHarmonic_harmonicPart hm)
      hx.harmonicPart_ne_top).2.2.2 R, escapeProbability_apply, div_eq_mul_inv]

/-- **The escape law from the reference rule**: at a solved charge `x` of a closed share profile and
a rule `s` with the tree-law visitation from `s` of the pricing output nonzero and finite at every
rule, the escape law from `s` itself is the escape measure of the harmonic part divided by `x(s)`.
-/
theorem IsSolvedCharge.escapeLaw_self [DecidableEq V] (hm : G.IsClosedShareProfile sp)
    (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0)
    (ht : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ ⊤) :
    G.escapeLaw γ sp x s s =
      (x s)⁻¹ • G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x) := by
  rw [hx.escapeLaw_eq_withDensity hm hs ht s, ← withDensity_const]
  refine withDensity_congr_ae ?_
  have h0 := (escapeMeasure_represents hs ht (hx.isHarmonic_harmonicPart hm)
    hx.harmonicPart_ne_top).2.1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ξ hξ
  rw [NonnegKernel.martinKernelAt_self_of_mem_minimalMartinBoundary (not_not.1 hξ), one_div]

/-- **The law of the limit given escape**: at a solved charge `x` of a closed share profile and a
rule `s` with the tree-law visitation from `s` of the pricing output nonzero and finite at every
rule, the law of the Martin limit of the spine's path from `s`, under the path law conditioned on
the event that the path never stops, is the escape measure of the harmonic part divided by `𝔥(s)`.
Where `𝔥(s) = 0` the event is null, so the conditioned law is the zero measure, and the escape
measure has mass `𝔥(s) = 0`; both sides are zero by the conventions of `[0, ∞]`. -/
theorem IsSolvedCharge.map_cond_spinePathLaw_martinLimit [DecidableEq V] [Nonempty V]
    (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0)
    (ht : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ ⊤) :
    (G.spinePathLaw γ sp x s)[|{ω | ∀ n, ω n ≠ none}].map
        (martinLimit (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)) =
      (G.harmonicPart γ sp x s)⁻¹ •
        G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x) := by
  have : Countable V := G.countable_of_forall_treeLawVisitation_ne_zero _ hs
  rw [ProbabilityTheory.cond, Measure.map_smul, ← escapeLaw_eq_map, hx.escapeLaw_self hm hs ht,
    hx.spinePathLaw_escape_eq hm s, smul_smul,
    ← ENNReal.mul_inv (Or.inr (hx.ne_top s)) (Or.inr (hx.pos s).ne'), escapeProbability_apply,
    ENNReal.div_mul_cancel (hx.pos s).ne' (hx.ne_top s)]

/-! ### The packaged statement -/

/-- **The escaping spine converges, and the law of its limit** (no irreducibility): at a solved
charge `x` of a closed share profile and a rule `s` with the tree-law visitation from `s` of the
pricing output nonzero and finite at every rule, from every rule `R`: almost surely on the event
that the spine's path never stops, it converges in the Martin compactification of that mean matrix
at `Pi.single s 1` to a point of the minimal Martin boundary; the escape law from `R` (the law of
the limit on that event) is the escape measure of the harmonic part with density `Mk(R, ·)/x(R)`,
has mass `esc(R)` and is carried by the minimal boundary; and from `s` it is the escape measure
divided by `x(s)`. -/
theorem IsSolvedCharge.spinePath_escape_of_treeLawVisitation_ne_top [DecidableEq V]
    (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0)
    (ht : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ ⊤) :
    (∀ R, (∀ᵐ ω ∂G.spinePathLaw γ sp x R, (∀ n, ω n ≠ none) →
        ∃ ξ ∈ minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1),
          ∀ y : ℕ → V, (∀ n, ω n = some (y n)) →
            Tendsto (fun n => ofIndex (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)
              (y n)) atTop (𝓝 ξ)) ∧
      G.escapeLaw γ sp x s R =
        (G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x)).withDensity
          (fun ξ => martinKernelAt R ξ / x R) ∧
      G.escapeLaw γ sp x s R Set.univ = G.escapeProbability γ sp x R ∧
      G.escapeLaw γ sp x s R
        (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0) ∧
    G.escapeLaw γ sp x s s =
      (x s)⁻¹ • G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x) := by
  have : Nonempty V := ⟨s⟩
  refine ⟨fun R => ⟨?_, hx.escapeLaw_eq_withDensity hm hs ht R, hx.escapeLaw_univ hm hs R,
    hx.escapeLaw_compl_minimalMartinBoundary hm hs ht R⟩, hx.escapeLaw_self hm hs ht⟩
  filter_upwards [hx.ae_tendsto_martinLimit_spinePathLaw hm hs ht R] with ω hω hsurv
  exact ⟨_, (hω hsurv).1, (hω hsurv).2⟩

/-- **The escaping spine converges, at a positive charge**: at a charge positive on every
production, a solved charge of a closed share profile and a rule `s` from which the mean matrix of
the pricing output reaches every rule, the conclusion of
`CountableSkeleton.IsSolvedCharge.spinePath_escape_of_treeLawVisitation_ne_top`. -/
theorem IsSolvedCharge.spinePath_escape [DecidableEq V] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0) :
    (∀ R, (∀ᵐ ω ∂G.spinePathLaw γ sp x R, (∀ n, ω n ≠ none) →
        ∃ ξ ∈ minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1),
          ∀ y : ℕ → V, (∀ n, ω n = some (y n)) →
            Tendsto (fun n => ofIndex (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)
              (y n)) atTop (𝓝 ξ)) ∧
      G.escapeLaw γ sp x s R =
        (G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x)).withDensity
          (fun ξ => martinKernelAt R ξ / x R) ∧
      G.escapeLaw γ sp x s R Set.univ = G.escapeProbability γ sp x R ∧
      G.escapeLaw γ sp x s R
        (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0) ∧
    G.escapeLaw γ sp x s s =
      (x s)⁻¹ • G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x) :=
  hx.spinePath_escape_of_treeLawVisitation_ne_top hm hs (hx.treeLawVisitation_ne_top hγ hm s)

/-- **The escaping spine converges, at an irreducible mean matrix**: the conclusion of
`CountableSkeleton.IsSolvedCharge.spinePath_escape` at every rule `s`. Here `γ` is a positive
charge, `sp` is a closed share profile and `x` is a solved charge at `sp`. -/
theorem IsSolvedCharge.spinePath_escape_of_isIrreducible [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x)
    (hK : (G.meanMatrix (G.pricingOutput γ sp x)).IsIrreducible) (s : V) :
    (∀ R, (∀ᵐ ω ∂G.spinePathLaw γ sp x R, (∀ n, ω n ≠ none) →
        ∃ ξ ∈ minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1),
          ∀ y : ℕ → V, (∀ n, ω n = some (y n)) →
            Tendsto (fun n => ofIndex (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)
              (y n)) atTop (𝓝 ξ)) ∧
      G.escapeLaw γ sp x s R =
        (G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x)).withDensity
          (fun ξ => martinKernelAt R ξ / x R) ∧
      G.escapeLaw γ sp x s R Set.univ = G.escapeProbability γ sp x R ∧
      G.escapeLaw γ sp x s R
        (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0) ∧
    G.escapeLaw γ sp x s s =
      (x s)⁻¹ • G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x) :=
  hx.spinePath_escape hγ hm fun R =>
    (NonnegKernel.green_apply_ne_zero_iff _ s R).2 (hK s R).to_reflTransGen

end CountableSkeleton

end PricedGrammars
