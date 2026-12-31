/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.Census.ChargeCensusOrderZero
public import PricedGrammars.Pricing.ChartCoordinates
public import PricedGrammars.Pricing.ConditionedSkeleton
public import PricedGrammars.Pricing.EscortRows
public import PricedGrammars.Pricing.GeometricMixture
public import PricedGrammars.Pricing.NamedLawDoor
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalReal
import PricedGrammars.DerivationLaw.Census.ChargeCensusWall
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.TreeTotalPoweredInstances
import PricedGrammars.DerivationLaw.Collision.PoweredEscort
import PricedGrammars.DerivationLaw.Collision.PoweredRowsLikelihood
import PricedGrammars.DerivationLaw.Entropy.ChargeMaxEntropy
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannTuning
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedImport
import PricedGrammars.Pricing.ConditionedKeptTransport
import PricedGrammars.Pricing.ConditionedSubcritical
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.GeometricMixtureRows
import PricedGrammars.StructureChange.NamedLawInstancesConditional

/-!
# Named laws read through the chart: the flat law, the conditioned law, the maximum-entropy law,
the escort, the geometric mixture and tilted drawn rows

Several laws of the library are named by a weight table `ω` and read as the named rows
`Skeleton.namedRows ω` (the size tilt of `ω` at the parameter `x = 1`). This module identifies, for
each such law, its weight table, its tree total `NamedLaw.treeTotal ω` and the finiteness of its
size-weighted total `NamedLaw.sizeTotal ω`, which are the data the chart theorem of
`PricedGrammars.Pricing.NamedLawDoor` reads: positive weights, a finite tree total and a finite
size-weighted total (for some of these laws from the start only).

## Main results

* `NamedLaw.flatLaw_door` — at every skeleton, start `s` and `0 < x` below the radius of convergence
  of the counting series from `s`: the flat rows `sizeTiltRows unitCharge x` are the named law of
  the constant weight `x`; its tree total at every rule is the counting series `𝒞_R(x)`; the
  real counting series from `s` has derivative `(size-weighted total from s)/x` at `x`; and that
  size-weighted total is finite. No further hypothesis on the skeleton is read.
* `NamedLaw.conditionedLaw_door` — for a proper law `Q` on a skeleton and a start
  with `0 < q_s`: on the conditioned skeleton (the restriction along the support of `Q` at `s`)
  the rows of `Q` are strictly positive, their tree total at every rule is the finishing
  probability `q_R`, their named law is the finishing-conditioned law (the conditioned rows
  `keptConditionedRows`), and, when that law is subcritical there, their size-weighted total is
  finite from every rule.
* `NamedLaw.maxEntropyLaw_door` — at an admissible grammar with start `s` and positive charge
  `γ`, at every `θ` above the abscissa of convergence `θ_γ` of the charge census: the
  maximum-entropy rows are the named law of `e^{−θγ}`, its tree total is the charge census, and
  its size-weighted total from `s` is finite.
* `NamedLaw.escortLaw_door` — on a productive skeleton, preconditioned at `s`, at
  priced rows and every order `β` past the discovery exponent: the weights `Q^β` are
  strictly positive, their tree total is the powered sum `Y_β`, the escort rows are their
  named law, and their size-weighted total is finite from every rule.
* `NamedLaw.sizeTotal_geometricMixtureWeights_ne_top` — at proper subcritical `P` (zeros
  allowed), proper subcritical strictly positive `Q` on a skeleton and `α ∈ [0, 1]`,
  the mixture weights `P^α Q^{1−α}` have a finite size-weighted total from every rule.
* `NamedLaw.geometricMixture_door` — at two priced laws on a skeleton and
  `α ∈ [0, 1]`: the mixture weights are strictly positive, their tree total is the two-law
  powered sum `Z^{(α)}`, the geometric-mixture rows are their named law, and their size-weighted
  total is finite from every rule.
* `NamedLaw.geometricMixture_mask_door` — at proper subcritical `P` (zeros allowed, for instance
  the pricing of a mask), drawn `Q`, a start `s` and `α ∈ (0, 1]`: read
  on the restriction along the support of `P` at `s` (every rule derives within that support,
  `NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw`, in
  `PricedGrammars.Pricing.ConditionedSkeleton`), the mixture weights are strictly
  positive, their tree total is `Z^{(α)}`, their named law is the geometric-mixture rows read
  there, and their size-weighted total from the start is finite.
* `NamedLaw.drawnChart_door` — at an admissible grammar with a positive charge, drawn base rows
  `P⁰` at any positive charge and share vector (either arm), and any `ζ` at which the drawn rows
  at a share vector `m⋆` are the named law of `P⁰·e^{−Σ_i ζ_i a_i}` with a finite tree total
  at every rule: these weights are strictly positive and their size-weighted total is finite from
  every rule.

## Modeling decisions

* **Weights name, shares install.** Each weight table only names its law; the chart theorem of
  `PricedGrammars.Pricing.NamedLawDoor` delivers the share vector whose chart output is the
  law.
  No statement here sets a row of a law.
* **Tree total and size-weighted total** are the `[0, ∞]` objects `NamedLaw.treeTotal` and
  `NamedLaw.sizeTotal`; the tree totals are compared with the library's own normalisers
  (the counting series `BranchingGap.sizeTransform G G.unitCharge x`, the finishing probabilities
  `Skeleton.extinctionVector`, read through `ENNReal.ofReal`, the charge census, the powered
  sum, the two-law powered sum).
* **Skeletons of the conditioned and mask readings.** A weight table vanishing on part of a
  grammar is read on a smaller skeleton: the restriction along its support at the start
  (`Skeleton.restrictToKept`: the rules the start reaches through productions of the support
  that still finish within it, each with those productions), the support of `Q` for the
  finishing-conditioned law and the support of `P` for the mask mixture, each table read there
  through `Skeleton.keptProdFun`. No masked skeleton is formed.
* **Drawn and priced rows.** Rows `Q` with `Skeleton.IsDrawnRows G Q` are the rows of a
  priced law on either arm: the pricing output of a priced grammar, or the output of a cut pricing
  on its cut skeleton, read on the productions of `G`. They are outputs of a charge and a share
  vector, never an input.
* **The flat law at the start.** The derivative clause is read at the start `s`, where the radius of
  convergence of the counting series is defined, and the size-weighted total is the real moment
  series `Σ_τ |τ| x^{|τ|}` from `s`.

## Scope

* `NamedLaw.flatLaw_door` reads the size-weighted total and the derivative at the start only; at
  other rules it says nothing beyond the tree-total identity.
* `NamedLaw.conditionedLaw_door` needs `0 < q_s`; its size clause is conditional on the
  subcriticality of the finishing-conditioned law on the conditioned skeleton.
* `NamedLaw.maxEntropyLaw_door` states the size-weighted total from the start `s` only.
* `NamedLaw.escortLaw_door` needs the skeleton productive and preconditioned at `s`; at or below
  the discovery exponent nothing is claimed.
* `NamedLaw.geometricMixture_mask_door` takes the first law as proper and subcritical (the mask
  pricing supplies both); its size clause is read from the start of the restriction.
* `NamedLaw.drawnChart_door` assumes the identification of the drawn rows with the named law and
  the finiteness of the tree total; it does not produce `ζ`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace NamedLaw

open DerivationLaw BranchingGap Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The flat law -/

/-- **The flat law through the chart.** At every skeleton, start `s` and `0 < x` below the radius of
convergence of the counting series from `s`: the flat rows at `x` (the size tilt at the unit charge)
are the named law of the constant weight `x`; the tree total of that weight at every rule is the
counting series `𝒞_R(x)`; the real counting series from `s` has derivative `(Σ_τ |τ| x^{|τ|})/x` at
`x`; and this size-weighted total from `s` is finite. -/
theorem flatLaw_door (s : V) :
    ∀ x : ℝ, 0 < x → ENNReal.ofReal x < G.sizeWall G.unitCharge s →
      G.sizeTiltRows G.unitCharge x = G.namedRows (fun _ _ => x) ∧
      (∀ R, treeTotal (G := G) (fun _ _ => x) R = sizeTransform G G.unitCharge x R) ∧
      HasDerivAt (fun y : ℝ => (sizeTransform G G.unitCharge y s).toReal)
        ((sizeTotal (G := G) (fun _ _ => x) s).toReal / x) x ∧
      sizeTotal (G := G) (fun _ _ => x) s ≠ ⊤ := by
  intro x hx hxw
  have hconst : (fun T (p : G.Production T) => x * G.unitCharge T p) = fun _ _ => x := by
    funext T p
    simp [unitCharge]
  have hprob : ∀ {R : V} (τ : G.Derivation R), τ.prob (fun _ _ => x) = x ^ nodeCount τ :=
    fun τ => by rw [← hconst, Derivation.prob_const_mul, Derivation.prob_unitCharge, mul_one]
  have hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < G.sizeWall G.unitCharge s →
      Summable fun τ : G.Derivation s => y ^ nodeCount τ := fun y hy hyw =>
    summable_pow_nodeCount_of_lt_sizeWall hy hyw
  have h1 := Boltzmann.SizeSeries.summable_moment (a := fun τ : G.Derivation s => nodeCount τ) hsum
      hx
    hxw 1
  have hST : sizeTotal (G := G) (fun _ _ => x) s
      = ENNReal.ofReal (Boltzmann.SizeSeries.moment (fun τ : G.Derivation s => nodeCount τ) 1 x)
          := by
    rw [sizeTotal, Boltzmann.SizeSeries.moment, ENNReal.ofReal_tsum_of_nonneg (fun τ => by
        positivity) h1]
    refine tsum_congr fun τ => ?_
    rw [hprob, pow_one, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine ⟨sizeTiltRows_unitCharge_eq_namedRows hx.le, fun R => ?_, ?_, ?_⟩
  · have h := treeTotal_mul_eq_sizeTransform G.unitCharge (fun _ _ => zero_le_one) hx.le R
    rwa [hconst] at h
  · have hmom := Boltzmann.SizeSeries.hasDerivAt_moment (a := fun τ : G.Derivation s => nodeCount τ)
      hsum hx hxw 0
    have heq : (fun y : ℝ => (sizeTransform G G.unitCharge y s).toReal) =ᶠ[𝓝 x]
        Boltzmann.SizeSeries.moment (fun τ : G.Derivation s => nodeCount τ) 0 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [toReal_sizeTransform_unitCharge (le_of_lt hy), Boltzmann.SizeSeries.moment]
      simp
    refine (hmom.congr_of_eventuallyEq heq).congr_deriv ?_
    have hm0 : 0 ≤ Boltzmann.SizeSeries.moment (fun τ : G.Derivation s => nodeCount τ) 1 x :=
      tsum_nonneg fun τ => by positivity
    rw [hST, ENNReal.toReal_ofReal hm0, zero_add]
  · rw [hST]
    exact ENNReal.ofReal_ne_top

/-! ### The law conditioned on finishing -/

/-- **The finishing-conditioned law through the chart.** For a proper law `Q` on a skeleton
and a start that finishes with positive probability, read on the conditioned skeleton (the
restriction along the support of `Q` at `s`: the rules `s` reaches through productions that still
finish within the support): the rows of `Q` are strictly positive there; their tree total at
every rule `R` is the finishing probability `q_R`; their named law is the finishing-conditioned
law (the conditioned rows `keptConditionedRows`, which are the finishing-conditioned rows by
`keptConditionedRows_supportMask_eq_extinctionDualRows`); and if that law is subcritical on the
conditioned skeleton, their size-weighted total is finite from every rule. -/
theorem conditionedLaw_door [DecidableEq V] (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (s : V) (hq0 : 0 < G.extinctionVector Q s) :
    (∀ R (p : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).Production R),
      0 < G.keptProdFun (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0) Q R p) ∧
    (∀ R, treeTotal (G.keptProdFun (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0) Q) R =
      ENNReal.ofReal (G.extinctionVector Q R.1)) ∧
    (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).namedRows
        (G.keptProdFun (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0) Q) =
      G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0) ∧
    ((G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsSubcriticalLaw
        (G.keptConditionedRows Q (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)) →
      ∀ R, sizeTotal (G.keptProdFun (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0) Q) R ≠ ⊤) := by
  set hs := (extinctionVector_pos_iff_isMaskProductive hQ).1 hq0 with hhs
  set H := G.restrictToKept (G.supportMask Q) s hs with hH
  set c := G.keptProdFun (G.supportMask Q) s hs Q with hc
  have hq : ∀ S, 0 ≤ G.extinctionVector Q S := fun S => (extinctionVector_mem_Icc hQ S).1
  have hc0 : ∀ R (p : H.Production R), 0 < c R p := fun R p =>
    (G.mem_supportMask _ p.1).1 ((G.mem_keptProductiveMask _).1 p.2).1
  have hfix : ∀ R, DerivationLaw.weightedTreeOp H c
      (fun S => G.extinctionVector Q S.1) R = G.extinctionVector Q R.1 := fun R => by
    rw [DerivationLaw.weightedTreeOp_apply _ _ _]
    exact (extinctionVector_eq_sum_precondition hQ hq0 R).symm
  have hle : ∀ R, treeTotal c R ≤ ENNReal.ofReal (G.extinctionVector Q R.1) :=
    TreeSystem.treeTotal_ofReal_le_ofReal_of_postfixed c (fun R p => (hc0 R p).le)
      (fun S => hq S.1) (fun R => (hfix R).le)
  have hfin : ∀ R, treeTotal c R ≠ ⊤ := fun R => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle R)
  have hge : ∀ R, G.extinctionVector Q R.1 ≤ (treeTotal c R).toReal := by
    refine extinctionVector_le_of_supersolution_precondition hQ hq0
      (fun R => (treeTotal c R).toReal) (fun _ => ENNReal.toReal_nonneg)
      (fun R => ENNReal.toReal_le_of_le_ofReal (hq R.1) (hle R)) fun R => le_of_eq ?_
    have h := TreeSystem.weightedTreeOp_toReal_treeTotal (fun T p => ENNReal.ofReal (c T p))
      (fun _ _ => ENNReal.ofReal_ne_top) hfin R
    rw [DerivationLaw.weightedTreeOp_apply _ _ _] at h
    simp only [ENNReal.toReal_ofReal (hc0 R _).le] at h
    exact h
  have hpart : ∀ R, treeTotal c R = ENNReal.ofReal (G.extinctionVector Q R.1) := fun R =>
    le_antisymm (hle R) (by
      rw [← ENNReal.ofReal_toReal (hfin R)]
      exact ENNReal.ofReal_le_ofReal (hge R))
  have hrows : H.namedRows c = G.keptConditionedRows Q (G.supportMask Q) s hs := by
    have hZ : ∀ S, (sizeTransform H c 1 S).toReal = G.extinctionVector Q S.1 :=
      fun S => by
        rw [← treeTotal_eq_sizeTransform c fun R p => (hc0 R p).le, hpart,
          ENNReal.toReal_ofReal (hq S.1)]
    funext R p
    rw [namedRows_apply]
    simp only [hZ]
    rw [keptConditionedRows_supportMask_eq_extinctionDualRows hQ hq0 R p,
      extinctionDualRows_apply, prod_pow_mult_reachSet R p]
    rfl
  refine ⟨hc0, hpart, hrows, fun hsub => ?_⟩
  have hprodK := productive_precondition_extinctionDualRows hQ s hq0 hsub
  refine (sizeTotal_ne_top_iff_isSubcriticalLaw hprodK hc0 hfin).2 ?_
  rw [hrows]
  exact hsub

/-! ### The maximum-entropy law -/

/-- **The maximum-entropy law through the chart.** At an admissible grammar with start `s` and
positive charge `γ`, at every `θ` above the abscissa of convergence `θ_γ` of the charge census: the
maximum-entropy rows are the named law of the weights `e^{−θγ}`, the tree total of these
weights is the charge census at every rule, and their size-weighted total from `s` is finite. -/
theorem maxEntropyLaw_door (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) :
    ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) →
      G.maxEntropyRows γ θ = G.namedRows (fun R p => Real.exp (-(θ * γ R p))) ∧
      (∀ R, treeTotal (G := G) (fun R p => Real.exp (-(θ * γ R p))) R =
        G.chargeCensus γ θ R) ∧
      sizeTotal (G := G) (fun R p => Real.exp (-(θ * γ R p))) s ≠ ⊤ := by
  classical
  intro θ hθ
  have hpart : ∀ R, treeTotal (G := G) (fun R p => Real.exp (-(θ * γ R p))) R =
      G.chargeCensus γ θ R := fun R => (TreeSystem.chargeCensus_eq_treeTotal γ θ R).symm
  have hrows : G.maxEntropyRows γ θ = G.namedRows (fun R p => Real.exp (-(θ * γ R p))) := rfl
  refine ⟨hrows, hpart, ?_⟩
  have hsub := isSubcriticalLaw_maxEntropyRows hadm hθ
  rw [hrows] at hsub
  exact (sizeTotal_ne_top_iff_isSubcriticalLaw hadm.productive
    (fun _ _ => Real.exp_pos _) fun R => by
      rw [hpart]; exact chargeCensus_ne_top_of_wall_lt hadm hθ R).2 hsub s

/-! ### The escort -/

/-- **The escort through the chart.** On a productive skeleton, preconditioned at `s`,
at priced rows and every order `β` past the discovery exponent from `s`: the weights
`Q^β` are strictly positive, their tree total is the powered sum `Y_β` at every rule, the
escort rows are their named law, and their size-weighted total is finite from every rule. -/
theorem escortLaw_door [DecidableEq V] (hprod : G.Productive) (Q : G.ProdFun)
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) (hpre : G.IsPreconditioned s) :
    ∀ β : ℝ, G.discoveryExponent Q s < β →
      (∀ R (p : G.Production R), 0 < Q R p ^ β) ∧
      (∀ R, treeTotal (G := G) (fun R p => Q R p ^ β) R = G.poweredSum Q β R) ∧
      G.escortRows Q β = G.namedRows (fun R p => Q R p ^ β) ∧
      ∀ R, sizeTotal (G := G) (fun R p => Q R p ^ β) R ≠ ⊤ := by
  intro β hβ
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hβ0 : 0 ≤ β := (PricedDiscoveryLaw.discoveryExponent_nonneg hQ s).trans hβ.le
  have hpos : ∀ R (p : G.Production R), 0 < Q R p ^ β := fun R p => Real.rpow_pos_of_pos (hQpos R p)
      β
  have hpart : ∀ R, treeTotal (G := G) (fun R p => Q R p ^ β) R = G.poweredSum Q β R := by
    intro R
    rw [TreeSystem.poweredSum_eq_treeTotal Q hQp.1 β R, treeTotal]
    congr 1
    funext T p
    exact (ENNReal.ofReal_rpow_of_pos (hQpos T p)).symm
  have hrows : G.escortRows Q β = G.namedRows (fun R p => Q R p ^ β) :=
    tiltProb_rpow_poweredSum_eq_namedRows hQp.1 hβ0
  have hfin : ∀ R, G.poweredSum Q β R ≠ ⊤ := poweredSum_ne_top_of_isPreconditioned hQ hβ0
    hpre (PricedDiscoveryLaw.poweredSum_ne_top_of_lt hQ hβ)
  have hsub : G.IsSubcriticalLaw (G.namedRows (fun R p => Q R p ^ β)) := by
    rw [← hrows]
    exact isSubcriticalLaw_escortRows hQ hpre hβ
  exact ⟨hpos, hpart, hrows, (sizeTotal_ne_top_iff_isSubcriticalLaw hprod hpos
    fun R => by rw [hpart]; exact hfin R).2 hsub⟩

/-! ### The geometric mixture of two priced laws -/

/-- The size-weighted total of the mixture weights is finite from every rule, at proper
subcritical `P` (zeros allowed), proper subcritical strictly positive `Q` and `α ∈ [0, 1]`. -/
theorem sizeTotal_geometricMixtureWeights_ne_top [DecidableEq V] {P Q : G.ProdFun} (hPp :
    G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQp : G.IsProperLaw Q) (hQs : G.IsSubcriticalLaw Q) (hQ : G.IsPositiveLaw Q) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (R : V) :
    sizeTotal (G.geometricMixtureWeights P Q α) R ≠ ⊤ := by
  obtain ⟨hamgm, hsP, hsQ, -⟩ := geometricMixtureLaw_size_bound hPp hPs hQp hQs hQ hα R
  have hs := (hsP.mul_left α).add (hsQ.mul_left (1 - α))
  have hnn : ∀ τ : G.Derivation R, 0 ≤ α * (τ.prob P * (nodeCount τ : ℝ)) +
      (1 - α) * (τ.prob Q * (nodeCount τ : ℝ)) := fun τ =>
    add_nonneg (mul_nonneg hα.1 (mul_nonneg (Derivation.prob_nonneg hPp.1 τ)
      (Nat.cast_nonneg _))) (mul_nonneg (sub_nonneg.2 hα.2)
      (mul_nonneg (Derivation.prob_nonneg hQp.1 τ) (Nat.cast_nonneg _)))
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' τ : G.Derivation R,
    (α * (τ.prob P * (nodeCount τ : ℝ)) + (1 - α) * (τ.prob Q * (nodeCount τ : ℝ))))) ?_
  rw [sizeTotal, ENNReal.ofReal_tsum_of_nonneg hnn hs]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Derivation.prob_geometricMixtureWeights hPp.1 hQp.1]
  have hle : (if 0 < τ.prob P then τ.prob P ^ α * τ.prob Q ^ (1 - α) else 0)
      ≤ α * τ.prob P + (1 - α) * τ.prob Q := by
    split_ifs
    · exact hamgm τ
    · exact add_nonneg (mul_nonneg hα.1 (Derivation.prob_nonneg hPp.1 τ))
        (mul_nonneg (sub_nonneg.2 hα.2) (Derivation.prob_nonneg hQp.1 τ))
  calc (nodeCount τ : ℝ) * (if 0 < τ.prob P then τ.prob P ^ α * τ.prob Q ^ (1 - α) else 0)
      ≤ (nodeCount τ : ℝ) * (α * τ.prob P + (1 - α) * τ.prob Q) :=
        mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **The geometric mixture of two priced laws through the chart.** At two priced rows on
a skeleton and every `α ∈ [0, 1]`: the mixture weights `P^α Q^{1−α}` are strictly
positive, their tree total is the two-law powered sum `Z^{(α)}` at every rule, the rows of the
geometric mixture are their named law, and their size-weighted total is finite from every rule. -/
theorem geometricMixture_door [DecidableEq V] (P Q : G.ProdFun)
    (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (∀ R (p : G.Production R), 0 < G.geometricMixtureWeights P Q α R p) ∧
      (∀ R, treeTotal (G.geometricMixtureWeights P Q α) R = G.twoLawPoweredSum P Q α R) ∧
      G.namedRows (G.geometricMixtureWeights P Q α) = G.geometricMixtureRows P Q α ∧
      ∀ R, sizeTotal (G.geometricMixtureWeights P Q α) R ≠ ⊤ := by
  intro α hα
  have hPp := Skeleton.isProperLaw_of_isDrawnRows hP
  have hPpos := Skeleton.isPositiveLaw_of_isDrawnRows hP
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  refine ⟨fun R p => ?_, fun R => ?_, namedRows_geometricMixtureWeights hPp.1 hQpos α,
    sizeTotal_geometricMixtureWeights_ne_top hPp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) hQp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) hQpos hα⟩
  · rw [geometricMixtureWeights_apply, if_pos (hPpos R p)]
    exact mul_pos (Real.rpow_pos_of_pos (hPpos R p) _) (Real.rpow_pos_of_pos (hQpos R p) _)
  · rw [treeTotal_eq_sizeTransform _ (fun T p => geometricMixtureWeights_nonneg P α
      (hQpos T p).le)]
    exact sizeTransform_geometricMixtureWeights hPp.1 hQpos α R

/-- **The geometric mixture at a law with zeros, through the chart on its support.** At proper
subcritical `P` (zeros allowed), drawn `Q`, a start `s` and `α ∈ (0, 1]`,
read on the restriction along the support of `P` at `s` (the start derives within the support:
`isMaskProductive_supportMask_of_isSubcriticalLaw`): the mixture weights are strictly positive
there, their tree total at every rule is `Z^{(α)}` of that rule, their named law is the rows of the
geometric mixture read there, and their size-weighted total from the start is finite. -/
theorem geometricMixture_mask_door [DecidableEq V] (s : V) (P Q : G.ProdFun)
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (hQ : Skeleton.IsDrawnRows G Q) :
    ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      (∀ R (p : (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).Production R),
        0 < G.keptProdFun (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
          (G.geometricMixtureWeights P Q α) R p) ∧
      (∀ R, treeTotal (G.keptProdFun (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
          (G.geometricMixtureWeights P Q α)) R =
        G.twoLawPoweredSum P Q α R.1) ∧
      (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).namedRows
          (G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
            (G.geometricMixtureWeights P Q α)) =
        G.keptProdFun (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
          (G.geometricMixtureRows P Q α) ∧
      sizeTotal (G.keptProdFun (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
          (G.geometricMixtureWeights P Q α))
        (G.keptStart (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)) ≠ ⊤ := by
  intro α hα
  have hα' : α ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hα
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQs := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  set ω := G.geometricMixtureWeights P Q α with hωdef
  set hs := isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s with hhs
  set H := G.restrictToKept (G.supportMask P) s hs with hH
  set c := G.keptProdFun (G.supportMask P) s hs ω with hc
  have hω0 : ∀ T (p : G.Production T), 0 ≤ ω T p := fun T p =>
    geometricMixtureWeights_nonneg P α (hQpos T p).le
  have hωpos : ∀ T (p : G.Production T), 0 < P T p → 0 < ω T p := fun T p hp => by
    rw [hωdef, geometricMixtureWeights_apply, if_pos hp]
    exact mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (hQpos T p) _)
  have hpartG : ∀ R, treeTotal ω R = G.twoLawPoweredSum P Q α R := fun R => by
    rw [treeTotal_eq_sizeTransform ω hω0]
    exact sizeTransform_geometricMixtureWeights hPp.1 hQpos α R
  -- off the support of `P` the weights vanish, so the restriction loses no tree total
  have hpart : ∀ R, treeTotal c R = G.twoLawPoweredSum P Q α R.1 := fun R => by
    rw [← hpartG]
    refine (TreeSystem.treeTotal_restrictToKept (G.supportMask P) s hs
      (fun T p => ENNReal.ofReal (ω T p)) R).trans ?_
    change _ = TreeSystem.treeTotal (fun T p => ENNReal.ofReal (ω T p)) R.1
    congr 1
    funext T p
    split_ifs with hp
    · rfl
    · rw [eq_comm, ENNReal.ofReal_eq_zero, hωdef, geometricMixtureWeights_of_not_pos Q α
        fun h => hp ((G.mem_supportMask P p).2 h)]
  have hrows : H.namedRows c = G.keptProdFun (G.supportMask P) s hs
      (G.geometricMixtureRows P Q α) := by
    have hZK : ∀ S, (sizeTransform H c 1 S).toReal =
        (G.twoLawPoweredSum P Q α S.1).toReal := fun S => by
      rw [← treeTotal_eq_sizeTransform c fun R p => hω0 R.1 p.1, hpart]
    funext R p
    rw [namedRows_apply]
    simp only [hZK]
    change _ = G.geometricMixtureRows P Q α R.1 p.1
    rw [geometricMixtureRows_apply,
      prod_pow_mult_reachSet R p fun S => (G.twoLawPoweredSum P Q α S).toReal]
    rfl
  -- the size: a derivation of the restriction is read as a derivation of `G`
  have hsizeG := sizeTotal_geometricMixtureWeights_ne_top hPp hPs hQp hQs hQpos hα'
  refine ⟨fun R p => hωpos R.1 p.1
      ((G.mem_supportMask P p.1).1 ((G.mem_keptProductiveMask _).1 p.2).1), hpart, hrows,
    ne_top_of_le_ne_top (hsizeG s)
      (sizeTotal_keptProdFun_le (G.supportMask P) s hs ω (G.keptStart _ s hs))⟩

/-! ### Tilted drawn rows -/

/-- **Tilted drawn rows through the chart.** At an admissible grammar with start `s` and positive
charge `γ`, base rows drawn at a positive charge `γ_b` and share vector `m_b` (either arm), and a
share vector `m⋆`: at every `ζ` such that the weights `P⁰·e^{−Σ_i ζ_i a_i}` have a finite tree
total at every rule and the drawn rows at `(γ, m⋆)` are their named law, these weights are strictly
positive and their size-weighted total is finite from every rule. -/
theorem drawnChart_door [DecidableEq V] (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut cutb : Bool) (γb mb : G.ProdFun) (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb)
    (k : ℕ) (a : Fin k → G.ProdFun) (mstar : G.ProdFun) (hmstar : G.IsShareVector mstar) :
    ∀ ζ : Fin k → ℝ,
      (∀ R, treeTotal (G := G)
        (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) R ≠ ⊤) →
      G.drawnChart cut γ mstar =
        G.namedRows
          (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) →
      (∀ R (p : G.Production R),
        0 < G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) ∧
      ∀ R, sizeTotal (G := G)
        (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) R ≠ ⊤ := by
  intro ζ hfin heq
  have hbpos : G.IsPositiveLaw (G.drawnChart cutb γb mb) := by
    cases cutb
    · exact (ChargedChartBijection.chart_mem hadm.productive hγb hmb).2.1
    · exact ((G.bijOn_chart_cutGraph hadm.productive (γ := γb) hγb).mapsTo
        hmb).2.1
  have hpos : ∀ R (p : G.Production R),
      0 < G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p) :=
    fun R p => mul_pos (hbpos R p) (Real.exp_pos _)
  have hsub := (drawnChart_safe hadm cut hmstar).2.2
  rw [heq] at hsub
  exact ⟨hpos, (sizeTotal_ne_top_iff_isSubcriticalLaw hadm.productive hpos hfin).2
    hsub⟩

end NamedLaw

end PricedGrammars
